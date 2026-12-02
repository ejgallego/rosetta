/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import isabelle.*
import java.nio.charset.StandardCharsets.{ISO_8859_1, UTF_8}

object RosettaIsabelle {
  private val release = "Isabelle2025-2"

  private case class Reference(theory: String, kind: String, name: String) {
    def description: String = s"$theory $kind $name"

    def exportName: String = Export.THEORY_PREFIX + (kind match {
      case "constant" => "consts"
      case "theorem" => "thms"
      case _ => error(s"Unknown declaration kind: $kind (expected constant or theorem)")
    })

    def acceptsCommand(command: String): Boolean = kind match {
      case "constant" => Set("definition", "abbreviation", "fun", "function", "primrec")(command)
      case "theorem" => Set("lemma", "theorem", "corollary", "proposition")(command)
      case _ => false
    }
  }

  private case class Source(path: Path, digest: SHA1.Digest, text: String, syntax: Outer_Syntax) {
    val symbols: Symbol.Index = Symbol.Index(text)
    val commands: List[(Command_Span.Span, Text.Range)] = {
      var start = 0
      syntax.parse_spans(text).map { span =>
        val range = Text.Range(start, start + span.length)
        start = range.stop
        (span, range)
      }
    }

    def lspRange(range: Text.Range): JSON.Object.T = {
      def position(offset: Int): JSON.Object.T = {
        // Rosetta counts CR, LF and CRLF as line endings.
        val prefix = Line.normalize(text.substring(0, offset)).replace('\r', '\n')
        val pos = Line.Position.zero.advance(prefix)
        JSON.Object("line" -> pos.line, "character" -> pos.column)
      }
      JSON.Object("start" -> position(range.start), "end" -> position(range.stop))
    }
  }

  private def requireSuccessfulBuild(
    context: Export.Session_Context, session: String
  ): SQL.Database = {
    val db = context.session_db(session).getOrElse(error(s"Missing build database for $session"))
    if (!context.database_context.store.read_build(db, session).exists(_.ok)) {
      error(s"No successful build for $session")
    }
    db
  }

  private def readSource(
    context: Export.Session_Context, theory: Export.Theory_Context
  ): Source = {
    val files = theory(Export.FILES)
    val owner = files.session_name
    val db = requireSuccessfulBuild(context, owner)
    val store = context.database_context.store

    val file = theory.files0().headOption.map(_._2)
      .getOrElse(error(s"No theory source file for ${theory.theory}"))
    val archived = store.read_sources(db, owner, name = file).headOption
      .getOrElse(error(s"No archived source for $file in $owner"))
    val path = Path.explode(file).absolute
    val bytes = archived.bytes
    if (!path.is_file || Bytes.read(path) != bytes ||
        bytes.sha1_digest != archived.digest) {
      error(s"Source differs from the build database or is unavailable: $path")
    }
    val syntax = context.session_base.loaded_theory_syntax(theory.theory)
      .getOrElse(error(s"No theory syntax for ${theory.theory}"))
    Source(path, archived.digest, bytes.text, syntax)
  }

  private def piece(token: Token): JSON.Object.T = {
    val tokenType =
      if (token.is_command || token.is_keyword) "keyword"
      else if (token.is_comment) "comment"
      else if (token.is_string || token.kind == Token.Kind.CARTOUCHE) "string"
      else if (token.is_nat || token.is_float) "number"
      else ""
    JSON.Object("text" -> token.source, "tokenType" -> tokenType, "modifiers" -> Nil)
  }

  private def bindingName(token: Token): String = {
    if (!token.is_string) token.content
    else {
      // Isabelle/ML interprets numeric escapes as bytes. Present UTF-8 source to
      // the lexer as one character per byte, then decode the result as UTF-8.
      // Symbol.explode normalizes literal line endings before scanning.
      val spelling = Line.normalize(token.source).replace('\r', '\n')
      val byteSource = new String(spelling.getBytes(UTF_8), ISO_8859_1)
      val content = token.copy(source = byteSource).content
      // Input.source_content normalizes escaped CR and discards DEL padding.
      // Separately escaped CR and LF occupy separate symbol positions.
      val name = content.replace('\r', '\n').filterNot(_ == '\u007f')
      new String(name.getBytes(ISO_8859_1), UTF_8)
    }
  }

  private def readEntities(
    reference: Reference, theory: Export.Theory_Context
  ): Map[String, List[Export_Theory.Entity0]] = {
    val name = reference.exportName
    val owner = theory(Export.FILES).session_name
    if (!theory.get(name).exists(_.session_name == owner)) {
      error(s"No declaration export for ${reference.description}")
    }
    // Positions and names are in the entity header even with export_theory=false.
    Export_Theory.read_entities(theory, name, reference.kind, _ => Export_Theory.No_Content())
      .groupBy(_.name)
  }

  private def resolve(
    reference: Reference, candidates: List[Export_Theory.Entity0], source: Source
  ): JSON.Object.T = {
    val entity = candidates match {
      case List(entity) => entity
      case right => error(s"Expected one exact export for ${reference.description}, found ${right.size}")
    }
    val offset = entity.range
    if (entity.file.isEmpty || Path.explode(entity.file).absolute != source.path ||
        offset.start < 1 || offset.stop <= offset.start) {
      error(s"No source selection in the theory file for ${reference.description}")
    }
    val selection = source.symbols.decode(offset)
    val (span, range) = source.commands.find { case (span, range) =>
      reference.acceptsCommand(span.name) && range.contains(selection)
    }.getOrElse(error(s"No supported source command for ${reference.description}"))

    // Generated facts can inherit the position of a different authored binding.
    val starts = span.content.iterator.scanLeft(range.start)(_ + _.source.length)
    val binding = starts.zip(span.content.iterator).collectFirst {
      case (start, token) if token.is_name && {
        val stop = start + token.source.length
        val wholeToken = start == selection.start && selection.stop == stop
        // Isabelle can report the content range inside a quoted binding.
        wholeToken || (token.is_string && start < selection.start && selection.stop < stop)
      } => bindingName(token)
    }
    if (!binding.exists(name => entity.name == name || entity.name.endsWith("." + name))) {
      error(s"No matching authored name for ${reference.description}")
    }

    JSON.Object(
      "theory" -> reference.theory,
      "kind" -> reference.kind,
      "name" -> entity.name,
      "sourceSha1" -> source.digest.toString,
      "selectionRange" -> source.lspRange(selection),
      "excerpt" -> JSON.Object(
        "location" -> JSON.Object(
          "uri" -> source.path.java_path.toUri.toASCIIString,
          "range" -> source.lspRange(range)),
        "languageId" -> "isabelle",
        "pieces" -> span.content.map(piece)))
  }

  def run(args: List[String]): Unit = {
    val dirs = List.newBuilder[Path]
    val getopts = Getopts("""
Usage: isabelle scala isabelle/resolve.scala [-d DIR] SESSION THEORY KIND NAME [THEORY KIND NAME ...]

  Read a successful Isabelle2025-2 session build. Use the session-qualified
  theory name (e.g. HOL.HOL) and the exact exported constant or theorem name.
""", "d:" -> (dir => dirs += Path.explode(dir)))
    val (session, references) = getopts(args) match {
      case session :: rest if rest.nonEmpty && rest.length % 3 == 0 =>
        (session, rest.grouped(3).map {
          case List(theory, kind, name) => Reference(theory, kind, name)
          case _ => getopts.usage()
        }.toList)
      case _ => getopts.usage()
    }
    if (Isabelle_System.isabelle_name() != release) error(s"Expected $release")

    val options = Options.init()
    val background = Sessions.background(options, session, dirs = dirs.result())
    val output = using(Export.open_session_context(Store(options), background)) { context =>
      requireSuccessfulBuild(context, session)
      val sources = scala.collection.mutable.Map.empty[String, Source]
      val entities = scala.collection.mutable.Map.empty[(String, String),
        Map[String, List[Export_Theory.Entity0]]]
      references.map { reference =>
        val theory = context.theory(reference.theory)
        val names = entities.getOrElseUpdate((reference.theory, reference.kind),
          readEntities(reference, theory))
        val source = sources.getOrElseUpdate(reference.theory, readSource(context, theory))
        resolve(reference, names.getOrElse(reference.name, Nil), source)
      }
    }
    println(JSON.Format(JSON.Object(
      "version" -> 2, "isabelle" -> release, "session" -> session, "declarations" -> output)))
  }
}

@main def resolve(args: String*): Unit = {
  try RosettaIsabelle.run(args.toList)
  catch {
    case Exn.ERROR(message) =>
      Console.err.println(message)
      sys.exit(1)
  }
}
