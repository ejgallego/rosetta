# Isabelle declarations

Use this resolver to attach an authored definition or theorem statement to a
document by its exact Isabelle export name. It uses the build database and
outer syntax parser from [Isabelle2025-2](https://isabelle.in.tum.de/website-Isabelle2025-2/index.html).
The built-in VS Code server advertises positional definition links. This
resolver answers name-based requests from session exports.

Run from the Rosetta checkout with the pinned Isabelle2025-2 release
(runtime ID `89701cf1768e`):

~~~sh
isabelle scala isabelle/resolve.scala HOL \
  HOL.HOL theorem HOL.if_True \
  HOL.HOL constant HOL.If > declarations.json
~~~

Pass the build session followed by one or more triples consisting of the
session-qualified theory name, entity kind, and exact exported name. The entity
kind is `constant` or `theorem`. The theory name and the entity name come from
different Isabelle namespaces. For a custom session, build it first and pass
the same session directories with `-d DIR` before the session name. The resolver
can also read theories from the session's parent heap chain. The requested
session and the theory's owning session must both have successful build records.

To retrieve the statement cited by the Holistcic blueprint, use the HOL
session from Holistcic's pinned Isabelle installation:

~~~sh
holistcic="$HOME/research/holistcic"
"$holistcic/.tools/Isabelle2025-2/bin/isabelle" scala isabelle/resolve.scala \
  HOL HOL.HOL theorem HOL.if_True > declarations.json
~~~

## Output

The JSON object contains `version` (currently 2), `isabelle`, `session`, and an
ordered `declarations` array. Each entry contains `theory`, `kind`, `name`,
`sourceSha1` (Isabelle's digest of the whole source file), `selectionRange`, and
`excerpt`. Decode `excerpt` with Rosetta's `FromJson SourceExcerpt` instance.
Regenerate any version 1 exports.

The excerpt contains `location`, `languageId`, and `pieces`. Its location's URI
names the local theory file and its range covers the outer syntax command.
The declaration's sibling `selectionRange` covers the authored name within
that command in the same file. Both ranges use zero-based UTF-16 positions,
with LF, CRLF, and bare CR each counting as one line ending. A quoted binding's
selection uses Isabelle's reported range inside the quotes, including any
positions within byte escapes. The exported name uses Isabelle/ML's decoded
spelling, with normalized line endings and DEL padding removed.
Concatenate `excerpt.pieces[*].text` for the original source, including Isabelle
symbol escapes and line endings. Token styles come from Isabelle's outer lexer.
A theorem excerpt ends before its proof commands. If one command declares
several names, the excerpt contains the whole command.

The resolver supports named constants in `definition`, `abbreviation`, `fun`,
`function`, and `primrec` commands and named facts in `lemma`, `theorem`,
`corollary`, and `proposition` commands. A successful lookup requires a
matching authored name at the exported position and a local theory file whose
bytes match the archive. A missing or ambiguous name, an unsupported command,
or a stale source file fails the batch before JSON is emitted. Run it against
a completed build with stable sources and databases.

The export supplies source evidence for Holistcic's declaration references.
Blueprint capture needs a consumer-side connection to use the resolved
reference. Correspondence claims still require their own assessment.

## Validation

With a distribution that includes the HOL heap and build database:

~~~sh
lake build
python3 tests/isabelle/check.py /path/to/Isabelle2025-2/bin/isabelle
~~~

The test builds a small temporary Isabelle session and checks quoted bindings,
exact excerpts, and UTF-16 positions in Unicode source with LF, CRLF, and bare CR
by decoding the results through Rosetta. It also checks rejection of missing or generated names,
stale source files, and a parent-theory lookup through a failed child session.
