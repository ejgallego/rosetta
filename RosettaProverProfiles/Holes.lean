/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document

public section

namespace Rosetta.ProverProfiles
open Lean

private def matchLiteral? (text : String) (p : String.Pos.Raw) (lit : String) :
    Option String.Pos.Raw := Id.run do
  let mut q := p
  let mut l : String.Pos.Raw := 0
  while !l.atEnd lit do
    if q.atEnd text || q.get text != l.get lit then
      return none
    q := q.next text
    l := l.next lit
  return some q

private def rangeOfBytes? (source : SourceIndex) (startByte stopByte : Nat) : Option Lsp.Range := do
  let s ← source.position? startByte
  let e ← source.position? stopByte
  return ⟨s, e⟩

private def skipLineComment (text : String) (p : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut q := p
  while !q.atEnd text do
    let c := q.get text
    q := q.next text
    if c == '\n' then break
  return q

private def skipCStyleString (text : String) (p : String.Pos.Raw) : String.Pos.Raw := Id.run do
  -- `p` points right after the opening `"`.
  let mut q := p
  while !q.atEnd text do
    let c := q.get text
    q := q.next text
    if c == '\\' && !q.atEnd text then
      q := q.next text
    else if c == '"' then
      break
  return q

private def skipCoqString (text : String) (p : String.Pos.Raw) : String.Pos.Raw := Id.run do
  -- `p` points right after the opening `"`. Rocq escapes `"` as `""`.
  let mut q := p
  while !q.atEnd text do
    let c := q.get text
    q := q.next text
    if c == '"' then
      if !q.atEnd text && q.get text == '"' then
        q := q.next text
      else
        break
  return q

private def skipNestedBlock (text : String) (p : String.Pos.Raw) (openDelim closeDelim : String)
    (skipStrings : Bool := false) (coqStrings : Bool := false) : String.Pos.Raw := Id.run do
  -- `p` points right after the first `openDelim`.
  let mut q := p
  let mut depth : Nat := 1
  while !q.atEnd text && depth > 0 do
    if let some q' := matchLiteral? text q openDelim then
      depth := depth + 1
      q := q'
    else if let some q' := matchLiteral? text q closeDelim then
      depth := depth - 1
      q := q'
    else if skipStrings && q.get text == '"' then
      let afterQuote := q.next text
      q := if coqStrings then skipCoqString text afterQuote else skipCStyleString text afterQuote
    else
      q := q.next text
  return q

private def skipCharLiteral? (text : String) (p : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  -- `p` points at `'`. Matches `'\...'` or `'<single non-quote/newline char>'`
  -- without swallowing Rust lifetimes (`'a`, `'static`) or Lean identifier primes.
  if p.atEnd text || p.get text != '\'' then return none
  let q := p.next text
  if q.atEnd text then return none
  let c := q.get text
  if c == '\'' || c == '\n' || c == '\r' then return none
  if c == '\\' then
    let mut r := q.next text
    if r.atEnd text then return none
    r := r.next text
    let mut steps := 0
    while !r.atEnd text && steps < 16 do
      let ch := r.get text
      if ch == '\'' then return some (r.next text)
      if ch == '\n' || ch == '\r' then return none
      r := r.next text
      steps := steps + 1
    return none
  else
    let r := q.next text
    if !r.atEnd text && r.get text == '\'' then
      return some (r.next text)
    else return none

private def skipRustRawString? (text : String) (p : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  -- Handles `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`.
  let mut q := p
  if q.atEnd text then return none
  let c0 := q.get text
  if c0 == 'b' || c0 == 'c' then
    q := q.next text
    if q.atEnd text || q.get text != 'r' then return none
    q := q.next text
  else if c0 == 'r' then
    q := q.next text
  else
    return none
  let mut hashes : Nat := 0
  while !q.atEnd text && q.get text == '#' do
    hashes := hashes + 1
    q := q.next text
  if q.atEnd text || q.get text != '"' then return none
  q := q.next text
  while !q.atEnd text do
    if q.get text == '"' then
      let mut r := q.next text
      let mut matched := 0
      while matched < hashes && !r.atEnd text && r.get text == '#' do
        matched := matched + 1
        r := r.next text
      if matched == hashes then
        return some r
    q := q.next text
  return some q

private def isAsciiIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isAsciiIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isCoqIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || (c.toNat ≥ 0x80 && !c.isWhitespace)

private def isCoqIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || (c.toNat ≥ 0x80 && !c.isWhitespace)

private def isIsabelleIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIsabelleIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Observe Lean 4 proof holes (`sorry`, `admit`) and `axiom` declarations in
`text` (skipping comments, strings, char literals, and `«...»` escaped
identifiers), augmented by any `"declaration uses 'sorry'"` diagnostics whose
line does not already carry a source-level proof hole (catching macro-expanded
`sorry`). Reports lexical/diagnostic evidence, not a kernel axiom audit. -/
def observeLeanHoles (text : String) (diagnostics : Array Lsp.Diagnostic := #[]) :
    Array ObservedHole := Id.run do
  let source := SourceIndex.ofString text
  let mut holes : Array ObservedHole := #[]
  let mut p : String.Pos.Raw := 0
  let mut prevChar? : Option Char := none
  while !p.atEnd text do
    if let some p' := matchLiteral? text p "--" then
      p := skipLineComment text p'
      prevChar? := some '\n'
    else if let some p' := matchLiteral? text p "/-" then
      p := skipNestedBlock text p' "/-" "-/"
      prevChar? := some ' '
    else if p.get text == '"' then
      p := skipCStyleString text (p.next text)
      prevChar? := some '"'
    else if p.get text == '«' then
      let mut q := p.next text
      while !q.atEnd text do
        let c := q.get text
        q := q.next text
        if c == '»' then break
      p := q
      prevChar? := some '»'
    else if p.get text == '\'' && !(prevChar?.any Lean.isIdRest) then
      if let some p' := skipCharLiteral? text p then
        p := p'
        prevChar? := some '\''
      else
        prevChar? := some '\''
        p := p.next text
    else if Lean.isIdFirst (p.get text) then
      let start := p
      let mut q := p.next text
      while !q.atEnd text && Lean.isIdRest (q.get text) do
        q := q.next text
      let tok := String.Pos.Raw.extract text start q
      if prevChar? != some '.' then
        if tok == "sorry" || tok == "admit" then
          if let some r := rangeOfBytes? source start.byteIdx q.byteIdx then
            holes := holes.push {
              kind := .proofHole, range := r, label := tok
              detail := s!"Lean 4 source token '{tok}'" }
        else if tok == "axiom" then
          if let some r := rangeOfBytes? source start.byteIdx q.byteIdx then
            holes := holes.push {
              kind := .assumption, range := r, label := "axiom"
              detail := "Lean 4 axiom declaration" }
      prevChar? := if q > start then some ((q.prev text).get text) else prevChar?
      p := q
    else
      prevChar? := some (p.get text)
      p := p.next text
  for diag in diagnostics do
    if diag.message.contains "declaration uses 'sorry'" then
      let covered := holes.any fun h =>
        h.kind == .proofHole && h.range.start.line == diag.range.start.line
      if !covered then
        holes := holes.push {
          kind := .proofHole, range := diag.range, label := "sorry"
          detail := "Lean 4 diagnostic: declaration uses 'sorry'" }
  return holes

/-- Observe Rocq/Coq proof holes (`Admitted`, `admit`) and global assumptions
(`Axiom`, `Axioms`, `Parameter`, `Parameters`, `Conjecture`, `Conjectures`) in
`text`, skipping nested `(* ... *)` comments and `"..."` strings. Section-local
`Variable`/`Hypothesis` declarations are not flagged. -/
def observeCoqHoles (text : String) : Array ObservedHole := Id.run do
  let source := SourceIndex.ofString text
  let mut holes : Array ObservedHole := #[]
  let mut p : String.Pos.Raw := 0
  let mut prevChar? : Option Char := none
  while !p.atEnd text do
    if let some p' := matchLiteral? text p "(*" then
      p := skipNestedBlock text p' "(*" "*)" (skipStrings := true) (coqStrings := true)
      prevChar? := some ' '
    else if p.get text == '"' then
      p := skipCoqString text (p.next text)
      prevChar? := some '"'
    else if isCoqIdentStart (p.get text) then
      let start := p
      let mut q := p.next text
      while !q.atEnd text && isCoqIdentCont (q.get text) do
        q := q.next text
      let tok := String.Pos.Raw.extract text start q
      if prevChar? != some '.' then
        match tok with
        | "Admitted" =>
          if let some r := rangeOfBytes? source start.byteIdx q.byteIdx then
            holes := holes.push {
              kind := .proofHole, range := r, label := tok
              detail := "Rocq Admitted proof" }
        | "admit" =>
          if let some r := rangeOfBytes? source start.byteIdx q.byteIdx then
            holes := holes.push {
              kind := .proofHole, range := r, label := tok
              detail := "Rocq admit tactic" }
        | "Axiom" | "Axioms" | "Parameter" | "Parameters" | "Conjecture" | "Conjectures" =>
          if let some r := rangeOfBytes? source start.byteIdx q.byteIdx then
            holes := holes.push {
              kind := .assumption, range := r, label := tok
              detail := s!"Rocq {tok} assumption" }
        | _ => pure ()
      prevChar? := if q > start then some ((q.prev text).get text) else prevChar?
      p := q
    else
      prevChar? := some (p.get text)
      p := p.next text
  return holes

private def observeIsabelleLexicalHoles (text : String) (includeProofHoles : Bool) :
    Array ObservedHole := Id.run do
  let source := SourceIndex.ofString text
  let mut holes : Array ObservedHole := #[]
  let mut p : String.Pos.Raw := 0
  let mut prevChar? : Option Char := none
  while !p.atEnd text do
    if let some p' := matchLiteral? text p "(*" then
      p := skipNestedBlock text p' "(*" "*)"
      prevChar? := some ' '
    else if let some p' := matchLiteral? text p "\\<open>" then
      p := skipNestedBlock text p' "\\<open>" "\\<close>"
      prevChar? := some ' '
    else if p.get text == '‹' then
      p := skipNestedBlock text (p.next text) "‹" "›"
      prevChar? := some ' '
    else if let some p' := matchLiteral? text p "\\<" then
      let mut q := p'
      while !q.atEnd text do
        let c := q.get text
        q := q.next text
        if c == '>' || c == '\n' then break
      p := q
      prevChar? := some '>'
    else if p.get text == '"' then
      p := skipCStyleString text (p.next text)
      prevChar? := some '"'
    else if isIsabelleIdentStart (p.get text) then
      let start := p
      let mut q := p.next text
      while !q.atEnd text && isIsabelleIdentCont (q.get text) do
        q := q.next text
      let tok := String.Pos.Raw.extract text start q
      if prevChar? != some '.' then
        if includeProofHoles && (tok == "sorry" || tok == "oops") then
          if let some r := rangeOfBytes? source start.byteIdx q.byteIdx then
            holes := holes.push {
              kind := .proofHole, range := r, label := tok
              detail := s!"Isabelle {tok}" }
        else if tok == "axiomatization" then
          if let some r := rangeOfBytes? source start.byteIdx q.byteIdx then
            holes := holes.push {
              kind := .assumption, range := r, label := "axiomatization"
              detail := "Isabelle axiomatization" }
      prevChar? := if q > start then some ((q.prev text).get text) else prevChar?
      p := q
    else
      prevChar? := some (p.get text)
      p := p.next text
  return holes

/-- Observe Isabelle proof holes (`sorry`, `oops`) and `axiomatization`
commands in `text`, skipping `(* ... *)` comments, `\<open>...\<close>` and
`‹...›` cartouches, Isabelle symbol escapes `\<...>`, and quoted inner syntax. -/
def observeIsabelleHoles (text : String) : Array ObservedHole :=
  observeIsabelleLexicalHoles text (includeProofHoles := true)

/-- Combine Isabelle PIDE `text_improper` semantic decoration ranges (`sorry`,
`oops`) with lexical `axiomatization` detection for a verified scratch theory. -/
def observeIsabellePideHoles (source : SourceIndex) (improperRanges : Array Lsp.Range) :
    Array ObservedHole := Id.run do
  let mut holes : Array ObservedHole := #[]
  for range in improperRanges do
    if let some (s, e) := source.byteRange? range then
      let tok := (String.Pos.Raw.extract source.text ⟨s⟩ ⟨e⟩).trimAscii.toString
      if tok == "sorry" || tok == "oops" then
        holes := holes.push {
          kind := .proofHole, range, label := tok
          detail := s!"Isabelle PIDE text_improper: {tok}" }
  for hole in observeIsabelleLexicalHoles source.text (includeProofHoles := false) do
    holes := holes.push hole
  return holes.qsort fun a b => compare a.range.start b.range.start == .lt

/-- Observe Rust unfinished-implementation stub macros (`todo!`,
`unimplemented!`) in `text`, skipping `//` comments, nested `/* ... */`
comments, normal/raw/byte/C string literals, and char literals without
misclassifying Rust lifetimes (`'a`, `'static`). -/
def observeRustHoles (text : String) : Array ObservedHole := Id.run do
  let source := SourceIndex.ofString text
  let mut holes : Array ObservedHole := #[]
  let mut p : String.Pos.Raw := 0
  let mut prevChar? : Option Char := none
  while !p.atEnd text do
    if let some p' := matchLiteral? text p "//" then
      p := skipLineComment text p'
      prevChar? := some '\n'
    else if let some p' := matchLiteral? text p "/*" then
      p := skipNestedBlock text p' "/*" "*/"
      prevChar? := some ' '
    else if let some p' := skipRustRawString? text p then
      p := p'
      prevChar? := some '"'
    else if let some p' := matchLiteral? text p "b\"" then
      p := skipCStyleString text p'
      prevChar? := some '"'
    else if let some p' := matchLiteral? text p "c\"" then
      p := skipCStyleString text p'
      prevChar? := some '"'
    else if p.get text == '"' then
      p := skipCStyleString text (p.next text)
      prevChar? := some '"'
    else if p.get text == '\'' then
      if let some p' := skipCharLiteral? text p then
        p := p'
        prevChar? := some '\''
      else
        prevChar? := some '\''
        p := p.next text
    else if let some p' := matchLiteral? text p "r#" then
      -- Raw identifier like `r#todo` (not a macro invocation if raw ident, skip `r#` + ident).
      let mut q := p'
      while !q.atEnd text && isAsciiIdentCont (q.get text) do
        q := q.next text
      prevChar? := if q > p then some ((q.prev text).get text) else prevChar?
      p := q
    else if isAsciiIdentStart (p.get text) then
      let start := p
      let mut q := p.next text
      while !q.atEnd text && isAsciiIdentCont (q.get text) do
        q := q.next text
      let tok := String.Pos.Raw.extract text start q
      if prevChar? != some '.' && (tok == "todo" || tok == "unimplemented") then
        let mut r := q
        while !r.atEnd text && (r.get text == ' ' || r.get text == '\t') do
          r := r.next text
        if !r.atEnd text && r.get text == '!' then
          let afterBang := r.next text
          if afterBang.atEnd text || afterBang.get text != '=' then
            if let some range := rangeOfBytes? source start.byteIdx afterBang.byteIdx then
              holes := holes.push {
                kind := .stub, range, label := tok ++ "!"
                detail := s!"Rust {tok}! stub macro" }
            prevChar? := some '!'
            p := afterBang
            continue
      prevChar? := if q > start then some ((q.prev text).get text) else prevChar?
      p := q
    else
      prevChar? := some (p.get text)
      p := p.next text
  return holes

end Rosetta.ProverProfiles
