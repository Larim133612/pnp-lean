import Pnp.Karp.Clique

/-!
# DNF NON-TAUTOLOGY: the language and the reduction

*Instance:* a Boolean formula in disjunctive normal form (a disjunction of terms, every term a
conjunction of literals).  *Question:* is the formula **not** a tautology, i.e. is there a truth
assignment making every term false?  (Its complement, DNF TAUTOLOGY, is the classical
coNP-complete problem of Cook 1971.)

## Encoding of instances

As for SAT (`Pnp/CookLevin/SAT.lean`): the rows `clauses w` are now the terms; position `j` of a
term holds `pos` (literal `xⱼ`), `neg` (literal `¬xⱼ`) or `zero` (variable absent).  A term is
true under `a` iff all its literals are (`TermTrue`).

## The reduction (from SAT)

`flipW` exchanges `pos` and `neg` symbol by symbol.  By De Morgan, an assignment satisfies every
clause of `w` iff it falsifies every term of `flipW w` (a term of `flipW w` is false iff some
literal of it is false iff the corresponding literal of the clause of `w` is true).
-/

namespace Pnp.Karp.NonTaut

open Pnp.CookLevin SatSym

/-- A literal symbol at position `j` is true under `a` (`zero` and `sep` impose nothing). -/
def litOk (a : ℕ → Bool) (j : ℕ) : SatSym → Prop
  | pos => a j = true
  | neg => a j = false
  | _ => True

/-- A term (conjunction) is true under `a` iff all its literals are true. -/
def TermTrue (a : ℕ → Bool) (t : List SatSym) : Prop := ∀ j < t.length, litOk a j (t.getD j zero)

/-- **DNF NON-TAUTOLOGY** over `SatSym`: some assignment makes every term false. -/
def NTLang : Millennium.Language (List SatSym) := fun w =>
  ∃ a : ℕ → Bool, ∀ t ∈ clauses w, ¬ TermTrue a t

/-- Exchange `pos` and `neg`. -/
def flipS : SatSym → SatSym
  | pos => neg
  | neg => pos
  | s => s

/-- Exchange `pos` and `neg` in every symbol of a word. -/
def flipW (w : List SatSym) : List SatSym := w.map flipS

end Pnp.Karp.NonTaut
