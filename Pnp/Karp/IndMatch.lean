import Pnp.Karp.TFIS

/-!
# INDUCED MATCHING: the language and the reduction instance

INDUCED MATCHING is NP-complete (Stockmeyer–Vazirani 1982; Cameron 1989): is there a
matching of at least `k` edges such that no edge of the graph joins two of its edges?

## Encoding

As for `ISLang` (`Pnp/Karp/IndSet.lean`): rows `clauses w = kr :: rows`, `k = |kr|`, `rows` an
adjacency matrix on `n = |rows|` vertices, `TFIS.tAdj` (distinct, either entry `pos`).  A
matching is a set `E` of pairs `(a, b)` with `a < b < n` adjacent; it is induced if for distinct
`e, f ∈ E` every end of `e` differs from and is not adjacent to every end of `f`.

## The reduction (from INDEPENDENT SET, M34)

Add a pendant vertex `n + u` to every vertex `u` (rows truncated to `[0, n)`; `imRow`), same
`k`.  An independent set `S` gives the induced matching `{(u, n + u) | u ∈ S}`; conversely one
original end of every edge of an induced matching gives an independent set of the same size.
-/

namespace Pnp.Karp.IndMatch

open Pnp.CookLevin SatSym Pnp.Karp.TFIS Pnp.Karp.POKnap

/-- **INDUCED MATCHING** over `SatSym` (see the module docstring). -/
def IMLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | kr :: rows => ∃ E : Finset (ℕ × ℕ), kr.length ≤ E.card ∧
      (∀ e ∈ E, e.1 < e.2 ∧ e.2 < rows.length ∧ tAdj rows e.1 e.2) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ a ∈ [e.1, e.2], ∀ b ∈ [f.1, f.2], a ≠ b ∧ ¬ tAdj rows a b

/-- Row `u < n` of the instance: the original row restricted to `[0, n)`, plus `n + u`. -/
def imRow (rows : List (List SatSym)) (u : ℕ) : List SatSym :=
  (List.range (2 * rows.length)).map fun c =>
    if c < rows.length then ent rows u c else if c = rows.length + u then pos else zero

/-- The **INDUCED MATCHING** instance of the INDEPENDENT SET word `x`. -/
def IMI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (kr :: ((List.range rows.length).map (imRow rows) ++
      List.replicate rows.length [])).flatMap (· ++ [sep])

end Pnp.Karp.IndMatch
