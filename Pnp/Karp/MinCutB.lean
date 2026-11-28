import Pnp.Karp.MaxCut

/-!
# MINIMUM CUT INTO BOUNDED SETS (unit weights): the language and the reduction instance

Garey–Johnson ND17.  *Instance:* a graph `G = (V, E)`, specified vertices `s, t ∈ V`, positive
integers `B ≤ |V|` and `K`.  *Question:* is there a partition of `V` into disjoint sets `V₁ ∋ s`,
`V₂ ∋ t` with `|V₁|, |V₂| ≤ B` such that at most `K` edges join `V₁` and `V₂`?  Garey–Johnson
state the problem with edge weights and note that it remains NP-complete for unit weights and
`B = |V| / 2`; this file treats the unit-weight problem.

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w = kr :: br :: sr :: tr :: rows`, with
`K = |kr|`, `B = |br|`, `s = |sr|`, `t = |tr|` (unary), and `rows` the graph on `[0, n)`,
`n = |rows|`, by its lower triangle exactly as for MAX CUT (`Pnp/Karp/MaxCut.lean`; `cutVal`).
A partition is a side map `side : ℕ → Bool` (`V₁ = {i < n | side i}`).

## The reduction (from MAX CUT, M56; Garey–Johnson–Stockmeyer)

For a MAX CUT instance `kr :: rows` (`K = |kr|`, `n = |rows|`): add `n + 2` isolated vertices
(`N = 2n + 2` vertices), take the complement `H` on `[0, N)`, `B = n + 1`, `s = n`, `t = n + 1`
and the bound `(n + 1)² - K`.  Both sides of a partition have exactly `n + 1` vertices, and then
`cut_H = (n + 1)² - cut_G`; the isolated vertices allow every cut of `G` to be balanced with `s`,
`t` on different sides.  (`mbT`; python brute force on random small graphs agrees.)
-/

namespace Pnp.Karp.MinCutB

open Pnp.CookLevin SatSym Pnp.Karp.MaxCut

/-- **MINIMUM CUT INTO BOUNDED SETS** (unit weights) over `SatSym` (see the module docstring). -/
def MBLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: br :: sr :: tr :: rows =>
      sr.length < rows.length ∧ tr.length < rows.length ∧
      ∃ side : ℕ → Bool, side sr.length = true ∧ side tr.length = false ∧
        ((Finset.range rows.length).filter (fun i => side i = true)).card ≤ br.length ∧
        ((Finset.range rows.length).filter (fun i => side i = false)).card ≤ br.length ∧
        cutVal rows side ≤ kr.length
  | _ => False

/-- Row `i` of the complement `H` of `G` plus isolated vertices (lower triangle, length `i`). -/
def hRow (rows : List (List SatSym)) (i : ℕ) : List SatSym :=
  if i < rows.length then
    (List.range i).map fun j => if (rows.getD i []).getD j zero = pos then zero else pos
  else List.replicate i pos

/-- The generic transformer on MAX CUT words `kr :: rows`. -/
def mbT (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows =>
      (List.replicate ((rows.length + 1) ^ 2 - kr.length) zero ::
        List.replicate (rows.length + 1) zero :: List.replicate rows.length zero ::
        List.replicate (rows.length + 1) zero ::
        (List.range (2 * rows.length + 2)).map (hRow rows)).flatMap (· ++ [sep])

/-- The **MINIMUM CUT INTO BOUNDED SETS** instance of the formula `w`. -/
def MBI (w : List SatSym) : List SatSym := mbT (MCI w)

end Pnp.Karp.MinCutB
