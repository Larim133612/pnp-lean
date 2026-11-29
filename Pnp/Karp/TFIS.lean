import Pnp.Karp.IndSet
import Pnp.Karp.POKnap

/-!
# INDEPENDENT SET in triangle-free graphs: the language and the reduction instance

INDEPENDENT SET remains NP-complete for triangle-free graphs (Poljak 1974): subdividing every
edge twice adds exactly one to the independence number per edge.

## Encoding

As for `ISLang` (`Pnp/Karp/IndSet.lean`): rows `clauses w = kr :: rows`, `k = |kr|`, `rows` an
adjacency matrix on `n = |rows|` vertices; `u, v` are adjacent (`tAdj`) iff `u ≠ v` and the
entry `(u, v)` or `(v, u)` is `pos`.  `TFISLang w` holds iff the graph has no triangle and
`ISLang w` (an independent set of at least `k` vertices).

## The reduction (from INDEPENDENT SET, M34)

For `kr :: rows` (`n = |rows|`): the vertices `i < n`, and for every pair `p < n²`,
`(i, j) = (p / n, p % n)`, two vertices `a_p = n + 2p`, `b_p = n + 2p + 1` with the edge
`a_p — b_p`; if `i < j` are adjacent (`tE`) also `i — a_p` and `b_p — j`.  The new bound is
`k + n²`.  Every gadget `{a_p, b_p}` holds at most one vertex of an independent set, and holds
none only if `i` and `j` are both in it; dropping one end of every such edge leaves an
independent set of the original graph.
-/

namespace Pnp.Karp.TFIS

open Pnp.CookLevin SatSym Pnp.Karp.IndSet Pnp.Karp.POKnap

/-- Adjacency in the graph `rows`: distinct, and either entry is `pos`. -/
def tAdj (rows : List (List SatSym)) (u v : ℕ) : Prop :=
  u ≠ v ∧ (ent rows u v = pos ∨ ent rows v u = pos)

/-- **INDEPENDENT SET in triangle-free graphs** over `SatSym` (see the module docstring). -/
def TFISLang : Millennium.Language (List SatSym) := fun w =>
  (match clauses w with
    | [] => True
    | _ :: rows => ∀ a < rows.length, ∀ b < rows.length, ∀ c < rows.length,
        tAdj rows a b → tAdj rows b c → tAdj rows a c → False) ∧
    ISLang w

/-- The pair `p` is an edge `i < j` of `rows` (`(i, j) = (p / n, p % n)`). -/
def tE (rows : List (List SatSym)) (p : ℕ) : Prop :=
  p / rows.length < p % rows.length ∧ tAdj rows (p / rows.length) (p % rows.length)

instance (rows : List (List SatSym)) (p : ℕ) : Decidable (tE rows p) := by
  unfold tE tAdj; infer_instance

/-- The rows of the gadget of the pair `p` (vertices `a_p`, `b_p`). -/
def tfRows (rows : List (List SatSym)) (p : ℕ) : List (List SatSym) :=
  let n := rows.length
  [(List.range (n + 2 * p + 2)).map fun c =>
      if c = n + 2 * p + 1 ∨ (tE rows p ∧ c = p / n) then pos else zero,
    (List.range n).map fun c => if tE rows p ∧ c = p % n then pos else zero]

/-- The **triangle-free INDEPENDENT SET** instance of the INDEPENDENT SET word `x`. -/
def TFI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (List.replicate (kr.length + rows.length * rows.length) zero ::
      (List.replicate rows.length [] ++
        (List.range (rows.length * rows.length)).flatMap (tfRows rows))).flatMap (· ++ [sep])

end Pnp.Karp.TFIS
