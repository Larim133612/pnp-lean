import Pnp.Karp.Longest

/-!
# DISJOINT CONNECTING PATHS: the language and the reduction instance

Garey–Johnson ND40.  *Instance:* a graph `G = (V, E)` and a collection of disjoint vertex pairs
`(s₁, t₁), …, (s_k, t_k)`.  *Question:* does `G` contain `k` mutually vertex-disjoint paths,
one connecting `sᵢ` and `tᵢ` for each `i`?

## Encoding of instances

Rows `clauses w = hr :: rest`, `n = |hr|`: the graph on `[0, n)` is given by the rows
`rest.take n` with the adjacency `adjR` of `Pnp/Karp/Longest.lean`; every further row `r` of
`P = rest.drop n` is a pair: the positions of its `pos` symbols, which must be exactly two,
`s < t` (`pairOf`).  A solution assigns to every pair `i` a list `σᵢ` (a path: from `sᵢ` to `tᵢ`,
along edges, vertices `< n`); all the paths together have no repeated vertex (in particular each
is simple and the pairs are disjoint).

## The reduction (from SAT)

For a dense CNF word `w` with clauses `c₀, …, c_{M-1}` (`M = mC w`) and `L = NV w`:

* variable terminals `s_j = 2j`, `t_j = 2j + 1` (`j < L`), clause terminals `c_k = 2L + 2k`,
  `c'_k = 2L + 2k + 1` (`k < M`);
* for every `k < M`, `j < L` three vertices `ob k j + 0` (the occurrence vertex `v_{k,j}`),
  `ob k j + 1`, `ob k j + 2` (dummies), `ob k j = 2L + 2M + 3 (k L + j)`; `n = 2L + 2M + 3 M L`;
* the positive route of `j`: `s_j, rP j 0, …, rP j (M-1), t_j` with `rP j k = v_{k,j}` if
  `sy w k j = pos` and the dummy `ob k j + 1` otherwise; the negative route likewise with `rN`,
  `neg` and `ob k j + 2`; consecutive route vertices are adjacent;
* `c_k` and `c'_k` are adjacent to `v_{k,j}` for every literal `(k, j)`;
* the pairs `(s_j, t_j)` and `(c_k, c'_k)`.

The path of `j` is one of its two routes (`x_j` true: the negative route, which blocks the
negative occurrences); the path of clause `k` is `c_k, v_{k,j}, c'_k` for an occurrence not
blocked, i.e. a true literal.
-/

namespace Pnp.Karp.DisjPaths

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

/-- The pair of a pair row: its first two `pos` positions. -/
def posIdx (r : List SatSym) : List ℕ := (List.range r.length).filter fun p => r.getD p zero = pos

/-- **DISJOINT CONNECTING PATHS** over `SatSym` (see the module docstring). -/
def DPLang : Millennium.Language (List SatSym) := fun w =>
  ∃ hr rest, clauses w = hr :: rest ∧ (∀ r ∈ rest.drop hr.length, (posIdx r).length = 2) ∧
    ∃ σs : List (List ℕ), σs.length = (rest.drop hr.length).length ∧ σs.flatten.Nodup ∧
      ∀ i < σs.length,
        (σs.getD i []).head? = ((posIdx ((rest.drop hr.length).getD i [])).head?) ∧
        (σs.getD i []).getLast? = ((posIdx ((rest.drop hr.length).getD i [])).getLast?) ∧
        (∀ v ∈ σs.getD i [], v < hr.length) ∧
        ∀ m, m + 1 < (σs.getD i []).length →
          adjR (rest.take hr.length) ((σs.getD i []).getD m 0) ((σs.getD i []).getD (m + 1) 0)

/-! ## The graph of the reduction -/

/-- The base index of the three vertices of `(k, j)`. -/
def ob (L M k j : ℕ) : ℕ := 2 * L + 2 * M + 3 * (k * L + j)

/-- Position `k` of the positive route of variable `j`. -/
def rP (w : List SatSym) (L M j k : ℕ) : ℕ := if sy w k j = pos then ob L M k j else ob L M k j + 1

/-- Position `k` of the negative route of variable `j`. -/
def rN (w : List SatSym) (L M j k : ℕ) : ℕ := if sy w k j = neg then ob L M k j else ob L M k j + 2

/-- A route of variable `j` as a vertex list `s_j, r 0, …, r (M-1), t_j`. -/
def route (M j : ℕ) (r : ℕ → ℕ) : List ℕ :=
  2 * j :: ((List.range M).map r ++ [2 * j + 1])

/-- `u` and `v` are consecutive in the list `l` (in this order). -/
def consec (l : List ℕ) (u v : ℕ) : Prop := ∃ m < l.length, m + 1 < l.length ∧ l.getD m 0 = u ∧ l.getD (m + 1) 0 = v

/-- The directed form of the edges: route steps and clause–occurrence edges. -/
def dEdge (w : List SatSym) (u v : ℕ) : Prop :=
  (∃ j < NV w, consec (route (mC w) j (rP w (NV w) (mC w) j)) u v ∨
      consec (route (mC w) j (rN w (NV w) (mC w) j)) u v) ∨
    ∃ k < mC w, ∃ j < NV w, (sy w k j = pos ∨ sy w k j = neg) ∧ v = ob (NV w) (mC w) k j ∧
      (u = 2 * NV w + 2 * k ∨ u = 2 * NV w + 2 * k + 1)

instance (w : List SatSym) (u v : ℕ) : Decidable (dEdge w u v) := by
  unfold dEdge consec; infer_instance

/-- The number of vertices. -/
def nV (w : List SatSym) : ℕ := 2 * NV w + 2 * mC w + 3 * (mC w * NV w)

/-- Adjacency row `u` (entry `v` is `pos` iff `{u, v}` is an edge). -/
def gRow (w : List SatSym) (u : ℕ) : List SatSym :=
  (List.range (nV w)).map fun v => if dEdge w u v ∨ dEdge w v u then pos else zero

/-- The pair row of `{a, b}`. -/
def pRow (n a b : ℕ) : List SatSym := (List.range n).map fun p => if p = a ∨ p = b then pos else zero

/-- The **DISJOINT CONNECTING PATHS** instance of the formula `w`. -/
def dpI (w : List SatSym) : List SatSym :=
  (List.replicate (nV w) zero ::
    ((List.range (nV w)).map (gRow w) ++
      (List.range (NV w)).map (fun j => pRow (nV w) (2 * j) (2 * j + 1)) ++
      (List.range (mC w)).map (fun k => pRow (nV w) (2 * NV w + 2 * k) (2 * NV w + 2 * k + 1))))
    |>.flatMap (· ++ [sep])

end Pnp.Karp.DisjPaths
