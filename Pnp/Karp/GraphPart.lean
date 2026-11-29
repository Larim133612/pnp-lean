import Pnp.Karp.ThreePartU

/-!
# GRAPH PARTITIONING (numbers in unary): the language and the reduction instance

## Encoding of instances

A word `w` over `SatSym` is read as its rows `clauses w = kr :: jr :: nr :: rest`; every number is
the *length* of a row (unary):

* the weight bound `K = |kr|`, the cut bound `J = |jr|`, the number of vertices `n = |nr|`;
* the vertex weights `wt v = |rest_v|` for `v < n`;
* the edges: the rows `E = rest.drop n` in groups of three, edge `e < |E| / 3` joins the vertices
  `|E_{3e}|` and `|E_{3e+1}|` and has length `|E_{3e+2}|` (edges with an end `≥ n` are ignored;
  parallel edges are allowed).

`GPLang w` holds iff there is a partition of `[0, n)` (a class map `c`) such that every class has
total weight `≤ K` and the edges with ends in different classes have total length `≤ J`
(Garey–Johnson ND14; the number of classes is free).  All numbers being unary, NP-hardness of
this language is NP-hardness in the strong sense.

## The reduction (from unary 3-PARTITION)

For a 3-PARTITION word `items ++ [Bv]` (`B = |Bv|`, `B/4 < aᵢ < B/2`, `Σ aᵢ = m B`), let
`N = Σ aᵢ`; item `i` becomes the group of the `aᵢ` vertices `[oᵢ, oᵢ + aᵢ)`, `oᵢ = a₀ + … + a_{i-1}`.
All weights and lengths are `1`; the edges are all pairs `u < v < N` plus, once more, all pairs
inside each group; `K = B`, `J = N (N - B) / 2`.

A class map with classes of sizes `s_j ≤ B` cuts at least `(N² - Σ s_j²) / 2 ≥ N (N - B) / 2`
complete-graph pairs, with equality iff all `s_j = B`; a split group adds a cut doubled pair.
So `cut ≤ J` iff all classes have exactly `B` vertices and no group is split, i.e. the classes
are unions of items summing to `B` (exactly three items each, by the bounds): a 3-partition.
-/

namespace Pnp.Karp.GraphPart

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The weight of vertex `v`. -/
def wt (rest : List (List SatSym)) (v : ℕ) : ℕ := (rest.getD v []).length

/-- Field `j < 3` of edge `e` (as a number). -/
def eF (E : List (List SatSym)) (e j : ℕ) : ℕ := (E.getD (3 * e + j) []).length

/-- **GRAPH PARTITIONING** (unary) over `SatSym` (see the module docstring). -/
def GPLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | kr :: jr :: nr :: rest => ∃ c : ℕ → ℕ,
      (∀ v < nr.length, (((List.range nr.length).filter (fun u => c u = c v)).map
        (wt rest)).sum ≤ kr.length) ∧
      (((List.range ((rest.drop nr.length).length / 3)).filter (fun e =>
        eF (rest.drop nr.length) e 0 < nr.length ∧ eF (rest.drop nr.length) e 1 < nr.length ∧
        c (eF (rest.drop nr.length) e 0) ≠ c (eF (rest.drop nr.length) e 1))).map
          (fun e => eF (rest.drop nr.length) e 2)).sum ≤ jr.length
  | _ => False

/-- The edge rows of all pairs `o + p < o + q`, `p < q < a`. -/
def pairsE (o a : ℕ) : List (List SatSym) :=
  (List.range a).flatMap (fun p => ((List.range a).filter (p < ·)).flatMap
    (fun q => [uRow (o + p), uRow (o + q), [pos]]))

/-- The edge rows of the pairs inside the groups of `items`, starting at offset `o`. -/
def grpE : ℕ → List (List SatSym) → List (List SatSym)
  | _, [] => []
  | o, r :: rs => pairsE o r.length ++ grpE (o + r.length) rs

/-- The instance rows for items `I` and bound row `Bv` (`N = Σ |aᵢ|`). -/
def gpRows (I : List (List SatSym)) (Bv : List SatSym) : List (List SatSym) :=
  [Bv, uRow ((I.map List.length).sum * ((I.map List.length).sum - Bv.length) / 2),
    uRow (I.map List.length).sum] ++
  List.replicate (I.map List.length).sum [pos] ++
  pairsE 0 (I.map List.length).sum ++ grpE 0 I

/-- The generic transformer on 3-PARTITION words `items ++ [Bv]`. -/
def gpT (x : List SatSym) : List SatSym :=
  (gpRows (clauses x).dropLast ((clauses x).getLast?.getD [])).flatMap (· ++ [sep])

/-- The **GRAPH PARTITIONING** instance of the formula `w`. -/
def GPI (w : List SatSym) : List SatSym := gpT (TPUI w)

end Pnp.Karp.GraphPart
