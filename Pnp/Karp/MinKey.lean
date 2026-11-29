import Pnp.Karp.VertexCover

/-!
# MINIMUM CARDINALITY KEY: the language and the reduction instance

Garey–Johnson SR26.  *Instance:* a set `A` of attribute names, a collection `F` of functional
dependencies (ordered pairs of subsets of `A`) and a positive integer `M`.  *Question:* is there a
key `K` for `⟨A, F⟩` with `|K| ≤ M`, i.e. a subset `K ⊆ A` with `|K| ≤ M` such that `(K, A)`
belongs to the closure `F*` of `F` (every attribute is derivable from `K` by the dependencies)?
(G&J ask for a *minimal* such `K`; any such `K` contains a minimal one, which is no larger.)

## Encoding of instances

Rows `clauses w = mr :: nr :: fds`: `M = |mr|`, `A = [0, |nr|)`, and every row `f` of `fds` is the
dependency `L_f → R_f` with `L_f = {a | f.getD a zero = pos}` and `R_f = {a | f.getD a zero = neg}`
(an attribute in both sides is useless on the right).  An attribute `a` is *derivable* from `K`
(`Derivable fds K a`) iff `a ∈ K`, or some row `f` has `a ∈ R_f` and every `b ∈ L_f` derivable.
The closure of `K` is the least set containing `K` and closed under `F`, so `(K, A) ∈ F*` iff
every `a ∈ A` is derivable.

## The reduction (from VERTEX COVER, M35)

For a VERTEX COVER word `kr :: rows`, `n = |rows|`: `M = |kr|`, the attributes are the `n`
vertices and one attribute `n + u·n + v` per ordered pair `(u, v)`, `u, v < n`, and the rows are
(all of length `n + n²`)

* for every vertex `i < n`: `L = {i}`, `R` = the pair attributes of the edges at `i`
  (`(u, v)` with `u ≠ v`, entry `(u, v)` of `rows` = `pos` and `i ∈ {u, v}`);
* one row with `L = ∅`, `R` = the pair attributes of the non-edges;
* one row with `L` = all pair attributes, `R` = all vertices.

A vertex cover `C` is a key (its vertices derive every edge attribute, then the last row derives
every vertex).  Conversely, for a key `K` the set `C = {a | a ∈ K, a < n} ∪ {u | n + u·n + v ∈ K}`
is a vertex cover with `|C| ≤ |K|`: for an edge `(u, v)` with `u, v ∉ C`, none of `u`, `v`,
`n + u·n + v` is derivable (by induction on derivations).
-/

namespace Pnp.Karp.MinKey

open Pnp.CookLevin SatSym

/-- Attributes derivable from `K` by the dependency rows `fds`. -/
inductive Derivable (fds : List (List SatSym)) (K : Finset ℕ) : ℕ → Prop
  | base {a : ℕ} : a ∈ K → Derivable fds K a
  | step {a : ℕ} (f : List SatSym) : f ∈ fds → f.getD a zero = neg →
      (∀ b, f.getD b zero = pos → Derivable fds K b) → Derivable fds K a

/-- **MINIMUM CARDINALITY KEY** over `SatSym` (see the module docstring). -/
def MKLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | mr :: nr :: fds => ∃ K : Finset ℕ, K.card ≤ mr.length ∧ (∀ a ∈ K, a < nr.length) ∧
      ∀ a < nr.length, Derivable fds K a
  | _ => False

/-- The entry `(i, j)` of `rows`. -/
def ent (rows : List (List SatSym)) (i j : ℕ) : SatSym := (rows.getD i []).getD j zero

/-- The pair `(p / n, p % n)` is an edge of `rows` (`n = |rows|`). -/
def isEdge (rows : List (List SatSym)) (p : ℕ) : Prop :=
  p / rows.length ≠ p % rows.length ∧ ent rows (p / rows.length) (p % rows.length) = pos

instance (rows : List (List SatSym)) (p : ℕ) : Decidable (isEdge rows p) := by
  unfold isEdge; infer_instance

/-- The dependency row of the vertex `i`. -/
def vRow (rows : List (List SatSym)) (i : ℕ) : List SatSym :=
  (List.range (rows.length + rows.length * rows.length)).map fun a =>
    if a = i then pos
    else if rows.length ≤ a ∧ isEdge rows (a - rows.length) ∧
        ((a - rows.length) / rows.length = i ∨ (a - rows.length) % rows.length = i) then neg
    else zero

/-- The dependency row deriving the non-edge attributes. -/
def nRow (rows : List (List SatSym)) : List SatSym :=
  (List.range (rows.length + rows.length * rows.length)).map fun a =>
    if rows.length ≤ a ∧ ¬ isEdge rows (a - rows.length) then neg else zero

/-- The dependency row "all pair attributes → all vertices". -/
def lRow (rows : List (List SatSym)) : List SatSym :=
  (List.range (rows.length + rows.length * rows.length)).map fun a =>
    if rows.length ≤ a then pos else neg

/-- The dependency rows of the reduction. -/
def mkRows (rows : List (List SatSym)) : List (List SatSym) :=
  (List.range rows.length).map (vRow rows) ++ [nRow rows, lRow rows]

/-- The **MINIMUM CARDINALITY KEY** instance of the VERTEX COVER word `x`. -/
def MKI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => (kr :: List.replicate (rows.length + rows.length * rows.length) zero ::
      mkRows rows).flatMap (· ++ [sep])

end Pnp.Karp.MinKey
