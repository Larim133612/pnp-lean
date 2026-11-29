import Pnp.Karp.DisjPaths
import Pnp.Karp.MinEqDi

/-!
# DIRECTED TWO-COMMODITY INTEGRAL FLOW: the language and the reduction instance

Garey–Johnson ND38.  *Instance:* a directed graph `G = (V, A)`, specified vertices `s₁, s₂, t₁,
t₂`, a capacity `c(a) ∈ ℤ⁺` for each arc, and requirements `R₁, R₂ ∈ ℤ⁺`.  *Question:* are there
flow functions `f₁, f₂ : A → ℤ₀⁺` such that `f₁(a) + f₂(a) ≤ c(a)` for every arc, flow `fᵢ` is
conserved at every vertex other than `sᵢ, tᵢ`, and the net flow of `fᵢ` into `tᵢ` is at least
`Rᵢ`?  Garey–Johnson: NP-complete *even if `c(a) = 1` for all `a` and `R₁ = 1`* (Even, Itai and
Shamir 1976).  We treat this unit-capacity form: the arcs are given by an adjacency matrix, every
arc has capacity `1`.

## Encoding of instances

Rows `clauses w = s₁ :: t₁ :: s₂ :: t₂ :: r₁ :: r₂ :: M`, every number in unary (the length of its
row), and `M` the adjacency matrix on the vertices `0, …, |M| - 1` (`arcV` of
`Pnp/Karp/MinEqDi.lean`: an arc `u → v` iff `u, v < |M|` and entry `(u, v)` is `pos`).  Flows are
functions `ℕ → ℕ → ℕ` (`f u v` = flow on the arc `u → v`); `capOK` bounds `f + g` by the
capacity (`1` on arcs, `0` elsewhere), `inF`/`outF` sum over the vertices `< |M|`.

## The reduction (from SAT)

For a dense CNF word `w` with clauses `c₀, …, c_{M-1}` (`M = mC w`) and `L = NV w`:

* chain vertices `u_j = j` (`j ≤ L`), `s₁ = u₀`, `t₁ = u_L`; `s₂ = L + 1`, `t₂ = L + 2`; clause
  vertices `c_k = L + 3 + k`;
* for every variable `j < L` two lanes `p < 2` (`p = 0`: "`x_j` true", `p = 1`: "`x_j` false")
  of `2M + 1` vertices `z j p q = L + 3 + M + (2 j + p)(2M + 1) + q` (`q ≤ 2M`), arcs
  `u_j → z j p 0 → z j p 1 → ⋯ → z j p (2M) → u_{j+1}`;
* the arc `z j p (2k) → z j p (2k+1)` is the occurrence arc of `(k, j)` on lane `p`; if the
  literal of `x_j` in `c_k` is falsified by lane `p` (`occ`: `p = 0` and `neg`, or `p = 1` and
  `pos`), there are arcs `s₂ → z j p (2k)` and `z j p (2k+1) → c_k`;
* arcs `c_k → t₂`; `R₁ = 1`, `R₂ = M`.

Commodity 1 is a single path through one lane per variable (it blocks the occurrence arcs of the
literals that the chosen value falsifies); commodity 2 sends one unit `s₂ → occurrence arc → c_k
→ t₂` per clause, through a literal that is true.
-/

namespace Pnp.Karp.TwoFlow

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham Pnp.Karp.MinEqDi

instance (M : List (List SatSym)) (u v : ℕ) : Decidable (arcV M u v) := by
  unfold arcV; infer_instance

/-- Capacities: `f u v + g u v ≤ 1` on arcs of `M`, `= 0` elsewhere. -/
def capOK (M : List (List SatSym)) (f g : ℕ → ℕ → ℕ) : Prop :=
  ∀ u v, f u v + g u v ≤ if arcV M u v then 1 else 0

/-- Flow of `f` into `v` (from the vertices `< n`). -/
def inF (n : ℕ) (f : ℕ → ℕ → ℕ) (v : ℕ) : ℕ := ∑ u ∈ Finset.range n, f u v

/-- Flow of `f` out of `v` (to the vertices `< n`). -/
def outF (n : ℕ) (f : ℕ → ℕ → ℕ) (v : ℕ) : ℕ := ∑ u ∈ Finset.range n, f v u

/-- `f` is a flow from `s` to `t` of value at least `r` on the vertices `< n`. -/
def FlowOK (n : ℕ) (f : ℕ → ℕ → ℕ) (s t r : ℕ) : Prop :=
  (∀ v < n, v ≠ s → v ≠ t → inF n f v = outF n f v) ∧ outF n f t + r ≤ inF n f t

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW** (unit capacities) over `SatSym` (see the module
docstring). -/
def TCLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | s₁ :: t₁ :: s₂ :: t₂ :: r₁ :: r₂ :: M =>
      ∃ f g : ℕ → ℕ → ℕ, capOK M f g ∧ FlowOK M.length f s₁.length t₁.length r₁.length ∧
        FlowOK M.length g s₂.length t₂.length r₂.length
  | _ => False

/-! ## The digraph of the reduction -/

/-- Lane vertex `q` of lane `p` of variable `j`. -/
def zV (L M j p q : ℕ) : ℕ := L + 3 + M + (2 * j + p) * (2 * M + 1) + q

/-- The literal of `x_j` in clause `k` is falsified by lane `p`. -/
def occ (w : List SatSym) (k j p : ℕ) : Prop :=
  (p = 0 ∧ sy w k j = neg) ∨ (p = 1 ∧ sy w k j = pos)

instance (w : List SatSym) (k j p : ℕ) : Decidable (occ w k j p) := by
  unfold occ; infer_instance

/-- The arcs of the reduction digraph. -/
def tcArc (w : List SatSym) (u v : ℕ) : Prop :=
  let L := NV w
  let M := mC w
  (∃ j < L, ∃ p < 2, u = j ∧ v = zV L M j p 0) ∨
  (∃ j < L, ∃ p < 2, ∃ q < 2 * M, u = zV L M j p q ∧ v = zV L M j p (q + 1)) ∨
  (∃ j < L, ∃ p < 2, u = zV L M j p (2 * M) ∧ v = j + 1) ∨
  (∃ k < M, ∃ j < L, ∃ p < 2, occ w k j p ∧ u = L + 1 ∧ v = zV L M j p (2 * k)) ∨
  (∃ k < M, ∃ j < L, ∃ p < 2, occ w k j p ∧ u = zV L M j p (2 * k + 1) ∧ v = L + 3 + k) ∨
  (∃ k < M, u = L + 3 + k ∧ v = L + 2)

instance (w : List SatSym) (u v : ℕ) : Decidable (tcArc w u v) := by
  unfold tcArc; infer_instance

/-- The number of vertices. -/
def nT (w : List SatSym) : ℕ := NV w + 3 + mC w + 2 * NV w * (2 * mC w + 1)

/-- Adjacency row `u`. -/
def tRow (w : List SatSym) (u : ℕ) : List SatSym :=
  (List.range (nT w)).map fun v => if tcArc w u v then pos else zero

/-- The **DIRECTED TWO-COMMODITY INTEGRAL FLOW** instance of the formula `w`:
`s₁ = 0`, `t₁ = L`, `s₂ = L + 1`, `t₂ = L + 2`, `R₁ = 1`, `R₂ = M`. -/
def tcI (w : List SatSym) : List SatSym :=
  ([] :: List.replicate (NV w) zero :: List.replicate (NV w + 1) zero ::
    List.replicate (NV w + 2) zero :: [zero] :: List.replicate (mC w) zero ::
    (List.range (nT w)).map (tRow w)).flatMap (· ++ [sep])

end Pnp.Karp.TwoFlow
