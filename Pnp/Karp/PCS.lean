import Pnp.Karp.POKnap

/-!
# PRECEDENCE CONSTRAINED SCHEDULING: the language and the reduction instance

Garey–Johnson SS9.  *Instance:* a set `T` of tasks, each of length `1`, a number `m ∈ ℤ⁺` of
processors, a partial order `<` on `T` and an overall deadline `D ∈ ℤ⁺`.  *Question:* is there
an `m`-processor schedule `σ : T → {0, …, D - 1}` meeting the deadline (at most `m` tasks in
every time slot) such that `t < t'` implies `σ(t) < σ(t')`?

## Encoding of instances

Rows `clauses w = mv :: dv :: tasks`: `m = |mv|`, `D = |dv|` (unary), `N = |tasks|` tasks, and
row `tasks[j]` lists the predecessors of task `j`: `i < j` is required iff the entry `i` of
that row is `pos`.  The relation is not required to be a partial order (a cyclic relation has
no schedule; the reduction below produces a partial order of height three).

## The reduction (from CLIQUE, M35; Lenstra–Rinnooy Kan style, `D = 3`)

For a CLIQUE word `kr :: rows` with `n = |rows|`, `J = |kr| ≤ n`, `L = J(J-1)/2`: tasks
`u < n` (vertices, no predecessors), `n + p` for `p < n²` (the pair `(p / n, p % n)`: if it is
an edge `u < v` (`POKnap.isE`) its predecessors are `u` and `v`, otherwise its predecessor is
the first task of `X₂`), and three dummy layers `X₁ → X₂ → X₃` (every task of a layer precedes
every task of the next) of sizes `M - c₁`, `M - c₂`, `M - c₃`, where `M = n + n² + 1` is the
number of processors and `c₁ = J`, `c₂ = n - J + L`, `c₃ = n² - L`.  With `D = 3` the layers
are forced into the slots `0, 1, 2`, leaving exactly `c₁, c₂, c₃` places for the other
`n + n² = c₁ + c₂ + c₃` tasks; the non-edges must go to slot `2`, so at least `L` edges are in
slot `1` with both ends among the at most `J` vertices of slot `0`: a `J`-clique.  For
`J > n` (and a word without rows) the instance is the fixed no-instance `pcsNo`.
-/

namespace Pnp.Karp.PCS

open Pnp.CookLevin SatSym Pnp.Karp.POKnap

/-- **PRECEDENCE CONSTRAINED SCHEDULING** over `SatSym` (see the module docstring). -/
def PCSLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | mv :: dv :: tasks => ∃ σ : ℕ → ℕ, (∀ j < tasks.length, σ j < dv.length) ∧
      (∀ s, ((List.range tasks.length).filter fun j => σ j = s).length ≤ mv.length) ∧
      ∀ j < tasks.length, ∀ i < tasks.length, ent tasks j i = pos → σ i < σ j
  | _ => False

/-- The fixed no-instance: one task, deadline `0`. -/
def pcsNo : List SatSym := [sep, sep, zero, sep]

/-- The number of processors `M = n + n² + 1`. -/
def pM (n : ℕ) : ℕ := n + n * n + 1

/-- The free capacities `c₁ = J`, `c₂ = n - J + J(J-1)/2`, `c₃ = n² - J(J-1)/2`. -/
def c1 (_n J : ℕ) : ℕ := J
def c2 (n J : ℕ) : ℕ := n - J + J * (J - 1) / 2
def c3 (n J : ℕ) : ℕ := n * n - J * (J - 1) / 2

/-- The predecessor row of the pair task `n + p`. -/
def pairRow (rows : List (List SatSym)) (J p : ℕ) : List SatSym :=
  if isE rows p then tRow rows.length (p / rows.length) (p % rows.length)
  else List.replicate (rows.length + rows.length * rows.length + (pM rows.length - J)) zero ++ [pos]

/-- The task rows of the reduction (vertices, pairs, `X₁`, `X₂`, `X₃`). -/
def pcsTasks (rows : List (List SatSym)) (J : ℕ) : List (List SatSym) :=
  let n := rows.length
  let b1 := n + n * n
  let d1 := pM n - c1 n J
  let d2 := pM n - c2 n J
  let d3 := pM n - c3 n J
  List.replicate n [] ++ (List.range (n * n)).map (pairRow rows J) ++ List.replicate d1 [] ++
    List.replicate d2 (List.replicate b1 zero ++ List.replicate d1 pos) ++
    List.replicate d3 (List.replicate (b1 + d1) zero ++ List.replicate d2 pos)

/-- The **PRECEDENCE CONSTRAINED SCHEDULING** instance of the CLIQUE word `x`. -/
def PCSI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => pcsNo
  | kr :: rows => if rows.length < kr.length then pcsNo else
      (List.replicate (pM rows.length) zero :: [zero, zero, zero] ::
        pcsTasks rows kr.length).flatMap (· ++ [sep])

end Pnp.Karp.PCS
