import Pnp.Karp.PartTri

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS: the language and the reduction instance

Garey–Johnson GT12.  *Instance:* graphs `G = (V, E)`, `H = (V', E')` with `|V| = q |V'|`.
*Question:* can `V` be partitioned into `q` disjoint sets `V₁, …, V_q` such that each `G[Vᵢ]`
contains a subgraph isomorphic to `H`?

## Encoding of instances

Rows `clauses w = hr :: rest`, `h = |hr|`: `H` has the vertices `[0, h)` and the adjacency matrix
`rest.take h`; `G` has the vertices `[0, n)`, `n = |rest.drop h|`, and the adjacency matrix
`rest.drop h` (adjacency `PartTri.Adj`: a `pos` entry in either orientation).
`PILang w` asks for a class map `c` and a position map `g` such that every class (restricted to
`[0, n)`) has exactly `h` vertices, `g` is injective on each class with values `< h` (so it is a
bijection of the class onto `[0, h)`), and the edges of `H` are carried to edges of `G`
(`Adj H (g i) (g j)` implies `Adj G i j` for `i ≠ j` in one class).  This is GJ's question:
the classes have size `|V'|`, `|V| = q |V'|` is then automatic, and `g⁻¹` embeds `H`.

## The reduction (from PARTITION INTO TRIANGLES, M73)

`PII w = [zero, zero, zero, sep] ++ k3W ++ w`: `h = 3`, `H = K₃`, `G` = the graph of `w`.
-/

namespace Pnp.Karp.PartIso

open Pnp.CookLevin SatSym Pnp.Karp.PartTri

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS** over `SatSym` (see the module docstring). -/
def PILang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | hr :: rest =>
    ∃ c g : ℕ → ℕ,
      (∀ i < (rest.drop hr.length).length,
        ((List.range (rest.drop hr.length).length).filter (fun j => c j = c i)).length
          = hr.length) ∧
      (∀ i < (rest.drop hr.length).length, g i < hr.length) ∧
      (∀ i < (rest.drop hr.length).length, ∀ j < (rest.drop hr.length).length,
        i ≠ j → c i = c j → g i ≠ g j) ∧
      ∀ i < (rest.drop hr.length).length, ∀ j < (rest.drop hr.length).length,
        i ≠ j → c i = c j → Adj (rest.take hr.length) (g i) (g j) → Adj (rest.drop hr.length) i j

/-- The rows of `K₃` (each edge written in both orientations). -/
def k3Rows : List (List SatSym) := [[zero, pos, pos], [pos, zero, pos], [pos, pos, zero]]

/-- The encoding of `K₃`. -/
def k3W : List SatSym := k3Rows.flatMap (· ++ [sep])

/-- The **PARTITION INTO ISOMORPHIC SUBGRAPHS** instance of the graph `w`: `H = K₃`. -/
def PII (w : List SatSym) : List SatSym := [zero, zero, zero, sep] ++ k3W ++ w

end Pnp.Karp.PartIso
