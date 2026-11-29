import Pnp.Karp.ThreeSAT

/-!
# 3-SAT with at most three occurrences per variable: the language and the reduction instance

Garey–Johnson LO2 (comment: 3SAT remains NP-complete if every variable occurs in at most three
clauses, Tovey's version allows clauses of two and three literals).  `S3OLang w` holds iff `w`
is a satisfiable dense CNF formula (`Pnp/CookLevin/SAT.lean`) with at most three literals per
clause (`ThreeSAT.SAT3Lang`) **in which every variable occurs in at most three clauses**.

## The reduction (from 3-SAT, M33)

For a 3-SAT word `w` with clauses `c_0, …, c_{m-1}`, let `L = |w|` (so `m ≤ L` and every clause
mentions only variables `< L`) and `P = L + 1`.  The output has the variables `y(v, j) = v·P + j`
for `v < L`, `j ≤ L` (copies of `x_v`), the clauses

* `c_j` with `x_v` replaced by `y(v, j)` (`j < m`; same signs);
* the implication chain `¬y(v, j) ∨ y(v, (j + 1) % P)` for `v < L`, `j ≤ L` (a cycle, so all
  copies of `x_v` get equal values),

all rows of length `L·P`.  The variable `y(v, j)` occurs at most in `c_j` and in the chain
clauses `(v, j)` and `(v, j - 1 mod P)`.
-/

namespace Pnp.Karp.Sat3Occ

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-- **3-SAT with at most three occurrences per variable** over `SatSym`. -/
def S3OLang : Millennium.Language (List SatSym) := fun w =>
  SAT3Lang w ∧ ∀ v, ((clauses w).filter (fun c => c.getD v zero ≠ zero)).length ≤ 3

/-- The renamed copy of the clause `c = c_j` (`P = L + 1`, rows of length `L·P`). -/
def origRow (L j : ℕ) (c : List SatSym) : List SatSym :=
  (List.range (L * (L + 1))).map fun a => if a % (L + 1) = j then c.getD (a / (L + 1)) zero else zero

/-- The chain clause `¬y(v, j) ∨ y(v, (j + 1) % P)`. -/
def chainRow (L v j : ℕ) : List SatSym :=
  (List.range (L * (L + 1))).map fun a =>
    if a = v * (L + 1) + j then neg else if a = v * (L + 1) + (j + 1) % (L + 1) then pos else zero

/-- All chain clauses, `v < L`, `j ≤ L`. -/
def chainRows (L : ℕ) : List (List SatSym) :=
  (List.range L).flatMap fun v => (List.range (L + 1)).map (chainRow L v)

/-- The clauses of the reduction. -/
def s3oRows (w : List SatSym) : List (List SatSym) :=
  (clauses w).zipIdx.map (fun cj => origRow w.length cj.2 cj.1) ++ chainRows w.length

/-- The **3-SAT with ≤ 3 occurrences** instance of the 3-SAT word `w`. -/
def S3OI (w : List SatSym) : List SatSym := (s3oRows w).flatMap (· ++ [sep])

end Pnp.Karp.Sat3Occ
