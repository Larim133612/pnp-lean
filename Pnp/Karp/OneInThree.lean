import Pnp.Karp.ThreeSAT
import Pnp.Karp.Ham

/-!
# ONE-IN-THREE 3SAT: the language and the reduction instance

Garey–Johnson LO4.  *Instance:* a collection `C` of clauses over a set `U` of variables, every
clause with exactly three literals.  *Question:* is there a truth assignment for `U` such that
every clause of `C` has **exactly one** true literal?

## Encoding of instances

Dense CNF words as for SAT (`Pnp/CookLevin/SAT.lean`): the rows `clauses w` are the clauses;
position `j` of a clause holds `pos` (`xⱼ`), `neg` (`¬xⱼ`) or `zero` (absent), so the variables
of a clause are distinct.  `OILang w`: every clause has exactly three literals (non-`zero`
symbols), and some assignment makes exactly one literal of every clause true (`litV`).

## The reduction (from 3-SAT; Schaefer 1978)

For a word `x` all of whose clauses have at most three literals (`Is3`, M34) with clauses
`c₀, …, c_{M-1}` and `L = NV x` (every variable of a clause is `< L`): clause `k` gets the fresh
variables `L + 13 k + i`, `i < 13`.  Its three *slots* `s₀, s₁, s₂` are its literals (in order of
position) padded with fresh variables `f_t = L + 13 k + 4 + 3 t` (`t ≥` the number of literals);
each pad is forced false by the two clauses `R(f_t, g_t, h_t)`, `R(f_t, ¬g_t, ¬h_t)`
(`g_t = f_t + 1`, `h_t = f_t + 2`).  With `a, b, c, d = L + 13 k + 0, 1, 2, 3` the gadget
`R(¬s₀, a, b)`, `R(b, s₁, c)`, `R(c, d, ¬s₂)` has an exactly-one solution iff `s₀ ∨ s₁ ∨ s₂`
(checked by brute force over all 2³·2⁴ cases).  Every output clause is printed as a row of length
`NT = L + 13 M` (`litRow`).  The SAT instance is `oiI w = oiT (red w)` (`red` from
`Pnp/Karp/ThreeSAT.lean`).
-/

namespace Pnp.Karp.OneInThree

open Pnp.CookLevin SatSym Pnp.Karp.ThreeSAT

/-- The value of the literal symbol `s` at position `j` under `a` (`false` for `zero`, `sep`). -/
def litV (a : ℕ → Bool) (j : ℕ) : SatSym → Bool
  | pos => a j
  | neg => !a j
  | _ => false

/-- The number of true literals of the clause `c` under `a`. -/
def nTrue (a : ℕ → Bool) (c : List SatSym) : ℕ :=
  (List.range c.length).countP fun j => litV a j (c.getD j zero)

/-- **ONE-IN-THREE 3SAT** over `SatSym` (see the module docstring). -/
def OILang : Millennium.Language (List SatSym) := fun w =>
  (∀ c ∈ clauses w, (c.filter (· ≠ zero)).length = 3) ∧
    ∃ a : ℕ → Bool, ∀ c ∈ clauses w, nTrue a c = 1

/-- A literal: a variable and whether it is negated. -/
abbrev Lit := ℕ × Bool

/-- The negation of a literal. -/
def nLit (l : Lit) : Lit := (l.1, !l.2)

/-- The row of length `NT` of a clause given by its literals (on distinct variables). -/
def litRow (NT : ℕ) (ls : List Lit) : List SatSym :=
  (List.range NT).map fun p => if (p, false) ∈ ls then pos else if (p, true) ∈ ls then neg else zero

/-- The positions of the literals of a clause. -/
def litPos (c : List SatSym) : List ℕ := (List.range c.length).filter fun j => c.getD j zero ≠ zero

/-- Slot `t` of clause `k` (`L` original variables): its `t`-th literal, or the pad `f_t`. -/
def slot (L k : ℕ) (c : List SatSym) (t : ℕ) : Lit :=
  if h : t < (litPos c).length then
    ((litPos c)[t], decide (c.getD (litPos c)[t] zero = neg))
  else (L + 13 * k + 4 + 3 * t, false)

/-- The pad clauses of slot `t` (empty if the slot is a literal of the clause). -/
def padCl (L k : ℕ) (c : List SatSym) (t : ℕ) : List (List Lit) :=
  if t < (litPos c).length then []
  else
    let f := L + 13 * k + 4 + 3 * t
    [[(f, false), (f + 1, false), (f + 2, false)], [(f, false), (f + 1, true), (f + 2, true)]]

/-- All output clauses of clause `k`. -/
def gadget (L k : ℕ) (c : List SatSym) : List (List Lit) :=
  let b := L + 13 * k
  padCl L k c 0 ++ padCl L k c 1 ++ padCl L k c 2 ++
    [[nLit (slot L k c 0), (b, false), (b + 1, false)],
     [(b + 1, false), slot L k c 1, (b + 2, false)],
     [(b + 2, false), (b + 3, false), nLit (slot L k c 2)]]

/-- The ONE-IN-THREE 3SAT instance of a 3-CNF word `x`. -/
def oiT (x : List SatSym) : List SatSym :=
  let L := Pnp.Karp.Ham.NV x
  let NT := L + 13 * (clauses x).length
  ((List.range (clauses x).length).flatMap fun k =>
    (gadget L k ((clauses x).getD k [])).map (litRow NT)).flatMap (· ++ [sep])

/-- The ONE-IN-THREE 3SAT instance of a formula `w`: through the 3-SAT instance `red w`. -/
def oiI (w : List SatSym) : List SatSym := oiT (red w)

end Pnp.Karp.OneInThree
