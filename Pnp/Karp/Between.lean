import Pnp.Karp.NAE
import Pnp.Karp.Ham

/-!
# BETWEENNESS: the language and the reduction instance

Garey–Johnson MS1.  *Instance:* a finite set `A` and a collection `C` of ordered triples
`(a, b, c)` of distinct elements of `A`.  *Question:* is there a one-to-one function
`f : A → {1, …, |A|}` such that for each `(a, b, c) ∈ C` either `f(a) < f(b) < f(c)` or
`f(c) < f(b) < f(a)`?  (Opatrny 1979.)

## Encoding of instances

Rows `clauses w = hr :: T`: `A = [0, n)` with `n = |hr|`, and `T` lists the triples, three rows per
triple, each element in unary (the length of its row): triple `i` is
`(|T_{3i}|, |T_{3i+1}|, |T_{3i+2}|)` (`trip`).  `BTLang w` asks that `3 ∣ |T|` and that some `f`
injective on `[0, n)` puts every triple (of elements `< n`) in betweenness order.  An injective
`f : [0, n) → ℕ` and a bijection onto `{1, …, n}` give the same orders (compose with the rank),
and the betweenness condition itself forces the three elements of a triple to be distinct.

## The reduction (from NAE-3SAT, M60)

For a dense CNF word `x` (`L = NV x` variables, clauses `c₀, …, c_{M-1}`, `M = mC x`): elements
`p = 0`, the literals `x_j ↦ 1 + 2j`, `¬x_j ↦ 2 + 2j` (`j < L`) and one element `d_k = 1 + 2L + k`
per clause; `n = 1 + 2L + M`.  Triples:

* `(x_j, p, ¬x_j)` for every `j < L` (a literal is "true" iff it is on the left of `p`);
* a clause with exactly three literals `a, b, c` (in position order): `(a, d_k, b)` and
  `(d_k, p, c)` (if `a, b` lie on one side of `p` then so does `d_k`, and `c` lies on the other);
* a clause with exactly two literals `a, b`: `(a, p, b)`;
* any other clause (0, 1 or ≥ 4 literals): `(p, d_k, x_0)` and `(d_k, p, x_0)`, which cannot both
  hold (a 0/1-literal clause is never NAE-satisfied; NAE-3SAT words have no ≥ 4-literal clause).

So the instance is a yes-instance iff the `Is3` word `x` is NAE-satisfiable.  The reduction from
SAT is `BTI = btT ∘ naeI`.
-/

namespace Pnp.Karp.Between

open Pnp.CookLevin SatSym Pnp.Karp.Ham

/-- Triple `i` of the triple rows `T`. -/
def trip (T : List (List SatSym)) (i : ℕ) : ℕ × ℕ × ℕ :=
  ((T.getD (3 * i) []).length, (T.getD (3 * i + 1) []).length, (T.getD (3 * i + 2) []).length)

/-- `b` lies strictly between `a` and `c` in the order given by `f`. -/
def Btw (f : ℕ → ℕ) (a b c : ℕ) : Prop := (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a)

/-- **BETWEENNESS** over `SatSym` (see the module docstring). -/
def BTLang : Millennium.Language (List SatSym) := fun w =>
  match clauses w with
  | [] => False
  | hr :: T => T.length % 3 = 0 ∧ ∃ f : ℕ → ℕ, Set.InjOn f (Set.Iio hr.length) ∧
      ∀ i < T.length / 3, (trip T i).1 < hr.length ∧ (trip T i).2.1 < hr.length ∧
        (trip T i).2.2 < hr.length ∧ Btw f (trip T i).1 (trip T i).2.1 (trip T i).2.2

/-! ## The reduction instance -/

/-- The element of the literal at position `j` of clause `c`. -/
def litE (c : List SatSym) (j : ℕ) : ℕ := if c.getD j zero = pos then 1 + 2 * j else 2 + 2 * j

/-- The literals of clause `c`, as elements, in position order. -/
def lits (c : List SatSym) : List ℕ :=
  ((List.range c.length).filter fun j => c.getD j zero ≠ zero).map (litE c)

/-- The triples of clause `c` with clause element `d`. -/
def clT (c : List SatSym) (d : ℕ) : List (ℕ × ℕ × ℕ) :=
  match lits c with
  | [a, b, e] => [(a, d, b), (d, 0, e)]
  | [a, b] => [(a, 0, b)]
  | _ => [(0, d, 1), (d, 0, 1)]

/-- All triples of the instance of `x`. -/
def trips (x : List SatSym) : List (ℕ × ℕ × ℕ) :=
  (List.range (NV x)).map (fun j => (1 + 2 * j, 0, 2 + 2 * j)) ++
    (List.range (mC x)).flatMap fun k => clT ((clauses x).getD k []) (1 + 2 * NV x + k)

/-- The number of elements. -/
def nB (x : List SatSym) : ℕ := 1 + 2 * NV x + mC x

/-- The unary rows of a triple. -/
def tRows (t : ℕ × ℕ × ℕ) : List (List SatSym) :=
  [List.replicate t.1 zero, List.replicate t.2.1 zero, List.replicate t.2.2 zero]

/-- The generic transformer on dense CNF words. -/
def btT (x : List SatSym) : List SatSym :=
  (List.replicate (nB x) zero :: (trips x).flatMap tRows).flatMap (· ++ [sep])

/-- The **BETWEENNESS** instance of the formula `w` (via NAE-3SAT). -/
def BTI (w : List SatSym) : List SatSym := btT (NAE.naeI w)

end Pnp.Karp.Between
