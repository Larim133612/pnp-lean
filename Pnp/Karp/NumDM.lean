import Pnp.Karp.ThreePartU

/-!
# Unary NUMERICAL 3-DIMENSIONAL MATCHING (strong NP-completeness): language and instance

## The language (numbers in unary)

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items ++ [Bv]`; the
value of a row is its length.  The items come in consecutive triples of rows
`(w_k, x_k, y_k)`: the three sets of NUMERICAL 3DM (Garey–Johnson SP16) are
`W = {rows i | i % 3 = 0}`, `X = {i % 3 = 1}`, `Y = {i % 3 = 2}`, each with `m` elements
(`3 m` items).  `NDMLang w` holds iff there is an assignment `f` of the items to `m` groups
(`f i < m`) that is injective on each of the three sets — so, `W, X, Y` having `m` elements
each, every group contains exactly one element of each set — and every group has total size
exactly `B = |Bv|`.  NP-completeness of this language is NP-completeness of NUMERICAL 3DM in
the strong sense.

## The reduction (from 3DM, our own construction, reusing M63/M64)

The items are those of the unary 3-PARTITION reduction (M64, `ThreePartU.lean`), whose only
groups summing to the bound are (`IsPat`) `{cp c e s, al c t s, be c t e}` and
`{al 0 t s, al 1 t s, al 2 t s}`.  Give every item the class `cls`: `al c ↦ c`,
`cp c ↦ c + 1`, `be c ↦ c + 2` (mod `3`); then every intended group has one item of each
class.  The instance lists the same items reordered inside each block (`triBlk3`,
`gadBlk3`) so that the item at position `i` has class `i % 3`.  Hence a 3-PARTITION solution
of the M64 instance is a NUMERICAL 3DM solution of this one, and conversely every NUMERICAL
3DM solution is a 3-PARTITION solution.
-/

namespace Pnp.Karp.NumDM

open Pnp.CookLevin SatSym Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-! ## The language -/

/-- **NUMERICAL 3-DIMENSIONAL MATCHING with numbers in unary** over `SatSym` (see the module
docstring): the set of item `i` is `i % 3`. -/
def NDMLang : Millennium.Language (List SatSym) := fun w =>
  ∃ items Bv, clauses w = items ++ [Bv] ∧ items.length % 3 = 0 ∧
    ∃ f : ℕ → ℕ, (∀ i < items.length, f i < items.length / 3) ∧
      (∀ i < items.length, ∀ j < items.length, i % 3 = j % 3 → f i = f j → i = j) ∧
      ∀ g < items.length / 3, unSum items f g = Bv.length

/-! ## The instance -/

/-- The class (the NUMERICAL 3DM set) of an item. -/
def cls : El → ℕ
  | .al c _ _ => c % 3
  | .cp c _ _ => (c + 1) % 3
  | .be c _ _ => (c + 2) % 3

/-- The twelve items of triple number `l` (those of `triBlk l t`), reordered so that the
`j`-th has class `j % 3`. -/
def triBlk3 (l : ℕ) (t : ℕ × ℕ × ℕ) : List El :=
  [.al 0 l true, .al 1 l true, .al 2 l true, .al 0 l false, .al 1 l false, .al 2 l false,
    .cp 2 t.2.2 false, .cp 0 t.1 false, .cp 1 t.2.1 false,
    .be 1 l t.2.1, .be 2 l t.2.2, .be 0 l t.1]

/-- The three items of element `e` of coordinate `c < 3` (those of `gadBlk q K c e`),
reordered so that the `j`-th has class `j`. -/
def gadBlk3 (q K c e : ℕ) : List El :=
  if c = 0 then [.al c (K + c * q + e) false, .cp c e true, .be c (K + c * q + e) e]
  else if c = 1 then [.be c (K + c * q + e) e, .al c (K + c * q + e) false, .cp c e true]
  else [.cp c e true, .be c (K + c * q + e) e, .al c (K + c * q + e) false]

/-- All items of the instance (as `els`, block by block). -/
def els3 (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) : List El :=
  (List.range ts.length).flatMap (fun l => triBlk3 l (ts.getD l (0, 0, 0))) ++
    (List.range (3 * q)).flatMap fun u => gadBlk3 q ts.length (u / q) (u % q)

/-- The **unary NUMERICAL 3DM** instance of the triples `ts` over `[0, q)`. -/
def NDW (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) : List SatSym :=
  ((els3 q ts).map (fun x => uRow (uval q (mT q ts) x)) ++ [uRow (uB (mT q ts))]).flatMap
    (· ++ [sep])

/-- The **unary NUMERICAL 3DM** instance of the formula `w`, via its 3DM triples (M46). -/
def NDI (w : List SatSym) : List SatSym := NDW (qB w) (tris w)

end Pnp.Karp.NumDM
