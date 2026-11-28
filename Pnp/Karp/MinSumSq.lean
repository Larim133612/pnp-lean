import Pnp.Karp.ThreePartU

/-!
# Unary MINIMUM SUM OF SQUARES (strong NP-completeness): language and instance

## The language (numbers in unary)

An instance is a word `w` over `SatSym`, read as its rows `clauses w = items ++ [Kv, Jv]`; the
value of a row is its length.  `MSSLang w` holds iff the items can be split into `K = |Kv|`
groups (`f i < K`) such that the sum over the groups of the square of the group's total size
is at most `J = |Jv|` (Garey–Johnson SP19, MINIMUM SUM OF SQUARES).  NP-completeness of this
language is NP-completeness in the strong sense.

## The reduction (from unary 3-PARTITION, a generic transformer)

For a unary 3-PARTITION instance `u` (rows `items ++ [Bv]`, `|items| = 3 m`) `mssT u` has the
items `uRow |a|`, `K = m` and `J = m B²`.  When the item sizes total `m B` (true for the
instances `TPUI w`, `tpu_total`), the group totals `s_g` satisfy
`Σ (s_g - B)² = Σ s_g² - m B²`, so `Σ s_g² ≤ m B²` iff every group totals `B`.
-/

namespace Pnp.Karp.MinSumSq

open Pnp.CookLevin SatSym Pnp.Karp.ThreePartU

/-- The sum over the groups `g < K` of the squared group totals. -/
def sqSum (items : List (List SatSym)) (f : ℕ → ℕ) (K : ℕ) : ℕ :=
  ((List.range K).map fun g => unSum items f g ^ 2).sum

/-- **MINIMUM SUM OF SQUARES with numbers in unary** over `SatSym` (see the module
docstring). -/
def MSSLang : Millennium.Language (List SatSym) := fun w =>
  ∃ items Kv Jv, clauses w = items ++ [Kv, Jv] ∧
    ∃ f : ℕ → ℕ, (∀ i < items.length, f i < Kv.length) ∧ sqSum items f Kv.length ≤ Jv.length

/-- The MINIMUM SUM OF SQUARES instance of a unary 3-PARTITION instance `u`: the items
(all rows but the last), `K = ⌊|items| / 3⌋`, `J = K B²` (`B` the length of the last row). -/
def mssT (u : List SatSym) : List SatSym :=
  ((clauses u).dropLast.map (fun r => uRow r.length) ++
      [uRow ((clauses u).dropLast.length / 3),
        uRow ((clauses u).dropLast.length / 3 * ((clauses u).getLastD []).length ^ 2)]).flatMap
    (· ++ [sep])

/-- The **unary MINIMUM SUM OF SQUARES** instance of the formula `w`. -/
def MSSI (w : List SatSym) : List SatSym := mssT (TPUI w)

end Pnp.Karp.MinSumSq
