import Pnp.Karp.TFIS
import Pnp.Karp.VertexCover

/-!
# VERTEX COVER in triangle-free graphs: the language and the reduction instance

VERTEX COVER remains NP-complete for triangle-free graphs (complement of M129, Poljak 1974).

## Encoding

As for `VCLang` (`Pnp/Karp/VertexCover.lean`): rows `clauses w = kr :: rows`, `k = |kr|`,
`rows` an adjacency matrix on `n = |rows|` vertices.  `TFVCLang w` holds iff the graph has no
triangle (for `TFIS.tAdj`: distinct and either entry `pos`) and `VCLang w`.

## The reduction (from INDEPENDENT SET in triangle-free graphs, M129)

For a word `kr :: rows` with `k ≤ n`: the same rows with the bound `n - k`
(`VertexCover.isBody_iff_vcBody`); for `k > n` (no independent set of size `k`) and for a word
without rows, the empty word (not in `VCLang`).
-/

namespace Pnp.Karp.TFVC

open Pnp.CookLevin SatSym Pnp.Karp.TFIS

/-- **VERTEX COVER in triangle-free graphs** over `SatSym` (see the module docstring). -/
def TFVCLang : Millennium.Language (List SatSym) := fun w =>
  (match clauses w with
    | [] => True
    | _ :: rows => ∀ a < rows.length, ∀ b < rows.length, ∀ c < rows.length,
        tAdj rows a b → tAdj rows b c → tAdj rows a c → False) ∧
    VertexCover.VCLang w

/-- The **triangle-free VERTEX COVER** instance of the triangle-free INDEPENDENT SET word `x`. -/
def TFVI (x : List SatSym) : List SatSym :=
  match clauses x with
  | [] => []
  | kr :: rows => if rows.length < kr.length then [] else
      (List.replicate (rows.length - kr.length) zero :: rows).flatMap (· ++ [sep])

end Pnp.Karp.TFVC
