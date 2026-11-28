import Pnp.Karp.KernelRed
import Pnp.Karp.KernelProg
import Pnp.Karp.KernelNP

/-!
# KERNEL is NP-complete (official definitions)

`KerLang` (`Pnp/Karp/Kernel.lean`, Garey–Johnson GT57) is NP-complete.

* `ker_in_np` (`Pnp/Karp/KernelNP.lean`): membership in NP (certificate: the kernel);
* `sat_iff_ker` (`Pnp/Karp/KernelRed.lean`): Chvátal's reduction from SAT;
* `sat_le_ker_of` (`Pnp/Karp/KernelProg.lean`): the reduction program `kerT`;
* `Pnp.Karp.np_complete_of_sat_reduces` (`Pnp/Karp/Basic.lean`, using Cook–Levin).
-/

namespace Pnp.Karp.Kernel

open Pnp.CookLevin

/-- **SAT ≤ₚ KERNEL**. -/
theorem sat_le_ker :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang KerLang :=
  sat_le_ker_of sat_iff_ker

/-- **KERNEL is NP-complete** (official definitions). -/
theorem ker_np_complete :
    Millennium.NondeterministicPolynomialTimeComplete
      (Millennium.fin_encoding_string SatSym) KerLang :=
  Pnp.Karp.np_complete_of_sat_reduces ker_in_np sat_le_ker

end Pnp.Karp.Kernel
