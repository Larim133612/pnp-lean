import Pnp.Karp.LongestVerC
import Pnp.Karp.LongestVerP

/-!
# LONGEST CIRCUIT and LONGEST PATH ∈ NP

`lc_in_np` (`Pnp/Karp/LongestVerC.lean`) and `lp_in_np` (`Pnp/Karp/LongestVerP.lean`): the
verifiers read the certificate as one-hot blocks (the vertices of the circuit / path) and check
distinctness, the length bound, the endpoints (for a path) and the adjacency of consecutive
blocks.
-/
