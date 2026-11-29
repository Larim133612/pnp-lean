import Pnp.Karp.BiConnVerA

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP: the spanning tree core as a subroutine

The DEGREE-CONSTRAINED SPANNING TREE core (`dcv_pre`, `dcv_mainL` of
`Pnp/Karp/DegTreeVer.lean`) halts with `true` at the end.  `bcv_mainB` is its main loop with the
final `halt true` replaced by `brk`, so that the core can be run once per deleted vertex.

* `bcv_ex_mainB`: the loop halts with `false` or terminates with the certificate consumed;
* `bcv_ex_core`: `dcv_pre` followed by `bcv_mainB` on a matrix with `n ≠ 0` rows.
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

def bcv_mainB : Cmd := .loop (.pop 5 .brk dcv_body dcv_body)

theorem bcv_ex_mainB (M : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ M, sep ∉ r) :
    ∀ (k : ℕ) (s : hv_HS), dcv_Inv M n s → s.I = List.replicate k true →
    ∃ S' Z' : Str, S'.length = n ∧ Z'.length ≤ n * s.P.length ∧
    ExecLe bcv_mainB s.st (if dcv_mainF M n s.P.length k s.R s.S s.Z then
        .norm {s with I := [], R := s.R.drop (k * (2 * (n * s.P.length))), S := S', Z := Z'}.st
      else .halt false)
      ((k + 1) * (dcv_Tb n s.P.length s.M.length (hv_Tsc n M) + 1) + 2)
  | 0, s, hi, hI => by
    refine ⟨s.S, s.Z, hi.hS, hi.hZ, ?_⟩
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hI) (ExecLe.brk _))).cast ?_ ?_
    · simp only [dcv_mainF, if_true, Nat.zero_mul, List.drop_zero]
      congr 1; cases s; simp_all
    · omega
  | k + 1, s, hi, hI => by
    have hb := dcv_ex_body M n hsep {s with I := List.replicate k true}
      (by obtain ⟨⟩ := hi; constructor <;> assumption)
    simp only at hb
    simp only [dcv_mainF]
    by_cases hc : dcv_ok M n s.P.length s.R s.S s.Z = true
    · rw [if_pos hc] at hb
      have hi' : dcv_Inv M n {s with I := List.replicate k true, R := (s.R.drop (n * s.P.length)).drop (n * s.P.length), S := hv_orV (dcv_comp n s.P.length s.R) s.S, Z := hv_orV (hv_tk (n * s.P.length) (s.R.drop (n * s.P.length))) (hv_orV (hv_tk (n * s.P.length) s.R) s.Z)} := by
        obtain ⟨⟩ := hi
        constructor <;> simp_all [hv_length_tk, hv_length_orV, dcv_length_comp]
      obtain ⟨S', Z', hS', hZ', ih⟩ := bcv_ex_mainB M n hsep k _ hi' rfl
      refine ⟨S', Z', hS', hZ', ?_⟩
      simp only at ih
      simp only [hc, Bool.true_and]
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb)) ih).cast ?_ ?_
      · split_ifs
        · congr 1
          simp only [List.drop_drop]
          congr 3
          ring
        · rfl
      · simp only [Nat.succ_mul]; omega
    · rw [if_neg hc] at hb
      refine ⟨s.S, s.Z, hi.hS, hi.hZ, ?_⟩
      have hc' : dcv_ok M n s.P.length s.R s.S s.Z = false := by simpa using hc
      simp only [hc', Bool.false_and, Bool.false_eq_true, if_false]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hI, List.replicate_succ]) (by simpa using hb))).cast rfl ?_
      simp only [Nat.succ_mul]; omega

/-- The certificate length of one run of the core (`n` vertices, degree bound `K`). -/
def bcv_cl (n K : ℕ) : ℕ := n + (n - 1) * (2 * (n * K))

/-- The answer of one run of the core. -/
def bcv_coreF (M : List (List SatSym)) (K : ℕ) (y : Str) : Bool :=
  hv_permOk (hv_tk M.length y) (List.replicate M.length false) &&
    dcv_mainF M M.length K (M.length - 1) (y.drop M.length)
      (hv_orV (hv_tk M.length y) (List.replicate M.length false)) []

/-- Cost of one run of the core. -/
def bcv_Tcore (M : List (List SatSym)) (K : ℕ) : ℕ :=
  10 * (enc M).length + 100 * M.length + 100 +
    M.length * (dcv_Tb M.length K (enc M).length (hv_Tsc M.length M) + 1)

theorem bcv_ex_core (M : List (List SatSym)) (Kb y : Str) (hsep : ∀ r ∈ M, sep ∉ r)
    (hn : M.length ≠ 0) :
    ∃ S' Z' : Str, S'.length = M.length ∧ Z'.length ≤ M.length * Kb.length ∧
    ExecLe (.seq dcv_pre bcv_mainB) {hv_s0 y (enc M) with P := Kb}.st
      (if bcv_coreF M Kb.length y then
        .norm {hv_s0 y (enc M) with P := Kb, R := y.drop (bcv_cl M.length Kb.length), N := List.replicate M.length true, S := S', Z := Z'}.st
      else .halt false) (bcv_Tcore M Kb.length) := by
  set n := M.length
  set s0 : hv_HS := {hv_s0 y (enc M) with P := Kb}
  have h1 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide) s0.st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil, s0] at h1
  have h2 := hv_ex_cntL (M.flatMap (· ++ [sep])) {s0 with Q := enc M} (by simp [enc])
  rw [hv_count_sep M hsep] at h2
  simp only [List.append_nil, s0] at h2
  set s2 : hv_HS := {s0 with Q := [], N := List.replicate n true}
  have h3 := pv2_ex_chk0 n s2 rfl
  have hlen : (enc M).length = 2 * ((M.map List.length).sum + M.length) := by
    simp only [enc, length_flatMap_ic]; rw [sum_length_le]
  rw [if_neg hn] at h3
  have h4 := hv_ex_initI n s2 rfl rfl rfl
  have h5 := hv_ex_initS n {s2 with I := List.replicate (n - 1) true} rfl rfl rfl
  simp only at h5
  have h6 := hv_ex_takeN n
    {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ []} rfl rfl rfl rfl
  simp only at h6
  have h8 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := hv_tk n y}.st rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6] at h8
  set s9 : hv_HS := {s2 with I := List.replicate (n - 1) true, S := List.replicate n false ++ [], R := y.drop n, Y := [], X := hv_tk n y ++ []}
  have h9 := hv_ex_permC s9 rfl rfl rfl (by simp [s9, s2, s0, hv_length_tk])
  have h10 := hv_ex_drain 6 {s9 with S := hv_orV s9.X s9.S}.st
  simp only [hv_u6, hv_st6] at h10
  have hi : dcv_Inv M n {s9 with S := hv_orV s9.X s9.S, X := []} := by
    constructor <;> simp [s9, s2, s0, hv_length_tk, hv_length_orV]
  obtain ⟨S', Z', hS', hZ', h11⟩ := bcv_ex_mainB M n hsep (n - 1) _ hi rfl
  refine ⟨S', Z', hS', by simpa [s9, s2, s0] using hZ', ?_⟩
  simp only [s9, s2, s0, List.append_nil] at h3 h4 h5 h6 h8 h9 h10 h11
  rw [show (n - 1 + 1) = n by omega] at h11
  have e := dcv_chk h9 (fun _ => h10)
  have ep := h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
    (h6.seq_norm (h8.seq_norm e))))))
  refine (dcv_chk ep (fun _ => h11)).cast ?_ ?_
  · unfold bcv_coreF
    cases hb : hv_permOk (hv_tk n y) (List.replicate n false)
    · simp [hb]
    · simp only [hb, if_true, Bool.true_and]
      split_ifs
      · congr 1
        simp only [List.drop_drop, bcv_cl]
      · rfl
  · unfold bcv_Tcore
    simp [hv_length_tk, s9, s2, s0]
    have e1 : M.length = n := rfl
    rw [hlen, e1]
    omega

end Pnp.Karp.BiConn
