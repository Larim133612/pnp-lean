import Pnp.Karp.BiConnVerB

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP: the prefix of the verifier

For the rows `br :: M` (`n = |M|`, `l` the symbols of the rows of `M`) and the certificate `y`,
`bcv_cpre` strips `br` into the unary `B = |br|`, counts `n`, builds the matrix `mdv_rowsB M y`
of the chosen entries from the first `|l|` bits of `y` (`mdv_bld`), checks `#B ≤ B` and `3 ≤ n`
(`lcv_kL`), and leaves the code of the chosen matrix on stack `23`, `1^n` on stack `21` (the
vertex loop counter) and `1^(n-1)` on stack `22` (the degree bound of the core).
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi

def bcv_preA1 : Cmd :=
  .seq lcv_strip (.seq (hv_mvo 2 11) (.seq (copyVia 1 3 10) (.seq hv_cntL (.seq mdv_bld
    (move 3 1)))))

def bcv_p3 : Cmd := .seq (.push 2 true) (.seq (.push 2 true) (.push 2 true))

def bcv_preA2 : Cmd :=
  .seq lcv_kL (.seq (drain 11) (.seq bcv_p3 (.seq (copyVia 4 11 10) (.seq lcv_kL (drain 11)))))

/-- The hv-level part of the prefix. -/
def bcv_preA : Cmd := .seq bcv_preA1 bcv_preA2

/-- The part of the prefix that sets up the stacks `21`–`23`. -/
def bcv_preB : Cmd :=
  .seq (copyVia 1 23 10) (.seq (drain 1) (.seq (copyVia 4 21 10) (.seq (copyVia 4 22 10)
    (.seq (.pop 22 .skip .skip .skip) (drain 4)))))

def bcv_cpre : Cmd := .seq bcv_preA bcv_preB

/-- The hv-level state after the prefix. -/
abbrev bcv_hA (R B : Str) (n : ℕ) : hv_HS :=
  ⟨R, B, [], [], List.replicate n true, [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

theorem bcv_ex_preA (br : List SatSym) (M : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ br :: M, sep ∉ r) :
    ExecLe bcv_preA (hv_s0 y (enc (br :: M))).st
      (if (mdv_bl (M.flatMap (· ++ [sep])) y).count pos ≤ br.length ∧ 3 ≤ M.length then
        .norm (bcv_hA (y.drop (M.flatMap (· ++ [sep])).length) (enc (mdv_rowsB M y))
          M.length).st
      else .halt false)
      (10 * br.length + 60 * (M.flatMap (· ++ [sep])).length + 20 * M.length + 100) := by
  have hbr : sep ∉ br := hsep br (by simp)
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set l := M.flatMap (· ++ [sep]) with hl
  set m := M.length
  set b := br.length
  set B := mdv_rowsB M y
  set cnt := (mdv_bl l y).count pos
  have hlen : (enc M).length = 2 * l.length := by simp only [enc, length_flatMap_ic, l]
  have hml : m ≤ l.length := by
    have := sum_length_le M; simp only [l]; omega
  have hcnt : cnt ≤ l.length := by
    have := List.count_le_length (a := pos) (l := mdv_bl l y); rw [mdv_length_bl] at this
    exact this
  -- 1. strip `br`
  have h1 := lcv_ex_strip br (enc M) (hv_s0 y (enc (br :: M))) hbr (lcv_enc_cons br _)
  simp only [List.append_nil] at h1
  -- 2. `K := 1^b`
  have h2 := hv_ex_mvo (a := 2) (b := 11) (by decide) (by decide) (by decide)
    (⟨y, enc M, List.replicate b true, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
      []⟩ : hv_HS).st rfl
  simp only [hv_st2, hv_st11, hv_u2, hv_u11, List.append_nil] at h2
  -- 3. copy the matrix
  have h3 := hv_ex_copy (a := 1) (b := 3) (by decide) (by decide) (by decide)
    (⟨y, enc M, [], [], [], [], [], [], [], [], [], List.replicate b true, [], [], [], [], [], [],
      []⟩ : hv_HS).st rfl
  simp only [hv_st1, hv_st3, hv_u3, List.append_nil] at h3
  -- 4. count the rows
  have h4 := hv_ex_cntL l (⟨y, enc M, [], enc M, [], [], [], [], [], [], [],
    List.replicate b true, [], [], [], [], [], [], []⟩ : hv_HS) (by simp [enc, l])
  rw [hv_count_sep M hsM] at h4
  simp only [List.append_nil] at h4
  -- 5. build `B`
  have h5 := mdv_ex_bld l (⟨y, enc M, [], [], List.replicate m true, [], [], [], [], [], [],
    List.replicate b true, [], [], [], [], [], [], []⟩ : hv_HS) (by simp [enc, l])
  simp only [List.append_nil] at h5
  -- 6. move it to stack 1
  have h6 := exec_move (a := 3) (b := 1) (by decide) _ (⟨y.drop l.length, [],
    List.replicate cnt true, ((mdv_bl l y).flatMap ic).reverse, List.replicate m true, [], [], [],
    [], [], [], List.replicate b true, [], [], [], [], [], [], []⟩ : hv_HS).st rfl
  simp only [hv_st3, hv_st1, hv_u3, hv_u1, List.reverse_reverse, List.append_nil] at h6
  have eB : (mdv_bl l y).flatMap ic = enc B := by simp [enc, B, mdv_bl_rows, l]
  -- 7. `cnt ≤ b`
  have h7 := lcv_ex_kL cnt b (⟨y.drop l.length, enc B, List.replicate cnt true, [],
    List.replicate m true, [], [], [], [], [], [], List.replicate b true, [], [], [], [], [], [],
    []⟩ : hv_HS) rfl rfl
  have hpre : ExecLe bcv_preA1 (hv_s0 y (enc (br :: M))).st
      (.norm (⟨y.drop l.length, enc B, List.replicate cnt true, [], List.replicate m true, [], [],
        [], [], [], [], List.replicate b true, [], [], [], [], [], [], []⟩ : hv_HS).st)
      (3 * b + 3 + (4 * b + 4 + (5 * (2 * l.length) + 4 + (3 * l.length + 2 +
        (6 * l.length + 2 + (4 * l.length + 2)))))) := by
    refine (h1.seq_norm (h2.cast rfl le_rfl |>.seq_norm (h3.seq_norm (h4.seq_norm
      (h5.seq_norm ((ExecLe.of h6).cast (by rw [eB]) le_rfl)))))).cast rfl ?_
    simp only [hlen, List.length_reverse, length_flatMap_ic, mdv_length_bl, List.length_replicate]
    omega
  set sA : hv_HS := ⟨y.drop l.length, enc B, [], [], List.replicate m true, [], [], [], [], [],
    [], [], [], [], [], [], [], [], []⟩
  have hc : 100 ≤ 100 := le_rfl
  by_cases hk : cnt ≤ b
  swap
  · rw [if_neg hk] at h7
    rw [if_neg (by tauto)]
    exact (hpre.seq_norm (ExecLe.seq_halt h7)).mono (by omega)
  rw [if_pos hk] at h7
  have h8 := hv_ex_drain 11 (⟨y.drop l.length, enc B, [], [], List.replicate m true, [], [], [],
    [], [], [], List.replicate (b - cnt) true, [], [], [], [], [], [], []⟩ : hv_HS).st
  simp only [hv_st11, hv_u11, List.length_replicate] at h8
  have h9 : ExecLe bcv_p3 sA.st (.norm {sA with P := List.replicate 3 true}.st) 3 :=
    ((ExecLe.push 2 true _).seq_norm ((ExecLe.push 2 true _).seq_norm
      (ExecLe.push 2 true _))).cast (by simp [sA]) le_rfl
  have h10 := hv_ex_copy (a := 4) (b := 11) (by decide) (by decide) (by decide)
    {sA with P := List.replicate 3 true}.st rfl
  simp only [hv_st4, hv_st11, hv_u11, List.append_nil, sA] at h10
  have h11 := lcv_ex_kL 3 m (⟨y.drop l.length, enc B, List.replicate 3 true, [],
    List.replicate m true, [], [], [], [], [], [], List.replicate m true, [], [], [], [], [], [],
    []⟩ : hv_HS) rfl rfl
  have hB := fun (r : Res) (T : ℕ) (h : ExecLe (.seq lcv_kL (drain 11)) {sA with P := List.replicate 3 true, K := List.replicate m true}.st r T) =>
    (hpre.seq_norm (h7.seq_norm ((h8.cast rfl le_rfl).seq_norm (h9.seq_norm
      (h10.seq_norm h)))) : ExecLe bcv_preA _ r _)
  by_cases hm : 3 ≤ m
  swap
  · rw [if_neg hm] at h11
    rw [if_neg (by tauto)]
    exact (hB _ _ (ExecLe.seq_halt h11)).mono (by simp only [List.length_replicate]; omega)
  rw [if_pos hm] at h11
  rw [if_pos ⟨hk, hm⟩]
  have h12 := hv_ex_drain 11 (⟨y.drop l.length, enc B, [], [], List.replicate m true, [], [], [],
    [], [], [], List.replicate (m - 3) true, [], [], [], [], [], [], []⟩ : hv_HS).st
  simp only [hv_st11, hv_u11, List.length_replicate] at h12
  exact (hB _ _ ((h11.cast (by simp) le_rfl).seq_norm h12)).cast rfl
    (by simp only [List.length_replicate]; omega)

section St
variable (s : siv_S) (v : Str)
@[simp] theorem bcv_su4 : update s.st 4 v = {s with b := {s.b with N := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u4]; rfl
@[simp] theorem bcv_su9 : update s.st 9 v = {s with b := {s.b with S := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u9]; rfl
@[simp] theorem bcv_su11 : update s.st 11 v = {s with b := {s.b with K := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u11]; rfl
end St

/-- The state after the prefix: certificate `R`, `1^n` on `21`, `1^(n-1)` on `22`, the code
`D` of the chosen matrix on `23`. -/
abbrev bcv_sP (R : Str) (n : ℕ) (D : Str) : siv_S :=
  ⟨⟨R, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩, [], [],
    List.replicate n true, List.replicate (n - 1) true, D⟩

theorem bcv_ex_preB (R D : Str) (n : ℕ) :
    ExecLe bcv_preB (⟨bcv_hA R D n, [], [], [], [], []⟩ : siv_S).st (.norm (bcv_sP R n D).st)
      (12 * D.length + 20 * n + 30) := by
  have h1 := hv_ex_copy (a := 1) (b := 23) (by decide) (by decide) (by decide)
    (⟨bcv_hA R D n, [], [], [], [], []⟩ : siv_S).st rfl
  simp only [siv_st1, siv_st23, siv_u23, List.append_nil] at h1
  have h2 := hv_ex_drain 1 (⟨bcv_hA R D n, [], [], [], [], D⟩ : siv_S).st
  simp only [siv_st1, siv_u1] at h2
  have h3 := hv_ex_copy (a := 4) (b := 21) (by decide) (by decide) (by decide)
    (⟨{bcv_hA R D n with M := []}, [], [], [], [], D⟩ : siv_S).st rfl
  simp only [siv_st4, siv_st21, siv_u21, List.append_nil] at h3
  have h4 := hv_ex_copy (a := 4) (b := 22) (by decide) (by decide) (by decide)
    (⟨{bcv_hA R D n with M := []}, [], [], List.replicate n true, [], D⟩ : siv_S).st rfl
  simp only [siv_st4, siv_st22, siv_u22, List.append_nil] at h4
  have h5 : ExecLe (.pop 22 .skip .skip .skip)
      (⟨{bcv_hA R D n with M := []}, [], [], List.replicate n true, List.replicate n true, D⟩ :
        siv_S).st
      (.norm (⟨{bcv_hA R D n with M := []}, [], [], List.replicate n true,
        List.replicate (n - 1) true, D⟩ : siv_S).st) 2 := by
    rcases n with _ | n
    · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast rfl (by omega)
    · refine (ExecLe.pop_same (b := true) (s := List.replicate n true)
        (by simp [List.replicate_succ]) (ExecLe.skip _)).cast ?_ (by omega)
      simp
  have h6 := hv_ex_drain 4 (⟨{bcv_hA R D n with M := []}, [], [], List.replicate n true,
    List.replicate (n - 1) true, D⟩ : siv_S).st
  simp only [siv_st4, bcv_su4] at h6
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm h6))))).cast rfl ?_
  simp only [List.length_replicate]; omega

theorem bcv_ex_cpre (br : List SatSym) (M : List (List SatSym)) (y : Str)
    (hsep : ∀ r ∈ br :: M, sep ∉ r) :
    ExecLe bcv_cpre (siv_s0 y (enc (br :: M))).st
      (if (mdv_bl (M.flatMap (· ++ [sep])) y).count pos ≤ br.length ∧ 3 ≤ M.length then
        .norm (bcv_sP (y.drop (M.flatMap (· ++ [sep])).length) M.length
          (enc (mdv_rowsB M y))).st
      else .halt false)
      (10 * br.length + 60 * (M.flatMap (· ++ [sep])).length + 20 * M.length + 100 +
        (12 * (enc (mdv_rowsB M y)).length + 20 * M.length + 30)) := by
  have hA := siv_lift (c := bcv_preA) (by decide) (s := siv_s0 y (enc (br :: M)))
    (bcv_ex_preA br M y hsep)
  rw [siv_glR_ite] at hA
  split_ifs at hA ⊢ with hc
  · exact hA.seq_norm (bcv_ex_preB _ _ _)
  · exact (ExecLe.seq_halt hA).mono (by omega)

end Pnp.Karp.BiConn
