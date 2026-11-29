import Pnp.Karp.GraphHom
import Pnp.Karp.SubIsoVer

/-!
# GRAPH HOMOMORPHISM ∈ NP: the inner loop of the verifier

The verifier reuses the stack record `siv_S` of the SUBGRAPH ISOMORPHISM verifier
(`Pnp/Karp/SubIsoVer.lean`).  For the current row `i` of `G` (the rest of the row is on stack
`2`, as in `siv_sym`) and its block `X` (stack `6`), the inner loop reads the blocks `Y` of the
columns `j` from stack `0`; at a `pos` entry it runs the two-way edge check `hv_edgeC` against
the rows of `H` (stack `1`).

Also here: the at-most-one check `ghx_amo` of a block, and `ghx_tkM`, which moves the first `m`
rows of the code on stack `1` to stack `2` (reversed).
-/

namespace Pnp.Karp.GraphHom

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem ghx_u4 (s : siv_S) (v : Str) :
    update s.st 4 v = {s with b := {s.b with N := v}}.st := by
  rw [siv_u_lo s v (by decide), hv_u4]; rfl

theorem ghx_st4 (s : siv_S) : s.st 4 = s.b.N := rfl

/-! ## The edge check of one entry -/

/-- The verdict of one entry: a `pos` entry needs an edge of `H` between the blocks. -/
def ghx_okE (Hs : List (List SatSym)) (o : Option (List SatSym)) (X Y : Str) : Bool :=
  !(isPos (siv_hd o)) || hv_edgeB Hs X Y

/-- Read the next entry of the current row; if it is `pos`, check the edge. -/
def ghx_sym : Cmd :=
  .pop 2 .skip (.pop 2 .skip (.seq (.push 2 false) (.push 2 false)) .skip)
    (.pop 2 .skip hv_edgeC .skip)

/-- Cost of an edge check. -/
def ghx_Tc (n Lm Ts : ℕ) : ℕ := 10 * Lm + 52 * n + 2 * Ts + 50

theorem ghx_ex_chk (Hs : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ Hs, sep ∉ r) (s : siv_S)
    (hi : siv_ScI Hs n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe hv_edgeC s.st (if hv_edgeB Hs s.b.X s.b.Y then .norm s.st else .halt false)
      (ghx_Tc n s.b.M.length (hv_Tsc n Hs)) := by
  have h1 := siv_lift (c := hv_edgeC) (by decide) (s := s)
    (hv_ex_edgeC Hs n s.b hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT hi.hH hi.hRF hi.hCT hX hY)
  rw [siv_glR_ite] at h1
  exact h1.cast (by split_ifs <;> rfl) le_rfl

theorem ghx_ex_sym (Hs : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ Hs, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : siv_S)
    (hi : siv_ScI Hs n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n)
    (hP : s.b.P = siv_pc o Q) :
    ExecLe ghx_sym s.st
      (if ghx_okE Hs o s.b.X s.b.Y then
        .norm {s with b := {s.b with P := siv_pc (o.map List.tail) Q}}.st else .halt false)
      (ghx_Tc n s.b.M.length (hv_Tsc n Hs) + 3) := by
  unfold ghx_sym ghx_okE
  rcases o with _ | ⟨_ | ⟨x, r⟩⟩
  · simp only [siv_hd, isPos, Bool.not_false, Bool.true_or, if_true]
    refine (ExecLe.pop_nil (by simpa [siv_pc] using hP) (ExecLe.skip _)).cast ?_
      (by unfold ghx_Tc; omega)
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all [siv_pc]
  · simp only [siv_hd, List.headD_nil, isPos, Bool.not_false, Bool.true_or, if_true]
    have hc : ExecLe (if false = true then Cmd.skip else .seq (.push 2 false) (.push 2 false))
        (update (update s.st 2 (false :: Q)) 2 Q)
        (.norm {s with b := {s.b with P := siv_pc (Option.map List.tail (some [])) Q}}.st) 2 := by
      simp only [Bool.false_eq_true, if_false, siv_u2]
      refine ((ExecLe.push 2 false _).seq_norm (ExecLe.push 2 false _)).cast ?_ le_rfl
      simp only [siv_st2, siv_u2]
      rfl
    exact (ExecLe.pop_cons (b := false) (s := false :: Q) (by simpa [siv_pc] using hP)
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) hc)).cast rfl (by unfold ghx_Tc; omega)
  · have hx : x ≠ sep := fun e => ho _ rfl (e ▸ List.mem_cons_self ..)
    set P1 := r.flatMap ic ++ false :: false :: Q
    have hP1 : s.b.P = ic x ++ P1 := by simp [hP, siv_pc, P1]
    have e1 : siv_pc (Option.map List.tail (some (x :: r))) Q = P1 := rfl
    rw [e1]
    cases x with
    | sep => exact absurd rfl hx
    | zero =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.not_false, Bool.true_or, if_true]
      exact (ExecLe.pop_cons (b := false) (s := true :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := true) (s := P1) (by simp) (ExecLe.skip _))).cast
        (by simp) (by unfold ghx_Tc; omega)
    | neg =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.not_false, Bool.true_or, if_true]
      exact (ExecLe.pop_cons (b := true) (s := true :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := true) (s := P1) (by simp) (ExecLe.skip _))).cast
        (by simp) (by unfold ghx_Tc; omega)
    | pos =>
      simp only [siv_hd, List.headD_cons, isPos, Bool.not_true, Bool.false_or]
      have hi' : siv_ScI Hs n {s.b with P := P1} := by
        obtain ⟨⟩ := hi; constructor <;> assumption
      have hc := ghx_ex_chk Hs n hsep {s with b := {s.b with P := P1}} hi' hX hY
      have hc' : ExecLe (if false = true then Cmd.skip else hv_edgeC)
          (update (update s.st 2 (false :: P1)) 2 P1)
          (if hv_edgeB Hs s.b.X s.b.Y = true then .norm {s with b := {s.b with P := P1}}.st
            else .halt false) (ghx_Tc n s.b.M.length (hv_Tsc n Hs)) := by
        simp only [Bool.false_eq_true, if_false, siv_u2]
        exact hc.cast (by split_ifs <;> rfl) le_rfl
      exact (ExecLe.pop_cons (b := true) (s := false :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := false) (s := P1) (by simp) hc')).cast rfl (by omega)

/-! ## The inner loop -/

/-- One step of the inner loop: read block `Y` and the entry, check. -/
def ghx_ib : Cmd := .seq hv_takeN (.seq ghx_sym (drain 7))

def ghx_Tib (n Lm Ts : ℕ) : ℕ := ghx_Tc n Lm Ts + 12 * n + 20

theorem ghx_ex_ib (Hs : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ Hs, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : siv_S)
    (hi : siv_ScI Hs n s.b) (hN : s.b.N = List.replicate n true) (hK : s.b.K = [])
    (hY : s.b.Y = []) (hX : s.b.X.length ≤ n) (hP : s.b.P = siv_pc o Q) :
    ExecLe ghx_ib s.st
      (if ghx_okE Hs o s.b.X (hv_tk n s.b.R) then
        .norm {s with b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q}}.st
        else .halt false)
      (ghx_Tib n s.b.M.length (hv_Tsc n Hs)) := by
  have h1 := siv_lift (c := hv_takeN) (by decide) (s := s) (hv_ex_takeN n s.b hN hK hi.hT hY)
  simp only [siv_glR_norm] at h1
  set s1 : siv_S := {s with b := {s.b with R := s.b.R.drop n, Y := hv_tk n s.b.R}}
  have hi1 : siv_ScI Hs n s1.b := by obtain ⟨⟩ := hi; constructor <;> assumption
  have h2 := ghx_ex_sym Hs n hsep o ho Q s1 hi1 hX (by simp [s1, hv_length_tk]) hP
  unfold ghx_ib ghx_Tib
  by_cases hok : ghx_okE Hs o s.b.X (hv_tk n s.b.R) = true
  · rw [if_pos hok]
    rw [if_pos (by simpa [s1] using hok)] at h2
    have h3 := hv_ex_drain 7 {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}}.st
    simp only [siv_st7, siv_u7] at h3
    refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
    · congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all [s1]
    · simp [s1, hv_length_tk]; omega
  · rw [if_neg hok]
    rw [if_neg (by simpa [s1] using hok)] at h2
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by simp [s1]; omega)

/-- What the inner loop computes. -/
def ghx_inF (Hs : List (List SatSym)) (n : ℕ) (X : Str) :
    ℕ → Str → Option (List SatSym) → Bool
  | 0, _, _ => true
  | k + 1, R, o => ghx_okE Hs o X (hv_tk n R) && ghx_inF Hs n X k (R.drop n) (o.map List.tail)

def ghx_inL : Cmd := .loop (.pop 22 .brk ghx_ib ghx_ib)

theorem ghx_ex_inL (Hs : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ Hs, sep ∉ r) (Q : Str) :
    ∀ (k : ℕ) (o : Option (List SatSym)) (s : siv_S), (∀ r, o = some r → sep ∉ r) →
    siv_ScI Hs n s.b → s.b.N = List.replicate n true → s.b.K = [] → s.b.Y = [] →
    s.b.X.length ≤ n → s.b.P = siv_pc o Q → s.K2 = List.replicate k true →
    ExecLe ghx_inL s.st
      (if ghx_inF Hs n s.b.X k s.b.R o then
        .norm {s with b := {s.b with R := s.b.R.drop (k * n), P := siv_pc (o.map (List.drop k)) Q},
                      K2 := []}.st else .halt false)
      ((k + 1) * (ghx_Tib n s.b.M.length (hv_Tsc n Hs) + 1))
  | 0, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK2]) (ExecLe.brk _))).cast ?_
      (by unfold ghx_Tib ghx_Tc; omega)
    simp only [ghx_inF, if_true]
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; rcases o with _ | o <;> simp_all [siv_pc]
  | k + 1, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    have hb := ghx_ex_ib Hs n hsep o ho Q {s with K2 := List.replicate k true} hi hN hK hY hX hP
    simp only at hb
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe ghx_ib {s with K2 := List.replicate k true}.st r T →
        ExecLe (.pop 22 .brk ghx_ib ghx_ib) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hK2, List.replicate_succ]) (by simpa using h)
    simp only [ghx_inF]
    by_cases hok : ghx_okE Hs o s.b.X (hv_tk n s.b.R) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s' : siv_S := {s with K2 := List.replicate k true, b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q}}
      have ih := ghx_ex_inL Hs n hsep Q k (o.map List.tail) s' (siv_ho_tail ho)
        (by obtain ⟨⟩ := hi; constructor <;> assumption) hN hK hY hX rfl rfl
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ ?_
      · simp only [s', List.drop_drop, siv_map_drop]
        split_ifs
        · congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all
            [show n + k * n = (k + 1) * n by ring, Nat.add_comm]
        · rfl
      · simp only [s']; nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      exact (ExecLe.loop_halt (hpre _ _ hb)).cast (by simp) (by nlinarith)

/-! ## The at-most-one check of a block -/

/-- Halt `false` unless the block `X` has at most one `true` bit. -/
def ghx_amo : Cmd := .seq (copyVia 6 12 10) (.seq hv_zL (.seq (drain 13) (drain 10)))

theorem ghx_ex_amo (s : hv_HS) (hXC : s.XC = []) (hF : s.F = []) (hT : s.T = [])
    (hS : s.S = []) :
    ExecLe ghx_amo s.st (if hv_zok s.X [] false then .norm s.st else .halt false)
      (12 * s.X.length + 14) := by
  rcases s with ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩
  simp only at hXC hF hT hS ⊢
  subst hXC hF hT hS
  have h1 := hv_ex_copy (a := 6) (b := 12) (by decide) (by decide) (by decide)
    (hv_HS.st ⟨R, M, P, Q, N, I, X, Y, Z, [], [], K, [], [], H, RF, CT, CC, G⟩) rfl
  simp only [hv_st6, hv_st12, hv_u12, List.append_nil] at h1
  have h2 := hv_ex_zL X ⟨R, M, P, Q, N, I, X, Y, Z, [], [], K, X, [], H, RF, CT, CC, G⟩ false rfl
    (by simp [CookLevin.fl])
  simp only [List.drop_nil, List.append_nil] at h2
  unfold ghx_amo
  cases hz : hv_zok X [] false
  · simp only [hz, Bool.false_eq_true, if_false] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)
  · simp only [hz, if_true] at h2 ⊢
    have h3 := hv_ex_drain 13 (hv_HS.st ⟨R, M, P, Q, N, I, X, Y, Z, [], (hv_orV X []).reverse, K, [], CookLevin.fl (false || hv_anyT X), H, RF, CT, CC, G⟩)
    simp only [hv_st13, hv_u13] at h3
    have h4 := hv_ex_drain 10 (hv_HS.st ⟨R, M, P, Q, N, I, X, Y, Z, [], (hv_orV X []).reverse, K, [], [], H, RF, CT, CC, G⟩)
    simp only [hv_st10, hv_u10] at h4
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_
    simp only [List.length_reverse, hv_length_orV]
    have : (CookLevin.fl (false || hv_anyT X)).length ≤ 1 := by
      cases hv_anyT X <;> simp [CookLevin.fl]
    omega

/-- Read block `X` and check it. -/
def ghx_obA : Cmd := .seq hv_takeN (.seq (hv_mvo 7 6) ghx_amo)

theorem ghx_ex_obA (n : ℕ) (s : hv_HS) (hN : s.N = List.replicate n true) (hK : s.K = [])
    (hT : s.T = []) (hY : s.Y = []) (hX : s.X = []) (hXC : s.XC = []) (hF : s.F = [])
    (hS : s.S = []) :
    ExecLe ghx_obA s.st
      (if hv_zok (hv_tk n s.R) [] false then
        .norm {s with R := s.R.drop n, X := hv_tk n s.R}.st
        else .halt false) (26 * n + 26) := by
  rcases s with ⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, G⟩
  simp only at hN hK hT hY hX hXC hF hS ⊢
  subst hK hT hY hX hXC hF hS
  have h1 := hv_ex_takeN n ⟨R, M, P, Q, N, I, [], [], Z, [], [], [], [], [], H, RF, CT, CC, G⟩
    hN rfl rfl rfl
  simp only at h1
  have h2 := hv_ex_mvo (a := 7) (b := 6) (by decide) (by decide) (by decide)
    (hv_HS.st ⟨R.drop n, M, P, Q, N, I, [], hv_tk n R, Z, [], [], [], [], [], H, RF, CT, CC, G⟩) rfl
  simp only [hv_st7, hv_st6, hv_u7, hv_u6, List.append_nil] at h2
  have h3 := ghx_ex_amo ⟨R.drop n, M, P, Q, N, I, hv_tk n R, [], Z, [], [], [], [], [], H, RF, CT,
    CC, G⟩ rfl rfl rfl rfl
  simp only at h3
  unfold ghx_obA
  split_ifs with hp
  · rw [if_pos hp] at h3
    exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by simp [hv_length_tk]; omega)
  · rw [if_neg hp] at h3
    exact (h1.seq_norm (h2.seq_norm h3)).cast rfl (by simp [hv_length_tk]; omega)

/-! ## Moving the first rows -/

def ghx_trB : Cmd :=
  .pop 1 .brk (.pop 1 .brk (.seq (.push 2 false) (.seq (.push 2 false) .brk))
      (.seq (.push 2 false) (.push 2 true)))
    (.pop 1 .brk (.seq (.push 2 true) (.push 2 false)) (.seq (.push 2 true) (.push 2 true)))

/-- Move one row of the code on stack `1` to stack `2` (reversed). -/
def ghx_trR : Cmd := .loop ghx_trB

theorem ghx_ex_trR (Q : Str) : ∀ (r : List SatSym) (σ : ℕ → Str), sep ∉ r →
    σ 1 = r.flatMap ic ++ false :: false :: Q →
    ExecLe ghx_trR σ
      (.norm (update (update σ 1 Q) 2 ((r.flatMap ic ++ [false, false]).reverse ++ σ 2)))
      (5 * r.length + 5)
  | [], σ, _, hk => by
    refine (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := false :: Q) (by simp [hk])
      (ExecLe.pop_cons (b := false) (s := Q) (by simp)
        ((ExecLe.push 2 false _).seq_norm ((ExecLe.push 2 false _).seq_norm (ExecLe.brk _)))))).cast
      ?_ (by simp)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all
  | x :: r, σ, hr, hk => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set M1 := r.flatMap ic ++ false :: false :: Q
    have hb : ExecLe ghx_trB σ (.norm (update (update σ 1 M1) 2 ((ic x).reverse ++ σ 2))) 4 := by
      unfold ghx_trB
      cases x with
      | sep => exact absurd rfl hx
      | zero =>
        refine ExecLe.pop_cons (b := false) (s := true :: M1) (by simp [hk, ic, M1])
          (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            (((ExecLe.push 2 false _).seq_norm (ExecLe.push 2 true _)).cast ?_ le_rfl))
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
      | pos =>
        refine ExecLe.pop_cons (b := true) (s := false :: M1) (by simp [hk, ic, M1])
          (ExecLe.pop_cons (b := false) (s := M1) (by simp)
            (((ExecLe.push 2 true _).seq_norm (ExecLe.push 2 false _)).cast ?_ le_rfl))
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
      | neg =>
        refine ExecLe.pop_cons (b := true) (s := true :: M1) (by simp [hk, ic, M1])
          (ExecLe.pop_cons (b := true) (s := M1) (by simp)
            (((ExecLe.push 2 true _).seq_norm (ExecLe.push 2 true _)).cast ?_ le_rfl))
        congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [ic]
    have ih := ghx_ex_trR Q r (update (update σ 1 M1) 2 ((ic x).reverse ++ σ 2)) hr' (by simp [M1])
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all

theorem ghx_ex_trR_enc (rs : List (List SatSym)) (hs : ∀ r ∈ rs, sep ∉ r) (σ : ℕ → Str)
    (hk : σ 1 = enc rs) :
    ExecLe ghx_trR σ (.norm (update (update σ 1 (enc rs.tail)) 2
      ((enc (rs.take 1)).reverse ++ σ 2))) (5 * (enc rs).length + 5) := by
  rcases rs with _ | ⟨r, rs⟩
  · refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa [enc] using hk) (ExecLe.brk _))).cast ?_
      (by omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [enc]
  · rw [enc_cons] at hk
    refine (ghx_ex_trR _ r σ (hs r (by simp)) hk).cast ?_ ?_
    · simp [enc, ic]
    · rw [siv_length_enc_cons]; omega

def ghx_tkM : Cmd := .loop (.pop 22 .brk ghx_trR ghx_trR)

theorem ghx_ex_tkM (L : ℕ) : ∀ (m : ℕ) (rs : List (List SatSym)) (σ : ℕ → Str),
    (∀ r ∈ rs, sep ∉ r) → (enc rs).length ≤ L → σ 22 = List.replicate m true →
    σ 1 = enc rs →
    ExecLe ghx_tkM σ (.norm (update (update (update σ 22 []) 1 (enc (rs.drop m))) 2
      ((enc (rs.take m)).reverse ++ σ 2))) ((m + 1) * (5 * L + 7))
  | 0, rs, σ, _, _, hK, hM => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK]) (ExecLe.brk _))).cast ?_ (by omega)
    congr 1; funext j; simp only [update_apply]; split_ifs <;> simp_all [enc]
  | m + 1, rs, σ, hs, hL, hK, hM => by
    have h1 := ghx_ex_trR_enc rs hs (update σ 22 (List.replicate m true)) (by simpa using hM)
    have ih := ghx_ex_tkM L m rs.tail (update (update (update σ 22 (List.replicate m true)) 1
      (enc rs.tail)) 2 ((enc (rs.take 1)).reverse ++ σ 2)) (fun r hr => hs r (List.mem_of_mem_tail hr))
      (le_trans (by simpa using siv_length_enc_drop rs 1) hL) (by simp) (by simp)
    refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := List.replicate m true)
      (by simp [hK, List.replicate_succ]) (by simpa using h1)) ih).cast ?_ ?_
    · congr 1; funext j; simp only [update_apply]
      have e1 : rs.tail.drop m = rs.drop (m + 1) := by
        rw [List.drop_tail]
      have e2 : (enc (rs.tail.take m)).reverse ++ (enc (rs.take 1)).reverse ++ σ 2 =
          (enc (rs.take (m + 1))).reverse ++ σ 2 := by
        rcases rs with _ | ⟨r, rs⟩
        · simp [enc]
        · simp [enc, List.take_succ_cons]
      split_ifs <;> simp_all
    · nlinarith

end Pnp.Karp.GraphHom
