import Pnp.Karp.SubIsoVer
import Pnp.Karp.IndSubIso

/-!
# INDUCED SUBGRAPH ISOMORPHISM ∈ NP: the inner and outer loops of the verifier

The verifier of SUBGRAPH ISOMORPHISM (`Pnp/Karp/SubIsoVer.lean`, `siv_*`) with one change: for
every pattern entry `(i, j)`, `i ≠ j`, the host entry `(f i, f j)` is checked to be `pos` **iff**
the pattern entry is (`isv_sym`, `isv_okE`), instead of only when the pattern entry is `pos`.
-/

namespace Pnp.Karp.IndSubIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

/-- Check that the entry `X → Y` of the host graph is **not** `pos`. -/
def isv_chkN : Cmd := .seq (hv_scanP 6 7) (.pop 14 .skip (.halt false) (.halt false))

theorem isv_ex_chkN (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (s : siv_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe isv_chkN s.st (if hv_goS s.b.Y G s.b.X then .halt false else .norm s.st)
      (siv_Tc n s.b.M.length (hv_Tsc n G)) := by
  have h1 := siv_lift (c := hv_scanP 6 7) (by decide) (s := s)
    (hv_ex_scan67 G n s.b false hsep hi.hM hi.hQ hi.hCC hi.hG hi.hT (by simp [hi.hH, CookLevin.fl])
      hi.hRF hi.hCT hX hY)
  simp only [siv_glR_norm, Bool.false_or] at h1
  unfold isv_chkN siv_Tc
  cases hg : hv_goS s.b.Y G s.b.X
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_nil (by simp [CookLevin.fl]) (ExecLe.skip _))).cast ?_
      (by omega)
    simp only [Bool.false_eq_true, if_false]
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; have := hi.hH; cases b; simp_all [CookLevin.fl]
  · simp only [hg] at h1
    refine (h1.seq_norm (ExecLe.pop_cons (b := true) (s := []) (by simp [CookLevin.fl])
      (ExecLe.halt false _))).cast (by simp) (by omega)

/-- The induced check of a non-`pos` pattern entry (when `chk`). -/
def isv_nc (chk : Bool) : Cmd := if chk then isv_chkN else .skip

/-- The check of a `pos` pattern entry (when `chk`). -/
def isv_pc (chk : Bool) : Cmd := if chk then siv_chk else .skip

theorem isv_ex_nc (chk : Bool) (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (s : siv_S) (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe (isv_nc chk) s.st
      (if (!chk || !hv_goS s.b.Y G s.b.X) then .norm s.st else .halt false)
      (siv_Tc n s.b.M.length (hv_Tsc n G)) := by
  cases chk
  · exact (ExecLe.skip _).cast (by simp) (by unfold siv_Tc; omega)
  · refine (isv_ex_chkN G n hsep s hi hX hY).cast ?_ le_rfl
    cases hv_goS s.b.Y G s.b.X <;> rfl

theorem isv_ex_pc (chk : Bool) (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (s : siv_S) (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n) :
    ExecLe (isv_pc chk) s.st
      (if (!chk || hv_goS s.b.Y G s.b.X) then .norm s.st else .halt false)
      (siv_Tc n s.b.M.length (hv_Tsc n G)) := by
  cases chk
  · exact (ExecLe.skip _).cast (by simp) (by unfold siv_Tc; omega)
  · exact (siv_ex_chk G n hsep s hi hX hY).cast (by simp) le_rfl

/-- Read the next pattern entry; if `chk`, check that the host entry is `pos` iff it is. -/
def isv_sym (chk : Bool) : Cmd :=
  .pop 2 (isv_nc chk) (.pop 2 (isv_nc chk) (.seq (.seq (.push 2 false) (.push 2 false))
      (isv_nc chk)) (isv_nc chk))
    (.pop 2 (isv_nc chk) (isv_pc chk) (isv_nc chk))

/-- The verdict of one entry. -/
def isv_okE (chk : Bool) (G : List (List SatSym)) (o : Option (List SatSym)) (X Y : Str) : Bool :=
  !chk || (isPos (siv_hd o) == hv_goS Y G X)

theorem isv_ex_sym (chk : Bool) (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : siv_S)
    (hi : siv_ScI G n s.b) (hX : s.b.X.length ≤ n) (hY : s.b.Y.length ≤ n)
    (hP : s.b.P = siv_pc o Q) :
    ExecLe (isv_sym chk) s.st
      (if isv_okE chk G o s.b.X s.b.Y then
        .norm {s with b := {s.b with P := siv_pc (o.map List.tail) Q}}.st else .halt false)
      (siv_Tc n s.b.M.length (hv_Tsc n G) + 4) := by
  unfold isv_sym isv_okE
  have hiP : ∀ P, siv_ScI G n {s.b with P := P} := fun P => by
    obtain ⟨⟩ := hi; constructor <;> assumption
  rcases o with _ | ⟨_ | ⟨x, r⟩⟩
  · have e : {s with b := {s.b with P := siv_pc (Option.map List.tail none) Q}} = s := by
      rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all [siv_pc]
    rw [e]
    refine (ExecLe.pop_nil (by simpa [siv_pc] using hP) (isv_ex_nc chk G n hsep s hi hX hY)).cast
      ?_ (by omega)
    simp [siv_hd, isPos]
  · set s' : siv_S := {s with b := {s.b with P := siv_pc (Option.map List.tail (some [])) Q}}
    have hc : ExecLe (.seq (.push 2 false) (.push 2 false))
        (update (update s.st 2 (false :: Q)) 2 Q) (.norm s'.st) 2 := by
      simp only [siv_u2]
      refine ((ExecLe.push 2 false _).seq_norm (ExecLe.push 2 false _)).cast ?_ le_rfl
      simp only [siv_st2, siv_u2]
      rfl
    have hn := isv_ex_nc chk G n hsep s' (hiP _) hX hY
    exact (ExecLe.pop_cons (b := false) (s := false :: Q) (by simpa [siv_pc] using hP)
      (ExecLe.pop_cons (b := false) (s := Q) (by simp) (hc.seq_norm hn))).cast
      (by simp [s', siv_hd, isPos]) (by have : s'.b.M = s.b.M := rfl; rw [this] at *; omega)
  · have hx : x ≠ sep := fun e => ho _ rfl (e ▸ List.mem_cons_self ..)
    set P1 := r.flatMap ic ++ false :: false :: Q
    have hP1 : s.b.P = ic x ++ P1 := by simp [hP, siv_pc, P1]
    have e1 : siv_pc (Option.map List.tail (some (x :: r))) Q = P1 := rfl
    rw [e1]
    have hn := isv_ex_nc chk G n hsep {s with b := {s.b with P := P1}} (hiP _) hX hY
    have hp := isv_ex_pc chk G n hsep {s with b := {s.b with P := P1}} (hiP _) hX hY
    cases x with
    | sep => exact absurd rfl hx
    | zero =>
      exact (ExecLe.pop_cons (b := false) (s := true :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := true) (s := P1) (by simp) (by simpa using hn))).cast
        (by simp [siv_hd, isPos]) (by omega)
    | neg =>
      exact (ExecLe.pop_cons (b := true) (s := true :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := true) (s := P1) (by simp) (by simpa using hn))).cast
        (by simp [siv_hd, isPos]) (by omega)
    | pos =>
      exact (ExecLe.pop_cons (b := true) (s := false :: P1) (by simp [hP1, ic])
        (ExecLe.pop_cons (b := false) (s := P1) (by simp) (by simpa using hp))).cast
        (by simp [siv_hd, isPos]) (by omega)

/-- One step of the inner loop: read block `Y`, the diagonal bit and the pattern entry. -/
def isv_ib : Cmd :=
  .seq hv_takeN (.seq (.pop 23 (isv_sym true) (isv_sym true) (isv_sym false)) (drain 7))

theorem isv_ex_p23 (t : siv_S) (D : Str) (F : Bool → Str → Res) (T : ℕ)
    (hs : ∀ chk D', ExecLe (isv_sym chk) {t with DC := D'}.st (F chk D') T) :
    ExecLe (.pop 23 (isv_sym true) (isv_sym true) (isv_sym false)) {t with DC := D}.st
      (F (!(D.headD false)) D.tail) (T + 1) := by
  rcases D with _ | ⟨d, D⟩
  · exact ExecLe.pop_nil (by simp) (hs true [])
  · refine ExecLe.pop_cons (b := d) (s := D) (by simp) ?_
    simp only [siv_u23]
    cases d
    · exact hs true D
    · exact hs false D

theorem isv_ex_ib (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r)
    (o : Option (List SatSym)) (ho : ∀ r, o = some r → sep ∉ r) (Q : Str) (s : siv_S)
    (hi : siv_ScI G n s.b) (hN : s.b.N = List.replicate n true) (hK : s.b.K = [])
    (hY : s.b.Y = []) (hX : s.b.X.length ≤ n) (hP : s.b.P = siv_pc o Q) :
    ExecLe isv_ib s.st
      (if isv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) then
        .norm {s with b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q},
                      DC := s.DC.tail}.st else .halt false)
      (siv_Tib n s.b.M.length (hv_Tsc n G)) := by
  have h1 := siv_lift (c := hv_takeN) (by decide) (s := s) (hv_ex_takeN n s.b hN hK hi.hT hY)
  simp only [siv_glR_norm] at h1
  set s1 : siv_S := {s with b := {s.b with R := s.b.R.drop n, Y := hv_tk n s.b.R}}
  have hi1 : siv_ScI G n s1.b := by obtain ⟨⟩ := hi; constructor <;> assumption
  have hs := fun chk (D : Str) => isv_ex_sym chk G n hsep o ho Q {s1 with DC := D} hi1 hX
    (by simp [s1, hv_length_tk]) hP
  have h2 : ExecLe (.pop 23 (isv_sym true) (isv_sym true) (isv_sym false)) s1.st
      (if isv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) then
        .norm {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail}.st
        else .halt false) (siv_Tc n s.b.M.length (hv_Tsc n G) + 5) := by
    have := isv_ex_p23 s1 s.DC (fun chk D => if isv_okE chk G o s.b.X (hv_tk n s.b.R) then
        .norm {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := D}.st
        else .halt false) (siv_Tc n s.b.M.length (hv_Tsc n G) + 4)
        (fun chk D => (hs chk D).cast rfl le_rfl)
    exact this
  unfold isv_ib siv_Tib
  by_cases hok : isv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) = true
  · rw [if_pos hok] at h2 ⊢
    have h3 := hv_ex_drain 7
      {s1 with b := {s1.b with P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail}.st
    simp only [siv_st7, siv_u7] at h3
    refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ ?_
    · congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all [s1]
    · simp [s1, hv_length_tk]; omega
  · rw [if_neg hok] at h2 ⊢
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-- What the inner loop computes. -/
def isv_inF (G : List (List SatSym)) (n : ℕ) (X : Str) :
    ℕ → Str → Str → Option (List SatSym) → Bool
  | 0, _, _, _ => true
  | k + 1, R, D, o => isv_okE (!(D.headD false)) G o X (hv_tk n R) &&
      isv_inF G n X k (R.drop n) D.tail (o.map List.tail)

def isv_inL : Cmd := .loop (.pop 22 .brk isv_ib isv_ib)

theorem isv_ex_inL (G : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ G, sep ∉ r) (Q : Str) :
    ∀ (k : ℕ) (o : Option (List SatSym)) (s : siv_S), (∀ r, o = some r → sep ∉ r) →
    siv_ScI G n s.b → s.b.N = List.replicate n true → s.b.K = [] → s.b.Y = [] →
    s.b.X.length ≤ n → s.b.P = siv_pc o Q → s.K2 = List.replicate k true →
    ExecLe isv_inL s.st
      (if isv_inF G n s.b.X k s.b.R s.DC o then
        .norm {s with b := {s.b with R := s.b.R.drop (k * n), P := siv_pc (o.map (List.drop k)) Q},
                      DC := s.DC.drop k, K2 := []}.st else .halt false)
      ((k + 1) * (siv_Tib n s.b.M.length (hv_Tsc n G) + 1))
  | 0, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simp [hK2]) (ExecLe.brk _))).cast ?_
      (by unfold siv_Tib siv_Tc; omega)
    simp only [isv_inF, if_true]
    congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; rcases o with _ | o <;> simp_all [siv_pc]
  | k + 1, o, s, ho, hi, hN, hK, hY, hX, hP, hK2 => by
    have hb := isv_ex_ib G n hsep o ho Q {s with K2 := List.replicate k true} hi hN hK hY hX hP
    simp only at hb
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe isv_ib {s with K2 := List.replicate k true}.st r T →
        ExecLe (.pop 22 .brk isv_ib isv_ib) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate k true)
        (by simp [hK2, List.replicate_succ]) (by simpa using h)
    simp only [isv_inF]
    by_cases hok : isv_okE (!(s.DC.headD false)) G o s.b.X (hv_tk n s.b.R) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s' : siv_S := {s with K2 := List.replicate k true, b := {s.b with R := s.b.R.drop n, P := siv_pc (o.map List.tail) Q}, DC := s.DC.tail}
      have ih := isv_ex_inL G n hsep Q k (o.map List.tail) s' (siv_ho_tail ho)
        (by obtain ⟨⟩ := hi; constructor <;> assumption) hN hK hY hX rfl rfl
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast ?_ ?_
      · simp only [s', List.drop_drop, siv_map_drop, List.drop_tail]
        split_ifs
        · congr 1; rcases s with ⟨b, _, _, _, _, _⟩; cases b; simp_all
            [show n + k * n = (k + 1) * n by ring, Nat.add_comm]
        · rfl
      · simp only [s']; nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      exact (ExecLe.loop_halt (hpre _ _ hb)).cast (by simp) (by nlinarith)


/-! ## The outer loop -/

/-- One step of the outer loop. -/
def isv_ob : Cmd :=
  .seq siv_obA (.seq (hv_mvo 0 21) (.seq (copyVia 20 0 10) (.seq (copyVia 19 22 10)
    (.seq (copyVia 8 23 10) (.seq isv_inL (.seq (siv_skR 2) (.seq (drain 23) (.seq (drain 0)
      (.seq (hv_mvo 21 0) (.seq (.push 8 false) (drain 6)))))))))))

/-- What the outer loop computes. -/
def isv_outF (G : List (List SatSym)) (n h : ℕ) (C : Str) :
    ℕ → Str → Str → Str → List (List SatSym) → Bool
  | 0, _, _, _, _ => true
  | m + 1, R, S, Z, rs =>
      (hv_permOk (hv_tk n R) S && isv_inF G n (hv_tk n R) h C Z rs.head?) &&
        isv_outF G n h C m (R.drop n) (hv_orV (hv_tk n R) S) (false :: Z) rs.tail

theorem isv_ex_ob (G : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ G, sep ∉ r)
    (Lr LP : ℕ) (rs : List (List SatSym)) (hrs : ∀ r ∈ rs, sep ∉ r) (s : siv_S)
    (hi : siv_OI G n h C s) (hP : s.b.P = enc rs) (hZ : s.b.Z.length ≤ h)
    (hR : s.b.R.length ≤ Lr) (hC : C.length ≤ Lr) (hLP : (enc rs).length ≤ LP) :
    ExecLe isv_ob s.st
      (if (hv_permOk (hv_tk n s.b.R) s.b.S && isv_inF G n (hv_tk n s.b.R) h C s.b.Z rs.head?)
        then .norm {s with b := {s.b with R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S, Z := false :: s.b.Z, P := enc rs.tail}}.st
        else .halt false)
      (siv_Tob n h Lr LP (siv_Tib n s.b.M.length (hv_Tsc n G))) := by
  obtain ⟨⟨hM, hQ, hCC, hG, hT, hH, hRF, hCT⟩, hN, hK, hY, hX, hXC, hF, hS, hNH, hC0, hRS, hK2,
    hDC⟩ := hi
  rcases s with ⟨⟨R, M, P, Q, N, I, X, Y, Z, S, T, K, XC, F, H, RF, CT, CC, GG⟩, NH, C0, RS, K2, DC⟩
  simp only at *
  subst M Q CC GG T H RF CT N K Y X XC F NH C0 RS K2 DC P
  have hA := siv_lift (c := siv_obA) (by decide)
    (s := ⟨⟨R, enc G, enc rs, [], List.replicate n true, I, [], [], Z, S, [], [], [], [], [], [], [], [], []⟩,
      List.replicate h true, C, [], [], []⟩)
    (siv_ex_obA n _ rfl rfl rfl rfl rfl rfl rfl hS)
  rw [siv_glR_ite] at hA
  simp only [siv_glR_norm, siv_glR_halt] at hA
  unfold isv_ob
  by_cases hp : hv_permOk (hv_tk n R) S = true
  swap
  · rw [if_neg hp] at hA
    rw [if_neg (by simp [hp])]
    exact (ExecLe.seq_halt hA).cast rfl (by unfold siv_Tob; omega)
  rw [if_pos hp] at hA
  set X1 := hv_tk n R
  set R1 := R.drop n
  set S1 := hv_orV X1 S
  let mk : Str → Str → Str → Str → Str → Str → siv_S := fun R P X RS K2 DC =>
    ⟨⟨R, enc G, P, [], List.replicate n true, I, X, [], Z, S1, [], [], [], [], [], [], [], [], []⟩,
      List.replicate h true, C, RS, K2, DC⟩
  have h2 : ExecLe (hv_mvo 0 21) (mk R1 (enc rs) X1 [] [] []).st
      (.norm (mk [] (enc rs) X1 R1 [] []).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 0) (b := 21) (by decide) (by decide) (by decide)
      (mk R1 (enc rs) X1 [] [] []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h3 : ExecLe (copyVia 20 0 10) (mk [] (enc rs) X1 R1 [] []).st
      (.norm (mk C (enc rs) X1 R1 [] []).st) (5 * C.length + 4) :=
    (hv_ex_copy (a := 20) (b := 0) (by decide) (by decide) (by decide)
      (mk [] (enc rs) X1 R1 [] []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h4 : ExecLe (copyVia 19 22 10) (mk C (enc rs) X1 R1 [] []).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) []).st) (5 * h + 4) :=
    (hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 [] []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h5 : ExecLe (copyVia 8 23 10) (mk C (enc rs) X1 R1 (List.replicate h true) []).st
      (.norm (mk C (enc rs) X1 R1 (List.replicate h true) Z).st) (5 * Z.length + 4) :=
    (hv_ex_copy (a := 8) (b := 23) (by decide) (by decide) (by decide)
      (mk C (enc rs) X1 R1 (List.replicate h true) []).st rfl).cast (by simp [mk]) (by simp [mk])
  have h6 := isv_ex_inL G n hsep (enc rs.tail) h rs.head?
    (mk C (enc rs) X1 R1 (List.replicate h true) Z)
    (fun r hr => hrs r (List.mem_of_mem_head? hr)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    rfl (by simp [mk, X1, hv_length_tk]) (by simp [mk, siv_pc_head]) rfl
  simp only [mk] at h6
  have hR1 : R1.length ≤ Lr := by simp only [R1, List.length_drop]; omega
  unfold siv_Tob
  by_cases hin : isv_inF G n X1 h C Z rs.head? = true
  swap
  · rw [if_neg (by simpa using hin)] at h6
    rw [if_neg (by simp [hin])]
    refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm
      (ExecLe.seq_halt h6)))))).cast rfl ?_
    generalize (h + 1) * (siv_Tib n (List.length (enc G)) (hv_Tsc n G) + 1) = W
    omega
  rw [if_pos (by simpa using hin)] at h6
  rw [if_pos (by simp [hp, hin])]
  set C1 := C.drop (h * n)
  set P1 := siv_pc (rs.head?.map (List.drop h)) (enc rs.tail)
  set D1 := Z.drop h
  have h6' : ExecLe isv_inL (mk C (enc rs) X1 R1 (List.replicate h true) Z).st
      (.norm (mk C1 P1 X1 R1 [] D1).st) ((h + 1) * (siv_Tib n (enc G).length (hv_Tsc n G) + 1)) :=
    h6.cast rfl le_rfl
  have hP1 : P1.length ≤ LP :=
    le_trans (by simpa [siv_pc_head] using siv_length_pc_drop rs.head? (enc rs.tail) h) hLP
  have h7 : ExecLe (siv_skR 2) (mk C1 P1 X1 R1 [] D1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] D1).st) (3 * P1.length + 3) :=
    (siv_ex_skR_pc _ (fun r hr => by
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
        exact fun hm => hrs r' (List.mem_of_mem_head? hr') (List.mem_of_mem_drop hm))
      (enc rs.tail) (fun h0 => by rcases rs with _ | ⟨r, rs⟩ <;> simp_all [enc]) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h8 : ExecLe (drain 23) (mk C1 (enc rs.tail) X1 R1 [] D1).st
      (.norm (mk C1 (enc rs.tail) X1 R1 [] []).st) (2 * D1.length + 2) :=
    (hv_ex_drain 23 _).cast (by simp [mk]) (by simp [mk])
  have h9 : ExecLe (drain 0) (mk C1 (enc rs.tail) X1 R1 [] []).st
      (.norm (mk [] (enc rs.tail) X1 R1 [] []).st) (2 * C1.length + 2) :=
    (hv_ex_drain 0 _).cast (by simp [mk]) (by simp [mk])
  have h10 : ExecLe (hv_mvo 21 0) (mk [] (enc rs.tail) X1 R1 [] []).st
      (.norm (mk R1 (enc rs.tail) X1 [] [] []).st) (4 * R1.length + 4) :=
    (hv_ex_mvo (a := 21) (b := 0) (by decide) (by decide) (by decide) _ rfl).cast
      (by simp [mk]) (by simp [mk])
  have h11 := ExecLe.push 8 false (mk R1 (enc rs.tail) X1 [] [] []).st
  have h12 := hv_ex_drain 6 (update (mk R1 (enc rs.tail) X1 [] [] []).st 8
    (false :: (mk R1 (enc rs.tail) X1 [] [] []).st 8))
  have hD1 : D1.length ≤ h := by simp only [D1, List.length_drop]; omega
  have hC1 : C1.length ≤ Lr := by simp only [C1, List.length_drop]; omega
  refine (hA.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6'.seq_norm
    (h7.seq_norm (h8.seq_norm (h9.seq_norm (h10.seq_norm (h11.seq_norm h12))))))))))).cast
    (by simp [mk]) ?_
  have hX1 : X1.length = n := hv_length_tk _ _
  simp [mk, hX1]
  generalize (h + 1) * (siv_Tib n (List.length (enc G)) (hv_Tsc n G) + 1) = W
  omega

def isv_outL : Cmd := .loop (.pop 5 (.halt true) isv_ob isv_ob)

theorem isv_ex_outL (G : List (List SatSym)) (n h : ℕ) (C : Str) (hsep : ∀ r ∈ G, sep ∉ r)
    (Lr LP : ℕ) (hC : C.length ≤ Lr) : ∀ (m : ℕ) (rs : List (List SatSym)) (s : siv_S),
    (∀ r ∈ rs, sep ∉ r) → siv_OI G n h C s → s.b.P = enc rs → s.b.I = List.replicate m true →
    s.b.Z.length + m ≤ h + 1 → s.b.R.length ≤ Lr → (enc rs).length ≤ LP →
    ExecLe isv_outL s.st (.halt (isv_outF G n h C m s.b.R s.b.S s.b.Z rs))
      ((m + 1) * (siv_Tob n h Lr LP (siv_Tib n s.b.M.length (hv_Tsc n G)) + 2))
  | 0, rs, s, _, _, _, hI, _, _, _ =>
    (ExecLe.loop_halt (ExecLe.pop_nil (by simp [hI]) (ExecLe.halt true _))).cast
      (by simp [isv_outF]) (by nlinarith)
  | m + 1, rs, s, hrs, hi, hP, hI, hZ, hR, hLP => by
    set s' : siv_S := {s with b := {s.b with I := List.replicate m true}}
    have hi' : siv_OI G n h C s' := by
      obtain ⟨⟨⟩⟩ := hi; constructor <;> first | assumption | constructor <;> assumption
    have hb := isv_ex_ob G n h C hsep Lr LP rs hrs s' hi' hP (by simp [s']; omega) hR hC hLP
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe isv_ob s'.st r T →
        ExecLe (.pop 5 (.halt true) isv_ob isv_ob) s.st r (T + 1) := fun r T h =>
      ExecLe.pop_cons (b := true) (s := List.replicate m true)
        (by simp [hI, List.replicate_succ]) (by simpa [s'] using h)
    simp only [isv_outF]
    simp only [s'] at hb
    by_cases hok : (hv_permOk (hv_tk n s.b.R) s.b.S &&
        isv_inF G n (hv_tk n s.b.R) h C s.b.Z rs.head?) = true
    · rw [if_pos hok] at hb
      rw [hok, Bool.true_and]
      set s'' : siv_S := {s with b := {s.b with I := List.replicate m true, R := s.b.R.drop n, S := hv_orV (hv_tk n s.b.R) s.b.S, Z := false :: s.b.Z, P := enc rs.tail}}
      have hi'' : siv_OI G n h C s'' := by
        obtain ⟨⟨⟩⟩ := hi; constructor <;> (try constructor) <;>
          simp_all [s'', hv_length_orV, hv_length_tk]
      have ih := isv_ex_outL G n h C hsep Lr LP hC m rs.tail s''
        (fun r hr => hrs r (List.mem_of_mem_tail hr)) hi'' rfl rfl
        (by simp [s'']; omega) (by simp [s'']; omega)
        (le_trans (by simpa using siv_length_enc_drop rs 1) hLP)
      refine (ExecLe.loop_norm (hpre _ _ hb) ih).cast rfl ?_
      simp only [s'']
      generalize siv_Tob n h Lr LP (siv_Tib n (List.length s.b.M) (hv_Tsc n G)) = W
      nlinarith
    · rw [if_neg hok] at hb
      rw [Bool.eq_false_iff.mpr hok, Bool.false_and]
      refine (ExecLe.loop_halt (hpre _ _ hb)).cast rfl ?_
      generalize siv_Tob n h Lr LP (siv_Tib n (List.length s.b.M) (hv_Tsc n G)) = W
      nlinarith



end Pnp.Karp.IndSubIso
