import Pnp.Karp.MinKeyVerB

/-!
# MINIMUM CARDINALITY KEY ∈ NP: the verifier, part C (final scan, the whole verifier)

`mkv_exec_ver`: the program `mkv_ver` halts with `mkv_vres (dec z).1 (dec z).2` on every input
`z`, within `mkv_Tver |z|` steps.
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS Pnp.Karp.UFVS

/-! ## Semantics of the final scan -/

/-- The claimed blocks from `Y` on have `0 < π < I`. -/
def mkv_fz (I : ℕ) (Y : Str) : Bool :=
  mkv_all (fun Z => Z.head? = some false → 0 < fvv_rk Z ∧ fvv_rk Z < I) Y

theorem mkv_fz_step (I : ℕ) (Y : Str) :
    mkv_fz I Y = (decide (Y.head? = some false → 0 < fvv_rk Y ∧ fvv_rk Y < I) &&
      mkv_fz I (mkv_nx2 Y)) :=
  mkv_all_step _ (by simp) Y

/-- The final scan (`I`: the row count + 1, `c`: the budget, `N`: the attribute count). -/
def mkv_fin (I : ℕ) : ℕ → ℕ → Str → Bool
  | _, 0, Y => mkv_fz I Y
  | c, N + 1, Y => decide (Y.head? = some false) &&
      (if fvv_rk Y = 0 then decide (0 < c) && mkv_fin I (c - 1) N (mkv_nx2 Y)
        else decide (fvv_rk Y < I) && mkv_fin I c N (mkv_nx2 Y))

/-! ## The final scan -/

/-- A claimed block with `π ≥ 1` (its first unit popped): compare, skip. -/
def mkv_W : Cmd :=
  .seq (.push 7 true) (.seq (.seq ufv_dL (move 5 4)) (.seq fvv_su ufv_sb))

/-- A claimed block with `π = 0`: pop the budget, skip. -/
def mkv_Z0 : Cmd := .seq fvv_bud (.seq fvv_su ufv_sb)

def mkv_Hlt : Cmd := .pop 7 mkv_Z0 mkv_Z0 mkv_W

def mkv_Hge : Cmd := .pop 7 (.halt false) (.halt false) mkv_W

def mkv_fB : Cmd :=
  .pop 10 (.pop 7 (.halt true) mkv_Hge mkv_cB) (.pop 7 (.halt false) mkv_Hlt (.halt false))
    (.pop 7 (.halt false) mkv_Hlt (.halt false))

def mkv_fL : Cmd := .loop mkv_fB

theorem mkv_ex_W (R y Q I D C P s : Str) (a : ℕ) :
    ExecLe mkv_W (ufv_st R y Q (List.replicate a true) [] s I D C P)
      (if (fvv_units s).1 + 1 < a then
        .norm (ufv_st R y Q (List.replicate a true) [] (mkv_nx2 (false :: true :: s)) I D C P)
      else .halt false) (12 * s.length + 30) := by
  have hP := ExecLe.push 7 true (ufv_st R y Q (List.replicate a true) [] s I D C P)
  rw [ufv_st_7, ufv_u7] at hP
  have hd := mkv_ex_dLr R y Q I D C P (true :: s) a
  have hs1 := fvv_units_length s
  have hs2 := fvv_units_length (fvv_units s).2
  by_cases ha : (fvv_units s).1 + 1 < a
  · rw [if_pos (by simpa [fvv_units] using ha)] at hd
    rw [if_pos ha]
    have h1 := ufv_ex_su R y Q (List.replicate a true) [] I D C P (fvv_units (true :: s)).2
    have h2 := ufv_ex_sb R y Q (List.replicate a true) [] I D C P
      (fvv_units (fvv_units (true :: s)).2).2
    exact (hP.seq_norm (hd.seq_norm (h1.seq_norm h2))).cast
      (by simp [mkv_nx2, ufv_nx, fvv_units]) (by simp [fvv_units]; omega)
  · rw [if_neg (by simpa [fvv_units] using ha)] at hd
    rw [if_neg ha]
    exact (hP.seq_norm (ExecLe.seq_halt hd)).cast rfl (by simp; omega)

theorem mkv_ex_Z0 (R y Q K I D P s : Str) (c : ℕ) :
    ExecLe mkv_Z0 (ufv_st R y Q K [] s I D (List.replicate c true) P)
      (if 0 < c then
        .norm (ufv_st R y Q K [] (ufv_nx (fvv_units s).2) I D (List.replicate (c - 1) true) P)
      else .halt false) (6 * s.length + 10) := by
  rcases c with _ | c
  · exact (ExecLe.seq_halt (ExecLe.pop_nil rfl (ExecLe.halt false _))).cast (by simp)
      (by omega)
  · have hb : ExecLe fvv_bud (ufv_st R y Q K [] s I D (List.replicate (c + 1) true) P)
        (.norm (ufv_st R y Q K [] s I D (List.replicate c true) P)) 2 :=
      ExecLe.pop_cons (b := true) (s := List.replicate c true) (by simp [List.replicate_succ])
        (by rw [ufv_u6]; exact ExecLe.skip _)
    have h1 := ufv_ex_su R y Q K [] I D (List.replicate c true) P s
    have h2 := ufv_ex_sb R y Q K [] I D (List.replicate c true) P (fvv_units s).2
    have := fvv_units_length s
    exact (hb.seq_norm (h1.seq_norm h2)).cast (by simp) (by omega)

theorem mkv_ex_fz (R y Q P : Str) (a c N : ℕ) (ha : a ≤ N) : ∀ (m : ℕ) (Y : Str),
    Y.length ≤ m → m ≤ N →
    ExecLe mkv_fL (ufv_st R y Q (List.replicate a true) [] Y [] [] (List.replicate c true) P)
      (.halt (mkv_fz a Y)) ((m + 1) * (14 * N + 30))
  | m, [], _, _ => (ExecLe.loop_halt (ExecLe.pop_nil rfl (ExecLe.pop_nil rfl
      (ExecLe.halt true _)))).cast (by simp [mkv_fz, mkv_all]) (by nlinarith)
  | 0, b :: s, h, _ => by simp at h
  | m + 1, b :: s, hY, hm => by
    have hlt := mkv_nx2_lt (Y := b :: s) (by simp)
    have ih := mkv_ex_fz R y Q P a c N ha m (mkv_nx2 (b :: s)) (by omega) (by omega)
    rw [mkv_fz_step]
    simp only [List.length_cons] at hY
    have hpop : ∀ (c' : Cmd) (res : Res) (T : ℕ),
        ExecLe c' (ufv_st R y Q (List.replicate a true) [] s [] [] (List.replicate c true) P)
          res T → ∀ c₀ : Cmd, c' = (if b then mkv_cB else mkv_Hge) →
        ExecLe mkv_fB (ufv_st R y Q (List.replicate a true) [] (b :: s) [] []
          (List.replicate c true) P) res (T + 2) := by
      intro c' res T h c₀ e
      subst e
      exact ExecLe.pop_nil rfl (ExecLe.pop_cons (b := b) (s := s) rfl (by rw [ufv_u7]; exact h))
    rcases b with _ | _
    · rcases s with _ | ⟨_ | _, s'⟩
      · exact (ExecLe.loop_halt (hpop _ _ _ (ExecLe.pop_nil rfl (ExecLe.halt false _)) .skip
          rfl)).cast (by simp [fvv_rk, fvv_units]) (by nlinarith)
      · exact (ExecLe.loop_halt (hpop _ _ _ (ExecLe.pop_cons (b := false) (s := s') rfl
          (ExecLe.halt false _)) .skip rfl)).cast (by simp [fvv_rk, fvv_units]) (by nlinarith)
      · have hW := mkv_ex_W R y Q [] [] (List.replicate c true) P s' a
        simp only [List.length_cons] at hY
        by_cases hc : (fvv_units s').1 + 1 < a
        · rw [if_pos hc] at hW
          refine (ExecLe.loop_norm (hpop _ _ _ (ExecLe.pop_cons (b := true) (s := s') rfl (by
            rw [ufv_u7]; exact hW)) .skip rfl) ih).cast ?_ (by nlinarith)
          simp [fvv_rk, fvv_units, hc]
        · rw [if_neg hc] at hW
          refine (ExecLe.loop_halt (hpop _ _ _ (ExecLe.pop_cons (b := true) (s := s') rfl (by
            rw [ufv_u7]; exact hW)) .skip rfl)).cast ?_ (by nlinarith)
          simp [fvv_rk, fvv_units, hc]
    · have hB := mkv_ex_cB R y Q (List.replicate a true) [] [] (List.replicate c true) P true s
      refine (ExecLe.loop_norm (hpop _ _ _ hB .skip rfl) ih).cast ?_ (by nlinarith)
      simp

theorem mkv_ex_fin (R y Q P : Str) (a N : ℕ) (ha : a ≤ N) : ∀ (n c : ℕ) (Y : Str),
    Y.length ≤ N → n ≤ N →
    ExecLe mkv_fL (ufv_st R y Q (List.replicate a true) [] Y [] (List.replicate n true)
        (List.replicate c true) P)
      (.halt (mkv_fin a c n Y)) ((n + N + 1) * (14 * N + 30))
  | 0, c, Y, hY, _ => (mkv_ex_fz R y Q P a c N ha Y.length Y le_rfl hY).cast
      (by simp [mkv_fin]) (by nlinarith)
  | n + 1, c, Y, hY, hn => by
    have hpop : ∀ (c' : Cmd) (res : Res) (T : ℕ),
        ExecLe c' (ufv_st R y Q (List.replicate a true) [] Y [] (List.replicate n true)
          (List.replicate c true) P) res T →
        c' = .pop 7 (.halt false) mkv_Hlt (.halt false) →
        ExecLe mkv_fB (ufv_st R y Q (List.replicate a true) [] Y [] (List.replicate (n + 1) true)
          (List.replicate c true) P) res (T + 1) := by
      intro c' res T h e
      subst e
      exact ExecLe.pop_cons (b := true) (s := List.replicate n true)
        (by simp [List.replicate_succ]) (by rw [ufv_u10]; exact h)
    have hnx := (mkv_nx2_length Y).trans hY
    rcases Y with _ | ⟨_ | _, s⟩
    · exact (ExecLe.loop_halt (hpop _ _ _ (ExecLe.pop_nil rfl (ExecLe.halt false _)) rfl)).cast
        (by simp [mkv_fin]) (by nlinarith)
    · simp only [List.length_cons] at hY
      have hpop2 : ∀ (res : Res) (T : ℕ),
          ExecLe mkv_Hlt (ufv_st R y Q (List.replicate a true) [] s [] (List.replicate n true)
            (List.replicate c true) P) res T →
          ExecLe mkv_fB (ufv_st R y Q (List.replicate a true) [] (false :: s) []
            (List.replicate (n + 1) true) (List.replicate c true) P) res (T + 2) :=
        fun res T h => hpop _ _ _ (ExecLe.pop_cons (b := false) (s := s) rfl
          (by rw [ufv_u7]; exact h)) rfl
      rcases s with _ | ⟨_ | _, s'⟩
      · have hZ := mkv_ex_Z0 R y Q (List.replicate a true) [] (List.replicate n true) P [] c
        rcases c with _ | c
        · exact (ExecLe.loop_halt (hpop2 _ _ (ExecLe.pop_nil rfl hZ))).cast
            (by simp [mkv_fin, fvv_rk, fvv_units]) (by nlinarith)
        · simp only [Nat.lt_add_one_iff, zero_le, if_true] at hZ
          have ih := mkv_ex_fin R y Q P a N ha n c [] (by simp) (by omega)
          refine (ExecLe.loop_norm (hpop2 _ _ (ExecLe.pop_nil rfl hZ)) (ih.cast rfl le_rfl)).cast
            ?_ (by nlinarith)
          simp [mkv_fin, fvv_rk, fvv_units, ufv_nx, mkv_nx2]
      · have hZ := mkv_ex_Z0 R y Q (List.replicate a true) [] (List.replicate n true) P s' c
        simp only [List.length_cons] at hY
        rcases c with _ | c
        · exact (ExecLe.loop_halt (hpop2 _ _ (ExecLe.pop_cons (b := false) (s := s') rfl
            (by rw [ufv_u7]; exact hZ)))).cast
            (by simp [mkv_fin, fvv_rk, fvv_units]) (by nlinarith)
        · simp only [Nat.lt_add_one_iff, zero_le, if_true] at hZ
          have ih := mkv_ex_fin R y Q P a N ha n c (mkv_nx2 (false :: false :: s')) hnx
            (by omega)
          have e : ufv_nx (fvv_units s').2 = mkv_nx2 (false :: false :: s') := by
            simp [mkv_nx2, ufv_nx, fvv_units]
          rw [e] at hZ
          refine (ExecLe.loop_norm (hpop2 _ _ (ExecLe.pop_cons (b := false) (s := s') rfl
            (by rw [ufv_u7]; exact hZ))) ih).cast ?_ (by nlinarith)
          simp [mkv_fin, fvv_rk, fvv_units]
      · have hW := mkv_ex_W R y Q [] (List.replicate n true) (List.replicate c true) P s' a
        simp only [List.length_cons] at hY
        have ih := mkv_ex_fin R y Q P a N ha n c (mkv_nx2 (false :: true :: s')) hnx (by omega)
        by_cases hc : (fvv_units s').1 + 1 < a
        · rw [if_pos hc] at hW
          refine (ExecLe.loop_norm (hpop2 _ _ (ExecLe.pop_cons (b := true) (s := s') rfl
            (by rw [ufv_u7]; exact hW))) ih).cast ?_ (by nlinarith)
          simp [mkv_fin, fvv_rk, fvv_units, hc]
        · rw [if_neg hc] at hW
          refine (ExecLe.loop_halt (hpop2 _ _ (ExecLe.pop_cons (b := true) (s := s') rfl
            (by rw [ufv_u7]; exact hW)))).cast ?_ (by nlinarith)
          simp [mkv_fin, fvv_rk, fvv_units, hc]
    · exact (ExecLe.loop_halt (hpop _ _ _ (ExecLe.pop_cons (b := true) (s := s) rfl
        (ExecLe.halt false _)) rfl)).cast (by simp [mkv_fin]) (by nlinarith)


/-! ## The whole verifier -/

/-- The answer of the verifier on `(w, y)`. -/
def mkv_vres (w : List SatSym) (y : Str) : Bool :=
  match clauses w with
  | mr :: nr :: fds => mkv_go y fds y 1 && mkv_fin (fds.length + 1) mr.length nr.length y
  | _ => false

def mkv_tail : Cmd :=
  .seq (.push 9 true) (.seq mkv_oL (.seq (move 9 4) (.seq (copyVia 1 7 8) mkv_fL)))

def mkv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (copyVia 0 1 8)
    (.seq dsv_bL (.seq mkv_nL mkv_tail)))))

/-- Time bound of the verifier. -/
def mkv_Tver (n : ℕ) : ℕ := 100 * (n + 2) ^ 3

theorem mkv_ex_tail (y : Str) (fds : List (List SatSym)) (c n N : ℕ) (hy : y.length ≤ N)
    (hn : n ≤ N) (hf : fds.length + 1 ≤ N) (hs : ∀ r ∈ fds, sep ∉ r) :
    ExecLe mkv_tail (ufv_st y y (enc fds) [] [] [] [] (List.replicate n true)
        (List.replicate c true) [])
      (.halt (mkv_go y fds y 1 && mkv_fin (fds.length + 1) c n y))
      (1 + mkv_To N fds + (2 * N + 2) + (5 * N + 4) + (2 * N + 1) * (14 * N + 30)) := by
  have hP := ExecLe.push 9 true (ufv_st y y (enc fds) [] [] [] [] (List.replicate n true)
    (List.replicate c true) [])
  rw [ufv_st_9, ufv_u9] at hP
  have hO := mkv_ex_oL y (List.replicate n true) (List.replicate c true) N hy fds y 1 hs hy
    (by omega)
  rw [show [true] = List.replicate 1 true from rfl] at hP
  by_cases hg : mkv_go y fds y 1 = true
  · rw [if_pos hg] at hO
    set R' := mkv_nx2^[fds.length] y
    have hM := exec_move (a := 9) (b := 4) (by decide) (List.replicate (1 + fds.length) true)
      (ufv_st R' y [] [] [] [] (List.replicate (1 + fds.length) true) (List.replicate n true)
        (List.replicate c true) []) rfl
    rw [ufv_u9, ufv_u4, ufv_st_4, List.reverse_replicate, List.append_nil] at hM
    have hC := exec_copyVia (a := 1) (b := 7) (t := 8) (by decide) (by decide) (by decide)
      (ufv_st R' y [] (List.replicate (1 + fds.length) true) [] [] [] (List.replicate n true)
        (List.replicate c true) []) rfl
    rw [ufv_st_1, ufv_st_7, List.append_nil, ufv_u7] at hC
    have hF := mkv_ex_fin R' y [] [] (1 + fds.length) N (by omega) n c y hy hn
    refine (hP.seq_norm (hO.seq_norm ((ExecLe.of hM).seq_norm ((ExecLe.of hC).seq_norm
      hF)))).cast (by rw [hg, Bool.true_and, Nat.add_comm]) ?_
    simp only [List.length_replicate]
    have : (n + N + 1) * (14 * N + 30) ≤ (2 * N + 1) * (14 * N + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [if_neg hg] at hO
    refine (hP.seq_norm (ExecLe.seq_halt hO)).cast (by simp [hg]) (by omega)

theorem mkv_exec_ver (z : Str) :
    ExecLe mkv_ver (init [z]).stk (.halt (mkv_vres (dec z).1 (dec z).2)) (mkv_Tver z.length) := by
  have hl := dec_length z
  set w := (dec z).1
  set y := (dec z).2
  have h0 : (init [z]).stk 0 = z := rfl
  have he : ∀ j, j ≠ 0 → (init [z]).stk j = [] := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [init]
  have hA := exec_phaseA z (init [z]).stk h0
  set σ₁ := update (update (init [z]).stk 0 y) 2 ((w.flatMap ic).reverse ++ (init [z]).stk 2)
  have hT := exec_trimC_word 2 w σ₁ (by simp [σ₁, he 2 (by decide)])
  set σ₂ := update σ₁ 2 (((trunc w).flatMap ic).reverse)
  have hM := exec_move (a := 2) (b := 3) (by decide) _ σ₂ rfl
  have hσ : update (update σ₂ 2 []) 3 ((σ₂ 2).reverse ++ σ₂ 3) =
      ufv_st y [] (enc (clauses w)) [] [] [] [] [] [] [] := by
    funext j
    by_cases h3 : j = 3
    · subst h3; simp [σ₂, σ₁, ufv_st, enc, trunc, he]
    rw [update_of_ne h3]
    by_cases h2 : j = 2
    · subst h2; simp [ufv_st]
    rw [update_of_ne h2]
    simp only [σ₂, σ₁]
    rw [update_of_ne h2, update_of_ne h2]
    by_cases h0 : j = 0
    · subst h0; simp [ufv_st]
    rw [update_of_ne h0, he j h0]
    simp only [ufv_st, h0, h3, if_false]
    split_ifs <;> rfl
  rw [hσ] at hM
  have hC := exec_copyVia (a := 0) (b := 1) (t := 8) (by decide) (by decide) (by decide)
    (ufv_st y [] (enc (clauses w)) [] [] [] [] [] [] []) rfl
  rw [ufv_st_0, ufv_st_1, List.append_nil, ufv_u1] at hC
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hpre : ∀ (c : Cmd) (r : Res) (T : ℕ),
      ExecLe c (ufv_st y y (enc (clauses w)) [] [] [] [] [] [] []) r T →
      ExecLe (.seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (copyVia 0 1 8) c))))
        (init [z]).stk r
        (3 * z.length + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2 +
          (5 * y.length + 4 + T)))) :=
    fun c r T h => hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm ((ExecLe.of hC).seq_norm h)))
  have hsep := sep_not_mem_clauses w
  have hz2 : z.length * z.length ≤ (z.length + 2) ^ 2 := by nlinarith
  have hz3 : (z.length + 2) ^ 2 ≤ (z.length + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hz1 : z.length + 2 ≤ (z.length + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold mkv_vres mkv_ver
  rcases hcw : clauses w with _ | ⟨mr, _ | ⟨nr, fds⟩⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.loop_halt
      (ExecLe.pop_nil (σ := ufv_st y y [] [] [] [] [] [] [] []) rfl (ExecLe.halt false _))))).cast
      rfl ?_
    simp only [htl, mkv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hB := ufv_ex_bd y y (enc []) mr 0 (hsep mr (by simp))
    rw [List.replicate_zero, Nat.add_zero] at hB
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    refine (hpre _ _ _ (hB.seq_norm (ExecLe.seq_halt (ExecLe.loop_halt
      (ExecLe.pop_nil rfl (ExecLe.halt false _)))))).cast rfl ?_
    simp only [htl, mkv_Tver]; omega
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons, enc_cons] at hpre
    have hB := ufv_ex_bd y y (nr.flatMap ic ++ false :: false :: enc fds) mr 0 (hsep mr (by simp))
    rw [List.replicate_zero, Nat.add_zero] at hB
    have hN := mkv_ex_nd y y (enc fds) (List.replicate mr.length true) nr 0 (hsep nr (by simp))
    rw [List.replicate_zero, Nat.add_zero] at hN
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hTl := mkv_ex_tail y fds mr.length nr.length z.length (by omega) (by omega) (by omega)
      (fun r hr => hsep r (by simp [hr]))
    refine (hpre _ _ _ (hB.seq_norm (hN.seq_norm hTl))).cast rfl ?_
    rw [mkv_To_eq]
    simp only [htl, mkv_Tver]
    have h1 : (fds.map List.length).sum * (16 * z.length + 45) ≤
        z.length * (16 * z.length + 45) := Nat.mul_le_mul_right _ (by omega)
    have h2 : fds.length * ((z.length + 1) * (14 * z.length + 30) + 20 * z.length + 32) ≤
        z.length * ((z.length + 1) * (14 * z.length + 30) + 20 * z.length + 32) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

theorem mkv_Tver_le (n : ℕ) : mkv_Tver n ≤ tb 10 n := by
  unfold mkv_Tver tb
  have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : (n + 2) ^ 10 = (n + 2) ^ 7 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 100 ≤ (n + 2) ^ 7 := by norm_num at hm; omega
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.MinKey
