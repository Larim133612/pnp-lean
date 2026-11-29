import Pnp.Karp.SchedIDVerA

/-!
# SCHEDULING WITH INDIVIDUAL DEADLINES ∈ NP: the verifier program, part B

The task step (`sdv_pre`, `sdv_post`), the main loop `sdv_mL` and the whole verifier
`sdv_ver` (see `Pnp/Karp/SchedIDVerA.lean`).
-/

namespace Pnp.Karp.SchedID

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.POKnap

section Step
variable {R : Str} {m : ℕ} {Y : Str} {n s : ℕ} {P W : Str} {k c : ℕ}

/-- The count check `c ≤ m`. -/
def sdv_cc : Cmd := .seq (copyVia 4 11 15) (.seq (pkv_dec 12 11 (.halt false)) (drain 11))

theorem sdv_ex_cc {Q : Str} : ExecLe sdv_cc (sdv_st R Q m Y n s P W k 0 c)
    (if c ≤ m then .norm (sdv_st R Q m Y n s P W k 0 0) else .halt false) (7 * m + 3 * c + 10) := by
  have h1 := exec_copyVia (a := 4) (b := 11) (t := 15) (by decide) (by decide) (by decide)
    (sdv_st R Q m Y n s P W k 0 c) rfl
  rw [sdv_s4, sdv_s11, List.replicate_zero, List.append_nil, sdv_u11, List.length_replicate] at h1
  have h2 := pkv_ex_decS (a := 12) (k := 11) (by decide) c m (sdv_st R Q m Y n s P W k m c) rfl rfl
  rw [sdv_u12z, sdv_u11] at h2
  by_cases hc : c ≤ m
  · rw [if_pos hc] at h2 ⊢
    have h3 := exec_drain 11 (List.replicate (m - c) true) (sdv_st R Q m Y n s P W k (m - c) 0) rfl
    rw [sdv_u11z, List.length_replicate] at h3
    exact ((ExecLe.of h1).seq_norm (h2.seq_norm (ExecLe.of h3))).cast rfl (by omega)
  · rw [if_neg hc] at h2 ⊢
    exact ((ExecLe.of h1).seq_norm (ExecLe.seq_halt h2)).cast rfl (by omega)

/-- The deadline check `σ j < |d|`, then clear `σ j`. -/
def sdv_dc : Cmd := .seq (copyVia 7 11 15) (.seq (.push 11 true) (.seq sdv_dR
  (.seq (.pop 11 .skip (.halt false) (.halt false)) (drain 7))))

theorem sdv_ex_dc {d : List SatSym} {L : List (List SatSym)} (hd : sep ∉ d) :
    ExecLe sdv_dc (sdv_st R (enc (d :: L)) m Y n s P W k 0 c)
      (if s < d.length then .norm (sdv_st R (enc L) m Y n 0 P W k 0 c) else .halt false)
      (7 * s + 4 * d.length + 16) := by
  rw [enc_cons]
  have h1 := exec_copyVia (a := 7) (b := 11) (t := 15) (by decide) (by decide) (by decide)
    (sdv_st R (d.flatMap ic ++ false :: false :: enc L) m Y n s P W k 0 c) rfl
  rw [sdv_s7, sdv_s11, List.replicate_zero, List.append_nil, sdv_u11, List.length_replicate] at h1
  have h2 : ExecLe (.push 11 true) (sdv_st R (d.flatMap ic ++ false :: false :: enc L) m Y n s P W k s c)
      (.norm (sdv_st R (d.flatMap ic ++ false :: false :: enc L) m Y n s P W k (s + 1) c)) 1 :=
    (ExecLe.push 11 true _).cast (by rw [sdv_s11, ← List.replicate_succ, sdv_u11]) le_rfl
  have h3 := sdv_ex_dR (R := R) (m := m) (Y := Y) (n := n) (s := s) (P := P) (W := W) (k := k)
    (c := c) (Q := enc L) d (s + 1) hd
  have h5 := exec_drain 7 (List.replicate s true) (sdv_st R (enc L) m Y n s P W k 0 c) rfl
  rw [sdv_u7z, List.length_replicate] at h5
  by_cases hs : s < d.length
  · rw [if_pos hs]
    have e : s + 1 - d.length = 0 := by omega
    rw [e] at h3
    have h4 : ExecLe (.pop 11 .skip (.halt false) (.halt false)) (sdv_st R (enc L) m Y n s P W k 0 c)
        (.norm (sdv_st R (enc L) m Y n s P W k 0 c)) 2 := ExecLe.pop_nil rfl (ExecLe.skip _)
    exact ((ExecLe.of h1).seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (ExecLe.of h5))))).cast
      rfl (by omega)
  · rw [if_neg hs]
    obtain ⟨x, hx⟩ : ∃ x, s + 1 - d.length = x + 1 := ⟨s - d.length, by omega⟩
    rw [hx] at h3
    have h4 : ExecLe (.pop 11 .skip (.halt false) (.halt false)) (sdv_st R (enc L) m Y n s P W k (x + 1) c)
        (.halt false) 2 :=
      ExecLe.pop_cons (b := true) (s := List.replicate x true) (by simp [List.replicate_succ])
        ((ExecLe.halt false _).cast rfl (by omega))
    exact ((ExecLe.of h1).seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.seq_halt h4)))).cast
      rfl (by omega)

/-- Start of a task: read `p`, `σ j`, and set up the inner loop. -/
def sdv_pre : Cmd := .seq (sdv_pk (.halt true)) (.seq sdv_rdP (.seq (sdv_pk (.halt true))
  (.seq sdv_rdS (.seq (copyVia 5 9 15) (copyVia 6 10 15)))))

theorem sdv_ex_pre {p d : List SatSym} {L : List (List SatSym)} (hp : sep ∉ p) :
    ExecLe sdv_pre (sdv_st R (enc (p :: d :: L)) m Y n 0 [] [] 0 0 0)
      (.norm (sdv_st (sdv_uv R).2 (enc (d :: L)) m Y n (sdv_uv R).1 (p.map isPos) Y n 0 0))
      (5 * p.length + 2 * R.length + 5 * Y.length + 5 * n + 25) := by
  have h1 := sdv_ex_pkC (.halt true) (sdv_st R (enc (p :: d :: L)) m Y n 0 [] [] 0 0 0)
    (sdv_enc_ne _ _)
  have h2 := sdv_ex_rdP (R := R) (m := m) (Y := Y) (n := n) (s := 0) (W := []) (k := 0) (t := 0)
    (c := 0) (L := d :: L) hp
  have h3 := sdv_ex_pkC (.halt true) (sdv_st R (enc (d :: L)) m Y n 0 (p.map isPos) [] 0 0 0)
    (sdv_enc_ne _ _)
  have h4 := sdv_ex_rdS (Q := enc (d :: L)) (m := m) (Y := Y) (n := n) (P := p.map isPos) (W := [])
    (k := 0) (t := 0) (c := 0) R 0
  rw [Nat.add_zero] at h4
  have h5 := exec_copyVia (a := 5) (b := 9) (t := 15) (by decide) (by decide) (by decide)
    (sdv_st (sdv_uv R).2 (enc (d :: L)) m Y n (sdv_uv R).1 (p.map isPos) [] 0 0 0) rfl
  rw [sdv_s5, sdv_s9, List.append_nil, sdv_u9] at h5
  have h6 := exec_copyVia (a := 6) (b := 10) (t := 15) (by decide) (by decide) (by decide)
    (sdv_st (sdv_uv R).2 (enc (d :: L)) m Y n (sdv_uv R).1 (p.map isPos) Y 0 0 0) rfl
  rw [sdv_s6, sdv_s10, List.replicate_zero, List.append_nil, sdv_u10, List.length_replicate] at h6
  exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm ((ExecLe.of h5).seq_norm
    (ExecLe.of h6)))))).cast rfl (by omega)

/-- End of a task: the inner loop and the checks. -/
def sdv_post : Cmd := .seq sdv_iL (.seq (drain 8) (.seq (drain 9) (.seq sdv_cc sdv_dc)))

theorem sdv_ex_post (Z : ℕ) (hs : s ≤ Z) (hY : Y.length ≤ Z) {d : List SatSym}
    {L : List (List SatSym)} (hd : sep ∉ d) (P : Str) :
    ExecLe sdv_post (sdv_st R (enc (d :: L)) m Y n s P Y n 0 0)
      (if (sdv_ok s n P Y && decide (sdv_cnt s n P Y ≤ m)) && decide (s < d.length) then
        .norm (sdv_st R (enc L) m Y n 0 [] [] 0 0 0) else .halt false)
      (n * (10 * Z + 20) + 2 * P.length + 2 * Y.length + 7 * m + 3 * n + 7 * s +
        4 * d.length + 40) := by
  have h1 := sdv_ex_iL (R := R) (Q := enc (d :: L)) (m := m) (Y := Y) (n := n) Z hs n P Y 0 hY
  have hc := sdv_cnt_le s n P Y
  cases hok : sdv_ok s n P Y
  · rw [hok] at h1
    simp only [Bool.false_and, Bool.false_eq_true, if_false] at h1 ⊢
    exact (ExecLe.seq_halt h1).cast rfl (by omega)
  · rw [hok, if_pos rfl, Nat.zero_add] at h1
    simp only [Bool.true_and]
    have h2 := exec_drain 8 (P.drop n) (sdv_st R (enc (d :: L)) m Y n s (P.drop n) (sdv_wd n Y) 0 0
      (sdv_cnt s n P Y)) rfl
    rw [sdv_u8] at h2
    have h3 := exec_drain 9 (sdv_wd n Y) (sdv_st R (enc (d :: L)) m Y n s [] (sdv_wd n Y) 0 0
      (sdv_cnt s n P Y)) rfl
    rw [sdv_u9] at h3
    have hP : (P.drop n).length ≤ P.length := by simp
    have hW := sdv_wd_len n Y
    have h4 := sdv_ex_cc (R := R) (Q := enc (d :: L)) (m := m) (Y := Y) (n := n) (s := s) (P := [])
      (W := []) (k := 0) (c := sdv_cnt s n P Y)
    have hpre : ∀ (r : Res) (T : ℕ), ExecLe (.seq sdv_cc sdv_dc)
        (sdv_st R (enc (d :: L)) m Y n s [] [] 0 0 (sdv_cnt s n P Y)) r T →
        ExecLe sdv_post (sdv_st R (enc (d :: L)) m Y n s P Y n 0 0) r
          (n * (10 * Z + 20) + 2 + (2 * (P.drop n).length + 2 + (2 * (sdv_wd n Y).length + 2 + T))) :=
      fun r T h => h1.seq_norm ((ExecLe.of h2).seq_norm ((ExecLe.of h3).seq_norm h))
    by_cases hcm : sdv_cnt s n P Y ≤ m
    · rw [if_pos hcm] at h4
      have h5 := sdv_ex_dc (R := R) (m := m) (Y := Y) (n := n) (s := s) (P := []) (W := []) (k := 0)
        (c := 0) (L := L) hd
      simp only [hcm, decide_true, Bool.true_and]
      by_cases hsd : s < d.length
      · rw [if_pos hsd] at h5
        simp only [hsd, decide_true, if_true]
        exact (hpre _ _ (h4.seq_norm h5)).cast rfl (by omega)
      · rw [if_neg hsd] at h5
        simp only [hsd, decide_false, Bool.false_eq_true, if_false]
        exact (hpre _ _ (h4.seq_norm h5)).cast rfl (by omega)
    · rw [if_neg hcm] at h4
      simp only [hcm, decide_false, Bool.false_and, Bool.false_eq_true, if_false]
      exact (hpre _ _ (ExecLe.seq_halt h4)).cast rfl (by omega)

end Step

/-! ## The main loop -/

def sdv_mL : Cmd := .loop (.seq sdv_pre sdv_post)

/-- Cost of a task. -/
def sdv_D (Z : ℕ) : ℕ := Z * (10 * Z + 20) + 50 * Z + 100

/-- Cost of the main loop. -/
def sdv_Tg (Z : ℕ) (rows : List (List SatSym)) : ℕ :=
  10 * (rows.map List.length).sum + rows.length * sdv_D Z + 10

theorem sdv_ex_mL (Z m : ℕ) (Y : Str) (n : ℕ) (hY : Y.length ≤ Z) (hn : n ≤ Z) (hm : m ≤ Z) :
    ∀ (rows : List (List SatSym)) (R : Str), (∀ r ∈ rows, sep ∉ r) → R.length ≤ Z →
    ExecLe sdv_mL (sdv_st R (enc rows) m Y n 0 [] [] 0 0 0) (.halt (sdv_go m Y n rows R))
      (sdv_Tg Z rows)
  | [], R, _, _ => (ExecLe.loop_halt (ExecLe.seq_halt (ExecLe.seq_halt
      (ExecLe.pop_nil (by simp [enc]) (ExecLe.halt true _))))).cast (by simp [sdv_go])
      (by simp [sdv_Tg])
  | [p], R, hs, _ => by
    have hp := hs p (by simp)
    have h1 := sdv_ex_pkC (.halt true) (sdv_st R (enc [p]) m Y n 0 [] [] 0 0 0) (sdv_enc_ne _ _)
    have h2 := sdv_ex_rdP (R := R) (m := m) (Y := Y) (n := n) (s := 0) (W := []) (k := 0) (t := 0)
      (c := 0) (L := []) hp
    have h3 : ExecLe (sdv_pk (.halt true)) (sdv_st R (enc []) m Y n 0 (p.map isPos) [] 0 0 0)
        (.halt true) 2 := ExecLe.pop_nil (by simp [enc]) (ExecLe.halt true _)
    refine (ExecLe.loop_halt (ExecLe.seq_halt (h1.seq_norm (h2.seq_norm
      (ExecLe.seq_halt h3))))).cast (by simp [sdv_go]) ?_
    simp only [sdv_Tg, sdv_D, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    nlinarith
  | p :: d :: rows, R, hs, hR => by
    have hp := hs p (by simp)
    have hd := hs d (by simp)
    have hs' : ∀ r ∈ rows, sep ∉ r := fun r hr => hs r (by simp [hr])
    have h1 := sdv_ex_pre (R := R) (m := m) (Y := Y) (n := n) (d := d) (L := rows) hp
    have hsZ : (sdv_uv R).1 ≤ Z := (sdv_uv_len1 R).trans hR
    have hRZ : (sdv_uv R).2.length ≤ Z := (sdv_uv_len2 R).trans hR
    have h2 := sdv_ex_post (R := (sdv_uv R).2) (m := m) (Y := Y) (n := n) Z hsZ hY (L := rows) hd
      (p.map isPos)
    have hT : sdv_Tg Z (p :: d :: rows) =
        10 * (p.length + d.length) + 2 * sdv_D Z + sdv_Tg Z rows := by
      simp only [sdv_Tg, List.map_cons, List.sum_cons, List.length_cons]; ring
    rw [hT]
    have hnZ : n * (10 * Z + 20) ≤ Z * (10 * Z + 20) := Nat.mul_le_mul_right _ hn
    simp only [List.length_map] at h2
    have hcost : 5 * p.length + 2 * R.length + 5 * Y.length + 5 * n + 25 +
        (n * (10 * Z + 20) + 2 * p.length + 2 * Y.length + 7 * m + 3 * n + 7 * (sdv_uv R).1 +
          4 * d.length + 40) ≤ 10 * (p.length + d.length) + 2 * sdv_D Z := by
      unfold sdv_D; omega
    cases hc : (sdv_ok (sdv_uv R).1 n (p.map isPos) Y &&
        decide (sdv_cnt (sdv_uv R).1 n (p.map isPos) Y ≤ m)) && decide ((sdv_uv R).1 < d.length)
    · rw [hc] at h2
      simp only [Bool.false_eq_true, if_false] at h2
      refine (ExecLe.loop_halt (h1.seq_norm h2)).cast ?_ (by omega)
      simp only [sdv_go, hc, Bool.false_and]
    · rw [hc, if_pos rfl] at h2
      have ih := sdv_ex_mL Z m Y n hY hn hm rows (sdv_uv R).2 hs' hRZ
      refine (ExecLe.loop_norm (h1.seq_norm h2) ih).cast ?_ (by omega)
      simp only [sdv_go, hc, Bool.true_and]

end Pnp.Karp.SchedID
