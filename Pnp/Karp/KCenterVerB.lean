import Pnp.Karp.KCenterVerA

/-!
# K-CENTER / K-MEDIAN ∈ NP: the rounds (BFS layers)

A round turns the vector `V` (stack `4`, with its column vector `dsv_dm rows V []` on stack `8`
and a copy of `V` on stack `9`) into the next BFS layer `kcv_step rows V`
(`V_v ∨ ∃ u, V_u ∧ (u, v) adjacent`): it duplicates the code of the rows (stacks `3`, `7`),
runs the layer pass `kcv_lyL` (`Pnp/Karp/KCenterVerA.lean`), restores the rows, moves the new
vector to stack `0` and runs pass 1 of the DOMINATING SET verifier on it (column vector,
budget `K + n ≥ n`).  `kcv_rL` runs one round per mark of stack `11`.

* `kcv_ex_round`, `kcv_ex_rL`: what the rounds compute (`kcv_it`, `kcv_tc`).
-/

namespace Pnp.Karp.KCenter

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet

/-! ## Auxiliary facts -/

theorem kcv_pad_app : ∀ (X Y : Str), hsv_pad (X ++ Y) X.length = X
  | [], _ => rfl
  | x :: X, Y => by simp [hsv_pad, kcv_pad_app X Y]

theorem kcv_dm_app : ∀ (rows : List (List SatSym)) (X Y D : Str), X.length = rows.length →
    dsv_dm rows (X ++ Y) D = dsv_dm rows X D
  | [], _, _, _, _ => rfl
  | r :: rows, [], Y, D, h => by simp at h
  | r :: rows, x :: X, Y, D, h => by
    simp only [dsv_dm, List.cons_append, List.headD_cons, List.tail_cons]
    exact kcv_dm_app rows X Y _ (by simpa using h)

theorem kcv_dm_pad : ∀ (rows : List (List SatSym)) (R D : Str),
    dsv_dm rows (hsv_pad R rows.length) D = dsv_dm rows R D
  | [], _, _ => rfl
  | r :: rows, R, D => by
    simp only [List.length_cons, hsv_pad, dsv_dm, List.headD_cons, List.tail_cons]
    exact kcv_dm_pad rows R.tail _

theorem kcv_or_length (r : List SatSym) (D : Str) : (dsv_or r D).length ≤ r.length + D.length := by
  simp only [dsv_or, List.length_append, dsv_orP_length, List.length_drop]; omega

theorem kcv_dm_length : ∀ (rows : List (List SatSym)) (R D : Str),
    (dsv_dm rows R D).length ≤ D.length + (rows.map List.length).sum
  | [], _, _ => by simp [dsv_dm]
  | r :: rows, R, D => by
    simp only [dsv_dm, List.map_cons, List.sum_cons]
    have := kcv_dm_length rows R.tail (if R.headD false = true then dsv_or r D else D)
    have := kcv_or_length r D
    split_ifs at * <;> omega

/-! ## One round -/

/-- The next BFS layer. -/
def kcv_step (rows : List (List SatSym)) (V : Str) : Str := kcv_lay V rows (dsv_dm rows V []) V

theorem kcv_step_length (rows : List (List SatSym)) (V : Str) :
    (kcv_step rows V).length = rows.length := kcv_lay_length _ _ _ _

def kcv_round (m : Bool) : Cmd :=
  .seq (move 3 2) (.seq (moveTwo 2 3 7) (.seq (kcv_lyL m) (.seq (move 7 2) (.seq (move 2 3)
    (.seq (drain 4) (.seq (drain 8) (.seq (drain 9) (.seq (move 13 0) (.seq dsv_aL
    (.seq (move 7 3) (.seq (move 5 4) (move 10 9))))))))))))

/-- Time bound of a round. -/
def kcv_Tr (rows : List (List SatSym)) : ℕ := 32 * (enc rows).length + 26

theorem kcv_ex_round (m : Bool) (R G : Str) (rows : List (List SatSym))
    (hrs : ∀ r ∈ rows, sep ∉ r) (V : Str) (hV : V.length = rows.length) (k : ℕ) (H : Str) :
    ExecLe (kcv_round m)
      (kcv_st R (enc rows) V [] (List.replicate k true) [] (dsv_dm rows V []) V [] G H [])
      (if kcv_cost m rows.length V ≤ H.length then
        .norm (kcv_st R (enc rows) (kcv_step rows V) []
          (List.replicate (rows.length + k - (kcv_step rows V).count true) true) []
          (dsv_dm rows (kcv_step rows V) []) (kcv_step rows V) [] G
          (H.drop (kcv_cost m rows.length V)) [])
      else .halt false) (kcv_Tr rows) := by
  obtain ⟨n, hn⟩ : ∃ n, rows.length = n := ⟨_, rfl⟩
  rw [hn] at hV
  rw [hn]
  set L := enc rows
  set Dm := dsv_dm rows V []
  have hEl : L.length = 2 * ((rows.map List.length).sum + n) := by
    rw [← hn]; exact dsv_enc_length rows
  have hDm : Dm.length ≤ (rows.map List.length).sum := by
    have := kcv_dm_length rows V []; simp only [List.length_nil, Nat.zero_add] at this
    exact this
  have hTr : kcv_Tr rows = 32 * L.length + 26 := rfl
  -- duplicate the rows
  have hM1 := exec_move (a := 3) (b := 2) (by decide) L
    (kcv_st R L V [] (List.replicate k true) [] Dm V [] G H []) rfl
  simp only [kcv_u3, kcv_st_2, List.append_nil] at hM1
  have hM2 := exec_moveTwo (s := 2) (a := 3) (b := 7) (by decide) (by decide) (by decide)
    L.reverse (update (kcv_st R [] V [] (List.replicate k true) [] Dm V [] G H []) 2 L.reverse)
    (by simp)
  simp only [List.reverse_reverse] at hM2
  simp [kcv_u2] at hM2
  -- the layer
  have hL := kcv_ex_ly m R V L G rows (List.replicate k true) Dm V H [] hrs
  rw [hn, List.drop_eq_nil_of_le (as := V) (by omega)] at hL
  simp only [List.append_nil, List.replicate_append_replicate] at hL
  unfold kcv_round
  by_cases hc : kcv_cost m n V ≤ H.length
  · rw [if_pos hc] at hL ⊢
    set H' := H.drop (kcv_cost m n V)
    set S := kcv_step rows V
    have hS : kcv_lay V rows Dm V = S := rfl
    rw [hS] at hL
    have hSl : S.length = n := by rw [← hn]; exact kcv_step_length rows V
    -- restore the rows, clean up
    have hM3 := exec_move (a := 7) (b := 2) (by decide) L
      (kcv_st R [] V [] (List.replicate (n + k) true) L (Dm.drop n) [] [] G
        H' S.reverse) rfl
    simp only [kcv_u7, kcv_st_2, List.append_nil] at hM3
    have hM4 := exec_move (a := 2) (b := 3) (by decide) L.reverse
      (update (kcv_st R [] V [] (List.replicate (n + k) true) [] (Dm.drop n)
        [] [] G H' S.reverse) 2 L.reverse) (by simp)
    simp only [List.reverse_reverse] at hM4
    simp [kcv_u2] at hM4
    have hD4 := exec_drain 4 V _ (kcv_st_4 (R := R) (Q := L) (W := [])
      (K := List.replicate (n + k) true) (C := []) (D := Dm.drop n) (E := [])
      (F := []) (G := G) (H := H') (I := S.reverse))
    rw [kcv_u4] at hD4
    have hD8 := exec_drain 8 (Dm.drop n) _ (kcv_st_8 (R := R) (Q := L) (V := []) (W := [])
      (K := List.replicate (n + k) true) (C := []) (E := [])
      (F := []) (G := G) (H := H') (I := S.reverse))
    rw [kcv_u8] at hD8
    have hD9 := exec_drain 9 [] _ (kcv_st_9 (R := R) (Q := L) (V := []) (W := [])
      (K := List.replicate (n + k) true) (C := []) (D := []) (F := [])
      (G := G) (H := H') (I := S.reverse))
    rw [kcv_u9] at hD9
    have hM5 := exec_move (a := 13) (b := 0) (by decide) S.reverse
      (kcv_st R L [] [] (List.replicate (n + k) true) [] [] [] [] G H'
        S.reverse) rfl
    simp only [kcv_u13, kcv_st_0, kcv_u0, List.reverse_reverse] at hM5
    -- pass 1
    have hP := kcv_frame (c := dsv_aL) (by decide) G H' []
      (dsv_ex_pass1 rows (S ++ R) [] [] [] [] (n + k) hrs)
    rw [hn, ← hSl, kcv_pad_app, List.drop_left, hSl, kcv_dm_app rows S R [] (hSl.trans hn.symm)] at hP
    have hcnt : S.count true ≤ n + k := by
      have := List.count_le_length (a := true) (l := S); omega
    rw [if_pos hcnt] at hP
    simp only [kcv_gres, kcv_st_glue, List.append_nil] at hP
    have hM6 := exec_move (a := 7) (b := 3) (by decide) _ _ (kcv_st_7 (R := R) (Q := [])
      (V := []) (W := S.reverse) (C := L.reverse) (K := List.replicate (n + k - S.count true) true)
      (D := dsv_dm rows S []) (E := []) (F := S.reverse) (G := G) (H := H') (I := []))
    simp only [kcv_u7, kcv_u3, kcv_st_3, List.reverse_reverse, List.append_nil] at hM6
    have hM7 := exec_move (a := 5) (b := 4) (by decide) _ _ (kcv_st_5 (R := R) (Q := L)
      (V := []) (W := S.reverse) (K := List.replicate (n + k - S.count true) true) (C := [])
      (D := dsv_dm rows S []) (E := []) (F := S.reverse) (G := G) (H := H') (I := []))
    simp only [kcv_u5, kcv_u4, kcv_st_4, List.reverse_reverse, List.append_nil] at hM7
    have hM8 := exec_move (a := 10) (b := 9) (by decide) _ _ (kcv_st_10 (R := R) (Q := L)
      (V := S) (W := []) (K := List.replicate (n + k - S.count true) true) (C := [])
      (D := dsv_dm rows S []) (E := []) (F := S.reverse) (G := G) (H := H') (I := []))
    simp only [kcv_u10, kcv_u9, kcv_st_9, List.reverse_reverse, List.append_nil] at hM8
    have := (ExecLe.of hM1).seq_norm ((ExecLe.of hM2).seq_norm (hL.seq_norm ((ExecLe.of hM3).seq_norm ((ExecLe.of hM4).seq_norm
      ((ExecLe.of hD4).seq_norm ((ExecLe.of hD8).seq_norm ((ExecLe.of hD9).seq_norm
      ((ExecLe.of hM5).seq_norm (hP.seq_norm ((ExecLe.of hM6).seq_norm ((ExecLe.of hM7).seq_norm
      (ExecLe.of hM8))))))))))))
    refine this.cast rfl ?_
    have hdl : (Dm.drop n).length ≤ (rows.map List.length).sum := by
      rw [List.length_drop]; omega
    rw [hTr]
    simp only [List.length_reverse, List.length_nil, hV, hSl]
    omega
  · rw [if_neg hc] at hL ⊢
    exact ((ExecLe.of hM1).seq_norm ((ExecLe.of hM2).seq_norm (ExecLe.seq_halt hL))).cast rfl
      (by rw [hTr]; omega)

/-! ## The rounds -/

def kcv_rB (m : Bool) : Cmd := .pop 11 .brk (kcv_round m) (kcv_round m)

def kcv_rL (m : Bool) : Cmd := .loop (kcv_rB m)

/-- The `t`-th BFS layer from `V`. -/
def kcv_it (rows : List (List SatSym)) : ℕ → Str → Str
  | 0, V => V
  | t + 1, V => kcv_it rows t (kcv_step rows V)

/-- The total cost of `t` rounds from `V`. -/
def kcv_tc (m : Bool) (rows : List (List SatSym)) : ℕ → Str → ℕ
  | 0, _ => 0
  | t + 1, V => kcv_cost m rows.length V + kcv_tc m rows t (kcv_step rows V)

theorem kcv_it_length (rows : List (List SatSym)) : ∀ (t : ℕ) (V : Str),
    V.length = rows.length → (kcv_it rows t V).length = rows.length
  | 0, _, h => h
  | t + 1, V, _ => kcv_it_length rows t _ (kcv_step_length rows V)

theorem kcv_ex_rL (m : Bool) (R : Str) (rows : List (List SatSym)) (hrs : ∀ r ∈ rows, sep ∉ r) :
    ∀ (t : ℕ) (V : Str) (k : ℕ) (H : Str), V.length = rows.length → ∃ k',
    ExecLe (kcv_rL m)
      (kcv_st R (enc rows) V [] (List.replicate k true) [] (dsv_dm rows V []) V []
        (List.replicate t true) H [])
      (if kcv_tc m rows t V ≤ H.length then
        .norm (kcv_st R (enc rows) (kcv_it rows t V) [] (List.replicate k' true) []
          (dsv_dm rows (kcv_it rows t V) []) (kcv_it rows t V) [] [] (H.drop (kcv_tc m rows t V))
          [])
      else .halt false) (t * (kcv_Tr rows + 1) + 2)
  | 0, V, k, H, _ => ⟨k, (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [kcv_it, kcv_tc]) (by omega)⟩
  | t + 1, V, k, H, hV => by
    have hr := kcv_ex_round m R (List.replicate t true) rows hrs V hV k H
    by_cases hc : kcv_cost m rows.length V ≤ H.length
    · rw [if_pos hc] at hr
      obtain ⟨k', ih⟩ := kcv_ex_rL m R rows hrs t (kcv_step rows V) _
        (H.drop (kcv_cost m rows.length V)) (kcv_step_length rows V)
      have hb : ExecLe (kcv_rB m) (kcv_st R (enc rows) V [] (List.replicate k true) []
          (dsv_dm rows V []) V [] (List.replicate (t + 1) true) H []) _ _ :=
        ExecLe.pop_cons (b := true) (s := List.replicate t true) rfl
          (by rw [kcv_u11]; exact hr)
      refine ⟨k', (ExecLe.loop_norm hb ih).cast ?_ (by rw [Nat.succ_mul]; omega)⟩
      simp only [kcv_it, kcv_tc, List.length_drop, List.drop_drop]
      by_cases hc2 : kcv_tc m rows t (kcv_step rows V) ≤ H.length - kcv_cost m rows.length V
      · rw [if_pos hc2, if_pos (by omega), Nat.add_comm]
      · rw [if_neg hc2, if_neg (by omega)]
    · rw [if_neg hc] at hr
      have hb : ExecLe (kcv_rB m) (kcv_st R (enc rows) V [] (List.replicate k true) []
          (dsv_dm rows V []) V [] (List.replicate (t + 1) true) H []) _ _ :=
        ExecLe.pop_cons (b := true) (s := List.replicate t true) rfl
          (by rw [kcv_u11]; exact hr)
      refine ⟨k, (ExecLe.loop_halt hb).cast ?_ (by rw [Nat.succ_mul]; omega)⟩
      simp only [kcv_tc]
      rw [if_neg (by omega)]

end Pnp.Karp.KCenter
