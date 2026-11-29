import Pnp.Karp.UFVSVerA

/-!
# UNDIRECTED FEEDBACK VERTEX SET ∈ NP: the verifier, part B (column checks, row loops)

* `ufv_chA`: the column is the parent of the row: its rank must be smaller (`ufv_dL`);
* `ufv_chB`: otherwise the row rank must be smaller (`fvv_cL`) and the parent of the column
  must be the row (`ufv_eL`, against the row index on stack `9`);
* `ufv_kL`: the scan of a row of a checked vertex, `fvv_sL` (on `ufv_st`): skipping a row.
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS

/-! ## The two column checks -/

def ufv_chA : Cmd := .pop 7 .skip (.seq ufv_dL (.seq (move 5 4) fvv_su)) (.seq fvv_su fvv_su)

theorem ufv_ex_chA (R y Q I D C P Y : Str) (a : ℕ) :
    ExecLe ufv_chA (ufv_st R y Q (List.replicate a true) [] Y I D C P)
      (if Y.head? = some false ∧ ¬ fvv_rk Y < a then .halt false
        else .norm (ufv_st R y Q (List.replicate a true) [] (ufv_nx Y) I D C P))
      (5 * Y.length + 2 * a + 12) := by
  rcases Y with _ | ⟨_ | _, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [ufv_nx]) (by omega)
  · have h1 := ufv_ex_dL R y Q I D C P s a 0
    rw [List.replicate_zero, Nat.zero_add] at h1
    have hs1 := fvv_units_length s
    by_cases ha : (fvv_units s).1 < a
    · rw [if_pos ha] at h1
      have hM := exec_move (a := 5) (b := 4) (by decide) (List.replicate (fvv_units s).1 true)
        (ufv_st R y Q (List.replicate (a - (fvv_units s).1) true)
          (List.replicate (fvv_units s).1 true) (fvv_units s).2 I D C P) rfl
      rw [ufv_u5, ufv_u4, ufv_st_4, List.reverse_replicate, List.replicate_append_replicate,
        show (fvv_units s).1 + (a - (fvv_units s).1) = a by omega] at hM
      have h2 := ufv_ex_su R y Q (List.replicate a true) [] I D C P (fvv_units s).2
      refine (ExecLe.pop_cons (b := false) (s := s) rfl (by
        rw [ufv_u7]; exact h1.seq_norm ((ExecLe.of hM).seq_norm h2))).cast ?_ ?_
      · simp [fvv_rk, ufv_nx, ha]
      · simp only [List.length_cons, List.length_replicate]; omega
    · rw [if_neg ha] at h1
      refine (ExecLe.pop_cons (b := false) (s := s) rfl (by
        rw [ufv_u7]; exact ExecLe.seq_halt h1)).cast ?_ ?_
      · simp [fvv_rk, ha]
      · simp; omega
  · refine (ExecLe.pop_cons (b := true) (s := s) rfl (by
      rw [ufv_u7]; exact ufv_ex_su2 R y Q _ [] I D C P s)).cast ?_ ?_
    · simp [ufv_nx]
    · simp; omega

def ufv_chB : Cmd :=
  .pop 7 .skip (.seq fvv_cL (.seq (move 5 4) (.seq ufv_eL (move 5 9)))) (.seq fvv_su fvv_su)

theorem ufv_ex_chB (R y Q D C P Y : Str) (a i : ℕ) :
    ExecLe ufv_chB (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
      (if Y.head? = some false ∧ (fvv_rk Y ≤ a ∨ ufv_pa Y ≠ i) then .halt false
        else .norm (ufv_st R y Q (List.replicate a true) [] (ufv_nx Y) (List.replicate i true)
          D C P))
      (6 * Y.length + 2 * a + 2 * i + 16) := by
  rcases Y with _ | ⟨_ | _, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [ufv_nx]) (by omega)
  · have h1 := ufv_ex_cL R y Q (List.replicate i true) D C P s a 0
    rw [List.replicate_zero, Nat.add_zero] at h1
    have hs1 := fvv_units_length s
    have hs2 := fvv_units_length (fvv_units s).2
    by_cases ha : a < (fvv_units s).1
    · rw [if_pos ha] at h1
      have hM := exec_move (a := 5) (b := 4) (by decide) (List.replicate a true)
        (ufv_st R y Q [] (List.replicate a true) (fvv_units s).2 (List.replicate i true) D C P) rfl
      rw [ufv_u5, ufv_u4, ufv_st_4, List.reverse_replicate, List.append_nil] at hM
      have h2 := ufv_ex_eL R y Q (List.replicate a true) D C P (fvv_units s).2 i 0
      rw [List.replicate_zero, Nat.add_zero] at h2
      by_cases hp : (fvv_units (fvv_units s).2).1 = i
      · rw [if_pos hp] at h2
        have hM2 := exec_move (a := 5) (b := 9) (by decide) (List.replicate i true)
          (ufv_st R y Q (List.replicate a true) (List.replicate i true)
            (fvv_units (fvv_units s).2).2 [] D C P) rfl
        rw [ufv_u5, ufv_u9, ufv_st_9, List.reverse_replicate, List.append_nil] at hM2
        refine (ExecLe.pop_cons (b := false) (s := s) rfl (by
          rw [ufv_u7]; exact h1.seq_norm ((ExecLe.of hM).seq_norm
            (h2.seq_norm (ExecLe.of hM2))))).cast ?_ ?_
        · simp [fvv_rk, ufv_pa, ufv_nx, ha, hp]
        · simp only [List.length_cons, List.length_replicate]; omega
      · rw [if_neg hp] at h2
        refine (ExecLe.pop_cons (b := false) (s := s) rfl (by
          rw [ufv_u7]; exact h1.seq_norm ((ExecLe.of hM).seq_norm
            (ExecLe.seq_halt h2)))).cast ?_ ?_
        · simp [fvv_rk, ufv_pa, hp]
        · simp only [List.length_cons, List.length_replicate]; omega
    · rw [if_neg ha] at h1
      refine (ExecLe.pop_cons (b := false) (s := s) rfl (by
        rw [ufv_u7]; exact ExecLe.seq_halt h1)).cast ?_ ?_
      · simp [fvv_rk, ha]
      · simp; omega
  · refine (ExecLe.pop_cons (b := true) (s := s) rfl (by
      rw [ufv_u7]; exact ufv_ex_su2 R y Q _ [] _ D C P s)).cast ?_ ?_
    · simp [ufv_nx]
    · simp; omega

/-! ## One column -/

def ufv_p11 : Cmd := .pop 11 .skip .skip .skip

def ufv_colS : Cmd := .seq (.pop 10 .skip .skip .skip) (.seq ufv_p11 ufv_sb)

def ufv_pc : Cmd := .pop 11 ufv_chB ufv_chA ufv_chB

def ufv_colP : Cmd := .pop 10 ufv_pc (.seq ufv_p11 ufv_sb) ufv_pc

theorem ufv_ex_p11 (R y Q K T Y I D C P : Str) :
    ExecLe ufv_p11 (ufv_st R y Q K T Y I D C P) (.norm (ufv_st R y Q K T Y I D C P.tail)) 2 :=
  fvv_pop3 (by rw [ufv_st_11, ufv_u11]; exact ExecLe.skip _)

theorem ufv_ex_pc (R y Q C Y D : Str) (a i : ℕ) (P : Str) :
    ExecLe ufv_pc (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
      (if Y.head? = some false ∧ (if P.head? = some false then ¬ fvv_rk Y < a
          else (fvv_rk Y ≤ a ∨ ufv_pa Y ≠ i)) then .halt false
        else .norm (ufv_st R y Q (List.replicate a true) [] (ufv_nx Y) (List.replicate i true)
          D C P.tail))
      (6 * Y.length + 2 * a + 2 * i + 17) := by
  rcases P with _ | ⟨_ | _, p⟩
  · exact (ExecLe.pop_nil rfl (ufv_ex_chB R y Q D C [] Y a i)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := false) (s := p) rfl (by
      rw [ufv_u11]; exact ufv_ex_chA R y Q _ D C p Y a)).cast (by simp) (by omega)
  · exact (ExecLe.pop_cons (b := true) (s := p) rfl (by
      rw [ufv_u11]; exact ufv_ex_chB R y Q D C p Y a i)).cast (by simp) (by omega)

theorem ufv_ex_col (R y Q C Y D P : Str) (a i : ℕ) {s : SatSym} (hs : s ≠ sep) :
    ExecLe (hsv_sel s .brk ufv_colS ufv_colP ufv_colS)
      (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
      (if ufv_bad a i s Y D P then .halt false
        else .norm (ufv_st R y Q (List.replicate a true) [] (ufv_nx Y) (List.replicate i true)
          D.tail C P.tail))
      (6 * Y.length + 2 * a + 2 * i + 20) := by
  have hS0 : ∀ D', ExecLe (.seq ufv_p11 ufv_sb)
      (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D' C P)
      (.norm (ufv_st R y Q (List.replicate a true) [] (ufv_nx Y) (List.replicate i true)
        D' C P.tail)) (4 * Y.length + 7) := fun D' =>
    ((ufv_ex_p11 _ _ _ _ _ _ _ _ _ _).seq_norm (ufv_ex_sb _ _ _ _ _ _ _ _ _ _)).cast rfl
      (by omega)
  have hS : ExecLe ufv_colS
      (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
      (.norm (ufv_st R y Q (List.replicate a true) [] (ufv_nx Y) (List.replicate i true)
        D.tail C P.tail)) (6 * Y.length + 2 * a + 2 * i + 20) := by
    have h1 : ExecLe (.pop 10 .skip .skip .skip)
        (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D C P)
        (.norm (ufv_st R y Q (List.replicate a true) [] Y (List.replicate i true) D.tail C P)) 2 :=
      fvv_pop3 (by rw [ufv_st_10, ufv_u10]; exact ExecLe.skip _)
    exact (h1.seq_norm (hS0 D.tail)).cast rfl (by omega)
  cases s with
  | sep => exact absurd rfl hs
  | zero => exact hS.cast (by simp [ufv_bad]) le_rfl
  | neg => exact hS.cast (by simp [ufv_bad]) le_rfl
  | pos =>
    show ExecLe ufv_colP _ _ _
    rcases D with _ | ⟨_ | _, d⟩
    · exact (ExecLe.pop_nil rfl (ufv_ex_pc R y Q C Y [] a i P)).cast
        (by simp [ufv_bad]) (by omega)
    · exact (ExecLe.pop_cons (b := false) (s := d) rfl (by
        rw [ufv_u10]; exact hS0 d)).cast (by simp [ufv_bad]) (by omega)
    · exact (ExecLe.pop_cons (b := true) (s := d) rfl (by
        rw [ufv_u10]; exact ufv_ex_pc R y Q C Y d a i P)).cast (by simp [ufv_bad]) (by omega)

/-! ## The row loops -/

def ufv_kB : Cmd :=
  .pop 3 (.halt true) (.pop 3 (.halt true) .brk ufv_colS) (.pop 3 (.halt true) ufv_colP ufv_colS)

def ufv_kL : Cmd := .loop ufv_kB

theorem ufv_ex_kL (R y Q' C : Str) (a i N : ℕ) (ha : a ≤ N) (hi : i ≤ N) :
    ∀ (r : List SatSym) (Y D P : Str), sep ∉ r → Y.length ≤ N →
    ExecLe ufv_kL
      (ufv_st R y (r.flatMap ic ++ false :: false :: Q') (List.replicate a true) [] Y
        (List.replicate i true) D C P)
      (if ufv_rowOk a i r Y D P then
        .norm (ufv_st R y Q' (List.replicate a true) [] (ufv_nx^[r.length] Y)
          (List.replicate i true) (D.drop r.length) C (P.drop r.length))
      else .halt false)
      (r.length * (11 * N + 24) + 3)
  | [], Y, D, P, _, _ => by
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) (cS := .brk) (cZ := ufv_colS)
      (cP := ufv_colP) (cN := ufv_colS) (Q := Q') sep
      (σ := ufv_st R y (false :: false :: Q') (List.replicate a true) [] Y
        (List.replicate i true) D C P) rfl (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp [ufv_rowOk]) (by simp)
  | s :: r, Y, D, P, hr, hY => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hc := ufv_ex_col R y (r.flatMap ic ++ false :: false :: Q') C Y D P a i hs
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) s
      (Q := r.flatMap ic ++ false :: false :: Q')
      (σ := ufv_st R y ((s :: r).flatMap ic ++ false :: false :: Q') (List.replicate a true) []
        Y (List.replicate i true) D C P) (by simp) (by rw [ufv_u3]; exact hc)
    simp only [List.flatMap_cons, List.append_assoc] at hb ⊢
    by_cases hbad : ufv_bad a i s Y D P = true
    · rw [if_pos hbad] at hb
      exact (ExecLe.loop_halt hb).cast (by simp [ufv_rowOk, hbad]) (by simp; nlinarith)
    · rw [if_neg hbad] at hb
      have ih := ufv_ex_kL R y Q' C a i N ha hi r (ufv_nx Y) D.tail P.tail
        (fun e => hr (List.mem_cons_of_mem _ e)) ((ufv_nx_length Y).trans hY)
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; nlinarith)
      simp only [ufv_rowOk, hbad, Bool.not_false, Bool.true_and, List.length_cons,
        iterate_succ_apply]
      cases D <;> cases P <;> simp

theorem ufv_ex_sL (R y Q' K T Y I D C P : Str) : ∀ r : List SatSym, sep ∉ r →
    ExecLe fvv_sL (ufv_st R y (r.flatMap ic ++ false :: false :: Q') K T Y I D C P)
      (.norm (ufv_st R y Q' K T Y I D C P)) (3 * r.length + 3)
  | [], _ => by
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) (cS := .brk) (cZ := .skip)
      (cP := .skip) (cN := .skip) (Q := Q') sep
      (σ := ufv_st R y (false :: false :: Q') K T Y I D C P) rfl (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | s :: r, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := ufv_ex_sL R y Q' K T Y I D C P r (fun e => hr (List.mem_cons_of_mem _ e))
    have hp : ExecLe (hsv_sel s .brk .skip .skip .skip)
        (ufv_st R y (r.flatMap ic ++ false :: false :: Q') K T Y I D C P)
        (.norm (ufv_st R y (r.flatMap ic ++ false :: false :: Q') K T Y I D C P)) 1 := by
      cases s with
      | sep => exact absurd rfl hs
      | _ => exact ExecLe.skip _
    have hb := dsv_pop2 (cE := .halt true) (cX := .halt true) s
      (Q := r.flatMap ic ++ false :: false :: Q')
      (σ := ufv_st R y ((s :: r).flatMap ic ++ false :: false :: Q') K T Y I D C P) (by simp)
      (by rw [ufv_u3]; exact hp)
    simp only [List.flatMap_cons, List.append_assoc] at hb ⊢
    exact (ExecLe.loop_norm hb ih).cast rfl (by simp; omega)

end Pnp.Karp.UFVS
