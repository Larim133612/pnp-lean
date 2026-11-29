import Pnp.Karp.MinKeyVerA

/-!
# MINIMUM CARDINALITY KEY ∈ NP: the verifier, part B (rows, final scan, the whole verifier)

Program (`mkv_ver`): parse, copy the certificate; read `|mr|` onto stack `6` (`dsv_bL`) and
`|nr|` onto stack `10` (`mkv_nL`); row index `1` on stack `9`; per row (`mkv_row`): `Y := y`,
skip the attribute block on stack `0`, read the row block: a used row is scanned
(`mkv_kL`, then `mkv_tL`), an unused row is skipped and `y` is scanned by `mkv_tL`; then the
final scan `mkv_fL` (row count + 1 on stack `4`): the first `|nr|` attribute blocks must be
claimed, those with `π = 0` consume the budget, all claimed blocks need `π < |fds| + 1`, and
claimed blocks after the first `|nr|` need `π ≠ 0`.
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS Pnp.Karp.UFVS

/-! ## Skipping on stack `0` -/

def mkv_su0 : Cmd := .loop (.pop 0 .brk .brk .skip)

theorem mkv_ex_su0 (y Q K T Y I D C P : Str) : ∀ R : Str,
    ExecLe mkv_su0 (ufv_st R y Q K T Y I D C P)
      (.norm (ufv_st (fvv_units R).2 y Q K T Y I D C P)) (2 * R.length + 2)
  | [] => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast (by simp [fvv_units])
      (by simp)
  | false :: s => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := s) rfl
      (by rw [ufv_u0]; exact ExecLe.brk _))).cast (by simp [fvv_units]) (by simp)
  | true :: s => by
    have ih := mkv_ex_su0 y Q K T Y I D C P s
    have hb : ExecLe (.pop 0 .brk .brk .skip) (ufv_st (true :: s) y Q K T Y I D C P)
        (.norm (ufv_st s y Q K T Y I D C P)) 2 :=
      ExecLe.pop_cons (b := true) (s := s) rfl (by rw [ufv_u0]; exact ExecLe.skip _)
    exact (ExecLe.loop_norm hb ih).cast (by simp [fvv_units]) (by simp; omega)

def mkv_sb0 : Cmd := .pop 0 .skip (.seq mkv_su0 mkv_su0) (.seq mkv_su0 mkv_su0)

theorem mkv_ex_sb0 (y Q K T Y I D C P R : Str) :
    ExecLe mkv_sb0 (ufv_st R y Q K T Y I D C P)
      (.norm (ufv_st (ufv_nx R) y Q K T Y I D C P)) (4 * R.length + 5) := by
  rcases R with _ | ⟨b, s⟩
  · exact (ExecLe.pop_nil rfl (ExecLe.skip _)).cast (by simp [ufv_nx]) (by simp)
  · have h1 := mkv_ex_su0 y Q K T Y I D C P s
    have h2 := mkv_ex_su0 y Q K T Y I D C P (fvv_units s).2
    have := fvv_units_length s
    exact (ExecLe.pop_same (b := b) (s := s) rfl (by
      rw [ufv_u0]; exact h1.seq_norm h2)).cast (by simp [ufv_nx]) (by simp; omega)

/-! ## A row -/

/-- What a row checks (`R`: the attribute block before the row block). -/
def mkv_rowR (y : Str) (i : ℕ) (r : List SatSym) (R : Str) : Bool :=
  if (ufv_nx R).head? = some false then mkv_rowOk (fvv_rk (ufv_nx R)) i r y else mkv_tl i y

def mkv_unu : Cmd := .seq mkv_su0 (.seq mkv_su0 (.seq fvv_sL mkv_tL))

def mkv_mode : Cmd := .pop 0 mkv_unu (.seq fvv_rdK (.seq mkv_su0 (.seq mkv_kL mkv_tL))) mkv_unu

def mkv_row : Cmd :=
  .seq (copyVia 1 7 8) (.seq mkv_sb0 (.seq mkv_mode (.seq (drain 4) (.push 9 true))))

/-- Cost of a row. -/
def mkv_Tr (N : ℕ) (r : List SatSym) : ℕ :=
  r.length * (16 * N + 45) + (N + 1) * (14 * N + 30) + 20 * N + 30

theorem mkv_ex_row (y Q' R D C : Str) (r : List SatSym) (i N : ℕ) (hr : sep ∉ r)
    (hy : y.length ≤ N) (hR : R.length ≤ N) (hi : i + 1 ≤ N) :
    ExecLe mkv_row
      (ufv_st R y (r.flatMap ic ++ false :: false :: Q') [] [] [] (List.replicate i true) D C [])
      (if mkv_rowR y i r R then
        .norm (ufv_st (mkv_nx2 R) y Q' [] [] [] (List.replicate (i + 1) true) D C [])
      else .halt false)
      (mkv_Tr N r) := by
  set Q := r.flatMap ic ++ false :: false :: Q'
  set I := List.replicate i true
  have hC1 := exec_copyVia (a := 1) (b := 7) (t := 8) (by decide) (by decide) (by decide)
    (ufv_st R y Q [] [] [] I D C []) rfl
  rw [ufv_st_1, ufv_st_7, List.append_nil, ufv_u7] at hC1
  have hS := mkv_ex_sb0 y Q [] [] y I D C [] R
  have hR1 : (ufv_nx R).length ≤ N := (ufv_nx_length R).trans hR
  -- the end of a row
  have hend : ∀ K : Str, K.length ≤ N →
      ExecLe (.seq (drain 4) (.push 9 true)) (ufv_st (mkv_nx2 R) y Q' K [] [] I D C [])
        (.norm (ufv_st (mkv_nx2 R) y Q' [] [] [] (List.replicate (i + 1) true) D C []))
        (2 * N + 3) := by
    intro K hK
    have h1 := exec_drain 4 K (ufv_st (mkv_nx2 R) y Q' K [] [] I D C []) rfl
    rw [ufv_u4] at h1
    have h2 := ExecLe.push 9 true (ufv_st (mkv_nx2 R) y Q' [] [] [] I D C [])
    rw [ufv_st_9, ufv_u9] at h2
    exact ((ExecLe.of h1).seq_norm h2).cast (by simp [I, List.replicate_succ]) (by omega)
  have hpre : ∀ (res : Res) (T : ℕ),
      ExecLe (.seq mkv_mode (.seq (drain 4) (.push 9 true)))
        (ufv_st (ufv_nx R) y Q [] [] y I D C []) res T →
      ExecLe mkv_row (ufv_st R y Q [] [] [] I D C []) res (5 * y.length + 4 + (4 * R.length + 5 + T)) :=
    fun res T h => (ExecLe.of hC1).seq_norm (hS.seq_norm h)
  have htl := mkv_ex_tL (ufv_nx (mkv_nx2 R)) y Q' [] C D [] i N (by omega)
  -- the unused branch
  have hunu : ∀ R₀ : Str, R₀.length ≤ N → (fvv_units (fvv_units R₀).2).2 = mkv_nx2 R →
      ExecLe mkv_unu (ufv_st R₀ y Q [] [] y I D C [])
        (if mkv_tl i y then .norm (ufv_st (mkv_nx2 R) y Q' [] [] [] I D C []) else .halt false)
        (4 * N + 4 + 3 * r.length + 3 + 1 + (N + 1) * (14 * N + 30)) := by
    intro R₀ hR₀ e
    have h1 := mkv_ex_su0 y Q [] [] y I D C [] R₀
    have h2 := mkv_ex_su0 y Q [] [] y I D C [] (fvv_units R₀).2
    rw [e] at h2
    have h3 := ufv_ex_sL (mkv_nx2 R) y Q' [] [] y I D C [] r hr
    have h4 := mkv_ex_tL (mkv_nx2 R) y Q' [] C D [] i N (by omega) y.length y le_rfl hy
    have hl := fvv_units_length R₀
    have hl2 := fvv_units_length (fvv_units R₀).2
    have : (y.length + 1) * (14 * N + 30) ≤ (N + 1) * (14 * N + 30) :=
      Nat.mul_le_mul_right _ (by omega)
    exact (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).mono (by omega)
  have hTr : 4 * N + 4 + 3 * r.length + 3 + 1 + (N + 1) * (14 * N + 30) + (2 * N + 3) +
      (5 * y.length + 4 + (4 * R.length + 5)) + 1 ≤ mkv_Tr N r := by
    unfold mkv_Tr; nlinarith
  unfold mkv_rowR
  rcases hR0 : ufv_nx R with _ | ⟨_ | _, s⟩
  · -- missing row block
    rw [hR0] at hpre hR1
    have hm := hunu [] (by simp) (by rw [mkv_nx2, hR0]; rfl)
    have hmode : ExecLe mkv_mode (ufv_st [] y Q [] [] y I D C []) _ _ := ExecLe.pop_nil rfl hm
    by_cases ht : mkv_tl i y = true
    · rw [if_pos ht] at hmode
      exact (hpre _ _ (hmode.seq_norm (hend [] (by simp)))).cast (by simp [ht]) (by omega)
    · rw [if_neg ht] at hmode
      exact (hpre _ _ (ExecLe.seq_halt hmode)).cast (by simp [ht]) (by omega)
  · -- a used row
    rw [hR0] at hpre hR1
    simp only [List.length_cons] at hR1
    have hs1 := fvv_units_length s
    have hs2 := fvv_units_length (fvv_units s).2
    have e : (fvv_units (fvv_units s).2).2 = mkv_nx2 R := by
      rw [mkv_nx2, hR0]; rfl
    have hk := ufv_ex_rdK y Q [] y I D C [] s 0
    rw [List.replicate_zero, Nat.add_zero] at hk
    have hu := mkv_ex_su0 y Q (List.replicate (fvv_units s).1 true) [] y I D C [] (fvv_units s).2
    rw [e] at hu
    have hkl := mkv_ex_kL (mkv_nx2 R) y Q' C D [] (fvv_units s).1 i N (by omega) (by omega) r y
      hr hy
    have hY' := (mkv_nx2_iter_length r.length y).trans hy
    have hpop : ∀ (res : Res) (T : ℕ), ExecLe (.seq mkv_kL mkv_tL) (ufv_st (mkv_nx2 R) y Q
        (List.replicate (fvv_units s).1 true) [] y I D C []) res T →
        ExecLe mkv_mode (ufv_st (false :: s) y Q [] [] y I D C []) res
          (2 * s.length + 2 + (2 * (fvv_units s).2.length + 2 + T) + 1) := fun res T h =>
      ExecLe.pop_cons (cn := mkv_unu) (ct := mkv_unu) (b := false) (s := s)
        (show ufv_st (false :: s) y Q [] [] y I D C [] 0 = false :: s from rfl)
        (by rw [ufv_u0]; exact hk.seq_norm (hu.seq_norm h))
    have hcost : (fvv_units s).1 ≤ N := by omega
    have hTl : (r.length * (16 * N + 45) + 3) + ((mkv_nx2^[r.length] y).length + 1) *
        (14 * N + 30) ≤ r.length * (16 * N + 45) + 3 + (N + 1) * (14 * N + 30) :=
      by have : ((mkv_nx2^[r.length] y).length + 1) * (14 * N + 30) ≤ (N + 1) * (14 * N + 30) :=
           Nat.mul_le_mul_right _ (by omega)
         omega
    have hTr' : mkv_Tr N r = r.length * (16 * N + 45) + (N + 1) * (14 * N + 30) + 20 * N + 30 :=
      rfl
    by_cases hc : mkv_rowC (fvv_units s).1 i r y = true
    · rw [if_pos hc] at hkl
      have ht := mkv_ex_tL (mkv_nx2 R) y Q' (List.replicate (fvv_units s).1 true) C D [] i N
        (by omega) _ (mkv_nx2^[r.length] y) le_rfl hY'
      by_cases htt : mkv_tl i (mkv_nx2^[r.length] y) = true
      · rw [if_pos htt] at ht
        have hm := hpop _ _ (hkl.seq_norm ht)
        refine (hpre _ _ (hm.seq_norm (hend _ (by simp; omega)))).cast
          (by simp [mkv_rowOk, fvv_rk, hc, htt]) (by omega)
      · rw [if_neg htt] at ht
        have hm := hpop _ _ (hkl.seq_norm ht)
        refine (hpre _ _ (ExecLe.seq_halt hm)).cast
          (by simp [mkv_rowOk, fvv_rk, hc, htt]) (by omega)
    · rw [if_neg hc] at hkl
      have hm := hpop _ _ (ExecLe.seq_halt hkl)
      refine (hpre _ _ (ExecLe.seq_halt hm)).cast
        (by simp [mkv_rowOk, fvv_rk, hc]) (by omega)
  · -- an unused row
    rw [hR0] at hpre hR1
    have hm := hunu (s) (by simp at hR1; omega) (by rw [mkv_nx2, hR0]; rfl)
    have hmode := ExecLe.pop_cons (cn := mkv_unu)
      (cf := .seq fvv_rdK (.seq mkv_su0 (.seq mkv_kL mkv_tL))) (b := true) (s := s)
      (show ufv_st (true :: s) y Q [] [] y I D C [] 0 = true :: s from rfl)
      (by rw [ufv_u0]; exact hm)
    by_cases ht : mkv_tl i y = true
    · rw [if_pos ht] at hmode
      exact (hpre _ _ (hmode.seq_norm (hend [] (by simp)))).cast (by simp [ht]) (by omega)
    · rw [if_neg ht] at hmode
      exact (hpre _ _ (ExecLe.seq_halt hmode)).cast (by simp [ht]) (by omega)


/-! ## The outer loop -/

def mkv_oB : Cmd := .pop 3 .brk (.seq (.push 3 false) mkv_row) (.seq (.push 3 true) mkv_row)

def mkv_oL : Cmd := .loop mkv_oB

/-- What the outer loop checks. -/
def mkv_go (y : Str) : List (List SatSym) → Str → ℕ → Bool
  | [], _, _ => true
  | r :: rows, R, i => mkv_rowR y i r R && mkv_go y rows (mkv_nx2 R) (i + 1)

/-- Cost of the outer loop. -/
def mkv_To (N : ℕ) : List (List SatSym) → ℕ
  | [] => 2
  | r :: rows => mkv_Tr N r + 2 + mkv_To N rows

theorem mkv_To_eq (N : ℕ) : ∀ rows : List (List SatSym),
    mkv_To N rows = (rows.map List.length).sum * (16 * N + 45) +
      rows.length * ((N + 1) * (14 * N + 30) + 20 * N + 32) + 2
  | [] => by simp [mkv_To]
  | r :: rows => by
    simp only [mkv_To, mkv_To_eq N rows, mkv_Tr, List.map_cons, List.sum_cons,
      List.length_cons]; ring

theorem mkv_ex_oL (y D C : Str) (N : ℕ) (hy : y.length ≤ N) : ∀ (rows : List (List SatSym))
    (R : Str) (i : ℕ), (∀ r ∈ rows, sep ∉ r) → R.length ≤ N → i + rows.length ≤ N →
    ExecLe mkv_oL (ufv_st R y (enc rows) [] [] [] (List.replicate i true) D C [])
      (if mkv_go y rows R i then
        .norm (ufv_st (mkv_nx2^[rows.length] R) y [] [] [] []
          (List.replicate (i + rows.length) true) D C [])
      else .halt false) (mkv_To N rows)
  | [], R, i, _, _, _ => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [mkv_go, enc]) (by simp [mkv_To])
  | r :: rows, R, i, hrows, hR, hi => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    simp only [List.length_cons] at hi
    rw [enc_cons]
    obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil
      (show r.flatMap ic ++ false :: false :: enc rows ≠ [] by simp)
    have hrow := mkv_ex_row y (enc rows) R D C r i N hr hy hR (by omega)
    have hnx := (mkv_nx2_length R).trans hR
    have hpk := fun res T (h : ExecLe mkv_row (ufv_st R y (r.flatMap ic ++ false :: false ::
        enc rows) [] [] [] (List.replicate i true) D C []) res T) =>
      fvv_peek (cn := .brk) (b := b) (s := t) (by rw [ufv_st_3, hbt]) h
    by_cases hok : mkv_rowR y i r R = true
    · rw [if_pos hok] at hrow
      have ih := mkv_ex_oL y D C N hy rows (mkv_nx2 R) (i + 1) hrs hnx (by omega)
      refine (ExecLe.loop_norm (hpk _ _ hrow) ih).cast ?_ (by simp [mkv_To] <;> omega)
      simp only [mkv_go, hok, Bool.true_and, List.length_cons, iterate_succ_apply,
        show i + 1 + rows.length = i + (rows.length + 1) by omega]
    · rw [if_neg hok] at hrow
      exact (ExecLe.loop_halt (hpk _ _ hrow)).cast (by simp [mkv_go, hok])
        (by simp [mkv_To] <;> omega)

/-! ## The attribute count row -/

def mkv_nL : Cmd := .loop (.pop 3 (.halt false) (.pop 3 (.halt false) .brk (.push 10 true))
    (.pop 3 (.halt false) (.push 10 true) (.push 10 true)))

theorem mkv_ex_nd (R y Q' C : Str) : ∀ (t : List SatSym) (c : ℕ), sep ∉ t →
    ExecLe mkv_nL
      (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] [] (List.replicate c true) C [])
      (.norm (ufv_st R y Q' [] [] [] [] (List.replicate (t.length + c) true) C []))
      (4 * t.length + 3)
  | [], c, _ => by
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) (cZ := .push 10 true)
      (cP := .push 10 true) (cN := .push 10 true) (cS := .brk) (Q := Q') sep
      (σ := ufv_st R y (false :: false :: Q') [] [] [] [] (List.replicate c true) C []) rfl
      (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | s :: t, c, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := mkv_ex_nd R y Q' C t (c + 1) (fun e => hr (List.mem_cons_of_mem _ e))
    have hp : ExecLe (hsv_sel s .brk (.push 10 true) (.push 10 true) (.push 10 true))
        (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] [] (List.replicate c true)
          C [])
        (.norm (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] []
          (List.replicate (c + 1) true) C [])) 1 := by
      have := ExecLe.push 10 true
        (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] [] (List.replicate c true)
          C [])
      rw [ufv_st_10, ufv_u10, ← List.replicate_succ] at this
      cases s with
      | sep => exact absurd rfl hs
      | _ => exact this
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) s
      (Q := t.flatMap ic ++ false :: false :: Q')
      (σ := ufv_st R y ((s :: t).flatMap ic ++ false :: false :: Q') [] [] [] []
        (List.replicate c true) C []) (by simp) (by rw [ufv_u3]; exact hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [List.length_cons]
    congr 3; omega

end Pnp.Karp.MinKey
