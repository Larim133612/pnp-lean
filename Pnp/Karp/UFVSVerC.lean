import Pnp.Karp.UFVSVerB

/-!
# UNDIRECTED FEEDBACK VERTEX SET ∈ NP: the verifier, part C (rows, the whole verifier)

Per row (`ufv_row`): `Y := y`, `D := true^i ++ [false]`, `P := [false]`; pop the row's flag,
read the rank into stack `4` (`fvv_rdK`) and the parent onto `P` (`ufv_rdP`); a checked row is
scanned (`ufv_kL`), otherwise the budget is popped and the row skipped.

`ufv_exec_ver`: the program `ufv_ver` halts with `ufv_vres (dec z).1 (dec z).2` on every input
`z`, within `ufv_Tver |z|` steps.
-/

namespace Pnp.Karp.UFVS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS

/-! ## Starting a row -/

theorem ufv_ex_rdK (y Q T Y I D C P : Str) : ∀ (R : Str) (k : ℕ),
    ExecLe fvv_rdK (ufv_st R y Q (List.replicate k true) T Y I D C P)
      (.norm (ufv_st (fvv_units R).2 y Q (List.replicate ((fvv_units R).1 + k) true) T Y I D C P))
      (2 * R.length + 2)
  | [], k => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [fvv_units]) (by simp)
  | false :: s, k => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := s) rfl
      (by rw [ufv_u0]; exact ExecLe.brk _))).cast (by simp [fvv_units]) (by simp)
  | true :: s, k => by
    have ih := ufv_ex_rdK y Q T Y I D C P s (k + 1)
    have hb : ExecLe (.pop 0 .brk .brk (.push 4 true))
        (ufv_st (true :: s) y Q (List.replicate k true) T Y I D C P)
        (.norm (ufv_st s y Q (List.replicate (k + 1) true) T Y I D C P)) 2 :=
      ExecLe.pop_cons (b := true) (s := s) rfl (by
        rw [ufv_u0]; exact (ExecLe.push 4 true _).cast (by simp [List.replicate_succ]) (by omega))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [fvv_units]
    congr 3; omega

/-- Read the parent of the row block onto stack `11`. -/
def ufv_rdP : Cmd := .loop (.pop 0 .brk .brk (.push 11 true))

theorem ufv_ex_rdP (y Q K T Y I D C : Str) : ∀ (R P : Str),
    ExecLe ufv_rdP (ufv_st R y Q K T Y I D C P)
      (.norm (ufv_st (fvv_units R).2 y Q K T Y I D C (List.replicate (fvv_units R).1 true ++ P)))
      (2 * R.length + 2)
  | [], P => (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast
      (by simp [fvv_units]) (by simp)
  | false :: s, P => (ExecLe.loop_brk (ExecLe.pop_cons (b := false) (s := s) rfl
      (by rw [ufv_u0]; exact ExecLe.brk _))).cast (by simp [fvv_units]) (by simp)
  | true :: s, P => by
    have ih := ufv_ex_rdP y Q K T Y I D C s (true :: P)
    have hb : ExecLe (.pop 0 .brk .brk (.push 11 true))
        (ufv_st (true :: s) y Q K T Y I D C P)
        (.norm (ufv_st s y Q K T Y I D C (true :: P))) 2 :=
      ExecLe.pop_cons (b := true) (s := s) rfl (by
        rw [ufv_u0]; exact (ExecLe.push 11 true _).cast (by simp) (by omega))
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [fvv_units, List.replicate_succ', List.append_assoc, List.singleton_append]

/-- A row of a vertex of `F`. -/
def ufv_skR : Cmd := .seq fvv_bud (.seq fvv_rdK (.seq ufv_rdP fvv_sL))

def ufv_mode : Cmd := .pop 0 ufv_skR (.seq fvv_rdK (.seq ufv_rdP ufv_kL)) ufv_skR

/-- Clean up after a row. -/
def ufv_end : Cmd :=
  .seq (drain 7) (.seq (drain 10) (.seq (drain 4) (.seq (drain 11) (.push 9 true))))

theorem ufv_ex_end (R y Q K Y I D C P : Str) :
    ExecLe ufv_end (ufv_st R y Q K [] Y I D C P)
      (.norm (ufv_st R y Q [] [] [] (true :: I) [] C []))
      (2 * Y.length + 2 * D.length + 2 * K.length + 2 * P.length + 9) := by
  have h1 := exec_drain 7 Y (ufv_st R y Q K [] Y I D C P) rfl
  rw [ufv_u7] at h1
  have h2 := exec_drain 10 D (ufv_st R y Q K [] [] I D C P) rfl
  rw [ufv_u10] at h2
  have h3 := exec_drain 4 K (ufv_st R y Q K [] [] I [] C P) rfl
  rw [ufv_u4] at h3
  have h4 := exec_drain 11 P (ufv_st R y Q [] [] [] I [] C P) rfl
  rw [ufv_u11] at h4
  have h5 := ExecLe.push 9 true (ufv_st R y Q [] [] [] I [] C [])
  rw [ufv_st_9, ufv_u9] at h5
  exact ((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm ((ExecLe.of h3).seq_norm
    ((ExecLe.of h4).seq_norm h5)))).cast rfl (by omega)

def ufv_row : Cmd :=
  .seq (copyVia 1 7 8) (.seq (.push 10 false) (.seq (copyVia 9 10 8)
    (.seq (.push 11 false) (.seq ufv_mode ufv_end))))

theorem ufv_ex_row (y Q' R : Str) (r : List SatSym) (c i N : ℕ) (hr : sep ∉ r)
    (hy : y.length ≤ N) (hR : R.length ≤ N) (hi : i + 1 ≤ N) :
    ExecLe ufv_row
      (ufv_st R y (r.flatMap ic ++ false :: false :: Q') [] [] [] (List.replicate i true) []
        (List.replicate c true) [])
      (if R.head? = some false then
        (if ufv_rowOk (fvv_rk R) i r y (List.replicate i true ++ [false])
            (List.replicate (ufv_pa R) true ++ [false]) then
          .norm (ufv_st (ufv_nx R) y Q' [] [] [] (List.replicate (i + 1) true) []
            (List.replicate c true) []) else .halt false)
      else (if 0 < c then
          .norm (ufv_st (ufv_nx R) y Q' [] [] [] (List.replicate (i + 1) true) []
            (List.replicate (c - 1) true) []) else .halt false))
      (r.length * (11 * N + 24) + 30 * N + 40) := by
  set Q := r.flatMap ic ++ false :: false :: Q'
  set dg := List.replicate i true ++ [false]
  set I := List.replicate i true
  have hC1 := exec_copyVia (a := 1) (b := 7) (t := 8) (by decide) (by decide) (by decide)
    (ufv_st R y Q [] [] [] I [] (List.replicate c true) []) rfl
  rw [ufv_st_1, ufv_st_7, List.append_nil, ufv_u7] at hC1
  have hP := ExecLe.push 10 false (ufv_st R y Q [] [] y I [] (List.replicate c true) [])
  rw [ufv_st_10, ufv_u10] at hP
  have hC2 := exec_copyVia (a := 9) (b := 10) (t := 8) (by decide) (by decide) (by decide)
    (ufv_st R y Q [] [] y I [false] (List.replicate c true) []) rfl
  rw [ufv_st_9, ufv_st_10, ufv_u10] at hC2
  have hP2 := ExecLe.push 11 false (ufv_st R y Q [] [] y I dg (List.replicate c true) [])
  rw [ufv_st_11, ufv_u11] at hP2
  have hpre : ∀ (res : Res) (T : ℕ),
      ExecLe (.seq ufv_mode ufv_end)
        (ufv_st R y Q [] [] y I dg (List.replicate c true) [false]) res T →
      ExecLe ufv_row
        (ufv_st R y Q [] [] [] I [] (List.replicate c true) []) res
        (5 * y.length + 4 + (1 + (5 * i + 4 + (1 + T)))) := by
    intro res T h
    have hl : I.length = i := List.length_replicate
    have := (ExecLe.of hC1).seq_norm (hP.seq_norm ((ExecLe.of hC2).seq_norm (hP2.seq_norm h)))
    rw [hl] at this
    exact this
  have hdg : dg.length = i + 1 := by simp [dg]
  have hrk := fvv_rk_le R
  have hpa := ufv_pa_le R
  -- the skip branch
  have hskip : ∀ R₀ : Str, R₀.length ≤ N → (fvv_units (fvv_units R₀).2).2 = ufv_nx R →
      (fvv_units R₀).1 = fvv_rk R → (fvv_units (fvv_units R₀).2).1 = ufv_pa R →
      ExecLe ufv_skR (ufv_st R₀ y Q [] [] y I dg (List.replicate c true) [false])
        (if 0 < c then .norm (ufv_st (ufv_nx R) y Q' (List.replicate (fvv_rk R) true) [] y
          I dg (List.replicate (c - 1) true) (List.replicate (ufv_pa R) true ++ [false]))
          else .halt false)
        (3 * r.length + 4 * N + 12) := by
    intro R₀ hR₀ e2 e1 e3
    rcases c with _ | c
    · exact (ExecLe.seq_halt (ExecLe.pop_nil rfl (ExecLe.halt false _))).cast (by simp)
        (by omega)
    · have hb : ExecLe fvv_bud
          (ufv_st R₀ y Q [] [] y I dg (List.replicate (c + 1) true) [false])
          (.norm (ufv_st R₀ y Q [] [] y I dg (List.replicate c true) [false])) 2 :=
        ExecLe.pop_cons (b := true) (s := List.replicate c true) (by simp [List.replicate_succ])
          (by rw [ufv_u6]; exact ExecLe.skip _)
      have hk := ufv_ex_rdK y Q [] y I dg (List.replicate c true) [false] R₀ 0
      rw [List.replicate_zero, Nat.add_zero, e1] at hk
      have hp := ufv_ex_rdP y Q (List.replicate (fvv_rk R) true) [] y I dg
        (List.replicate c true) (fvv_units R₀).2 [false]
      rw [e2, e3] at hp
      have hs := ufv_ex_sL (ufv_nx R) y Q' (List.replicate (fvv_rk R) true) [] y
        I dg (List.replicate c true) (List.replicate (ufv_pa R) true ++ [false]) r hr
      have hl := fvv_units_length R₀
      exact (hb.seq_norm (hk.seq_norm (hp.seq_norm hs))).cast (by simp) (by omega)
  have hpost : ∀ (K Y' D' P' : Str) (C' : Str), K.length ≤ N → Y'.length ≤ N →
      D'.length ≤ N → P'.length ≤ N + 1 →
      ExecLe ufv_end (ufv_st (ufv_nx R) y Q' K [] Y' I D' C' P')
        (.norm (ufv_st (ufv_nx R) y Q' [] [] [] (List.replicate (i + 1) true) [] C' []))
        (8 * N + 11) := by
    intro K Y' D' P' C' hK hY hD hP
    exact (ufv_ex_end _ _ _ _ _ _ _ _ _).cast (by simp [I, List.replicate_succ]) (by omega)
  have h3r : 3 * r.length ≤ r.length * (11 * N + 24) := by nlinarith
  refine (hpre _ (r.length * (11 * N + 24) + 16 * N + 26) ?_).mono (by omega)
  rcases R with _ | ⟨_ | _, s⟩
  · -- missing block
    have hm := hskip [] (by simp) (by simp [ufv_nx, fvv_units]) (by simp [fvv_rk, fvv_units])
      (by simp [ufv_pa, fvv_units])
    have hmode : ExecLe ufv_mode
        (ufv_st [] y Q [] [] y I dg (List.replicate c true) [false]) _ _ :=
      ExecLe.pop_nil rfl hm
    rcases c with _ | c
    · exact (ExecLe.seq_halt hmode).cast (by simp) (by omega)
    · simp only [Nat.lt_add_one_iff, zero_le, if_true] at hmode
      refine (hmode.seq_norm (hpost _ _ _ _ _ ?_ ?_ ?_ ?_)).cast (by simp) ?_
      · simp only [List.length_replicate]; exact hrk.trans hR
      · omega
      · omega
      · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
      · omega
  · -- a checked vertex
    have hs1 := fvv_units_length s
    have hs2 := fvv_units_length (fvv_units s).2
    simp only [List.length_cons] at hR
    have hk := ufv_ex_rdK y Q [] y I dg (List.replicate c true) [false] s 0
    rw [List.replicate_zero, Nat.add_zero] at hk
    have hp := ufv_ex_rdP y Q (List.replicate (fvv_units s).1 true) [] y I dg
      (List.replicate c true) (fvv_units s).2 [false]
    have hrs : (fvv_units s).1 ≤ N := by omega
    have hkl := ufv_ex_kL (fvv_units (fvv_units s).2).2 y Q' (List.replicate c true)
      (fvv_units s).1 i N hrs (by omega) r y dg
      (List.replicate (fvv_units (fvv_units s).2).1 true ++ [false]) hr hy
    have hmode := ExecLe.pop_cons (cn := ufv_skR) (ct := ufv_skR) (b := false) (s := s)
      (show ufv_st (false :: s) y Q [] [] y I dg (List.replicate c true) [false] 0
        = false :: s from rfl) (by rw [ufv_u0]; exact hk.seq_norm (hp.seq_norm hkl))
    by_cases hok : ufv_rowOk (fvv_units s).1 i r y dg
        (List.replicate (fvv_units (fvv_units s).2).1 true ++ [false]) = true
    · rw [if_pos hok] at hmode
      refine (hmode.seq_norm (hpost _ _ _ _ _ ?_ ?_ ?_ ?_)).cast ?_ ?_
      · simp only [List.length_replicate]; exact hrs
      · exact (ufv_nx_iter_length _ _).trans hy
      · simp only [List.length_drop, hdg]; omega
      · simp only [List.length_drop, List.length_append, List.length_replicate,
          List.length_singleton]; omega
      · simp [fvv_rk, ufv_pa, ufv_nx, hok, dg]
      · omega
    · rw [if_neg hok] at hmode
      exact (ExecLe.seq_halt hmode).cast (by simp [fvv_rk, ufv_pa, hok, dg]) (by omega)
  · -- a vertex of `F`
    have hm := hskip s (by simp at hR; omega) (by simp [ufv_nx]) (by simp [fvv_rk])
      (by simp [ufv_pa])
    have hmode := ExecLe.pop_cons (cn := ufv_skR) (cf := .seq fvv_rdK (.seq ufv_rdP ufv_kL))
      (b := true) (s := s) (show ufv_st (true :: s) y Q [] [] y I dg
        (List.replicate c true) [false] 0 = true :: s from rfl) (by rw [ufv_u0]; exact hm)
    rcases c with _ | c
    · exact (ExecLe.seq_halt hmode).cast (by simp) (by omega)
    · simp only [Nat.lt_add_one_iff, zero_le, if_true] at hmode
      refine (hmode.seq_norm (hpost _ _ _ _ _ ?_ ?_ ?_ ?_)).cast (by simp) ?_
      · simp only [List.length_replicate]; exact hrk.trans hR
      · omega
      · omega
      · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
      · omega

/-! ## The outer loop -/

def ufv_oB : Cmd := .pop 3 (.halt true) (.seq (.push 3 false) ufv_row) (.seq (.push 3 true) ufv_row)

def ufv_oL : Cmd := .loop ufv_oB

/-- Cost of the outer loop. -/
def ufv_To (N : ℕ) : List (List SatSym) → ℕ
  | [] => 2
  | r :: rows => r.length * (11 * N + 24) + 30 * N + 42 + ufv_To N rows

theorem ufv_To_eq (N : ℕ) : ∀ rows : List (List SatSym),
    ufv_To N rows = (rows.map List.length).sum * (11 * N + 24) + rows.length * (30 * N + 42) + 2
  | [] => by simp [ufv_To]
  | r :: rows => by
    simp only [ufv_To, ufv_To_eq N rows, List.map_cons, List.sum_cons, List.length_cons]; ring

theorem ufv_ex_oL (y : Str) (N : ℕ) (hy : y.length ≤ N) : ∀ (rows : List (List SatSym))
    (R : Str) (c i : ℕ), (∀ r ∈ rows, sep ∉ r) → R.length ≤ N → i + rows.length ≤ N →
    ExecLe ufv_oL (ufv_st R y (enc rows) [] [] [] (List.replicate i true) []
      (List.replicate c true) []) (.halt (ufv_go y rows R c i)) (ufv_To N rows)
  | [], R, c, i, _, _, _ => (ExecLe.loop_halt (ExecLe.pop_nil rfl (ExecLe.halt true _))).cast
      (by simp [ufv_go]) (by simp [ufv_To])
  | r :: rows, R, c, i, hrows, hR, hi => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    simp only [List.length_cons] at hi
    rw [enc_cons]
    obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil
      (show r.flatMap ic ++ false :: false :: enc rows ≠ [] by simp)
    have hrow := ufv_ex_row y (enc rows) R r c i N hr hy hR (by omega)
    have hnx := (ufv_nx_length R).trans hR
    have hpk := fun res T (h : ExecLe ufv_row (ufv_st R y (r.flatMap ic ++ false :: false ::
        enc rows) [] [] [] (List.replicate i true) [] (List.replicate c true) []) res T) =>
      fvv_peek (cn := .halt true) (b := b) (s := t) (by rw [ufv_st_3, hbt]) h
    by_cases hF : R.head? = some false
    · rw [if_pos hF] at hrow
      by_cases hok : ufv_rowOk (fvv_rk R) i r y (List.replicate i true ++ [false])
          (List.replicate (ufv_pa R) true ++ [false]) = true
      · rw [if_pos hok] at hrow
        have ih := ufv_ex_oL y N hy rows (ufv_nx R) c (i + 1) hrs hnx (by omega)
        exact (ExecLe.loop_norm (hpk _ _ hrow) ih).cast (by simp [ufv_go, hF, hok])
          (by simp [ufv_To])
      · rw [if_neg hok] at hrow
        exact (ExecLe.loop_halt (hpk _ _ hrow)).cast (by simp [ufv_go, hF, hok])
          (by simp [ufv_To])
    · rw [if_neg hF] at hrow
      rcases c with _ | c
      · exact (ExecLe.loop_halt (hpk _ _ hrow)).cast (by simp [ufv_go, hF])
          (by simp [ufv_To])
      · simp only [Nat.lt_add_one_iff, zero_le, if_true, Nat.add_sub_cancel] at hrow
        have ih := ufv_ex_oL y N hy rows (ufv_nx R) c (i + 1) hrs hnx (by omega)
        exact (ExecLe.loop_norm (hpk _ _ hrow) ih).cast (by simp [ufv_go, hF])
          (by simp [ufv_To])

/-! ## The budget row -/

theorem ufv_ex_bd (R y Q' : Str) : ∀ (t : List SatSym) (c : ℕ), sep ∉ t →
    ExecLe dsv_bL
      (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] [] [] (List.replicate c true) [])
      (.norm (ufv_st R y Q' [] [] [] [] [] (List.replicate (t.length + c) true) []))
      (4 * t.length + 3)
  | [], c, _ => by
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) (cZ := .push 6 true)
      (cP := .push 6 true) (cN := .push 6 true) (cS := .brk) (Q := Q') sep
      (σ := ufv_st R y (false :: false :: Q') [] [] [] [] [] (List.replicate c true) []) rfl
      (ExecLe.brk _)
    exact (ExecLe.loop_brk hb).cast (by simp) (by simp)
  | s :: t, c, hr => by
    have hs : s ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have ih := ufv_ex_bd R y Q' t (c + 1) (fun e => hr (List.mem_cons_of_mem _ e))
    have hp : ExecLe (hsv_sel s .brk (.push 6 true) (.push 6 true) (.push 6 true))
        (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] [] [] (List.replicate c true)
          [])
        (.norm (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] [] []
          (List.replicate (c + 1) true) [])) 1 := by
      have := ExecLe.push 6 true
        (ufv_st R y (t.flatMap ic ++ false :: false :: Q') [] [] [] [] [] (List.replicate c true)
          [])
      rw [ufv_st_6, ufv_u6, ← List.replicate_succ] at this
      cases s with
      | sep => exact absurd rfl hs
      | _ => exact this
    have hb := dsv_pop2 (cE := .halt false) (cX := .halt false) s
      (Q := t.flatMap ic ++ false :: false :: Q')
      (σ := ufv_st R y ((s :: t).flatMap ic ++ false :: false :: Q') [] [] [] [] []
        (List.replicate c true) []) (by simp) (by rw [ufv_u3]; exact hp)
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [List.length_cons]
    congr 3; omega

/-! ## The whole verifier -/

def ufv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq (copyVia 0 1 8) (.seq dsv_bL ufv_oL))))

/-- Time bound of the verifier. -/
def ufv_Tver (n : ℕ) : ℕ := 100 * (n + 2) ^ 2

theorem ufv_exec_ver (z : Str) :
    ExecLe ufv_ver (init [z]).stk (.halt (ufv_vres (dec z).1 (dec z).2)) (ufv_Tver z.length) := by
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
  unfold ufv_vres ufv_ver
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · rw [hcw] at hpre
    refine (hpre _ _ _ (ExecLe.seq_halt (ExecLe.loop_halt
      (ExecLe.pop_nil (σ := ufv_st y y [] [] [] [] [] [] [] []) rfl (ExecLe.halt false _))))).cast
      rfl ?_
    simp only [htl, ufv_Tver]; nlinarith
  · rw [hcw] at hsum hsep hpre
    rw [enc_cons] at hpre
    have hB := ufv_ex_bd y y (enc rows) kr 0 (hsep kr (by simp))
    rw [List.replicate_zero, Nat.add_zero] at hB
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hO := ufv_ex_oL y z.length (by omega) rows y kr.length 0
      (fun r hr => hsep r (by simp [hr])) (by omega) (by omega)
    refine (hpre _ _ _ (hB.seq_norm hO)).cast rfl ?_
    rw [ufv_To_eq]
    simp only [htl, ufv_Tver]
    have h1 : (rows.map List.length).sum * (11 * z.length + 24) ≤
        z.length * (11 * z.length + 24) := Nat.mul_le_mul_right _ (by omega)
    have h2 : rows.length * (30 * z.length + 42) ≤ z.length * (30 * z.length + 42) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

theorem ufv_Tver_le (n : ℕ) : ufv_Tver n ≤ tb 9 n := by
  unfold ufv_Tver tb
  have hm : 2 ^ 7 ≤ (n + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have e : (n + 2) ^ 9 = (n + 2) ^ 7 * (n + 2) ^ 2 := by ring
  rw [e]
  have : 100 ≤ (n + 2) ^ 7 := by norm_num at hm; omega
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.UFVS
