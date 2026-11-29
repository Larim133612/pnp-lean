import Pnp.Karp.ShortWtVerD

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP: the whole verifier

Program (`swv_ver`):
1. `phaseA`, `trimC 2`, `move 2 3`: parse the input, the rows of `w` go to stack `3`;
2. `swv_init`: read `K` (bits, stack `4`), `W` (bits, stack `12`), `s` (unary, stack `8`: the
   current vertex), `t` (unary, stack `13`); halt `false` if there are fewer than four rows;
   copy the code of the edge rows to stack `14`;
3. `swv_outC`: the passes (`Pnp/Karp/ShortWtVerD.lean`);
4. `swv_fin`: check `c = t`, `AL ≤ K`, `AW ≤ W`.

`swv_exec_ver`: the program halts with `swv_res (dec z).1 (dec z).2` within
`swv_Tver |z| ≤ tb 13 |z|` steps.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack

/-! ## The bounds of the passes -/

theorem swv_outer_inv (n : ℕ) (E : List (List SatSym)) : ∀ (f : ℕ) (R : Str) (c : ℕ)
    (AL AW R' : Str) (c' : ℕ) (AL' AW' : Str),
    swv_outer E f R c AL AW = some (R', c', AL', AW') →
    (∀ r ∈ E, r.length + R.length ≤ n) → AL.length + R.length ≤ n →
    AW.length + R.length ≤ n → c ≤ n → AL'.length ≤ n ∧ AW'.length ≤ n ∧ c' ≤ n
  | 0, R, c, AL, AW, R', c', AL', AW', h, _, hAL, hAW, hc => by
    simp only [swv_outer, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact ⟨by omega, by omega, hc⟩
  | f + 1, R, c, AL, AW, R', c', AL', AW', h, hn, hAL, hAW, hc => by
    rcases R with _ | ⟨_ | _, R0⟩
    · simp only [swv_outer, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      exact ⟨by omega, by omega, hc⟩
    · simp only [swv_outer, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      exact ⟨by omega, by omega, hc⟩
    · simp only [swv_outer] at h
      cases hx : swv_pass R0 c AL AW E with
      | none => rw [hx] at h; simp at h
      | some x =>
        obtain ⟨R1, c1, AL1, AW1⟩ := x
        rw [hx] at h
        simp only [List.length_cons] at hn hAL hAW
        obtain ⟨i1, i2, i3, i4⟩ := swv_pass_inv n hx (fun r h => by have := hn r h; omega)
          (by omega) (by omega) hc
        exact swv_outer_inv n E f R1 c1 AL1 AW1 R' c' AL' AW' h
          (fun r h => by have := hn r h; omega) i2 i3 i4

/-! ## Initialization -/

/-- The empty stacks except the certificate and the rows. -/
def swv_z (R Q : Str) : swv_S := ⟨R, Q, [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def swv_init : Cmd := .seq (.seq (swv_rd 15 isPos) (move 15 4)) (.seq (.seq (swv_rd 15 isPos)
  (move 15 12)) (.seq (swv_rd 8 swv_one) (.seq (swv_rd 13 swv_one) (copyVia 3 14 18))))

/-- The state after the initialization. -/
def swv_sI (y : Str) (kr wr sr tr : List SatSym) (E : List (List SatSym)) : swv_S :=
  ⟨y, enc E, sv_bits kr, [], List.replicate sr.length true, [], [], [], sv_bits wr,
    List.replicate tr.length true, enc E, [], [], [], []⟩

/-- Reading a row into stack `15` and moving it to stack `k`. -/
theorem swv_ex_rdmv (s : swv_S) (hX : s.X = []) (r : List SatSym) (Q' : Str)
    (hQ : s.Q = r.flatMap ic ++ false :: false :: Q') (hr : sep ∉ r) (k : ℕ) (hk : k = 4 ∨ k = 12) :
    ExecLe (.seq (swv_rd 15 isPos) (move 15 k)) s.st
      (.norm (update {s with Q := Q'}.st k (sv_bits r ++ s.st k))) (5 * r.length + 5) := by
  have h1 := swv_ex_rd (k := 15) (by decide) isPos Q' r s.st (by simpa using hQ) hr
  have h2 := exec_move (a := 15) (b := k) (by omega) _
    (update (update s.st 3 Q') 15 ((r.map isPos).reverse ++ s.st 15)) rfl
  refine (h1.seq_norm (ExecLe.of h2)).cast ?_ (by simp [hX]; omega)
  congr 1
  rcases hk with rfl | rfl <;> (cases s; simp_all [sv_bits])

/-- Reading a row into stack `k` (unary). -/
theorem swv_ex_rdU (s : swv_S) (r : List SatSym) (Q' : Str)
    (hQ : s.Q = r.flatMap ic ++ false :: false :: Q') (hr : sep ∉ r) (k : ℕ) (hk : k = 8 ∨ k = 13)
    (hK : s.st k = []) :
    ExecLe (swv_rd k swv_one) s.st
      (.norm (update {s with Q := Q'}.st k (List.replicate r.length true))) (3 * r.length + 3) := by
  have h1 := swv_ex_rd (k := k) (by omega) swv_one Q' r s.st (by simpa using hQ) hr
  rw [swv_u3, hK, List.append_nil, swv_map_one] at h1
  refine h1.cast ?_ le_rfl
  rcases hk with rfl | rfl <;> rfl

theorem swv_ex_init (y : Str) (kr wr sr tr : List SatSym) (E : List (List SatSym))
    (hsep : ∀ r ∈ kr :: wr :: sr :: tr :: E, sep ∉ r) :
    ExecLe swv_init (swv_z y (enc (kr :: wr :: sr :: tr :: E))).st
      (.norm (swv_sI y kr wr sr tr E).st)
      (5 * kr.length + 5 * wr.length + 3 * sr.length + 3 * tr.length + 5 * (enc E).length + 30) := by
  set s0 := swv_z y (enc (kr :: wr :: sr :: tr :: E))
  have h1 := swv_ex_rdmv s0 rfl kr (enc (wr :: sr :: tr :: E)) (by simp [s0, swv_z, enc_cons])
    (hsep kr (by simp)) 4 (by omega)
  rw [swv_u4] at h1
  set s1 : swv_S := {{s0 with Q := enc (wr :: sr :: tr :: E)} with K := sv_bits kr ++ s0.st 4}
  have h2 := swv_ex_rdmv s1 rfl wr (enc (sr :: tr :: E)) (by simp [s1, enc_cons])
    (hsep wr (by simp)) 12 (by omega)
  rw [swv_u12] at h2
  set s2 : swv_S := {{s1 with Q := enc (sr :: tr :: E)} with Wb := sv_bits wr ++ s1.st 12}
  have h3 := swv_ex_rdU s2 sr (enc (tr :: E)) (by simp [s2, s1, enc_cons]) (hsep sr (by simp))
    8 (by omega) rfl
  rw [swv_u8] at h3
  set s3 : swv_S := {{s2 with Q := enc (tr :: E)} with C := List.replicate sr.length true}
  have h4 := swv_ex_rdU s3 tr (enc E) (by simp [s3, s2, s1, enc_cons]) (hsep tr (by simp))
    13 (by omega) rfl
  rw [swv_u13] at h4
  set s4 : swv_S := {{s3 with Q := enc E} with Tt := List.replicate tr.length true}
  have h5 := exec_copyVia (a := 3) (b := 14) (t := 18) (by decide) (by decide) (by decide) s4.st
    rfl
  rw [swv_u14] at h5
  unfold swv_init
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (ExecLe.of h5))))).cast ?_ ?_
  · congr 1; simp [s4, s3, s2, s1, s0, swv_z, swv_sI]
  · simp [s4, s3, s2, s1, s0, swv_z]; omega

theorem swv_ex_init_short (y : Str) (rows : List (List SatSym)) (hr : rows.length < 4)
    (hsep : ∀ r ∈ rows, sep ∉ r) (c : Cmd) :
    ExecLe (.seq swv_init c) (swv_z y (enc rows)).st (.halt false)
      (5 * (rows.map List.length).sum + 30) := by
  refine ExecLe.seq_halt ?_
  unfold swv_init
  rcases rows with _ | ⟨kr, _ | ⟨wr, _ | ⟨sr, _ | ⟨tr, E⟩⟩⟩⟩
  · exact (ExecLe.seq_halt (ExecLe.seq_halt (swv_ex_rd_nil 15 isPos _ (by simp [swv_z, enc])))).mono
      (by omega)
  · set s0 := swv_z y (enc [kr])
    have h1 := swv_ex_rdmv s0 rfl kr [] (by simp [s0, swv_z, enc, ic]) (hsep kr (by simp)) 4
      (by omega)
    have h2 := swv_ex_rd_nil 15 isPos (update {s0 with Q := []}.st 4 (sv_bits kr ++ s0.st 4))
      (by simp)
    exact (h1.seq_norm (ExecLe.seq_halt (ExecLe.seq_halt h2))).mono (by first | omega | (simp <;> omega))
  · set s0 := swv_z y (enc [kr, wr])
    have h1 := swv_ex_rdmv s0 rfl kr (enc [wr]) (by simp [s0, swv_z, enc_cons])
      (hsep kr (by simp)) 4 (by omega)
    rw [swv_u4] at h1
    set s1 : swv_S := {{s0 with Q := enc [wr]} with K := sv_bits kr ++ s0.st 4}
    have h2 := swv_ex_rdmv s1 rfl wr [] (by simp [s1, enc, ic]) (hsep wr (by simp)) 12
      (by omega)
    have h3 := swv_ex_rd_nil 8 swv_one (update {s1 with Q := []}.st 12 (sv_bits wr ++ s1.st 12))
      (by simp)
    exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).mono (by first | omega | (simp <;> omega))
  · set s0 := swv_z y (enc [kr, wr, sr])
    have h1 := swv_ex_rdmv s0 rfl kr (enc [wr, sr]) (by simp [s0, swv_z, enc_cons])
      (hsep kr (by simp)) 4 (by omega)
    rw [swv_u4] at h1
    set s1 : swv_S := {{s0 with Q := enc [wr, sr]} with K := sv_bits kr ++ s0.st 4}
    have h2 := swv_ex_rdmv s1 rfl wr (enc [sr]) (by simp [s1, enc_cons]) (hsep wr (by simp)) 12
      (by omega)
    rw [swv_u12] at h2
    set s2 : swv_S := {{s1 with Q := enc [sr]} with Wb := sv_bits wr ++ s1.st 12}
    have h3 := swv_ex_rdU s2 sr [] (by simp [s2, s1, enc, ic]) (hsep sr (by simp)) 8 (by omega)
      rfl
    have h4 := swv_ex_rd_nil 13 swv_one
      (update {s2 with Q := []}.st 8 (List.replicate sr.length true)) (by simp)
    exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.seq_halt h4)))).mono (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  · simp at hr; omega

/-! ## The final test -/

def swv_fin : Cmd := .seq (swv_eqF 8 13 17) (.pop 17 (.halt false) (.halt false)
  (.seq (.push 17 true) (.seq (kv_cmpLoop 5 4 17) (.pop 17 (.halt false) (.halt false)
    (.seq (.push 17 true) (.seq (kv_cmpLoop 10 12 17)
      (.pop 17 (.halt false) (.halt false) (.halt true))))))))

theorem swv_ex_fin (s : swv_S) (c t : ℕ) (hc : s.C = List.replicate c true)
    (ht : s.Tt = List.replicate t true) (hF : s.F = []) :
    ExecLe swv_fin s.st
      (.halt (decide (c = t) && kv_leF true s.AL s.K && kv_leF true s.AW s.Wb))
      (5 * (c + t) + 5 * (s.AL.length + s.K.length + s.AW.length + s.Wb.length) + 30) := by
  have h1 := swv_ex_eqF (a := 8) (b := 13) (f := 17) (by decide) (by decide) (by decide)
    _ _ s.st rfl rfl
  simp only [swv_st8, swv_st13, hc, ht, List.length_replicate, swv_u8, swv_u13, swv_u17,
    swv_st17, hF, List.append_nil] at h1
  set s1 : swv_S := {{s with C := []} with Tt := []}
  by_cases hct : c = t
  · rw [if_pos hct] at h1
    have hp := ExecLe.push 17 true {s1 with F := []}.st
    rw [swv_u17, swv_st17] at hp
    obtain ⟨σ', h2, h2f, h2j⟩ := kv_ex_cmp (a := 5) (b := 4) (f := 17) (by decide) (by decide)
      (by decide) s.AL s.K true {s1 with F := [true]}.st (by simp [s1]) (by simp [s1])
      (by simp [CookLevin.fl])
    have hrest : ExecLe (.pop 17 (.halt false) (.halt false) (.seq (.push 17 true)
        (.seq (kv_cmpLoop 10 12 17) (.pop 17 (.halt false) (.halt false) (.halt true))))) σ'
        (.halt (kv_leF true s.AL s.K && kv_leF true s.AW s.Wb))
        (5 * (s.AW.length + s.Wb.length) + 7) := by
      cases hr : kv_leF true s.AL s.K
      · rw [hr] at h2f
        exact (ExecLe.pop_nil h2f (ExecLe.halt false _)).cast (by simp) (by omega)
      · rw [hr] at h2f
        refine ExecLe.pop_cons (b := true) (s := []) h2f ?_
        have hp2 := ExecLe.push 17 true (update σ' 17 [])
        rw [update_self, update_idem] at hp2
        obtain ⟨σ'', h3, h3f, -⟩ := kv_ex_cmp (a := 10) (b := 12) (f := 17) (by decide)
          (by decide) (by decide) s.AW s.Wb true (update σ' 17 [true])
          (by simp [h2j 10, s1]) (by simp [h2j 12, s1]) (by simp [CookLevin.fl])
        refine (hp2.seq_norm (h3.seq_norm (T₂ := 2) ?_)).cast rfl (by omega)
        cases hr2 : kv_leF true s.AW s.Wb
        · rw [hr2] at h3f
          exact (ExecLe.pop_nil h3f (ExecLe.halt false _)).cast (by simp) (by omega)
        · rw [hr2] at h3f
          exact (ExecLe.pop_cons (b := true) (s := []) h3f (ExecLe.halt true _)).cast
            (by simp) (by omega)
    have hb : ExecLe (.pop 17 (.halt false) (.halt false) (.seq (.push 17 true)
        (.seq (kv_cmpLoop 5 4 17) (.pop 17 (.halt false) (.halt false) (.seq (.push 17 true)
          (.seq (kv_cmpLoop 10 12 17) (.pop 17 (.halt false) (.halt false) (.halt true))))))))
        {s1 with F := [true]}.st (.halt (kv_leF true s.AL s.K && kv_leF true s.AW s.Wb))
        (1 + (5 * (s.AL.length + s.K.length) + 3 + (5 * (s.AW.length + s.Wb.length) + 7)) + 1) := by
      refine ExecLe.pop_cons (b := true) (s := []) (by simp) ?_
      rw [if_pos rfl, swv_u17]
      exact hp.seq_norm (h2.seq_norm hrest)
    refine (h1.seq_norm hb).cast (by simp [hct]) (by omega)
  · rw [if_neg hct] at h1
    refine (h1.seq_norm (ExecLe.pop_nil (by simp) (ExecLe.halt false _))).cast
      (by simp [hct]) (by omega)

/-! ## The whole verifier -/

def swv_ver : Cmd :=
  .seq phaseA (.seq (trimC 2) (.seq (move 2 3) (.seq swv_init (.seq swv_outC swv_fin))))

/-- Time bound of the verifier. -/
def swv_Tver (n : ℕ) : ℕ := 1000 * (n + 2) ^ 3

theorem swv_enc_length (L : List (List SatSym)) :
    (enc L).length = 2 * ((L.map List.length).sum + L.length) := by
  rw [enc, length_flatMap_ic, ← sum_length_le]

theorem swv_cost_le (n : ℕ) :
    50 * n + 100 + (n + 1) * ((n + 1) * (200 * n + 200) + 5 * n + 10) ≤ swv_Tver n := by
  unfold swv_Tver
  nlinarith [Nat.zero_le n, sq_nonneg n]

theorem swv_exec_ver (z : Str) :
    ExecLe swv_ver (init [z]).stk (.halt (swv_res (dec z).1 (dec z).2)) (swv_Tver z.length) := by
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
      (swv_z y (enc (clauses w))).st := by
    funext j
    by_cases hj : j < 19
    · interval_cases j <;> simp [σ₂, σ₁, swv_z, update_apply, enc, trunc, he]
    · rw [swv_st_big _ _ (by omega)]
      simp [σ₂, σ₁, update_apply, he j (by omega), show j ≠ 0 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega]
  rw [hσ] at hM
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htl : (σ₂ 2).length = 2 * (trunc w).length := by
    simp only [σ₂, update_self]; rw [List.length_reverse, length_flatMap_ic]
  have hsep := sep_not_mem_clauses w
  set n := z.length
  have hcost0 : 3 * n + 4 + (4 * w.length + 6 + (2 * (σ₂ 2).length + 2)) ≤ 20 * n + 20 := by
    rw [htl]; omega
  have hcl2 := swv_cost_le n
  -- fewer than four rows
  have hshort : ∀ rows : List (List SatSym), clauses w = rows → rows.length < 4 →
      ExecLe swv_ver (init [z]).stk (.halt (swv_res w y)) (swv_Tver n) := by
    intro rows hcl hr
    have hf : swv_res w y = false := by
      unfold swv_res; rw [hcl]
      rcases rows with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> first | rfl | (simp at hr; omega)
    rw [hf]
    rw [hcl] at hM hsum hsep
    have hsh := swv_ex_init_short y rows hr hsep (.seq swv_outC swv_fin)
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm hsh))).cast rfl ?_
    omega
  rcases hcl : clauses w with _ | ⟨kr, _ | ⟨wr, _ | ⟨sr, _ | ⟨tr, E⟩⟩⟩⟩
  · exact hshort _ hcl (by simp)
  · exact hshort _ hcl (by simp)
  · exact hshort _ hcl (by simp)
  · exact hshort _ hcl (by simp)
  -- at least four rows
  rw [hcl] at hM hsum hsep
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  have hsepE : ∀ r ∈ E, sep ∉ r := fun r h => hsep r (by simp [h])
  have hEsum := swv_enc_length E
  have hEl : (E.map List.length).sum + E.length ≤ w.length := by omega
  have hI := swv_ex_init y kr wr sr tr E hsep
  set s := swv_sI y kr wr sr tr E
  have hrow : ∀ r ∈ E, r.length + y.length ≤ n := fun r h => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) h); omega
  have hO := swv_ex_outer n E hsepE (by omega) y.length s sr.length (by simp [s, swv_sI])
    ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by omega) rfl
    (fun r h => by have := hrow r h; simpa [s, swv_sI] using this)
    (by simp [s, swv_sI]; omega) (by simp [s, swv_sI]; omega) (by omega)
  have hOc : (y.length + 1) * swv_O n E ≤
      (n + 1) * ((n + 1) * (200 * n + 200) + 5 * n + 10) := by
    unfold swv_O swv_G
    have h1 : E.length + 1 ≤ n + 1 := by omega
    have h2 : y.length + 1 ≤ n + 1 := by omega
    calc (y.length + 1) * ((E.length + 1) * (200 * n + 200) + 5 * n + 10)
        ≤ (n + 1) * ((E.length + 1) * (200 * n + 200) + 5 * n + 10) :=
          Nat.mul_le_mul_right _ h2
      _ ≤ (n + 1) * ((n + 1) * (200 * n + 200) + 5 * n + 10) :=
          Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right (200 * n + 200) h1; omega)
  have hres : swv_res w y = match swv_outer E y.length y sr.length [] [] with
      | none => false
      | some (_, c, AL, AW) =>
        decide (c = tr.length) && kv_leF true AL (sv_bits kr) && kv_leF true AW (sv_bits wr) := by
    unfold swv_res; rw [hcl]; rfl
  rw [hres]
  have hR : s.R = y := rfl
  cases hx : swv_outer E y.length y sr.length [] [] with
  | none =>
    have hO' : ExecLe swv_outC s.st (.halt false) ((y.length + 1) * swv_O n E) := by
      have := hO; rw [show s.R = y from rfl, show s.AL = [] from rfl, show s.AW = [] from rfl,
        hx] at this; exact this
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hI.seq_norm
      (ExecLe.seq_halt hO'))))).cast rfl ?_
    have : (enc E).length ≤ 2 * w.length := by omega
    omega
  | some x =>
    obtain ⟨R', c', AL', AW'⟩ := x
    obtain ⟨i1, i2, i3⟩ := swv_outer_inv n E _ _ _ _ _ _ _ _ _ hx
      (fun r h => hrow r h) (by simp; omega) (by simp; omega) (by omega)
    have hO' : ExecLe swv_outC s.st (.norm (swv_sN s R' s.Q c' AL' AW').st)
        ((y.length + 1) * swv_O n E) := by
      have := hO; rw [show s.R = y from rfl, show s.AL = [] from rfl, show s.AW = [] from rfl,
        hx] at this; exact this
    have hF := swv_ex_fin (swv_sN s R' s.Q c' AL' AW') c' tr.length rfl rfl rfl
    refine (hA.seq_norm (hT.seq_norm ((ExecLe.of hM).seq_norm (hI.seq_norm
      (hO'.seq_norm hF))))).cast rfl ?_
    simp only [swv_sN, s, swv_sI, sv_bits, List.length_map]
    have : (enc E).length ≤ 2 * w.length := by omega
    omega

theorem swv_Tver_le (n : ℕ) : swv_Tver n ≤ tb 13 n := by
  unfold swv_Tver tb
  have h10 : 2 ^ 10 ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
  have e : (n + 2) ^ 13 = (n + 2) ^ 10 * (n + 2) ^ 3 := by ring
  rw [e]
  have : 1000 ≤ (n + 2) ^ 10 := le_trans (by norm_num) h10
  exact Nat.mul_le_mul_right _ this

end Pnp.Karp.ShortWt
