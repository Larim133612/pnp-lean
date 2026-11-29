import Pnp.Karp.ShortWtVerB

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP: the pass loop

`swv_ex_pass`: the loop `swv_passC` (one group of four edge rows per iteration) computes
`swv_pass` (`Pnp/Karp/ShortWtVerA.lean`), within `(|rows| + 1) · swv_G n` steps.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack

def swv_one : SatSym → Bool := fun _ => true

theorem swv_map_one : ∀ r : List SatSym,
    (r.map swv_one).reverse = List.replicate r.length true
  | [] => rfl
  | x :: r => by
    rw [List.map_cons, List.reverse_cons, swv_map_one r, List.length_cons, List.replicate_succ']
    rfl

def swv_unsel : Cmd := .seq swv_sk (.seq swv_sk (.seq swv_sk swv_sk))

def swv_selC : Cmd := .seq (swv_rd 9 swv_one) (.seq (swv_rd 11 swv_one)
  (.seq (swv_pk (.halt false) sv_addLoop) (.seq (swv_pk (.halt false) swv_addW) swv_vst)))

def swv_grp : Cmd := swv_pk .brk (.pop 0 swv_unsel swv_unsel swv_selC)

def swv_passC : Cmd := .loop swv_grp

/-- The state after a pass. -/
def swv_sN (s : swv_S) (R Q : Str) (c : ℕ) (AL AW : Str) : swv_S :=
  {s with R := R, Q := Q, C := List.replicate c true, AL := AL, AW := AW}

/-- The result of a pass as a result of the program. -/
def swv_pres (s : swv_S) : Option (Str × ℕ × Str × Str) → Res
  | none => .halt false
  | some (R, c, AL, AW) => .norm (swv_sN s R [] c AL AW).st

/-- Cost of one group. -/
def swv_G (n : ℕ) : ℕ := 200 * n + 200

theorem swv_headD_le {n : ℕ} {rows : List (List SatSym)} (h : ∀ r ∈ rows, r.length ≤ n) :
    (rows.headD []).length ≤ n := by
  cases rows with
  | nil => simp
  | cons r rows => exact h r (by simp)

theorem swv_tail3 (l : List (List SatSym)) : l.tail.tail.tail = l.drop 3 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> rfl

theorem swv_ex_unsel (s : swv_S) (n : ℕ) (r0 : List SatSym) (rest : List (List SatSym))
    (hQ : s.Q = enc (r0 :: rest)) (hsep : ∀ r ∈ r0 :: rest, sep ∉ r)
    (hn : ∀ r ∈ r0 :: rest, r.length ≤ n) :
    ExecLe swv_unsel s.st (.norm {s with Q := enc (rest.drop 3)}.st) (12 * n + 12) := by
  have hs : ∀ (rows : List (List SatSym)), (∀ r ∈ rows, sep ∉ r) → ∀ r ∈ rows.tail, sep ∉ r :=
    fun rows h r hr => h r (List.mem_of_mem_tail hr)
  have hl : ∀ (rows : List (List SatSym)), (∀ r ∈ rows, r.length ≤ n) →
      ∀ r ∈ rows.tail, r.length ≤ n := fun rows h r hr => h r (List.mem_of_mem_tail hr)
  have h1 := swv_ex_skE s.st (r0 :: rest) hQ hsep
  rw [swv_u3] at h1
  have h2 := swv_ex_skE {s with Q := enc rest}.st rest rfl (hs _ hsep)
  rw [swv_u3] at h2
  have h3 := swv_ex_skE {s with Q := enc rest.tail}.st rest.tail rfl (hs _ (hs _ hsep))
  rw [swv_u3] at h3
  have h4 := swv_ex_skE {s with Q := enc rest.tail.tail}.st rest.tail.tail rfl
    (hs _ (hs _ (hs _ hsep)))
  rw [swv_u3] at h4
  have b1 := swv_headD_le hn
  have b2 := swv_headD_le (hl _ hn)
  have b3 := swv_headD_le (hl _ (hl _ hn))
  have b4 := swv_headD_le (hl _ (hl _ (hl _ hn)))
  simp only [List.tail_cons] at h1 b2 b3 b4
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ (by omega)
  simp [swv_tail3]

theorem swv_ex_sel4 (s : swv_S) (hi : swv_Inv s) (hU : s.U = []) (hV : s.V = []) (c : ℕ)
    (hc : s.C = List.replicate c true) (r0 r1 r2 r3 : List SatSym) (E : List (List SatSym))
    (hQ : s.Q = enc (r0 :: r1 :: r2 :: r3 :: E)) (hsep : ∀ r ∈ r0 :: r1 :: r2 :: r3 :: E, sep ∉ r) :
    ExecLe swv_selC s.st
      (swv_vres {s with Q := enc E, U := List.replicate r0.length true,
                        V := List.replicate r1.length true,
                        AL := sv_addL false s.AL (sv_bits r2),
                        AW := sv_addL false s.AW (sv_bits r3)} c r0.length r1.length)
      (3 * r0.length + 3 + (3 * r1.length + 3) +
        (7 * r2.length + 8 * (s.AL.length + r2.length) + 20 + 2 +
        (7 * r3.length + 8 * (s.AW.length + r3.length) + 20 + 2 +
        (20 * (r0.length + r1.length + c) + 40)))) := by
  have h1 := swv_ex_rd (k := 9) (by decide) swv_one _ r0 s.st (by rw [swv_st3, hQ, enc_cons])
    (hsep r0 (by simp))
  rw [swv_u3, swv_u9, swv_st9, hU, List.append_nil, swv_map_one] at h1
  set s1 : swv_S := {s with Q := enc (r1 :: r2 :: r3 :: E), U := List.replicate r0.length true}
  have h2 := swv_ex_rd (k := 11) (by decide) swv_one (enc (r2 :: r3 :: E)) r1 s1.st
    (by simp [s1, enc_cons]) (hsep r1 (by simp))
  set s2 : swv_S := {s with Q := enc (r2 :: r3 :: E), U := List.replicate r0.length true,
                            V := List.replicate r1.length true}
  replace h2 : ExecLe (swv_rd 11 swv_one) s1.st (.norm s2.st) (3 * r1.length + 3) :=
    h2.cast (by simp [s1, s2, hV, swv_map_one]) le_rfl
  obtain ⟨b, t, hbt⟩ := swv_enc_ne (r := r2) (rows := r3 :: E)
  have h3 := swv_ex_addL s2 r2 (enc (r3 :: E)) (by simp [s2, enc_cons]) (hsep r2 (by simp))
  have h3' := swv_ex_pk (cE := .halt false) (b := b) (s := t) (by simpa [s2] using hbt) h3
  set s3 : swv_S := {s2 with Q := enc (r3 :: E), AL := sv_addL false s2.AL (sv_bits r2)}
  obtain ⟨b', t', hbt'⟩ := swv_enc_ne (r := r3) (rows := E)
  have h4 := swv_ex_addW s3 r3 (enc E) (by simp [s3, enc_cons]) (hsep r3 (by simp))
  have h4' := swv_ex_pk (cE := .halt false) (b := b') (s := t') (by simpa [s3] using hbt') h4
  set s4 : swv_S := {s3 with Q := enc E, AW := sv_addL false s3.AW (sv_bits r3)}
  have h5 := swv_ex_vst s4 ⟨by simp [s4, s3, s2, hi.X], by simp [s4, s3, s2, hi.Y],
    by simp [s4, s3, s2, hi.F], by simp [s4, s3, s2, hi.Tm]⟩ c r0.length r1.length
    (by simp [s4, s3, s2, hc]) (by simp [s4, s3, s2]) (by simp [s4, s3, s2])
  refine (h1.seq_norm (h2.seq_norm (h3'.seq_norm (h4'.seq_norm h5)))).cast ?_ ?_
  · rfl
  · simp only [s4, s3, s2, s1]; omega

theorem swv_ex_selS (s : swv_S) (r0 : List SatSym)
    (rest : List (List SatSym)) (hr : rest.length < 3) (hQ : s.Q = enc (r0 :: rest))
    (hsep : ∀ r ∈ r0 :: rest, sep ∉ r) (n : ℕ) (hn : ∀ r ∈ r0 :: rest, r.length ≤ n)
    (hA : s.AL.length ≤ n) :
    ExecLe swv_selC s.st (.halt false) (swv_G n) := by
  have h1 := swv_ex_rd (k := 9) (by decide) swv_one _ r0 s.st (by rw [swv_st3, hQ, enc_cons])
    (hsep r0 (by simp))
  rw [swv_u3, swv_u9] at h1
  set s1 : swv_S := {s with Q := enc rest, U := (r0.map swv_one).reverse ++ s.U}
  have b0 := hn r0 (by simp)
  rcases rest with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, E⟩⟩⟩
  · have h2 := swv_ex_rd_nil 11 swv_one s1.st (by simp [s1, enc])
    exact (h1.seq_norm (ExecLe.seq_halt h2)).cast rfl (by unfold swv_G; omega)
  · have h2 := swv_ex_rd (k := 11) (by decide) swv_one [] r1 s1.st
      (by simp [s1, enc, ic]) (hsep r1 (by simp))
    rw [swv_u3, swv_u11] at h2
    have h3 := swv_ex_pk_nil (cE := .halt false) (c := sv_addLoop)
      (σ := {{s1 with Q := []} with V := (r1.map swv_one).reverse ++ s1.st 11}.st) (by simp)
      (ExecLe.halt false _)
    have b1 := hn r1 (by simp)
    exact (h1.seq_norm (h2.seq_norm (ExecLe.seq_halt h3))).cast rfl (by unfold swv_G; omega)
  · have h2 := swv_ex_rd (k := 11) (by decide) swv_one (enc [r2]) r1 s1.st
      (by simp [s1, enc_cons]) (hsep r1 (by simp))
    rw [swv_u3, swv_u11] at h2
    set s2 : swv_S := {{s1 with Q := enc [r2]} with V := (r1.map swv_one).reverse ++ s1.st 11}
    obtain ⟨b, t, hbt⟩ := swv_enc_ne (r := r2) (rows := [])
    have h3 := swv_ex_addL s2 r2 [] (by simp [s2, enc, ic]) (hsep r2 (by simp))
    have h3' := swv_ex_pk (cE := .halt false) (b := b) (s := t) (by simpa [s2, s1] using hbt) h3
    have h4 := swv_ex_pk_nil (cE := .halt false) (c := swv_addW)
      (σ := {s2 with Q := [], AL := sv_addL false s2.AL (sv_bits r2)}.st) (by simp)
      (ExecLe.halt false _)
    have b1 := hn r1 (by simp)
    have b2 := hn r2 (by simp)
    refine (h1.seq_norm (h2.seq_norm (h3'.seq_norm (ExecLe.seq_halt h4)))).cast rfl ?_
    simp only [s2, s1, swv_G]; omega
  · simp at hr; omega

theorem swv_pass_F (R : Str) (c : ℕ) (AL AW : Str) (r0 : List SatSym)
    (rest : List (List SatSym)) (h : R.headD false = false) :
    swv_pass R c AL AW (r0 :: rest) = swv_pass R.tail c AL AW (rest.drop 3) := by
  rw [swv_pass.eq_def]; simp only [h, Bool.false_eq_true, if_false]

theorem swv_pop0F {c1 c2 : Cmd} (s : swv_S) (h : s.R.headD false = false) {r : Res} {T : ℕ}
    (hx : ExecLe c1 {s with R := s.R.tail}.st r T) : ExecLe (.pop 0 c1 c1 c2) s.st r (T + 1) := by
  rcases hR : s.R with _ | ⟨b, R'⟩
  · have e : {s with R := s.R.tail} = s := by cases s; simp_all
    rw [e] at hx
    exact ExecLe.pop_nil (by simp [hR]) hx
  · rw [hR] at h
    simp only [List.headD_cons] at h
    subst h
    refine ExecLe.pop_cons (b := false) (s := R') (by simp [hR]) ?_
    rw [swv_u0]; simpa [hR] using hx

theorem swv_pres_sN (s : swv_S) (R Q : Str) (c : ℕ) (AL AW : Str) (x) :
    swv_pres (swv_sN s R Q c AL AW) x = swv_pres s x := by
  cases x <;> rfl

theorem swv_pres_RQ (s : swv_S) (R Q : Str) (x) :
    swv_pres {s with R := R, Q := Q} x = swv_pres s x := by
  cases x <;> rfl

/-- One pass (by induction on a bound `m` of the number of rows). -/
theorem swv_ex_passM (n : ℕ) : ∀ (m : ℕ) (rows : List (List SatSym)) (s : swv_S) (c : ℕ),
    rows.length < m → swv_Inv s → s.U = [] → s.V = [] → s.Q = enc rows → s.C = List.replicate c true →
    (∀ r ∈ rows, sep ∉ r) → (∀ r ∈ rows, r.length + s.R.length ≤ n) →
    s.AL.length + s.R.length ≤ n → s.AW.length + s.R.length ≤ n → c ≤ n →
    ExecLe swv_passC s.st (swv_pres s (swv_pass s.R c s.AL s.AW rows))
      ((rows.length + 1) * swv_G n)
  | 0, rows, s, c, hm, _, _, _, _, _, _, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, [], s, c, _, _, _, _, hQ, hc, _, _, _, _, _ => by
    have h := swv_ex_pk_nil (cE := .brk) (c := .pop 0 swv_unsel swv_unsel swv_selC) (σ := s.st)
      (by simp [hQ, enc]) (ExecLe.brk _)
    refine (ExecLe.loop_brk h).cast ?_ (by simp [swv_G] <;> omega)
    rw [swv_pass]
    simp only [swv_pres]
    congr 1; cases s; simp_all [enc, swv_sN]
  | m + 1, r0 :: rest, s, c, hm, hi, hU, hV, hQ, hc, hsep, hn, hAL, hAW, hcn => by
    obtain ⟨b, t, hbt⟩ := swv_enc_ne (r := r0) (rows := rest)
    have hQ' : s.st 3 = b :: t := by simp [hQ, hbt]
    have hn' : ∀ r ∈ r0 :: rest, r.length ≤ n := fun r h => by have := hn r h; omega
    have ihU : ∀ R' : Str, R'.length ≤ s.R.length →
        ExecLe swv_passC {s with R := R', Q := enc (rest.drop 3)}.st
          (swv_pres s (swv_pass R' c s.AL s.AW (rest.drop 3)))
          (((rest.drop 3).length + 1) * swv_G n) := by
      intro R' hR'
      have := swv_ex_passM n m (rest.drop 3) {s with R := R', Q := enc (rest.drop 3)} c
        (by simp at hm ⊢; omega)
        ⟨hi.X, hi.Y, hi.F, hi.Tm⟩ hU hV rfl hc
        (fun r h => hsep r (List.mem_cons_of_mem _ (List.mem_of_mem_drop h)))
        (fun r h => by have := hn r (List.mem_cons_of_mem _ (List.mem_of_mem_drop h)); simp; omega)
        (by simp; omega) (by simp; omega) hcn
      exact this
    have hlen : (rest.drop 3).length + 1 ≤ rest.length + 1 := by simp
    have hcost : ∀ T, T ≤ 12 * n + 12 + 3 →
        T + 2 + ((rest.drop 3).length + 1) * swv_G n ≤ ((r0 :: rest).length + 1) * swv_G n := by
      intro T hT
      have : ((rest.drop 3).length + 1) * swv_G n ≤ (rest.length + 1) * swv_G n :=
        Nat.mul_le_mul_right _ hlen
      simp only [List.length_cons, swv_G] at *
      nlinarith
    cases hb0 : s.R.headD false
    · -- unselected
      have hu := swv_ex_unsel {s with R := s.R.tail} n r0 rest hQ hsep hn'
      have hb : ExecLe swv_grp s.st (.norm {s with R := s.R.tail, Q := enc (rest.drop 3)}.st)
          (12 * n + 12 + 1 + 2) := swv_ex_pk hQ' (swv_pop0F s hb0 hu)
      have ih := ihU s.R.tail (by simp)
      refine (ExecLe.loop_norm hb ih).cast ?_ (hcost _ (by omega))
      rw [swv_pass_F _ _ _ _ _ _ hb0]
    obtain ⟨R', hR⟩ : ∃ R', s.R = true :: R' := by
      rcases h : s.R with _ | ⟨_ | _, R'⟩ <;> simp_all
    · -- bit true
      have hR1 : 1 ≤ s.R.length := by simp [hR]
      rcases rest with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, E⟩⟩⟩
      · have hsem : swv_pass (true :: R') c s.AL s.AW [r0] = none := by rw [swv_pass.eq_def]; simp
        have h := swv_ex_selS {s with R := R'} r0 [] (by simp) hQ hsep n hn'
          (by simp; omega)
        have hb : ExecLe swv_grp s.st (.halt false) (swv_G n + 1 + 2) :=
          swv_ex_pk hQ' (ExecLe.pop_cons (b := true) (s := R') (by simp [hR])
            (by rw [swv_u0]; exact h))
        rw [hR, hsem]
        exact (ExecLe.loop_halt hb).cast rfl (by simp [swv_G]; omega)
      · have hsem : swv_pass (true :: R') c s.AL s.AW [r0, r1] = none := by
          rw [swv_pass.eq_def]; simp
        have h := swv_ex_selS {s with R := R'} r0 [r1] (by simp) hQ hsep n hn'
          (by simp; omega)
        have hb : ExecLe swv_grp s.st (.halt false) (swv_G n + 1 + 2) :=
          swv_ex_pk hQ' (ExecLe.pop_cons (b := true) (s := R') (by simp [hR])
            (by rw [swv_u0]; exact h))
        rw [hR, hsem]
        exact (ExecLe.loop_halt hb).cast rfl (by simp [swv_G]; omega)
      · have hsem : swv_pass (true :: R') c s.AL s.AW [r0, r1, r2] = none := by
          rw [swv_pass.eq_def]; simp
        have h := swv_ex_selS {s with R := R'} r0 [r1, r2] (by simp) hQ hsep n hn'
          (by simp; omega)
        have hb : ExecLe swv_grp s.st (.halt false) (swv_G n + 1 + 2) :=
          swv_ex_pk hQ' (ExecLe.pop_cons (b := true) (s := R') (by simp [hR])
            (by rw [swv_u0]; exact h))
        rw [hR, hsem]
        exact (ExecLe.loop_halt hb).cast rfl (by simp [swv_G]; omega)
      · have h := swv_ex_sel4 {s with R := R'} ⟨hi.X, hi.Y, hi.F, hi.Tm⟩ hU hV c hc
          r0 r1 r2 r3 E hQ hsep
        have b0 := hn' r0 (by simp)
        have b1 := hn' r1 (by simp)
        have b2 := hn' r2 (by simp)
        have b3 := hn' r3 (by simp)
        have b2' := hn r2 (by simp)
        have b3' := hn r3 (by simp)
        have hb := (swv_ex_pk (cE := .brk) hQ' (ExecLe.pop_cons (k := 0) (cn := swv_unsel) (cf := swv_unsel) (ct := swv_selC)
          (b := true) (s := R') (by simp [hR]) (by rw [swv_u0]; exact h))).mono
          (T' := swv_G n) (by
            simp only [swv_G]
            have : s.AL.length + 1 ≤ n := by omega
            have : s.AW.length + 1 ≤ n := by omega
            omega)
        have hEl : E.length + 1 + 1 ≤ (r0 :: r1 :: r2 :: r3 :: E).length + 1 := by simp
        have hcE : swv_G n + (E.length + 1) * swv_G n ≤
            ((r0 :: r1 :: r2 :: r3 :: E).length + 1) * swv_G n := by
          have := Nat.mul_le_mul_right (swv_G n) hEl
          rw [add_mul, one_mul] at this; omega
        have lAL := swv_addL_len false s.AL (sv_bits r2)
        have lAW := swv_addL_len false s.AW (sv_bits r3)
        simp only [sv_bits, List.length_map] at lAL lAW
        have hRl : R'.length + 1 = s.R.length := by simp [hR]
        -- the continuation from the vertex `c'`
        have hcont : ∀ c' : ℕ, c' ≤ n →
            ExecLe swv_passC (swv_sN s R' (enc E) c' (sv_addL false s.AL (sv_bits r2))
                (sv_addL false s.AW (sv_bits r3))).st
              (swv_pres s (swv_pass R' c' (sv_addL false s.AL (sv_bits r2))
                (sv_addL false s.AW (sv_bits r3)) E)) ((E.length + 1) * swv_G n) := by
          intro c' hc'
          have := swv_ex_passM n m E (swv_sN s R' (enc E) c' (sv_addL false s.AL (sv_bits r2))
                (sv_addL false s.AW (sv_bits r3))) c' (by simp at hm; omega)
            ⟨hi.X, hi.Y, hi.F, hi.Tm⟩ hU hV rfl rfl
            (fun r h => hsep r (by simp [h]))
            (fun r h => by have := hn r (by simp [h]); simp [swv_sN]; omega)
            (by simp [swv_sN, sv_bits]; omega) (by simp [swv_sN, sv_bits]; omega) hc'
          exact this.cast (by rw [swv_pres_sN]; rfl) le_rfl
        by_cases h0 : r0.length = c
        · have hsem : swv_pass (true :: R') c s.AL s.AW (r0 :: r1 :: r2 :: r3 :: E) =
              swv_pass R' r1.length (sv_addL false s.AL (sv_bits r2))
                (sv_addL false s.AW (sv_bits r3)) E := by
            rw [swv_pass.eq_def]; simp [h0]
          rw [swv_vres, if_pos h0] at hb
          have ih := hcont r1.length b1
          rw [hR, hsem]
          refine (ExecLe.loop_norm (hb.cast ?_ le_rfl) ih).cast rfl hcE
          congr 1; cases s; simp only [swv_sN] at *; subst hU; subst hV; rfl
        · by_cases h1 : r1.length = c
          · have hsem : swv_pass (true :: R') c s.AL s.AW (r0 :: r1 :: r2 :: r3 :: E) =
                swv_pass R' r0.length (sv_addL false s.AL (sv_bits r2))
                  (sv_addL false s.AW (sv_bits r3)) E := by
              rw [swv_pass.eq_def]; simp [h0, h1]
            rw [swv_vres, if_neg h0, if_pos h1] at hb
            have ih := hcont r0.length b0
            rw [hR, hsem]
            refine (ExecLe.loop_norm (hb.cast ?_ le_rfl) ih).cast rfl hcE
            congr 1; cases s; simp only [swv_sN] at *; subst hU; subst hV; rfl
          · have hsem : swv_pass (true :: R') c s.AL s.AW (r0 :: r1 :: r2 :: r3 :: E) = none := by
              rw [swv_pass.eq_def]; simp [h0, h1]
            rw [swv_vres, if_neg h0, if_neg h1] at hb
            rw [hR, hsem]
            exact (ExecLe.loop_halt hb).cast rfl (by simp [swv_G] <;> nlinarith)

/-- One pass. -/
theorem swv_ex_pass (n : ℕ) (rows : List (List SatSym)) (s : swv_S) (c : ℕ)
    (hi : swv_Inv s) (hU : s.U = []) (hV : s.V = []) (hQ : s.Q = enc rows)
    (hc : s.C = List.replicate c true) (hsep : ∀ r ∈ rows, sep ∉ r)
    (hn : ∀ r ∈ rows, r.length + s.R.length ≤ n) (hAL : s.AL.length + s.R.length ≤ n)
    (hAW : s.AW.length + s.R.length ≤ n) (hcn : c ≤ n) :
    ExecLe swv_passC s.st (swv_pres s (swv_pass s.R c s.AL s.AW rows))
      ((rows.length + 1) * swv_G n) :=
  swv_ex_passM n (rows.length + 1) rows s c (by omega) hi hU hV hQ hc hsep hn hAL hAW hcn

end Pnp.Karp.ShortWt
