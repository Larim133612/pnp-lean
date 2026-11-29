import Pnp.Karp.ShortWtVerE

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP: the checking relation

* walks `swv_Wk E σ π` (vertices `σ`, edges `π`), concatenation, shortcutting to a path
  (`swv_shortcut`), and the index form used by `SWLang` (`swv_Wk_iff`);
* soundness: a successful run of the passes gives a walk with the computed sums
  (`swv_outer_sound`);
* completeness: the certificate `swv_cert E π` (per edge `e` a pass with the single bit at the
  group of `e`) makes the passes follow the path (`swv_outer_complete`);
* `swv_swLang_iff`: `SWLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ swv_res w y`.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack

/-! ## Edges of a list of rows -/

section Edges
variable (r0 r1 r2 r3 : List SatSym) (E : List (List SatSym))

theorem swv_eF_zero (j : ℕ) (hj : j < 4) :
    eF (r0 :: r1 :: r2 :: r3 :: E) 0 j = [r0, r1, r2, r3].getD j [] := by
  interval_cases j <;> rfl

theorem swv_eF_succ (e j : ℕ) : eF (r0 :: r1 :: r2 :: r3 :: E) (e + 1) j = eF E e j := by
  simp only [eF, show 4 * (e + 1) + j = 4 * e + j + 1 + 1 + 1 + 1 by ring, List.getD_cons_succ]

theorem swv_nE_cons : nE (r0 :: r1 :: r2 :: r3 :: E) = nE E + 1 := by
  simp only [nE, List.length_cons]; omega

theorem swv_Joins_succ (e a b : ℕ) :
    Joins (r0 :: r1 :: r2 :: r3 :: E) (e + 1) a b ↔ Joins E e a b := by
  simp only [Joins, swv_eF_succ]

theorem swv_eL_succ (e : ℕ) : eL (r0 :: r1 :: r2 :: r3 :: E) (e + 1) = eL E e := by
  simp only [eL, swv_eF_succ]

theorem swv_eW_succ (e : ℕ) : eW (r0 :: r1 :: r2 :: r3 :: E) (e + 1) = eW E e := by
  simp only [eW, swv_eF_succ]

end Edges

theorem swv_nE_short (r0 : List SatSym) (rest : List (List SatSym)) (h : rest.length < 3) :
    nE (r0 :: rest) = 0 := by
  simp only [nE, List.length_cons]; omega

/-! ## Walks -/

/-- A walk with the vertices `σ` and the edges `π`. -/
def swv_Wk (E : List (List SatSym)) : List ℕ → List ℕ → Prop
  | [_], [] => True
  | a :: b :: σ, e :: π => e < nE E ∧ Joins E e a b ∧ swv_Wk E (b :: σ) π
  | _, _ => False

theorem swv_Wk_cons {E : List (List SatSym)} {a b : ℕ} {σ : List ℕ} {e : ℕ} {π : List ℕ} :
    swv_Wk E (a :: b :: σ) (e :: π) ↔ e < nE E ∧ Joins E e a b ∧ swv_Wk E (b :: σ) π :=
  Iff.rfl

theorem swv_Wk_ne {E : List (List SatSym)} : ∀ {σ π : List ℕ}, swv_Wk E σ π → σ ≠ []
  | [], _, h => by simp [swv_Wk] at h
  | _ :: _, _, _ => List.cons_ne_nil _ _

theorem swv_Wk_nil {E : List (List SatSym)} {σ : List ℕ} (h : swv_Wk E σ []) :
    ∃ a, σ = [a] := by
  rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩
  · simp [swv_Wk] at h
  · exact ⟨a, rfl⟩
  · simp [swv_Wk] at h

theorem swv_Wk_append {E : List (List SatSym)} {v : ℕ} {σ₂ π₂ : List ℕ}
    (h₂ : swv_Wk E (v :: σ₂) π₂) : ∀ {σ₁ π₁ : List ℕ}, swv_Wk E σ₁ π₁ →
    σ₁.getLast? = some v → swv_Wk E (σ₁ ++ σ₂) (π₁ ++ π₂)
  | [a], [], _, hl => by simp at hl; subst hl; simpa using h₂
  | a :: b :: σ, e :: π, h, hl => by
    obtain ⟨he, hj, h'⟩ := h
    have ih := swv_Wk_append h₂ h' (by simpa using hl)
    exact ⟨he, hj, by simpa using ih⟩
  | [], _, h, _ => by simp [swv_Wk] at h
  | [_], _ :: _, h, _ => by simp [swv_Wk] at h
  | _ :: _ :: _, [], h, _ => by simp [swv_Wk] at h

theorem swv_Wk_shift (r0 r1 r2 r3 : List SatSym) {E : List (List SatSym)} :
    ∀ {σ π : List ℕ}, swv_Wk E σ π →
    swv_Wk (r0 :: r1 :: r2 :: r3 :: E) σ (π.map (· + 1))
  | [_], [], _ => trivial
  | a :: b :: σ, e :: π, h => by
    obtain ⟨he, hj, h'⟩ := h
    exact ⟨by rw [swv_nE_cons]; dsimp only; omega, (swv_Joins_succ _ _ _ _ _ _ _ _).2 hj,
      swv_Wk_shift r0 r1 r2 r3 h'⟩
  | [], _, h => by simp [swv_Wk] at h
  | [_], _ :: _, h => by simp [swv_Wk] at h
  | _ :: _ :: _, [], h => by simp [swv_Wk] at h

/-- The index form of walks. -/
theorem swv_Wk_iff (E : List (List SatSym)) : ∀ (σ π : List ℕ),
    swv_Wk E σ π ↔ σ.length = π.length + 1 ∧ (∀ e ∈ π, e < nE E) ∧
      ∀ i < π.length, Joins E (π.getD i 0) (σ.getD i 0) (σ.getD (i + 1) 0)
  | [], π => by simp [swv_Wk]
  | [a], [] => by simp [swv_Wk]
  | [a], e :: π => by simp [swv_Wk]
  | a :: b :: σ, [] => by simp [swv_Wk]
  | a :: b :: σ, e :: π => by
    rw [swv_Wk_cons, swv_Wk_iff E (b :: σ) π]
    constructor
    · rintro ⟨he, hj, hl, hπ, hJ⟩
      refine ⟨by simp at hl ⊢; omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact he
        · exact hπ x hx
      · intro i hi
        rcases i with _ | i
        · simpa using hj
        · simpa using hJ i (by simp at hi; omega)
    · rintro ⟨hl, hπ, hJ⟩
      refine ⟨hπ e (by simp), by simpa using hJ 0 (by simp), by simp at hl ⊢; omega,
        fun x hx => hπ x (by simp [hx]), fun i hi => ?_⟩
      simpa using hJ (i + 1) (by simp; omega)

/-! ## Shortcutting -/

theorem swv_Wk_suffix {E : List (List SatSym)} {x : ℕ} : ∀ {σ π : List ℕ}, swv_Wk E σ π →
    x ∈ σ → ∃ σ₂ π₂, swv_Wk E (x :: σ₂) π₂ ∧ (x :: σ₂) <:+ σ ∧ π₂ <:+ π
  | [a], [], _, hx => by
    simp at hx; subst hx
    exact ⟨[], [], trivial, List.suffix_refl _, List.suffix_refl _⟩
  | a :: b :: σ, e :: π, h, hx => by
    by_cases hxa : x = a
    · subst hxa
      exact ⟨b :: σ, e :: π, h, List.suffix_refl _, List.suffix_refl _⟩
    · have hx' : x ∈ b :: σ := by simpa [hxa] using hx
      obtain ⟨σ₂, π₂, hw, hs, hp⟩ := swv_Wk_suffix h.2.2 hx'
      exact ⟨σ₂, π₂, hw, hs.trans (List.suffix_cons _ _), hp.trans (List.suffix_cons _ _)⟩
  | [], _, h, _ => by simp [swv_Wk] at h
  | [_], _ :: _, h, _ => by simp [swv_Wk] at h
  | _ :: _ :: _, [], h, _ => by simp [swv_Wk] at h

theorem swv_getLast?_suffix {l₁ l₂ : List ℕ} (h : l₁ <:+ l₂) (hne : l₁ ≠ []) :
    l₁.getLast? = l₂.getLast? := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getLast?_append]
  cases hl : l₁.getLast? with
  | none => simp at hl; exact absurd hl hne
  | some v => simp

/-- A walk can be shortened to a path with the same ends and a sublist of the edges. -/
theorem swv_shortcut {E : List (List SatSym)} : ∀ {σ π : List ℕ}, swv_Wk E σ π →
    ∃ σ' π', swv_Wk E σ' π' ∧ σ'.Nodup ∧ σ'.head? = σ.head? ∧ σ'.getLast? = σ.getLast? ∧
      π'.Sublist π
  | [a], [], h => ⟨[a], [], h, by simp, rfl, rfl, List.Sublist.refl _⟩
  | a :: b :: σ, e :: π, h => by
    obtain ⟨he, hj, h'⟩ := h
    obtain ⟨σ₁, π₁, hw, hnd, hh, hl, hs⟩ := swv_shortcut h'
    obtain ⟨τ, rfl⟩ : ∃ τ, σ₁ = b :: τ := by
      rcases σ₁ with _ | ⟨c, τ⟩
      · simp at hh
      · simp at hh; exact ⟨τ, by rw [hh]⟩
    by_cases ha : a ∈ b :: τ
    · obtain ⟨σ₂, π₂, hw₂, hsuf, hpsuf⟩ := swv_Wk_suffix hw ha
      refine ⟨a :: σ₂, π₂, hw₂, hsuf.sublist.nodup hnd, rfl, ?_, ?_⟩
      · rw [swv_getLast?_suffix hsuf (List.cons_ne_nil _ _), hl]; simp
      · exact (hpsuf.sublist.trans hs).trans (List.sublist_cons_self _ _)
    · refine ⟨a :: b :: τ, e :: π₁, ⟨he, hj, hw⟩, List.nodup_cons.2 ⟨ha, hnd⟩, rfl, ?_,
        hs.cons_cons _⟩
      simpa using hl
  | [], _, h => by simp [swv_Wk] at h
  | [_], _ :: _, h => by simp [swv_Wk] at h
  | _ :: _ :: _, [], h => by simp [swv_Wk] at h

/-! ## Soundness -/

theorem swv_bval_add (A : Str) (r : List SatSym) :
    sv_bval (sv_addL false A (sv_bits r)) = sv_bval A + bv r := by
  rw [sv_bval_addL, sv_bval_bits]; simp

theorem swv_pass_soundM : ∀ (m : ℕ) (rows : List (List SatSym)) (R : Str) (c : ℕ)
    (AL AW R' : Str) (c' : ℕ) (AL' AW' : Str), rows.length < m →
    swv_pass R c AL AW rows = some (R', c', AL', AW') →
    ∃ σ π, σ.head? = some c ∧ σ.getLast? = some c' ∧ swv_Wk rows σ π ∧
      sv_bval AL' = sv_bval AL + (π.map (eL rows)).sum ∧
      sv_bval AW' = sv_bval AW + (π.map (eW rows)).sum
  | 0, _, _, _, _, _, _, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, [], R, c, AL, AW, R', c', AL', AW', _, h => by
    rw [swv_pass.eq_def] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact ⟨[c], [], rfl, rfl, trivial, by simp, by simp⟩
  | m + 1, r0 :: rest, R, c, AL, AW, R', c', AL', AW', hm, h => by
    cases hb : R.headD false
    · rw [swv_pass_F _ _ _ _ _ _ hb] at h
      rcases rest with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, E⟩⟩⟩
      all_goals try
        (simp only [List.drop_nil, List.drop_succ_cons] at h
         rw [swv_pass.eq_def] at h
         simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl, rfl, rfl⟩ := h
         exact ⟨[c], [], rfl, rfl, trivial, by simp, by simp⟩)
      simp only [List.drop_succ_cons, List.drop_zero] at h
      obtain ⟨σ, π, hh, hl, hw, hL, hW⟩ := swv_pass_soundM m E _ _ _ _ _ _ _ _
        (by simp at hm; omega) h
      refine ⟨σ, π.map (· + 1), hh, hl, swv_Wk_shift r0 r1 r2 r3 hw, ?_, ?_⟩
      · rw [hL, List.map_map]; congr 2
      · rw [hW, List.map_map]; congr 2
    · obtain ⟨R0, rfl⟩ : ∃ R0, R = true :: R0 := by
        rcases R with _ | ⟨_ | _, R0⟩ <;> simp_all
      rcases rest with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, E⟩⟩⟩
      · rw [swv_pass.eq_def] at h; simp at h
      · rw [swv_pass.eq_def] at h; simp at h
      · rw [swv_pass.eq_def] at h; simp at h
      have key : ∀ d : ℕ, Joins (r0 :: r1 :: r2 :: r3 :: E) 0 c d →
          swv_pass R0 d (sv_addL false AL (sv_bits r2)) (sv_addL false AW (sv_bits r3)) E =
            some (R', c', AL', AW') →
          ∃ σ π, σ.head? = some c ∧ σ.getLast? = some c' ∧
            swv_Wk (r0 :: r1 :: r2 :: r3 :: E) σ π ∧
            sv_bval AL' = sv_bval AL + (π.map (eL (r0 :: r1 :: r2 :: r3 :: E))).sum ∧
            sv_bval AW' = sv_bval AW + (π.map (eW (r0 :: r1 :: r2 :: r3 :: E))).sum := by
        intro d hJ h'
        obtain ⟨σ, π, hh, hl, hw, hL, hW⟩ := swv_pass_soundM m E _ _ _ _ _ _ _ _
          (by simp at hm; omega) h'
        obtain ⟨τ, rfl⟩ : ∃ τ, σ = d :: τ := by
          rcases σ with _ | ⟨x, τ⟩
          · simp at hh
          · simp at hh; exact ⟨τ, by rw [hh]⟩
        refine ⟨c :: d :: τ, 0 :: π.map (· + 1), rfl, by simpa using hl,
          ⟨by rw [swv_nE_cons]; omega, hJ, swv_Wk_shift r0 r1 r2 r3 hw⟩, ?_, ?_⟩
        · rw [hL, swv_bval_add]
          simp only [List.map_cons, List.sum_cons, List.map_map]
          have : (π.map (eL (r0 :: r1 :: r2 :: r3 :: E) ∘ (· + 1))) = π.map (eL E) :=
            List.map_congr_left (fun e _ => swv_eL_succ r0 r1 r2 r3 E e)
          rw [this]; simp [eL, eF]; ring
        · rw [hW, swv_bval_add]
          simp only [List.map_cons, List.sum_cons, List.map_map]
          have : (π.map (eW (r0 :: r1 :: r2 :: r3 :: E) ∘ (· + 1))) = π.map (eW E) :=
            List.map_congr_left (fun e _ => swv_eW_succ r0 r1 r2 r3 E e)
          rw [this]; simp [eW, eF]; ring
      by_cases h0 : r0.length = c
      · rw [swv_pass.eq_def] at h
        simp only [List.headD_cons, if_true, h0, List.tail_cons] at h
        exact key _ (Or.inl ⟨by simp [eF, h0], by simp [eF]⟩) h
      · by_cases h1 : r1.length = c
        · rw [swv_pass.eq_def] at h
          simp only [List.headD_cons, if_true, h0, h1, if_false, List.tail_cons] at h
          exact key _ (Or.inr ⟨by simp [eF], by simp [eF, h1]⟩) h
        · rw [swv_pass.eq_def] at h; simp [h0, h1] at h

theorem swv_outer_sound (E : List (List SatSym)) : ∀ (f : ℕ) (R : Str) (c : ℕ)
    (AL AW R' : Str) (c' : ℕ) (AL' AW' : Str),
    swv_outer E f R c AL AW = some (R', c', AL', AW') →
    ∃ σ π, σ.head? = some c ∧ σ.getLast? = some c' ∧ swv_Wk E σ π ∧
      sv_bval AL' = sv_bval AL + (π.map (eL E)).sum ∧
      sv_bval AW' = sv_bval AW + (π.map (eW E)).sum
  | 0, R, c, AL, AW, R', c', AL', AW', h => by
    simp only [swv_outer, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact ⟨[c], [], rfl, rfl, trivial, by simp, by simp⟩
  | f + 1, R, c, AL, AW, R', c', AL', AW', h => by
    rcases R with _ | ⟨_ | _, R0⟩
    all_goals try
      (simp only [swv_outer, Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl, rfl, rfl⟩ := h
       exact ⟨[c], [], rfl, rfl, trivial, by simp, by simp⟩)
    simp only [swv_outer] at h
    cases hx : swv_pass R0 c AL AW E with
    | none => rw [hx] at h; simp at h
    | some x =>
      obtain ⟨R1, c1, AL1, AW1⟩ := x
      rw [hx] at h
      obtain ⟨σ₁, π₁, hh₁, hl₁, hw₁, hL₁, hW₁⟩ :=
        swv_pass_soundM (E.length + 1) E _ _ _ _ _ _ _ _ (by omega) hx
      obtain ⟨σ₂, π₂, hh₂, hl₂, hw₂, hL₂, hW₂⟩ := swv_outer_sound E f _ _ _ _ _ _ _ _ h
      obtain ⟨τ, rfl⟩ : ∃ τ, σ₂ = c1 :: τ := by
        rcases σ₂ with _ | ⟨x, τ⟩
        · simp at hh₂
        · simp at hh₂; exact ⟨τ, by rw [hh₂]⟩
      refine ⟨σ₁ ++ τ, π₁ ++ π₂, ?_, ?_, swv_Wk_append hw₂ hw₁ hl₁, ?_, ?_⟩
      · obtain ⟨a, σ', rfl⟩ := List.exists_cons_of_ne_nil (swv_Wk_ne hw₁)
        simpa using hh₁
      · rcases τ with _ | ⟨x, τ⟩
        · simp at hl₂; rw [List.append_nil, hl₁, hl₂]
        · rw [List.getLast?_append]; simp at hl₂ ⊢; rw [hl₂]
      · rw [hL₂, hL₁]; simp; ring
      · rw [hW₂, hW₁]; simp; ring

/-! ## Completeness -/

/-- The successor of an edge index in the next group. -/
def swv_dec : Option ℕ → Option ℕ
  | some (e + 1) => some e
  | _ => none

/-- The pass bits that select the edge `o` (or none). -/
def swv_blk : List (List SatSym) → Option ℕ → Str
  | [], _ => []
  | _ :: rest, o => (o == some 0) :: swv_blk (rest.drop 3) (swv_dec o)
termination_by rows => rows.length
decreasing_by all_goals (simp_wf; try omega)

/-- The number of group starts. -/
def swv_ng : List (List SatSym) → ℕ
  | [] => 0
  | _ :: rest => swv_ng (rest.drop 3) + 1
termination_by rows => rows.length
decreasing_by all_goals (simp_wf; try omega)

theorem swv_blk_lengthM : ∀ (m : ℕ) (rows : List (List SatSym)) (o : Option ℕ),
    rows.length < m → (swv_blk rows o).length = swv_ng rows ∧ 4 * swv_ng rows ≤ rows.length + 3
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | m + 1, [], o, _ => by rw [swv_blk.eq_def, swv_ng.eq_def]; simp
  | m + 1, r :: rest, o, hm => by
    have ih := swv_blk_lengthM m (rest.drop 3) (swv_dec o) (by simp at hm ⊢; omega)
    rw [swv_blk.eq_def, swv_ng.eq_def]
    simp only [List.length_cons, ih.1, true_and]
    have := ih.2
    simp only [List.length_drop] at this
    omega

theorem swv_blk_none : ∀ (m : ℕ) (rows : List (List SatSym)) (R : Str) (c : ℕ) (AL AW : Str),
    rows.length < m → swv_pass (swv_blk rows none ++ R) c AL AW rows = some (R, c, AL, AW)
  | 0, _, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | m + 1, [], R, c, AL, AW, _ => by rw [swv_blk.eq_def, swv_pass.eq_def]; simp
  | m + 1, r :: rest, R, c, AL, AW, hm => by
    rw [swv_blk.eq_def]
    simp only [List.cons_append]
    rw [swv_pass_F _ _ _ _ _ _ (by simp)]
    exact swv_blk_none m (rest.drop 3) R c AL AW (by simp at hm ⊢; omega)

theorem swv_blk_some : ∀ (m : ℕ) (rows : List (List SatSym)) (R : Str) (c d e : ℕ)
    (AL AW : Str), rows.length < m → e < nE rows → Joins rows e c d →
    swv_pass (swv_blk rows (some e) ++ R) c AL AW rows =
      some (R, d, sv_addL false AL (sv_bits (eF rows e 2)),
        sv_addL false AW (sv_bits (eF rows e 3)))
  | 0, _, _, _, _, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, [], R, c, d, e, AL, AW, _, he, _ => by simp [nE] at he
  | m + 1, r0 :: rest, R, c, d, e, AL, AW, hm, he, hJ => by
    rcases rest with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, E⟩⟩⟩
    · rw [swv_nE_short _ _ (by simp)] at he; omega
    · rw [swv_nE_short _ _ (by simp)] at he; omega
    · rw [swv_nE_short _ _ (by simp)] at he; omega
    rcases e with _ | e
    · -- the selected group
      rw [swv_blk.eq_def]
      simp only [List.cons_append, beq_self_eq_true, List.drop_succ_cons, List.drop_zero]
      have hn := swv_blk_none m E R
      unfold Joins at hJ
      simp only [eF, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at hJ
      by_cases h0 : r0.length = c
      · have hd : r1.length = d := by rcases hJ with ⟨_, h⟩ | ⟨h1, h2⟩ <;> omega
        rw [swv_pass.eq_def]
        simp only [List.headD_cons, if_true, h0, List.tail_cons]
        rw [show swv_dec (some 0) = none from rfl, hn _ _ _ (by simp at hm; omega), hd]
        simp [eF]
      · have h1 : r1.length = c := by rcases hJ with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
        have hd : r0.length = d := by rcases hJ with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        rw [swv_pass.eq_def]
        simp only [List.headD_cons, if_true, h0, h1, if_false, List.tail_cons]
        rw [show swv_dec (some 0) = none from rfl, hn _ _ _ (by simp at hm; omega), hd]
        simp [eF]
    · rw [swv_blk.eq_def]
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, swv_dec]
      rw [swv_pass_F _ _ _ _ _ _ (by simp)]
      simp only [List.tail_cons, List.drop_succ_cons, List.drop_zero]
      rw [swv_nE_cons] at he
      rw [swv_blk_some m E R c d e AL AW (by simp at hm; omega) (by omega)
        ((swv_Joins_succ _ _ _ _ _ _ _ _).1 hJ), swv_eF_succ, swv_eF_succ]

/-- The certificate of the edge sequence `π`. -/
def swv_cert (E : List (List SatSym)) (π : List ℕ) : Str :=
  π.flatMap (fun e => true :: swv_blk E (some e))

theorem swv_outer_complete (E : List (List SatSym)) : ∀ (π σ : List ℕ) (c : ℕ) (AL AW : Str)
    (f : ℕ), swv_Wk E σ π → σ.head? = some c → π.length ≤ f →
    ∃ c' AL' AW', σ.getLast? = some c' ∧
      swv_outer E f (swv_cert E π) c AL AW = some ([], c', AL', AW') ∧
      sv_bval AL' = sv_bval AL + (π.map (eL E)).sum ∧
      sv_bval AW' = sv_bval AW + (π.map (eW E)).sum
  | [], σ, c, AL, AW, f, hw, hh, _ => by
    obtain ⟨a, rfl⟩ := swv_Wk_nil hw
    simp at hh; subst hh
    refine ⟨a, AL, AW, rfl, ?_, by simp, by simp⟩
    rcases f with _ | f <;> rfl
  | e :: π, σ, c, AL, AW, f, hw, hh, hf => by
    rcases σ with _ | ⟨a, _ | ⟨b, τ⟩⟩
    · simp [swv_Wk] at hw
    · simp [swv_Wk] at hw
    simp at hh; subst hh
    obtain ⟨he, hJ, hw'⟩ := hw
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    obtain ⟨c', AL', AW', hl, ho, hL, hW⟩ := swv_outer_complete E π (b :: τ) b
      (sv_addL false AL (sv_bits (eF E e 2))) (sv_addL false AW (sv_bits (eF E e 3))) f hw'
      rfl (by simp at hf; omega)
    refine ⟨c', AL', AW', by simpa using hl, ?_, ?_, ?_⟩
    · simp only [swv_cert, List.flatMap_cons, List.cons_append, swv_outer]
      rw [swv_blk_some (E.length + 1) E _ a b e AL AW (by omega) he hJ]
      exact ho
    · rw [hL, swv_bval_add]; simp [eL]; ring
    · rw [hW, swv_bval_add]; simp [eW]; ring

theorem swv_cert_length (E : List (List SatSym)) (π : List ℕ) :
    (swv_cert E π).length = π.length * (swv_ng E + 1) := by
  unfold swv_cert
  induction π with
  | nil => simp
  | cons e π ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih,
      (swv_blk_lengthM (E.length + 1) E (some e) (by omega)).1]
    ring

/-! ## The checking relation -/

theorem swv_row_le (w : List SatSym) : ∀ r ∈ clauses w, r.length ≤ w.length := by
  intro r hr
  have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hr)
  have h2 := sum_length_le (clauses w)
  have h3 := length_trunc_le w
  unfold trunc at h3
  omega

theorem swv_swLang_iff (w : List SatSym) :
    SWLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ swv_res w y = true := by
  have hrow := swv_row_le w
  have hcl0 := length_clauses_le w
  rcases hcl : clauses w with _ | ⟨kr, _ | ⟨wr, _ | ⟨sr, _ | ⟨tr, E⟩⟩⟩⟩
  · unfold SWLang swv_res; rw [hcl]; simp
  · unfold SWLang swv_res; rw [hcl]; simp
  · unfold SWLang swv_res; rw [hcl]; simp
  · unfold SWLang swv_res; rw [hcl]; simp
  rw [hcl] at hrow hcl0
  have hres : ∀ y, swv_res w y = match swv_outer E y.length y sr.length [] [] with
      | none => false
      | some (_, c, AL, AW) =>
        decide (c = tr.length) && kv_leF true AL (sv_bits kr) && kv_leF true AW (sv_bits wr) := by
    intro y; unfold swv_res; rw [hcl]; rfl
  have hsw : SWLang w ↔ ∃ σ π : List ℕ, σ.length = π.length + 1 ∧ σ.Nodup ∧
      σ.head? = some sr.length ∧ σ.getLast? = some tr.length ∧ (∀ e ∈ π, e < nE E) ∧
      (∀ i < π.length, Joins E (π.getD i 0) (σ.getD i 0) (σ.getD (i + 1) 0)) ∧
      (π.map (eL E)).sum ≤ bv kr ∧ (π.map (eW E)).sum ≤ bv wr := by
    unfold SWLang; rw [hcl]
  rw [hsw]
  constructor
  · rintro ⟨σ, π, hl, hnd, hh, hlast, hπ, hJ, hL, hW⟩
    have hw := (swv_Wk_iff E σ π).2 ⟨hl, hπ, hJ⟩
    obtain ⟨c', AL', AW', hl', ho, hL', hW'⟩ := swv_outer_complete E π σ sr.length [] []
      (swv_cert E π).length hw hh (by rw [swv_cert_length]; nlinarith)
    refine ⟨swv_cert E π, ?_, ?_⟩
    · -- the length bound
      rw [swv_cert_length]
      have hng := (swv_blk_lengthM (E.length + 1) E none (by omega)).2
      -- the vertices are at most `|w|`
      have hv : ∀ x ∈ σ, x ≤ w.length := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rcases i with _ | i
        · have : σ.head? = some σ[0] := by
            rcases σ with _ | ⟨a, σ⟩
            · simp at hi
            · rfl
          rw [hh] at this; simp at this; rw [← this]
          exact hrow sr (by simp)
        · have hj := hJ i (by omega)
          have e1 : σ.getD (i + 1) 0 = σ[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
          rw [e1] at hj
          have hrE : ∀ e j, (eF E e j).length ≤ w.length := by
            intro e j
            unfold eF
            by_cases hk : 4 * e + j < E.length
            · rw [List.getD_eq_getElem _ _ hk]
              exact hrow _ (by simp [List.getElem_mem])
            · rw [List.getD_eq_default _ _ (by omega)]; simp
          rcases hj with ⟨_, h⟩ | ⟨h, _⟩
          · rw [← h]; exact hrE _ _
          · rw [← h]; exact hrE _ _
      have hsub : σ.toFinset ⊆ Finset.range (w.length + 1) := by
        intro x hx
        simp only [List.mem_toFinset] at hx
        simp only [Finset.mem_range]; have := hv x hx; omega
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
      have hπl : π.length ≤ w.length := by omega
      have hg : swv_ng E + 1 ≤ w.length := by simp at hcl0; omega
      rw [sq]
      exact Nat.mul_le_mul hπl hg
    · rw [hres, ho]
      rw [hlast] at hl'
      simp only [Option.some.injEq] at hl'
      subst hl'
      simp only [decide_true, Bool.true_and, Bool.and_eq_true, kv_le_iff, sv_bval_bits]
      simp only [sv_bval, zero_add] at hL' hW'
      omega
  · rintro ⟨y, -, hy⟩
    rw [hres] at hy
    cases hx : swv_outer E y.length y sr.length [] [] with
    | none => rw [hx] at hy; simp at hy
    | some x =>
      obtain ⟨R', c', AL', AW'⟩ := x
      rw [hx] at hy
      simp only [Bool.and_eq_true, decide_eq_true_eq, kv_le_iff, sv_bval_bits] at hy
      obtain ⟨⟨rfl, hL⟩, hW⟩ := hy
      obtain ⟨σ, π, hh, hl, hw, hL', hW'⟩ := swv_outer_sound E _ _ _ _ _ _ _ _ _ hx
      obtain ⟨σ', π', hw', hnd, hh', hl', hs⟩ := swv_shortcut hw
      obtain ⟨hlen, hπ, hJ⟩ := (swv_Wk_iff E σ' π').1 hw'
      simp only [sv_bval, zero_add] at hL' hW'
      refine ⟨σ', π', hlen, hnd, by rw [hh', hh], by rw [hl', hl], hπ, hJ, ?_, ?_⟩
      · have := (hs.map (eL E)).sum_le_sum (fun _ _ => Nat.zero_le _)
        omega
      · have := (hs.map (eW E)).sum_le_sum (fun _ _ => Nat.zero_le _)
        omega

end Pnp.Karp.ShortWt
