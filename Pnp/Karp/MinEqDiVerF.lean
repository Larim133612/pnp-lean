import Pnp.Karp.MinEqDiVerE

/-!
# MINIMUM EQUIVALENT DIGRAPH ∈ NP: the matrix of `B` and short certificates

* `mdv_bl_getD`, `mdv_rowsB_pos`, `mdv_rowsB_mask`: the entries of the matrix of `B`;
* `mdv_pp`: the list of the `pos` entries of a matrix (`mdv_pp_len`, `mdv_pp_mem`,
  `mdv_pp_nodup`);
* `mdv_medLang_iff`: `MEDLang w ↔ ∃ y, |y| ≤ |w|^4 ∧ mdv_res w y`.
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

/-! ## Entries of the matrix of `B` -/

theorem mdv_bsym_zero (b : Bool) : mdv_bsym zero b = zero := by cases b <;> rfl

theorem mdv_bsym_pos (x : SatSym) (b : Bool) : mdv_bsym x b = pos ↔ x = pos ∧ b = true := by
  cases x <;> cases b <;> simp [mdv_bsym]

theorem mdv_bl_getD : ∀ (r : List SatSym) (R : Str) (v : ℕ),
    (mdv_bl r R).getD v zero = mdv_bsym (r.getD v zero) (R.getD v false)
  | [], R, v => by simp [mdv_bl, mdv_bsym_zero]
  | x :: r, R, 0 => by cases R <;> simp [mdv_bl]
  | x :: r, R, v + 1 => by
    rw [mdv_bl, List.getD_cons_succ, mdv_bl_getD r R.tail v, List.getD_cons_succ]
    cases R <;> simp

theorem mdv_bl_prefix : ∀ (r : List SatSym) (A X : Str), r.length ≤ A.length →
    mdv_bl r (A ++ X) = mdv_bl r A
  | [], _, _, _ => rfl
  | x :: r, [], X, h => by simp at h
  | x :: r, a :: A, X, h => by
    simp only [mdv_bl, List.cons_append, List.headD_cons, List.tail_cons]
    rw [mdv_bl_prefix r A X (by simpa using h)]

theorem mdv_rowsB_prefix : ∀ (M : List (List SatSym)) (A X : Str),
    (M.flatMap (· ++ [sep])).length ≤ A.length → mdv_rowsB M (A ++ X) = mdv_rowsB M A
  | [], _, _, _ => rfl
  | r :: M, A, X, h => by
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_singleton] at h
    simp only [mdv_rowsB]
    rw [mdv_bl_prefix r A X (by omega), List.drop_append_of_le_length (by omega),
      mdv_rowsB_prefix M _ X (by rw [List.length_drop]; omega)]

theorem mdv_rowsB_pos : ∀ (M : List (List SatSym)) (R : Str) (i v : ℕ),
    ((mdv_rowsB M R).getD i []).getD v zero = pos → (M.getD i []).getD v zero = pos
  | [], _, i, v, h => by simp [mdv_rowsB] at h
  | r :: M, R, 0, v, h => by
    simp only [mdv_rowsB, List.getD_cons_zero, mdv_bl_getD, mdv_bsym_pos] at h
    simpa using h.1
  | r :: M, R, i + 1, v, h => by
    simp only [mdv_rowsB, List.getD_cons_succ] at h ⊢
    exact mdv_rowsB_pos M _ i v h

/-- The certificate bits choosing the arcs of `B` (rows `u, u + 1, …`). -/
def mdv_mask (B : Finset (ℕ × ℕ)) : ℕ → List (List SatSym) → Str
  | _, [] => []
  | u, r :: M => (List.range r.length).map (fun v => decide ((u, v) ∈ B)) ++
      false :: mdv_mask B (u + 1) M

theorem mdv_length_mask (B : Finset (ℕ × ℕ)) : ∀ (u : ℕ) (M : List (List SatSym)),
    (mdv_mask B u M).length = (M.flatMap (· ++ [sep])).length
  | _, [] => rfl
  | u, r :: M => by
    simp [mdv_mask, mdv_length_mask B (u + 1) M]

theorem mdv_rowsB_mask (B : Finset (ℕ × ℕ)) : ∀ (M : List (List SatSym)) (u i v : ℕ),
    ((mdv_rowsB M (mdv_mask B u M)).getD i []).getD v zero =
      mdv_bsym ((M.getD i []).getD v zero) (decide ((u + i, v) ∈ B))
  | [], u, i, v => by simp [mdv_rowsB, mdv_bsym_zero]
  | r :: M, u, 0, v => by
    simp only [mdv_rowsB, mdv_mask, List.getD_cons_zero, mdv_bl_getD, Nat.add_zero]
    by_cases hv : v < r.length
    · rw [List.getD_append _ _ _ _ (by simpa using hv)]
      simp [List.getD_eq_getElem?_getD, hv]
    · have : r.getD v zero = zero := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this, mdv_bsym_zero, mdv_bsym_zero]
  | r :: M, u, i + 1, v => by
    have e : (mdv_mask B u (r :: M)).drop (r.length + 1) = mdv_mask B (u + 1) M := by
      simp only [mdv_mask]
      rw [show ∀ (A C : Str), A ++ false :: C = (A ++ [false]) ++ C by simp]
      exact List.drop_left' (by simp)
    simp only [mdv_rowsB, List.getD_cons_succ, e]
    rw [mdv_rowsB_mask B M (u + 1) i v, show u + 1 + i = u + (i + 1) by omega]

/-! ## The `pos` entries of a matrix -/

/-- The `pos` entries `(u + i, v)` of the matrix `rs`. -/
def mdv_pp : ℕ → List (List SatSym) → List (ℕ × ℕ)
  | _, [] => []
  | u, r :: rs => ((List.range r.length).filter (fun v => decide (r.getD v zero = pos))).map
      (fun v => (u, v)) ++ mdv_pp (u + 1) rs

theorem mdv_filter_len : ∀ r : List SatSym,
    ((List.range r.length).filter (fun v => decide (r.getD v zero = pos))).length = r.count pos
  | [] => rfl
  | x :: r => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have e : ((fun v => decide ((x :: r).getD v zero = pos)) ∘ fun p => p + 1) =
        fun v => decide (r.getD v zero = pos) := by
      funext v; simp
    have ih := mdv_filter_len r
    rw [e, List.count_cons, List.getD_cons_zero]
    by_cases hx : x = pos
    · subst hx; rw [if_pos (by simp), List.length_cons, List.length_map, ih]; simp
    · rw [if_neg (by simpa using hx), List.length_map, ih]; simp [hx]

theorem mdv_pp_len : ∀ (u : ℕ) (rs : List (List SatSym)),
    (mdv_pp u rs).length = (rs.flatMap (· ++ [sep])).count pos
  | _, [] => rfl
  | u, r :: rs => by
    simp only [mdv_pp, List.length_append, List.length_map, mdv_filter_len, mdv_pp_len (u + 1) rs,
      List.flatMap_cons, List.count_append]
    simp

theorem mdv_pp_ge : ∀ (u : ℕ) (rs : List (List SatSym)), ∀ p ∈ mdv_pp u rs, u ≤ p.1
  | _, [] => by simp [mdv_pp]
  | u, r :: rs => by
    intro p hp
    simp only [mdv_pp, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨v, -, rfl⟩ | hp
    · exact le_rfl
    · have := mdv_pp_ge (u + 1) rs p hp; omega

theorem mdv_pp_mem : ∀ (u : ℕ) (rs : List (List SatSym)) (i v : ℕ),
    (u + i, v) ∈ mdv_pp u rs ↔ (rs.getD i []).getD v zero = pos
  | _, [], i, v => by simp [mdv_pp]
  | u, r :: rs, i, v => by
    simp only [mdv_pp, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Prod.mk.injEq]
    rcases i with _ | i
    · simp only [Nat.add_zero, List.getD_cons_zero]
      constructor
      · rintro (⟨v', ⟨-, h⟩, -, rfl⟩ | h)
        · exact h
        · have := mdv_pp_ge (u + 1) rs _ h; simp at this
      · intro h; exact Or.inl ⟨v, ⟨mdv_getD_pos_lt r v h, h⟩, by simp, rfl⟩
    · simp only [List.getD_cons_succ]
      rw [← mdv_pp_mem (u + 1) rs i v, show u + 1 + i = u + (i + 1) by omega]
      constructor
      · rintro (⟨v', -, h, -⟩ | h)
        · omega
        · exact h
      · intro h; exact Or.inr h

theorem mdv_pp_nodup : ∀ (u : ℕ) (rs : List (List SatSym)), (mdv_pp u rs).Nodup
  | _, [] => List.nodup_nil
  | u, r :: rs => by
    simp only [mdv_pp]
    refine List.nodup_append.2 ⟨?_, mdv_pp_nodup (u + 1) rs, ?_⟩
    · exact (List.nodup_range.filter _).map (fun a b h => by simpa using h)
    · intro p hp q hq hpq
      subst hpq
      simp only [List.mem_map] at hp
      obtain ⟨v, -, rfl⟩ := hp
      have := mdv_pp_ge (u + 1) rs _ hq; simp at this

/-! ## Short certificates -/

theorem mdv_medLang_iff (w : List SatSym) :
    MEDLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 4 ∧ mdv_res w y = true := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  have hsep := sep_not_mem_clauses w
  unfold MEDLang mdv_res
  rcases hc : clauses w with _ | ⟨kr, M⟩
  · simp [mdv_resR]
  dsimp only [mdv_resR]
  rw [hc] at hsum hsep
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set m := M.length with hm
  set l := M.flatMap (· ++ [sep]) with hl
  have hlM := sum_length_le M
  rw [← hl] at hlM
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  have hlw : l.length + 1 ≤ w.length := by omega
  have hml : m ≤ l.length := by omega
  constructor
  · rintro ⟨B, hB, hcard, hreach⟩
    set y1 := mdv_mask B 0 M with hy1
    set Bm := mdv_rowsB M y1 with hBm
    have hy1l : y1.length = l.length := mdv_length_mask B 0 M
    have hent : ∀ i v, (Bm.getD i []).getD v zero = pos ↔ (i, v) ∈ B := by
      intro i v
      rw [hBm, hy1, mdv_rowsB_mask, Nat.zero_add, mdv_bsym_pos]
      constructor
      · rintro ⟨-, h⟩; simpa using h
      · intro h; exact ⟨(hB _ h).2.2, by simp [h]⟩
    have hpaths : ∀ i < M.length, ∀ j < m, (M.getD i []).getD j zero = pos →
        ∃ σ, mdv_SP (mdv_E Bm m) m (0 + i) j σ := by
      intro i hi j hj hp
      have h1 : Relation.ReflTransGen (arcV M) i j := Relation.ReflTransGen.single ⟨hi, hj, hp⟩
      have h2 := (hreach i hi j hj).2 h1
      have h3 : Relation.ReflTransGen (mdv_E Bm m) i j := h2.mono fun a b hab => by
        obtain ⟨ha, hb, -⟩ := hB _ hab
        exact ⟨ha, hb, (hent a b).2 hab⟩
      rw [Nat.zero_add]
      exact mdv_simple (mdv_E Bm m) m j (fun x y h => ⟨h.1, h.2.1⟩) hj h3
    obtain ⟨y2, hy2, hy2l⟩ := mdv_oF_comp Bm m M 0 hsM hpaths
    refine ⟨y1 ++ y2, ?_, ?_⟩
    · rw [List.length_append, hy1l]
      have h1 : y2.length ≤ l.length * (l.length * l.length + l.length) := by
        refine le_trans hy2l (Nat.mul_le_mul_left _ ?_)
        have := Nat.mul_le_mul hml hml
        omega
      have h2 : l.length + l.length * (l.length * l.length + l.length) ≤ (l.length + 1) ^ 4 := by
        nlinarith [Nat.zero_le l.length]
      have h3 : (l.length + 1) ^ 4 ≤ w.length ^ 4 := Nat.pow_le_pow_left hlw 4
      omega
    · have hpre : mdv_rowsB M (y1 ++ y2) = Bm := mdv_rowsB_prefix M y1 y2 (by rw [hy1l])
      have hbl : mdv_bl l (y1 ++ y2) = mdv_bl l y1 := mdv_bl_prefix l y1 y2 (by rw [hy1l])
      have hdrop : (y1 ++ y2).drop l.length = y2 := List.drop_left' hy1l
      rw [hpre, hbl, hdrop, hy2, Bool.and_true, decide_eq_true_iff, hl, mdv_bl_rows, ← hBm,
        ← mdv_pp_len 0 Bm]
      have hsub : (mdv_pp 0 Bm).toFinset ⊆ B := by
        intro p hp
        rw [List.mem_toFinset] at hp
        have := (mdv_pp_mem 0 Bm p.1 p.2).1 (by simpa using hp)
        exact (hent _ _).1 this
      rw [← List.toFinset_card_of_nodup (mdv_pp_nodup 0 Bm)]
      exact le_trans (Finset.card_le_card hsub) hcard
  · rintro ⟨y, -, hy⟩
    rw [Bool.and_eq_true, decide_eq_true_iff] at hy
    obtain ⟨hcnt, hoF⟩ := hy
    set Bm := mdv_rowsB M y with hBm
    set Bf : Finset (ℕ × ℕ) :=
      ((mdv_pp 0 Bm).filter (fun p => decide (p.1 < m ∧ p.2 < m))).toFinset with hBf
    have hmem : ∀ p, p ∈ Bf ↔ p.1 < m ∧ p.2 < m ∧ (Bm.getD p.1 []).getD p.2 zero = pos := by
      intro p
      rw [hBf, List.mem_toFinset, List.mem_filter, decide_eq_true_iff,
        ← mdv_pp_mem 0 Bm p.1 p.2, Nat.zero_add]
      tauto
    have harc : ∀ p ∈ Bf, arcV M p.1 p.2 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := (hmem p).1 hp
      exact ⟨h1, h2, mdv_rowsB_pos M y _ _ h3⟩
    refine ⟨Bf, harc, ?_, fun u hu v hv => ⟨fun h => h.mono fun a b hab => harc _ hab,
      fun h => ?_⟩⟩
    · refine le_trans (List.toFinset_card_le _) (le_trans (List.length_filter_le _ _) ?_)
      rw [mdv_pp_len, hBm, ← mdv_bl_rows, ← hl]
      exact hcnt
    · clear hv
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih =>
        refine ih.trans ?_
        have := mdv_oF_sound Bm m M 0 _ hsM hoF _ hab.1 _ hab.2.1 hab.2.2
        rw [Nat.zero_add] at this
        exact this.mono fun a b h => (hmem (a, b)).2 h

end Pnp.Karp.MinEqDi
