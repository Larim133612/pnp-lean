import Pnp.Karp.IndMatchVerD

/-!
# INDUCED MATCHING ∈ NP (official definition)

The checking relation is `imv_vres w y = true` (`Pnp/Karp/IndMatchVerD.lean`).  For
`clauses w = kr :: rows`, `n = |rows|`, the certificate is `y = B ++ A` with `B = hv_tk n y`
(the second ends of the matching edges) and `A = y.drop n` (the first ends).  The verifier
accepts iff `A ∩ B = ∅`, every `a ∈ A` has an edge to `B`, `A` is an independent set of at
least `k` vertices (the INDEPENDENT SET main loop), and no vertex `u` of `A` (resp. `B`) has
two distinct neighbours `v, x` with `v ∈ B, x ∈ B` (resp. `v ∈ A`, `x ∈ A ∪ B`).  Then
`a ↦ {a, β a}` (`β a` a neighbour of `a` in `B`) is an induced matching of `|A|` edges.

* `imv_vres_iff`: the verdict in terms of the two bit predicates;
* `imv_lang_iff`: `IMLang w ↔ ∃ y, |y| ≤ |w|² ∧ imv_vres w y`;
* `im_in_np`: `IMLang ∈ NP`, via `imv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.IndMatch

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.MTsp Pnp.Karp.TFIS Pnp.Karp.IndSet

/-! ## Bit lemmas -/

theorem imv_tk_getD : ∀ (n : ℕ) (L : Str) (j : ℕ),
    (hv_tk n L).getD j false = (decide (j < n) && L.getD j false)
  | 0, L, j => by simp [hv_tk]
  | n + 1, L, 0 => by cases L <;> simp [hv_tk]
  | n + 1, L, j + 1 => by
    rw [hv_tk, List.getD_cons_succ, imv_tk_getD n L.tail j]
    cases L <;> simp

theorem imv_tk_append : ∀ (L M : Str), hv_tk L.length (L ++ M) = L
  | [], _ => rfl
  | x :: L, M => by simp [hv_tk, imv_tk_append L M]

theorem imv_edge_oh (rows : List (List SatSym)) (a : ℕ) (B : Str) :
    hv_edgeB rows (mtv_oh a) B = true ↔
      ∃ v, B.getD v false = true ∧ (POKnap.ent rows a v = pos ∨ POKnap.ent rows v a = pos) := by
  rw [hv_edgeB_iff]
  simp only [mtv_oh_getD, decide_eq_true_eq, POKnap.ent]
  constructor
  · rintro ⟨u, v, h, ⟨rfl, hv⟩ | ⟨hu, rfl⟩⟩
    · exact ⟨v, hv, Or.inl h⟩
    · exact ⟨u, hu, Or.inr h⟩
  · rintro ⟨v, hv, h | h⟩
    · exact ⟨a, v, h, Or.inl ⟨rfl, hv⟩⟩
    · exact ⟨v, a, h, Or.inr ⟨hv, rfl⟩⟩

theorem imv_goI_iff (K : ℕ) (rows : List (List SatSym)) (A : Str) :
    goI false K rows A [] 0 = true ↔ (∀ j, A.getD j false = true → j < rows.length) ∧
      K ≤ ((Finset.range rows.length).filter fun i => A.getD i false = true).card ∧
      ∀ i j, A.getD i false = true → A.getD j false = true → i ≠ j → POKnap.ent rows i j ≠ pos := by
  rw [goI_iff false K A rows A [] 0 0 (by simp) le_rfl (fun _ => rfl)]
  have hcard : cntB false A 0 rows.length =
      ((Finset.range rows.length).filter fun i => A.getD i false = true).card := by
    rw [← card_filter_eq_cntB]; simp
  unfold IndSet.Good
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_implies, finB, Bool.false_eq_true,
    if_false, decide_eq_true_eq, hcard, POKnap.ent]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i j hi hj hij => h3 i (h1 i hi) hi j (Ne.symm hij) hj⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i _ hi j hji hj => h3 i j hi hj (Ne.symm hji)⟩

/-! ## The verdict -/

/-- What the verifier checks, for the bit predicates `Ab` (first ends) and `Bb` (second ends). -/
def imv_Cond (rows : List (List SatSym)) (k : ℕ) (Ab Bb : ℕ → Prop) [DecidablePred Ab] :
    Prop :=
  (∀ i, Ab i → ¬ Bb i) ∧
  (∀ a, Ab a → ∃ v, Bb v ∧ (POKnap.ent rows a v = pos ∨ POKnap.ent rows v a = pos)) ∧
  (∀ u v x, Ab u → Bb v → Bb x → u ≠ v → v ≠ x → u ≠ x → ¬ (tAdj rows u v ∧ tAdj rows u x)) ∧
  (∀ u v x, Bb u → Ab v → Ab x → u ≠ v → v ≠ x → u ≠ x → ¬ (tAdj rows u v ∧ tAdj rows u x)) ∧
  (∀ u v x, Bb u → Ab v → Bb x → u ≠ v → v ≠ x → u ≠ x → ¬ (tAdj rows u v ∧ tAdj rows u x)) ∧
  (∀ j, Ab j → j < rows.length) ∧
  k ≤ ((Finset.range rows.length).filter Ab).card ∧
  ∀ i j, Ab i → Ab j → i ≠ j → POKnap.ent rows i j ≠ pos

theorem imv_vres_iff (w : List SatSym) (y : Str) :
    imv_vres w y = true ↔ match clauses w with
      | [] => False
      | kr :: rows => imv_Cond rows kr.length
          (fun j => (y.drop rows.length).getD j false = true)
          (fun j => (hv_tk rows.length y).getD j false = true) := by
  unfold imv_vres
  rcases clauses w with _ | ⟨kr, rows⟩
  · simp
  · simp only [imv_chkB, Bool.and_eq_true, imv_dsB_iff, imv_all_iff, Nat.zero_add, imv_edge_oh,
      imv_tripB_iff, imv_goI_iff, imv_Cond]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩
      exact ⟨fun i hi hb => (by rw [h1 i hi] at hb; cases hb), h2, h3, h4, h5, h6, h7, h8⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨⟨fun i hi => by simpa using h1 i hi, h2, h3, h4, h5⟩, h6, h7, h8⟩

/-! ## Short certificates -/

theorem imv_tAdj_symm {rows : List (List SatSym)} {u v : ℕ} (h : tAdj rows u v) :
    tAdj rows v u := ⟨Ne.symm h.1, h.2.symm⟩

theorem imv_mem2 {a b x : ℕ} (h : x ∈ [min a b, max a b]) : x = a ∨ x = b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem imv_lang_iff (w : List SatSym) :
    IMLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ imv_vres w y = true := by
  classical
  have hcl := length_clauses_le w
  unfold IMLang
  simp only [imv_vres_iff]
  rcases hcw : clauses w with _ | ⟨kr, rows⟩
  · simp
  rw [hcw] at hcl
  simp only [List.length_cons] at hcl
  dsimp only
  set n := rows.length
  constructor
  · -- an induced matching gives a certificate
    rintro ⟨E, hk, hE, hind⟩
    set SA := E.image Prod.fst
    set SB := E.image Prod.snd
    let LB : Str := (List.range n).map fun i => decide (i ∈ SB)
    let LA : Str := (List.range n).map fun i => decide (i ∈ SA)
    have hLB : LB.length = n := by simp [LB]
    have hbit : ∀ (S : Finset ℕ), (∀ i ∈ S, i < n) → ∀ i,
        ((List.range n).map fun i => decide (i ∈ S)).getD i false = decide (i ∈ S) := by
      intro S hS i
      by_cases hi : i < n
      · simp [List.getD_eq_getElem?_getD, hi]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
        symm; simp only [decide_eq_false_iff_not]; exact fun h => hi (hS i h)
    have hSA : ∀ i ∈ SA, i < n := by
      intro i hi; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      have := hE e he; omega
    have hSB : ∀ i ∈ SB, i < n := by
      intro i hi; obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      exact (hE e he).2.1
    have hA : ∀ j, ((LB ++ LA).drop n).getD j false = true ↔ j ∈ SA := by
      intro j
      rw [← hLB, List.drop_left, hbit SA hSA]; simp
    have hB : ∀ j, (hv_tk n (LB ++ LA)).getD j false = true ↔ j ∈ SB := by
      intro j
      conv_lhs => rw [← hLB, imv_tk_append]
      rw [hbit SB hSB]; simp
    -- two adjacent ends belong to the same edge
    have hsame : ∀ e ∈ E, ∀ f ∈ E, ∀ a ∈ [e.1, e.2], ∀ b ∈ [f.1, f.2], tAdj rows a b → e = f := by
      intro e he f hf a ha b hb hab
      by_contra hne
      exact (hind e he f hf hne a ha b hb).2 hab
    have hfst : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → e = f := by
      intro e he f hf h
      by_contra hne
      exact (hind e he f hf hne e.1 (by simp) f.1 (by simp)).1 h
    have hsnd : ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → e = f := by
      intro e he f hf h
      by_contra hne
      exact (hind e he f hf hne e.2 (by simp) f.2 (by simp)).1 h
    have hfs : ∀ e ∈ E, ∀ f ∈ E, e.1 ≠ f.2 := by
      intro e he f hf h
      by_cases hef : e = f
      · subst hef; have := hE e he; omega
      · exact (hind e he f hf hef e.1 (by simp) f.2 (by simp)).1 h
    refine ⟨LB ++ LA, ?_, ?_⟩
    · simp only [List.length_append, hLB, LA, List.length_map, List.length_range]
      nlinarith
    simp only [hA, hB, imv_Cond]
    refine ⟨?_, ?_, ?_, ?_, ?_, hSA, ?_, ?_⟩
    · intro i hi hi'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 hi'
      exact hfs e he f hf hfe.symm
    · intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨e.2, Finset.mem_image_of_mem _ he, (hE e he).2.2.2⟩
    · intro u v x hu hv hx huv hvx hux ⟨h1, h2⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      have e1 := hsame e he f hf _ (by simp) _ (by simp) h1
      have e2 := hsame e he g hg _ (by simp) _ (by simp) h2
      subst e1 e2
      exact hvx rfl
    · intro u v x hu hv hx huv hvx hux ⟨h1, h2⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      have e1 := hsame e he f hf _ (by simp) _ (by simp) h1
      have e2 := hsame e he g hg _ (by simp) _ (by simp) h2
      subst e1 e2
      exact hvx rfl
    · intro u v x hu hv hx huv hvx hux ⟨h1, h2⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      have e1 := hsame e he f hf _ (by simp) _ (by simp) h1
      have e2 := hsame e he g hg _ (by simp) _ (by simp) h2
      subst e1 e2
      exact hux rfl
    · refine hk.trans ?_
      rw [← Finset.card_image_of_injOn (f := Prod.fst) (s := E)
        (fun e he f hf h => hfst e he f hf h)]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hSA i hi, hi⟩
    · intro i j hi hj hij hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hj
      have hef : e ≠ f := fun h => hij (h ▸ rfl)
      exact (hind e he f hf hef e.1 (by simp) f.1 (by simp)).2 ⟨hij, Or.inl hp⟩
  · -- a certificate gives an induced matching
    rintro ⟨y, -, h1, h2, h3, h4, h5, h6, h7, h8⟩
    set Ab := fun j => (y.drop n).getD j false = true
    set Bb := fun j => (hv_tk n y).getD j false = true
    have hBn : ∀ j, Bb j → j < n := by
      intro j hj
      simp only [Bb, imv_tk_getD, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.1
    have hind : ∀ i j, Ab i → Ab j → i ≠ j → ¬ tAdj rows i j := by
      rintro i j hi hj hij ⟨_, hp | hp⟩
      · exact h8 i j hi hj hij hp
      · exact h8 j i hj hi (Ne.symm hij) hp
    choose! β hβ using h2
    have hβB : ∀ a, Ab a → Bb (β a) := fun a ha => (hβ a ha).1
    have hβne : ∀ a, Ab a → a ≠ β a := fun a ha h => h1 a ha (h ▸ hβB a ha)
    have hβadj : ∀ a, Ab a → tAdj rows a (β a) := fun a ha => ⟨hβne a ha, (hβ a ha).2⟩
    have hβA : ∀ a, Ab a → ¬ Ab (β a) := fun a ha hb =>
      hind a (β a) ha hb (hβne a ha) (hβadj a ha)
    have hβinj : ∀ a a', Ab a → Ab a' → a ≠ a' → β a ≠ β a' := by
      intro a a' ha ha' hne heq
      refine h4 (β a) a a' (hβB a ha) ha ha' (Ne.symm (hβne a ha)) hne
        (fun h => hβA a ha (by rw [h]; exact ha')) ⟨imv_tAdj_symm (hβadj a ha), ?_⟩
      rw [heq]; exact imv_tAdj_symm (hβadj a' ha')
    set SA := (Finset.range n).filter Ab
    have hmem : ∀ a, a ∈ SA ↔ Ab a := fun a => by
      simp only [SA, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨h6 a h, h⟩⟩
    let ed : ℕ → ℕ × ℕ := fun a => (min a (β a), max a (β a))
    have hedinj : ∀ a a', Ab a → Ab a' → ed a = ed a' → a = a' := by
      intro a a' ha ha' h
      simp only [ed, Prod.mk.injEq] at h
      have : a = a' ∨ a = β a' := by omega
      rcases this with h' | h'
      · exact h'
      · exact absurd (h' ▸ ha) (hβA a' ha')
    refine ⟨SA.image ed, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (fun a ha a' ha' h =>
        hedinj a a' ((hmem a).1 ha) ((hmem a').1 ha') h)]
      exact h7
    · intro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      have ha' := (hmem a).1 ha
      have h1 := hβne a ha'
      have h2 := h6 a ha'
      have h3 := hBn _ (hβB a ha')
      refine ⟨by simp only [ed]; omega, by simp only [ed]; omega, ?_⟩
      simp only [ed]
      rcases le_total a (β a) with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hβadj a ha'
      · rw [min_eq_right h, max_eq_left h]; exact imv_tAdj_symm (hβadj a ha')
    · intro e he f hf hef u hu v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hf
      have hA := (hmem a).1 ha
      have hA' := (hmem a').1 ha'
      have hne : a ≠ a' := fun h => hef (h ▸ rfl)
      have hbb := hβinj a a' hA hA' hne
      have hab' : a ≠ β a' := fun h => hβA a' hA' (h ▸ hA)
      have hba' : β a ≠ a' := fun h => hβA a hA (h.symm ▸ hA')
      rcases imv_mem2 hu with rfl | rfl <;> rcases imv_mem2 hv with rfl | rfl
      · exact ⟨hne, hind _ _ hA hA' hne⟩
      · refine ⟨hab', fun hadj => h3 _ _ _ hA (hβB _ hA) (hβB _ hA') (hβne _ hA) hbb hab'
          ⟨hβadj _ hA, hadj⟩⟩
      · refine ⟨hba', fun hadj => h3 _ _ _ hA' (hβB _ hA') (hβB _ hA) (hβne _ hA')
          (Ne.symm hbb) (Ne.symm hba') ⟨hβadj _ hA', imv_tAdj_symm hadj⟩⟩
      · refine ⟨hbb, fun hadj => h5 _ _ _ (hβB _ hA) hA (hβB _ hA') (Ne.symm (hβne _ hA))
          hab' hbb ⟨imv_tAdj_symm (hβadj _ hA), hadj⟩⟩

/-! ## Transfer to the official class -/

/-- **INDUCED MATCHING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem im_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      IMLang := by
  classical
  have hrun := fun z => ((imv_exec_ver z).mono (imv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg imv_ver) (tb 21 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg imv_ver, 21, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => imv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => imv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [imv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.IndMatch
