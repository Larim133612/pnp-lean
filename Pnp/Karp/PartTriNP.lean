import Pnp.Karp.PartTriVerA
import Pnp.Karp.CliqueNP

/-!
# PARTITION INTO TRIANGLES ∈ NP (official definition)

The checking relation is `ptv_res w y = true` (`Pnp/Karp/PartTriVer.lean`,
`Pnp/Karp/PartTriVerA.lean`): with `n = |clauses w|`, the certificate is read as `n` blocks of
`n` bits, the one-hot codes of an ordering `σ` of the vertices, and the verifier checks
`3 ∣ n`, that the blocks code a permutation, and that every consecutive triple
`σ₃ₜ, σ₃ₜ₊₁, σ₃ₜ₊₂` is a triangle.

* `ptv_lang_iff`: `PTLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ ptv_res w y`.  For `→`, list the classes one
  after the other (`ptv_blocks`); for `←`, the class of the vertex `σᵢ` is `i / 3`;
* `pt_in_np`: `PTLang ∈ NP`, via `ptv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.PartTri

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham

theorem ptv_edgeB_adj (rows : List (List SatSym)) (X Y : Str) (u v : ℕ)
    (hX : ∀ x, X.getD x false = true ↔ x = u) (hY : ∀ x, Y.getD x false = true ↔ x = v) :
    hv_edgeB rows X Y = true ↔ Adj rows u v := by
  rw [hv_edgeB_iff]
  unfold Adj PartTri.ent
  constructor
  · rintro ⟨a, b, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [hX] at h1; rw [hY] at h2; subst h1 h2; exact Or.inl he
    · rw [hY] at h1; rw [hX] at h2; subst h1 h2; exact Or.inr he
  · rintro (h | h)
    · exact ⟨u, v, h, Or.inl ⟨(hX u).2 rfl, (hY v).2 rfl⟩⟩
    · exact ⟨v, u, h, Or.inr ⟨(hY v).2 rfl, (hX u).2 rfl⟩⟩

theorem ptv_adj_symm {rows : List (List SatSym)} {u v : ℕ} (h : Adj rows u v) : Adj rows v u :=
  h.symm

/-! ## Short certificates -/

theorem ptv_lang_iff (w : List SatSym) :
    PTLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ ptv_res w y = true := by
  classical
  have hcl := Clique.length_clauses_le w
  unfold PTLang
  simp only [ptv_res_iff]
  set rows := clauses w
  set n := rows.length
  constructor
  · rintro ⟨c, hcnt, hadj⟩
    set f : ℕ → List ℕ := fun t => (List.range n).filter (fun j => decide (c j = t)) with hf
    set D := ((List.range n).map c).dedup
    have hD : ∀ t ∈ D, (f t).length = 3 ∧ ∀ x ∈ f t, c x = t := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ht)
      refine ⟨hcnt i (List.mem_range.1 hi), fun x hx => ?_⟩
      simpa [f] using (List.mem_filter.1 hx).2
    obtain ⟨hlen3, hsame⟩ := ptv_blocks c f D hD
    set σ := D.flatMap f
    have hnd : σ.Nodup := by
      refine List.nodup_flatMap.2 ⟨fun t _ => List.nodup_range.filter _, ?_⟩
      refine (List.nodup_dedup _).imp (fun {a b} hab => ?_)
      intro x hxa hxb
      have h1 := (List.mem_filter.1 hxa).2
      have h2 := (List.mem_filter.1 hxb).2
      simp only [decide_eq_true_eq] at h1 h2
      exact hab (h1.symm.trans h2)
    have hmem : ∀ x, x ∈ σ ↔ x < n := by
      intro x
      simp only [σ, List.mem_flatMap]
      constructor
      · rintro ⟨t, -, hx⟩
        exact List.mem_range.1 (List.mem_filter.1 hx).1
      · intro hx
        exact ⟨c x, List.mem_dedup.2 (List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩),
          List.mem_filter.2 ⟨List.mem_range.2 hx, by simp⟩⟩
    have hperm : σ.Perm (List.range n) :=
      (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 (fun x => by rw [hmem, List.mem_range])
    have hlen : σ.length = n := by simpa using hperm.length_eq
    have hn3 : n % 3 = 0 := by omega
    set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
    have hsg : ∀ i < n, sg i < n := fun i hi => (hmem _).1 (ptv_getD_mem (by omega))
    have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
      intro i hi j hj h
      simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
        List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
      exact (hnd.getElem_inj_iff).1 h
    set y : Str := (List.range (n * n)).map fun p => decide (sg (p / n) = p % n) with hy
    have hB : ∀ i < n, ∀ v, (hv_B n y i).getD v false = decide (v = sg i) := by
      intro i hi v
      rw [hv_B_bit]
      by_cases hv : v < n
      · have hp' : i * n + v < n * n := by nlinarith
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
          Option.map_some, Option.getD_some]
        have hn0 : 0 < n := by omega
        rw [show (i * n + v) / n = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
            show (i * n + v) % n = v by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
        simp [hv, eq_comm]
      · have := hsg i hi
        simp only [hv, decide_false, Bool.false_and]
        symm; simp only [decide_eq_false_iff_not]; omega
    have hbit : ∀ i < n, ∀ v, (hv_B n y i).getD v false = true ↔ v = sg i := by
      intro i hi v; rw [hB i hi]; simp
    have hp : ∀ i < n, hv_permOk (hv_B n y i) (hv_Sacc n y i) = true := by
      intro i hi
      rw [hv_permOk_iff]
      refine ⟨sg i, hB i hi, ?_⟩
      rcases h : (hv_Sacc n y i).getD (sg i) false
      · rfl
      · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit n y i (sg i)).1 h
        rw [hB i' (by omega), decide_eq_true_iff] at h'
        have := hinj i hi i' (by omega) h'
        omega
    have he : ∀ i < n, ∀ i' < n, i / 3 = i' / 3 → i ≠ i' →
        hv_edgeB rows (hv_B n y i) (hv_B n y i') = true := by
      intro i hi i' hi' h3 hne
      refine (ptv_edgeB_adj rows _ _ (sg i) (sg i') (hbit i hi) (hbit i' hi')).2 ?_
      exact hadj (sg i) (hsg i hi) (sg i') (hsg i' hi')
        (fun e => hne (hinj i hi i' hi' e)) (hsame i i' (by omega) (by omega) h3)
    refine ⟨y, ?_, hn3, fun t ht => ?_⟩
    · simp only [y, List.length_map, List.length_range]
      have : n * n ≤ w.length * w.length := Nat.mul_le_mul hcl hcl
      nlinarith
    · have h2 : 3 * t + 2 < n := by omega
      exact ⟨hp _ (by omega), hp _ (by omega), hp _ (by omega),
        he _ (by omega) _ (by omega) (by omega) (by omega),
        he _ (by omega) _ (by omega) (by omega) (by omega),
        he _ (by omega) _ (by omega) (by omega) (by omega)⟩
  · rintro ⟨y, -, hn3, H⟩
    have hall : ∀ i < n, hv_permOk (hv_B n y i) (hv_Sacc n y i) = true := by
      intro i hi
      obtain ⟨t, k, hk, rfl⟩ : ∃ t k, k < 3 ∧ i = 3 * t + k := ⟨i / 3, i % 3, by omega, by omega⟩
      obtain ⟨p0, p1, p2, -, -, -⟩ := H t (by omega)
      interval_cases k
      · simpa using p0
      · exact p1
      · exact p2
    have hex : ∀ i, i < n → ∃ u, (∀ v, (hv_B n y i).getD v false = decide (v = u)) ∧
        (hv_Sacc n y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (hall i hi)
    choose! sg hsg1 hsg2 using hex
    have hlt : ∀ i < n, sg i < n := by
      intro i hi
      have := hsg1 i hi (sg i)
      rw [hv_B_bit] at this
      simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1
    have hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j := by
      intro i hi j hj h
      by_contra hne
      wlog hij : j < i generalizing i j
      · exact this j hj i hi h.symm (Ne.symm hne) (by omega)
      have hb : (hv_B n y j).getD (sg i) false = true := by rw [hsg1 j hj, h]; simp
      have := (hv_Sacc_bit n y i (sg i)).2 ⟨j, hij, hb⟩
      rw [hsg2 i hi] at this
      exact absurd this (by simp)
    have hbit : ∀ i < n, ∀ v, (hv_B n y i).getD v false = true ↔ v = sg i := by
      intro i hi v; rw [hsg1 i hi]; simp
    have hadjE : ∀ i < n, ∀ i' < n, i / 3 = i' / 3 → i ≠ i' → Adj rows (sg i) (sg i') := by
      intro i hi i' hi' h3 hne
      obtain ⟨t, k, hk, rfl⟩ : ∃ t k, k < 3 ∧ i = 3 * t + k := ⟨i / 3, i % 3, by omega, by omega⟩
      obtain ⟨k', hk', rfl⟩ : ∃ k', k' < 3 ∧ i' = 3 * t + k' := ⟨i' % 3, by omega, by omega⟩
      obtain ⟨-, -, -, e01, e12, e20⟩ := H t (by omega)
      have A := fun a b (ha : a < n) (hb : b < n) (h : hv_edgeB rows (hv_B n y a) (hv_B n y b) = true) =>
        (ptv_edgeB_adj rows _ _ (sg a) (sg b) (hbit a ha) (hbit b hb)).1 h
      have a01 := A _ _ (by omega) (by omega) e01
      have a12 := A _ _ (by omega) (by omega) e12
      have a20 := A _ _ (by omega) (by omega) e20
      interval_cases k <;> interval_cases k' <;> (try simp only [Nat.add_zero] at hne ⊢) <;>
        first
        | exact (hne rfl).elim
        | exact a01
        | exact a12
        | exact a20
        | exact ptv_adj_symm a01
        | exact ptv_adj_symm a12
        | exact ptv_adj_symm a20
    have hperm : ((List.range n).map sg).Perm (List.range n) := by
      have hnd : ((List.range n).map sg).Nodup :=
        List.Nodup.map_on (fun a ha b hb h => hinj a (List.mem_range.1 ha) b
          (List.mem_range.1 hb) h) List.nodup_range
      have hsub : (List.range n).map sg ⊆ List.range n := by
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        simpa using hlt a ha
      exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)
    have hsurj : ∀ v < n, ∃ i, i < n ∧ sg i = v := by
      intro v hv
      obtain ⟨i, hi, e⟩ := List.mem_map.1 (hperm.mem_iff.2 (List.mem_range.2 hv))
      exact ⟨i, List.mem_range.1 hi, e⟩
    let c : ℕ → ℕ := fun v => if h : ∃ i, i < n ∧ sg i = v then Nat.find h / 3 else 0
    have hc : ∀ i < n, c (sg i) = i / 3 := by
      intro i hi
      have hex' : ∃ j, j < n ∧ sg j = sg i := ⟨i, hi, rfl⟩
      simp only [c, dif_pos hex']
      have := Nat.find_spec hex'
      rw [hinj _ this.1 _ hi this.2]
    refine ⟨c, fun v hv => ?_, fun v hv v' hv' hne hcv => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := hsurj v hv
      rw [hc i hi]
      have e1 := (hperm.symm.filter (fun j => decide (c j = i / 3))).length_eq
      rw [e1, List.filter_map, List.length_map]
      have e2 : (List.range n).filter ((fun j => decide (c j = i / 3)) ∘ sg) =
          (List.range n).filter (fun j => decide (j / 3 = i / 3)) := by
        refine List.filter_congr (fun j hj => ?_)
        simp only [Function.comp, hc j (List.mem_range.1 hj)]
      rw [e2, ptv_cnt3]
      omega
    · obtain ⟨i, hi, rfl⟩ := hsurj v hv
      obtain ⟨i', hi', rfl⟩ := hsurj v' hv'
      rw [hc i hi, hc i' hi'] at hcv
      exact hadjE i hi i' hi' hcv (fun e => hne (by rw [e]))

/-! ## Transfer to the official class -/

/-- **PARTITION INTO TRIANGLES ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem pt_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      PTLang := by
  classical
  have hrun := fun z => ((ptv_exec_ver z).mono (ptv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg ptv_ver) (tb 13 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ptv_ver, 13, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => ptv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => ptv_res w y = true, 2, hR, fun w => ?_⟩
  rw [ptv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.PartTri
