import Pnp.Karp.PathPartVerA
import Pnp.Karp.PartTriNP

/-!
# PARTITION INTO PATHS OF LENGTH 2 ∈ NP (official definition)

The checking relation is `ppv_res w y = true` (`Pnp/Karp/PathPartVer.lean`,
`Pnp/Karp/PathPartVerA.lean`): with `n = |clauses w|`, the certificate is read as `n` blocks of
`n` bits, the one-hot codes of an ordering `σ` of the vertices, and the verifier checks
`3 ∣ n`, that the blocks code a permutation, and that in every consecutive triple
`σ₃ₜ, σ₃ₜ₊₁, σ₃ₜ₊₂` the middle vertex is adjacent to the two others.

* `ppv_flatMap_getD`: in a concatenation of blocks of length `3`, entry `3s + k` is entry `k`
  of block `s`;
* `ppv_lang_iff`: `PPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ ppv_res w y`.  For `→`, list the classes one
  after the other, each as `[a, centre, b]`; for `←`, the class of the vertex `σᵢ` is `i / 3`
  and its centre is `σ₃₍ᵢ/₃₎₊₁`;
* `pp_in_np`: `PPLang ∈ NP`, via `ppv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`
  (as `pt_in_np`, `Pnp/Karp/PartTriNP.lean`).
-/

namespace Pnp.Karp.PathPart

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham
  Pnp.Karp.PartTri

theorem ppv_flatMap_getD (f : ℕ → List ℕ) : ∀ D : List ℕ, (∀ t ∈ D, (f t).length = 3) →
    ∀ s < D.length, ∀ k < 3, (D.flatMap f).getD (3 * s + k) 0 = (f (D.getD s 0)).getD k 0
  | [], _, s, hs, _, _ => by simp at hs
  | t :: D, h, s, hs, k, hk => by
    have ht := h t (by simp)
    rw [List.flatMap_cons]
    rcases s with _ | s
    · rw [List.getD_append _ _ _ _ (by omega)]; simp
    · rw [List.getD_append_right _ _ _ _ (by omega), ht,
        show 3 * (s + 1) + k - 3 = 3 * s + k by omega]
      simp only [List.getD_cons_succ]
      exact ppv_flatMap_getD f D (fun t' ht' => h t' (by simp [ht'])) s
        (by simpa using hs) k hk

/-! ## Short certificates -/

theorem ppv_lang_iff (w : List SatSym) :
    PPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ ppv_res w y = true := by
  classical
  have hcl := Clique.length_clauses_le w
  unfold PPLang
  simp only [ppv_res_iff]
  set rows := clauses w
  set n := rows.length
  constructor
  · rintro ⟨c, hcnt, hctr⟩
    set L : ℕ → List ℕ := fun t => (List.range n).filter (fun j => decide (c j = t)) with hL
    set ctr : ℕ → ℕ := fun t =>
      if h : ∃ j, j < n ∧ c j = t ∧ ∀ k < n, c k = t → k ≠ j → Adj rows j k then
        Classical.choose h else 0 with hctrdef
    set f : ℕ → List ℕ := fun t => match (L t).erase (ctr t) with
      | [a, b] => [a, ctr t, b]
      | _ => [] with hf
    set D := ((List.range n).map c).dedup
    have hD : ∀ t ∈ D, ∃ a b, f t = [a, ctr t, b] ∧ (f t).Perm (L t) ∧
        Adj rows (ctr t) a ∧ Adj rows (ctr t) b := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ht)
      have hi' := List.mem_range.1 hi
      have hex : ∃ j, j < n ∧ c j = c i ∧ ∀ k < n, c k = c i → k ≠ j → Adj rows j k := by
        obtain ⟨j, hj, h1, h2⟩ := hctr i hi'
        exact ⟨j, hj, h1, h2⟩
      obtain ⟨hjn, hjc, hjA⟩ : ctr (c i) < n ∧ c (ctr (c i)) = c i ∧
          ∀ k < n, c k = c i → k ≠ ctr (c i) → Adj rows (ctr (c i)) k := by
        simp only [ctr, dif_pos hex]; exact Classical.choose_spec hex
      have hnd : (L (c i)).Nodup := List.nodup_range.filter _
      have hjL : ctr (c i) ∈ L (c i) := List.mem_filter.2 ⟨List.mem_range.2 hjn, by simp [hjc]⟩
      have hlen : ((L (c i)).erase (ctr (c i))).length = 2 := by
        rw [List.length_erase_of_mem hjL]
        have := hcnt i hi'
        simp only [L]; omega
      obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hlen
      have hft : f (c i) = [a, ctr (c i), b] := by simp only [f, hab]
      have hP : (f (c i)).Perm (L (c i)) := by
        rw [hft]
        refine List.Perm.trans ?_ (List.perm_cons_erase hjL).symm
        rw [hab]; exact List.Perm.swap _ _ _
      have hmemE : ∀ x ∈ (L (c i)).erase (ctr (c i)), x < n ∧ c x = c i ∧ x ≠ ctr (c i) := by
        intro x hx
        have hne : x ≠ ctr (c i) := fun e => (hnd.not_mem_erase) (e ▸ hx)
        have := (List.mem_of_mem_erase hx)
        simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq] at this
        exact ⟨this.1, this.2, hne⟩
      obtain ⟨ha1, ha2, ha3⟩ := hmemE a (by simp [hab])
      obtain ⟨hb1, hb2, hb3⟩ := hmemE b (by simp [hab])
      exact ⟨a, b, hft, hP, hjA a ha1 ha2 ha3, hjA b hb1 hb2 hb3⟩
    have hmf : ∀ t ∈ D, ∀ x, x ∈ f t ↔ x < n ∧ c x = t := by
      intro t ht x
      obtain ⟨a, b, -, hP, -, -⟩ := hD t ht
      rw [hP.mem_iff]; simp [L]
    have hD3 : ∀ t ∈ D, (f t).length = 3 ∧ ∀ x ∈ f t, c x = t := by
      intro t ht
      obtain ⟨a, b, hft, -, -, -⟩ := hD t ht
      exact ⟨by simp [hft], fun x hx => ((hmf t ht x).1 hx).2⟩
    obtain ⟨hlen3, -⟩ := ptv_blocks c f D hD3
    set σ := D.flatMap f
    have hnd : σ.Nodup := by
      refine List.nodup_flatMap.2 ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨a, b, -, hP, -, -⟩ := hD t ht
        exact hP.nodup_iff.2 (List.nodup_range.filter _)
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) (List.nodup_dedup _)
      intro x hxa hxb
      exact hab (((hmf a ha x).1 hxa).2.symm.trans ((hmf b hb x).1 hxb).2)
    have hmem : ∀ x, x ∈ σ ↔ x < n := by
      intro x
      simp only [σ, List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, hx⟩
        exact ((hmf t ht x).1 hx).1
      · intro hx
        have hcx : c x ∈ D := List.mem_dedup.2 (List.mem_map.2 ⟨x, List.mem_range.2 hx, rfl⟩)
        exact ⟨c x, hcx, (hmf _ hcx x).2 ⟨hx, rfl⟩⟩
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
    have hE : ∀ i < n, ∀ i' < n, Adj rows (sg i) (sg i') →
        hv_edgeB rows (hv_B n y i) (hv_B n y i') = true := fun i hi i' hi' h =>
      (ptv_edgeB_adj rows _ _ (sg i) (sg i') (hbit i hi) (hbit i' hi')).2 h
    refine ⟨y, ?_, hn3, fun t ht => ?_⟩
    · simp only [y, List.length_map, List.length_range]
      have : n * n ≤ w.length * w.length := Nat.mul_le_mul hcl hcl
      nlinarith
    · have h2 : 3 * t + 2 < n := by omega
      have htD : t < D.length := by omega
      have hmD : D.getD t 0 ∈ D := by
        rw [List.getD_eq_getElem _ _ htD]; exact List.getElem_mem _
      obtain ⟨a, b, hft, -, hA, hB'⟩ := hD _ hmD
      have hg := ppv_flatMap_getD f D (fun t ht => (hD3 t ht).1) t htD
      have g0 : sg (3 * t) = a := by
        have := hg 0 (by omega); rw [hft] at this; exact this
      have g1 : sg (3 * t + 1) = ctr (D.getD t 0) := by
        have := hg 1 (by omega); rw [hft] at this; exact this
      have g2 : sg (3 * t + 2) = b := by
        have := hg 2 (by omega); rw [hft] at this; exact this
      refine ⟨hp _ (by omega), hp _ (by omega), hp _ (by omega),
        hE _ (by omega) _ (by omega) ?_, hE _ (by omega) _ (by omega) ?_,
        hE _ (by omega) _ (by omega) ?_⟩
      · rw [g0, g1]; exact ptv_adj_symm hA
      · rw [g1, g2]; exact hB'
      · rw [g1, g2]; exact ptv_adj_symm hB'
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
    have hA : ∀ a b, a < n → b < n → hv_edgeB rows (hv_B n y a) (hv_B n y b) = true →
        Adj rows (sg a) (sg b) := fun a b ha hb h =>
      (ptv_edgeB_adj rows _ _ (sg a) (sg b) (hbit a ha) (hbit b hb)).1 h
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
    refine ⟨c, fun v hv => ?_, fun v hv => ?_⟩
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
      have hj : 3 * (i / 3) + 1 < n := by omega
      refine ⟨sg (3 * (i / 3) + 1), hlt _ hj, by rw [hc _ hj, hc i hi]; omega,
        fun v' hv' hcv hne => ?_⟩
      obtain ⟨i', hi', rfl⟩ := hsurj v' hv'
      rw [hc i' hi', hc i hi] at hcv
      obtain ⟨-, -, -, e01, e12, -⟩ := H (i / 3) (by omega)
      have hk : i' = 3 * (i / 3) ∨ i' = 3 * (i / 3) + 2 := by
        have : i' ≠ 3 * (i / 3) + 1 := fun e => hne (by rw [e])
        omega
      rcases hk with rfl | rfl
      · exact ptv_adj_symm (hA _ _ (by omega) hj e01)
      · exact hA _ _ hj (by omega) e12

/-! ## Transfer to the official class -/

/-- **PARTITION INTO PATHS OF LENGTH 2 ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem pp_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      PPLang := by
  classical
  have hrun := fun z => ((ppv_exec_ver z).mono (ptv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg ppv_ver) (tb 13 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ppv_ver, 13, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => ppv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => ppv_res w y = true, 2, hR, fun w => ?_⟩
  rw [ppv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.PathPart
