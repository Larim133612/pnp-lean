import Pnp.Karp.PathForbVerB
import Pnp.Karp.DHamNP
import Pnp.Karp.LongestVerP

/-!
# PATH WITH FORBIDDEN PAIRS ∈ NP: what the verifier checks

* `pfv_pairB_iff`: the pair check of a block `X` against the union `S` of the earlier blocks;
* `pfv_mainF_iff`, `pfv_vresR_iff`: the characterization of the verifier's answer;
* `pfv_pfLang_iff`: `PFLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ pfv_vres w y`.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest

theorem pfv_rf_bit (n : ℕ) (S : Str) (u : ℕ) :
    (List.replicate n false ++ S).getD u false = true ↔ n ≤ u ∧ S.getD (u - n) false = true := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hu : u < n
  · rw [List.getElem?_append_left (by simpa using hu)]
    simp [hu]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2

theorem pfv_row_drop (rows : List (List SatSym)) (n u : ℕ) :
    rows.getD (n + u) [] = (rows.drop n).getD u [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem pfv_pairB_iff (rows : List (List SatSym)) (n : ℕ) (X S : Str) :
    pfv_pairB rows n X S = true ↔ ∀ u v, S.getD u false = true → X.getD v false = true →
      entR (rows.drop n) u v ≠ pos ∧ entR (rows.drop n) v u ≠ pos := by
  unfold pfv_pairB
  rw [Bool.not_eq_true', Bool.or_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true,
    hv_goS_iff, hv_goS_iff]
  constructor
  · rintro ⟨h1, h2⟩ u v hu hv
    refine ⟨fun he => h1 ⟨n + u, v, ?_, hv, ?_⟩, fun he => h2 ⟨n + v, u, ?_, hu, ?_⟩⟩
    · rw [pfv_rf_bit]; simpa using hu
    · rw [pfv_row_drop]; exact he
    · rw [pfv_rf_bit]; simpa using hv
    · rw [pfv_row_drop]; exact he
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hu, hv, he⟩
      rw [pfv_rf_bit] at hu
      obtain ⟨u', rfl⟩ : ∃ u', u = n + u' := ⟨u - n, by omega⟩
      rw [pfv_row_drop] at he
      exact (h u' v (by simpa using hu.2) hv).1 he
    · rintro ⟨u, v, hu, hv, he⟩
      rw [pfv_rf_bit] at hu
      obtain ⟨u', rfl⟩ : ∃ u', u = n + u' := ⟨u - n, by omega⟩
      rw [pfv_row_drop] at he
      exact (h v u' hv (by simpa using hu.2)).2 he

theorem pfv_mainF_iff (rows : List (List SatSym)) (n t : ℕ) (y : Str) : ∀ (k j : ℕ),
    pfv_mainF rows n t k (y.drop ((j + 1) * n)) (hv_B n y j) (hv_Sacc n y j) = true ↔
      (∀ i, j ≤ i → i ≤ j + k → pfv_pairB rows n (hv_B n y i) (hv_Sacc n y i) = true ∧
        hv_permOk (hv_B n y i) (hv_Sacc n y i) = true ∧
        (i < j + k → dv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true)) ∧
      (hv_B n y (j + k)).getD t false = true
  | 0, j => by
    rw [pfv_mainF, Bool.and_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun i hi1 hi2 => ?_, h2⟩
      obtain rfl : i = j := by omega
      exact ⟨h0, h1, fun h => by omega⟩
    · rintro ⟨h, h2⟩
      exact ⟨(h j le_rfl (by omega)).1, (h j le_rfl (by omega)).2.1, h2⟩
  | k + 1, j => by
    have ih := pfv_mainF_iff rows n t y k (j + 1)
    have e1 : (y.drop ((j + 1) * n)).drop n = y.drop ((j + 1 + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
    have e3 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
    rw [pfv_mainF, e1, e2, e3, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ih,
      show j + 1 + k = j + (k + 1) by omega]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, h3, h4⟩
      refine ⟨fun i hi1 hi2 => ?_, h4⟩
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
      · exact ⟨h0, h1, fun _ => h2⟩
      · have := h3 i (by omega) (by omega)
        exact ⟨this.1, this.2.1, fun h => this.2.2 (by omega)⟩
    · rintro ⟨h, h4⟩
      have h0 := h j le_rfl (by omega)
      refine ⟨⟨h0.1, h0.2.1, h0.2.2 (by omega)⟩, fun i hi1 hi2 => ?_, h4⟩
      have := h i (by omega) (by omega)
      exact ⟨this.1, this.2.1, fun h' => this.2.2 (by omega)⟩

theorem pfv_vresR_iff (hr sr tr : List SatSym) (rest : List (List SatSym)) (y : Str) :
    pfv_vresR (hr :: sr :: tr :: rest) y = true ↔
      (hv_B hr.length (lpv_rest y) 0).getD sr.length false = true ∧
      (∀ i ≤ lpv_lead y,
        pfv_pairB rest hr.length (hv_B hr.length (lpv_rest y) i)
          (hv_Sacc hr.length (lpv_rest y) i) = true ∧
        hv_permOk (hv_B hr.length (lpv_rest y) i) (hv_Sacc hr.length (lpv_rest y) i) = true ∧
        (i < lpv_lead y → dv_edgeB rest (hv_B hr.length (lpv_rest y) i)
          (hv_B hr.length (lpv_rest y) (i + 1)) = true)) ∧
      (hv_B hr.length (lpv_rest y) (lpv_lead y)).getD tr.length false = true := by
  unfold pfv_vresR
  set n := hr.length
  have h := pfv_mainF_iff rest n tr.length (lpv_rest y) (lpv_lead y) 0
  have e0 : hv_B n (lpv_rest y) 0 = hv_tk n (lpv_rest y) := by simp [hv_B]
  have eS : hv_Sacc n (lpv_rest y) 0 = List.replicate n false := rfl
  rw [e0, eS, show (0 + 1) * n = n by ring, Nat.zero_add] at h
  rw [Bool.and_eq_true, h, e0]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i hi => h2 i (Nat.zero_le _) hi, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i _ hi => h2 i hi, h3⟩

/-! ## Short certificates -/

theorem pfv_pfLang_iff (w : List SatSym) :
    PFLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ pfv_vres w y = true := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have hcl : ((clauses w).map List.length).sum + (clauses w).length ≤ w.length := by
    have := length_trunc_le w; omega
  unfold pfv_vres
  rcases hc : clauses w with _ | ⟨hr, _ | ⟨sr, _ | ⟨tr, rest⟩⟩⟩
  rotate_left 3
  · simp only [pfv_vresR_iff]
    have hP : PFLang w ↔ ∃ σ : List ℕ, σ.head? = some sr.length ∧ σ.getLast? = some tr.length ∧
        (∀ v ∈ σ, v < hr.length) ∧ σ.Nodup ∧
        (∀ i, i + 1 < σ.length → entR rest (σ.getD i 0) (σ.getD (i + 1) 0) = pos) ∧
        ∀ i j, i < j → j < σ.length →
          entR (rest.drop hr.length) (σ.getD i 0) (σ.getD j 0) ≠ pos ∧
            entR (rest.drop hr.length) (σ.getD j 0) (σ.getD i 0) ≠ pos := by
      unfold PFLang
      rw [hc]
      constructor
      · rintro ⟨_, _, _, _, he, h⟩
        simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact h
      · intro h
        exact ⟨_, _, _, _, rfl, h⟩
    rw [hP]
    rw [hc] at hcl
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hcl
    set n := hr.length
    set F := rest.drop n
    constructor
    · rintro ⟨σ, hhd, hlast, hlt, hnd, hadj, hpair⟩
      set L := σ.length with hL
      set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
      have hsg : ∀ i < L, sg i < n := fun i hi => by
        have hm : σ.getD i 0 ∈ σ := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        exact hlt _ hm
      have hinj : ∀ i < L, ∀ j < L, sg i = sg j → i = j := by
        intro i hi j hj h
        simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
          List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
        exact (hnd.getElem_inj_iff).1 h
      have hL1 : 1 ≤ L := by
        rcases σ with _ | ⟨x, σ'⟩
        · simp at hhd
        · simp [hL]
      have hn0 : 0 < n := by have := hsg 0 (by omega); omega
      have hLn : L ≤ n := by
        have hsub : σ ⊆ List.range n := fun x hx => List.mem_range.2 (hlt x hx)
        simpa using (List.subperm_of_subset hnd hsub).length_le
      set Bs : Str := (List.range (L * n)).map fun p => decide (sg (p / n) = p % n) with hBs
      have hB : ∀ i < L, ∀ v, (hv_B n Bs i).getD v false = decide (v = sg i) := by
        intro i hi v
        rw [hv_B_bit]
        by_cases hv : v < n
        · have hp' : i * n + v < L * n := by nlinarith
          simp only [Bs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
            Option.map_some, Option.getD_some]
          rw [show (i * n + v) / n = i by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
              show (i * n + v) % n = v by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
          simp [hv, eq_comm]
        · have := hsg i hi
          simp only [hv, decide_false, Bool.false_and]
          symm; simp only [decide_eq_false_iff_not]; omega
      have hS : ∀ i < L, ∀ u, (hv_Sacc n Bs i).getD u false = true ↔ ∃ i' < i, u = sg i' := by
        intro i hi u
        rw [hv_Sacc_bit]
        constructor
        · rintro ⟨i', hi', h⟩
          rw [hB i' (by omega), decide_eq_true_iff] at h
          exact ⟨i', hi', h⟩
        · rintro ⟨i', hi', rfl⟩
          exact ⟨i', hi', by rw [hB i' (by omega)]; simp⟩
      have hs0 : sg 0 = sr.length := by
        rcases σ with _ | ⟨x, σ'⟩
        · simp at hhd
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          simp [sg, hhd]
      have hta : sg (L - 1) = tr.length := by
        rw [List.getLast?_eq_getElem?] at hlast
        show σ.getD (L - 1) 0 = _
        rw [List.getD_eq_getElem?_getD, hL, hlast]; rfl
      refine ⟨List.replicate (L - 1) true ++ false :: Bs, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate, List.length_cons, Bs,
          List.length_map, List.length_range]
        have h1 : L * n ≤ n * n := Nat.mul_le_mul_right _ hLn
        have h2 : n + 3 ≤ w.length := by omega
        have h3 : L - 1 + (L * n + 1) = L + L * n := by omega
        rw [h3]
        nlinarith
      rw [lpv_lead_rep, lpv_rest_rep]
      refine ⟨?_, fun i hi => ⟨?_, ?_, fun hi1 => ?_⟩, ?_⟩
      · rw [hB 0 hL1, hs0]; simp
      · rw [pfv_pairB_iff]
        intro u v hu hv
        obtain ⟨i', hi', rfl⟩ := (hS i (by omega) u).1 hu
        rw [hB i (by omega), decide_eq_true_iff] at hv
        subst hv
        exact hpair i' i hi' (by omega)
      · rw [hv_permOk_iff]
        refine ⟨sg i, hB i (by omega), ?_⟩
        rcases h : (hv_Sacc n Bs i).getD (sg i) false
        · rfl
        · obtain ⟨i', hi', h'⟩ := (hS i (by omega) (sg i)).1 h
          have := hinj i (by omega) i' (by omega) h'
          omega
      · rw [dv_edgeB_iff]
        exact ⟨sg i, sg (i + 1), hadj i (by omega), by rw [hB i (by omega)]; simp,
          by rw [hB _ (by omega)]; simp⟩
      · rw [hB _ (by omega), hta]; simp
    · rintro ⟨y, -, hs, H, ht⟩
      set a := lpv_lead y
      set R0 := lpv_rest y
      have hex : ∀ i, i ≤ a → ∃ u, (∀ v, (hv_B n R0 i).getD v false = decide (v = u)) ∧
          (hv_Sacc n R0 i).getD u false = false := fun i hi =>
        (hv_permOk_iff _ _).1 (H i hi).2.1
      choose! sg hsg1 hsg2 using hex
      have hlt : ∀ i ≤ a, sg i < n := by
        intro i hi
        have := hsg1 i hi (sg i)
        rw [hv_B_bit] at this
        simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
        exact this.1
      have hinj : ∀ i ≤ a, ∀ j ≤ a, sg i = sg j → i = j := by
        intro i hi j hj h
        by_contra hne
        wlog hij : j < i generalizing i j
        · exact this j hj i hi h.symm (Ne.symm hne) (by omega)
        have hb : (hv_B n R0 j).getD (sg i) false = true := by rw [hsg1 j hj, h]; simp
        have := (hv_Sacc_bit n R0 i (sg i)).2 ⟨j, hij, hb⟩
        rw [hsg2 i hi] at this
        exact absurd this (by simp)
      have hbit : ∀ i ≤ a, ∀ v, (hv_B n R0 i).getD v false = true ↔ v = sg i := by
        intro i hi v; rw [hsg1 i hi]; simp
      have hget : ∀ i ≤ a, ((List.range (a + 1)).map sg).getD i 0 = sg i := by
        intro i hi
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
      refine ⟨(List.range (a + 1)).map sg, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.head?_cons, Option.some.injEq]
        exact ((hbit 0 (Nat.zero_le _) _).1 hs).symm
      · rw [List.getLast?_eq_getElem?]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        rw [List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.some.injEq]
        exact ((hbit a le_rfl _).1 ht).symm
      · intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact hlt i (by omega)
      · exact List.Nodup.map_on (fun x hx z hz h => hinj x (by simpa [Nat.lt_succ_iff] using hx)
          z (by simpa [Nat.lt_succ_iff] using hz) h) List.nodup_range
      · intro i hi
        simp only [List.length_map, List.length_range] at hi
        rw [hget i (by omega), hget (i + 1) (by omega)]
        obtain ⟨u, v, he, h1, h2⟩ := (dv_edgeB_iff _ _ _).1 ((H i (by omega)).2.2 (by omega))
        rw [hbit i (by omega)] at h1; rw [hbit _ (by omega)] at h2
        subst h1 h2
        exact he
      · intro i j hij hj
        simp only [List.length_map, List.length_range] at hj
        rw [hget i (by omega), hget j (by omega)]
        have hp := (pfv_pairB_iff _ _ _ _).1 (H j (by omega)).1 (sg i) (sg j)
          ((hv_Sacc_bit n R0 j (sg i)).2 ⟨i, hij, by rw [hbit i (by omega)]⟩)
          (by rw [hbit j (by omega)])
        exact hp
  all_goals
    simp [PFLang, hc, pfv_vresR]

end Pnp.Karp.PathForb
