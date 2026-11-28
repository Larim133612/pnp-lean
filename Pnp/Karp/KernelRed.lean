import Pnp.Karp.Kernel
import Pnp.Karp.SetSplitRed

/-!
# KERNEL: correctness of the reduction from SAT

`sat_iff_ker`: `SATLang w ↔ KerLang (kerT w)`.
-/

namespace Pnp.Karp.Kernel

open Pnp.CookLevin SatSym Pnp.Karp.SetSplit

theorem kr_getD_append {α : Type*} (l₁ l₂ : List α) (j : ℕ) (d : α) :
    (l₁ ++ l₂).getD j d = if j < l₁.length then l₁.getD j d else l₂.getD (j - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]

theorem kr_getD_rep (t j : ℕ) : (List.replicate t zero).getD j zero = zero := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem kr_len_fm {α : Type*} (p : ℕ) (f : ℕ → List α) (hf : ∀ m, (f m).length = p) :
    ∀ n, ((List.range n).flatMap f).length = p * n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, kr_len_fm p f hf n]
    simp [hf, Nat.mul_succ]

theorem kr_get_fm {α : Type*} (p : ℕ) (f : ℕ → List α) (hf : ∀ m, (f m).length = p) :
    ∀ n m k, m < n → k < p → ((List.range n).flatMap f)[p * m + k]? = (f m)[k]?
  | 0, _, _, hm, _ => by omega
  | n + 1, m, k, hm, hk => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge m n with h | h
    · rw [List.getElem?_append_left (by rw [kr_len_fm p f hf]; nlinarith),
        kr_get_fm p f hf n m k h hk]
    · have : m = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [kr_len_fm p f hf]; omega), kr_len_fm p f hf]
      simp

theorem kr_cRows_len (cs : List (List SatSym)) : (cRows cs).length = 3 * cs.length :=
  kr_len_fm 3 _ (fun _ => by simp) _

theorem kr_lRows_len (M N : ℕ) : (lRows M N).length = 2 * N :=
  kr_len_fm 2 _ (fun _ => by simp) _

theorem kr_row_c (cs : List (List SatSym)) (N m k : ℕ) (hm : m < cs.length) (hk : k < 3) :
    (cRows cs ++ lRows cs.length N).getD (3 * m + k) [] = cRow cs.length m k (cs.getD m []) := by
  rw [kr_getD_append, if_pos (by rw [kr_cRows_len]; omega), List.getD_eq_getElem?_getD]
  unfold cRows
  rw [kr_get_fm 3 _ (fun _ => by simp) _ m k hm hk]
  simp [hk]

theorem kr_row_l0 (cs : List (List SatSym)) (N i : ℕ) (hi : i < N) :
    (cRows cs ++ lRows cs.length N).getD (3 * cs.length + 2 * i) [] =
      List.replicate (3 * cs.length + 2 * i + 1) zero ++ [pos] := by
  rw [kr_getD_append, if_neg (by rw [kr_cRows_len]; omega), kr_cRows_len,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
  unfold lRows
  rw [show 2 * i = 2 * i + 0 by rfl, kr_get_fm 2 _ (fun _ => by simp) _ i 0 hi (by omega)]
  simp

theorem kr_row_l1 (cs : List (List SatSym)) (N i : ℕ) (hi : i < N) :
    (cRows cs ++ lRows cs.length N).getD (3 * cs.length + 2 * i + 1) [] =
      List.replicate (3 * cs.length + 2 * i) zero ++ [pos] := by
  rw [kr_getD_append, if_neg (by rw [kr_cRows_len]; omega), kr_cRows_len,
    show 3 * cs.length + 2 * i + 1 - 3 * cs.length = 2 * i + 1 by omega,
    List.getD_eq_getElem?_getD]
  unfold lRows
  rw [kr_get_fm 2 _ (fun _ => by simp) _ i 1 hi (by omega)]
  simp

theorem kr_lit_pos (t j : ℕ) : (List.replicate t zero ++ [pos]).getD j zero = pos ↔ j = t := by
  rw [kr_getD_append, List.length_replicate]
  split_ifs with h
  · rw [kr_getD_rep]; simp; omega
  · rcases Nat.lt_or_ge (j - t) 1 with h' | h'
    · rw [show j - t = 0 by omega]; simp; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h')]; simp; omega

theorem kr_trip (k e : ℕ) (hk : k < 3) :
    (trip k).getD e zero = pos ↔ e = (k + 1) % 3 := by
  rcases Nat.lt_or_ge e 3 with he | he
  · interval_cases k <;> interval_cases e <;> simp [trip]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by interval_cases k <;> simp [trip] <;> omega)]
    simp; omega

theorem kr_cRow (M m k : ℕ) (c : List SatSym) (j : ℕ) (hm : m < M) (hk : k < 3) :
    (cRow M m k c).getD j zero = pos ↔
      j = 3 * m + (k + 1) % 3 ∨ (3 * M ≤ j ∧ (dbl c).getD (j - 3 * M) zero = pos) := by
  have ht : (trip k).length = 3 := by interval_cases k <;> rfl
  unfold cRow
  rw [kr_getD_append, kr_getD_append, kr_getD_append]
  simp only [List.length_append, List.length_replicate, ht]
  have e1 : 3 * m + 3 + 3 * (M - 1 - m) = 3 * M := by omega
  rw [e1]
  split_ifs with h1 h2 h3
  · rw [kr_getD_rep]; simp
    have : (k + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    omega
  · rw [kr_trip k _ hk]
    have : (k + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    constructor
    · intro h; left; omega
    · rintro (h | h) <;> omega
  · rw [kr_getD_rep]; simp; omega
  · have : (k + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    constructor
    · intro h; right; exact ⟨by omega, h⟩
    · rintro (h | ⟨_, h⟩)
      · omega
      · exact h

theorem kr_sep_cRow (M m k : ℕ) (c : List SatSym) : sep ∉ cRow M m k c := by
  unfold cRow
  simp only [List.mem_append, not_or]
  refine ⟨⟨⟨by simp [List.mem_replicate], ?_⟩, by simp [List.mem_replicate]⟩, ssr_sep_dbl c⟩
  unfold trip; split_ifs <;> simp

theorem kr_clauses (w : List SatSym) :
    clauses (kerT w) = cRows (clauses w) ++ lRows (clauses w).length w.length := by
  refine Pnp.Karp.Clique.clauses_flatMap _ fun c hc => ?_
  rcases List.mem_append.1 hc with hc | hc
  · simp only [cRows, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc
    exact kr_sep_cRow _ _ _ _
  · simp only [lRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain ⟨_, _, rfl | rfl⟩ := hc <;> simp [List.mem_replicate]

section
variable (cs : List (List SatSym)) (N : ℕ)

theorem kr_arc_c (m k j : ℕ) (hm : m < cs.length) (hk : k < 3) :
    arc (cRows cs ++ lRows cs.length N) (3 * m + k) j ↔
      j = 3 * m + (k + 1) % 3 ∨
        (3 * cs.length ≤ j ∧ (dbl (cs.getD m [])).getD (j - 3 * cs.length) zero = pos) := by
  unfold arc Pnp.Karp.CommonSub.ent
  rw [kr_row_c cs N m k hm hk, kr_cRow _ _ _ _ _ hm hk]

theorem kr_arc_l0 (i j : ℕ) (hi : i < N) :
    arc (cRows cs ++ lRows cs.length N) (3 * cs.length + 2 * i) j ↔
      j = 3 * cs.length + 2 * i + 1 := by
  unfold arc Pnp.Karp.CommonSub.ent
  rw [kr_row_l0 cs N i hi, kr_lit_pos]

theorem kr_arc_l1 (i j : ℕ) (hi : i < N) :
    arc (cRows cs ++ lRows cs.length N) (3 * cs.length + 2 * i + 1) j ↔
      j = 3 * cs.length + 2 * i := by
  unfold arc Pnp.Karp.CommonSub.ent
  rw [kr_row_l1 cs N i hi, kr_lit_pos]

end

/-- Classification of the vertices. -/
theorem kr_cases (M N v : ℕ) (hv : v < 3 * M + 2 * N) :
    (∃ m k, m < M ∧ k < 3 ∧ v = 3 * m + k) ∨ (∃ i, i < N ∧ v = 3 * M + 2 * i) ∨
      (∃ i, i < N ∧ v = 3 * M + 2 * i + 1) := by
  rcases Nat.lt_or_ge v (3 * M) with h | h
  · exact Or.inl ⟨v / 3, v % 3, by omega, by omega, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (v - 3 * M) with h2 | h2
    · exact Or.inr (Or.inl ⟨(v - 3 * M) / 2, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨(v - 3 * M) / 2, by omega, by omega⟩)

theorem kr_fwd (w : List SatSym) (a : ℕ → Bool) (ha : ∀ c ∈ clauses w, ClauseSat a c) :
    KerLang (kerT w) := by
  unfold KerLang
  rw [kr_clauses]
  set cs := clauses w with hcs
  set N := w.length with hN
  set M := cs.length with hM
  have hlen : (cRows cs ++ lRows M N).length = 3 * M + 2 * N := by
    rw [List.length_append, kr_cRows_len, kr_lRows_len]
  rw [hlen]
  let P : ℕ → Prop := fun v => 3 * M ≤ v ∧ (a ((v - 3 * M) / 2) = true ↔ (v - 3 * M) % 2 = 0)
  have P0 : ∀ i, P (3 * M + 2 * i) ↔ a i = true := fun i => by
    simp only [P]; rw [show 3 * M + 2 * i - 3 * M = 2 * i by omega]
    simp
  have P1 : ∀ i, P (3 * M + 2 * i + 1) ↔ a i = false := fun i => by
    simp only [P]; rw [show 3 * M + 2 * i + 1 - 3 * M = 2 * i + 1 by omega,
      show (2 * i + 1) / 2 = i by omega]
    simp; omega
  have Pc : ∀ m k, k < 3 → m < M → ¬ P (3 * m + k) := fun m k hk hm h => by
    simp only [P] at h; omega
  refine ⟨(Finset.range (3 * M + 2 * N)).filter P, fun v hv => by simpa using (Finset.mem_filter.1 hv).1,
    fun u hu v hv huv harc => ?_, fun v hv hvK => ?_⟩
  · have huP := (Finset.mem_filter.1 hu).2
    have hvP := (Finset.mem_filter.1 hv).2
    rcases kr_cases M N u (by simpa using (Finset.mem_filter.1 hu).1) with
      ⟨m, k, hm, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Pc m k hk hm huP
    · rw [kr_arc_l0 cs N i v hi] at harc; subst harc
      rw [P0] at huP; rw [P1] at hvP; simp_all
    · rw [kr_arc_l1 cs N i v hi] at harc; subst harc
      rw [P1] at huP; rw [P0] at hvP; simp_all
  · have hvP : ¬ P v := fun h => hvK (Finset.mem_filter.2 ⟨by simpa using hv, h⟩)
    rcases kr_cases M N v hv with ⟨m, k, hm, hk, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · have hcm : cs.getD m [] ∈ clauses w := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; exact List.getElem_mem _
      obtain ⟨j, hj, hl⟩ := ha _ hcm
      have hjN : j < N := lt_of_lt_of_le hj (Pnp.Karp.SetSplit.ssr_len w _ hcm)
      revert hl; cases hs : (cs.getD m []).getD j zero <;> simp only [litTrue] <;> intro hl
      · refine ⟨3 * M + 2 * j, Finset.mem_filter.2 ⟨by simp; omega, (P0 j).2 hl⟩, ?_⟩
        rw [kr_arc_c cs N m k _ hm hk]; right
        refine ⟨by omega, ?_⟩
        rw [show 3 * M + 2 * j - 3 * M = 2 * j by omega]; exact (ssr_even _ j).2 hs
      · refine ⟨3 * M + 2 * j + 1, Finset.mem_filter.2 ⟨by simp; omega, (P1 j).2 hl⟩, ?_⟩
        rw [kr_arc_c cs N m k _ hm hk]; right
        refine ⟨by omega, ?_⟩
        rw [show 3 * M + 2 * j + 1 - 3 * M = 2 * j + 1 by omega]; exact (ssr_odd _ j).2 hs
      · exact hl.elim
      · exact hl.elim
    · refine ⟨3 * M + 2 * i + 1, Finset.mem_filter.2 ⟨by simp; omega, (P1 i).2 ?_⟩,
        (kr_arc_l0 cs N i _ hi).2 rfl⟩
      rw [P0] at hvP; simpa using hvP
    · refine ⟨3 * M + 2 * i, Finset.mem_filter.2 ⟨by simp; omega, (P0 i).2 ?_⟩,
        (kr_arc_l1 cs N i _ hi).2 rfl⟩
      rw [P1] at hvP; simpa using hvP

theorem kr_bwd (w : List SatSym) (h : KerLang (kerT w)) :
    ∃ a : ℕ → Bool, ∀ c ∈ clauses w, ClauseSat a c := by
  unfold KerLang at h
  rw [kr_clauses] at h
  set cs := clauses w with hcs
  set N := w.length with hN
  set M := cs.length with hM
  have hlen : (cRows cs ++ lRows M N).length = 3 * M + 2 * N := by
    rw [List.length_append, kr_cRows_len, kr_lRows_len]
  rw [hlen] at h
  obtain ⟨K, hKlt, hind, hdom⟩ := h
  -- no clause vertex in `K`
  have hnc : ∀ m k, m < M → k < 3 → 3 * m + k ∉ K := by
    intro m k hm hk hu
    have hk1 : (k + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    have harc1 := (kr_arc_c cs N m k (3 * m + (k + 1) % 3) hm hk).2 (Or.inl rfl)
    have hvK : 3 * m + (k + 1) % 3 ∉ K := fun hv =>
      hind _ hu _ hv (by omega) harc1
    obtain ⟨x, hx, hxa⟩ := hdom _ (by omega) hvK
    rw [kr_arc_c cs N m _ x hm hk1] at hxa
    rcases hxa with hxa | hxa
    · have hk2 : ((k + 1) % 3 + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
      have : arc (cRows cs ++ lRows M N) (3 * m + ((k + 1) % 3 + 1) % 3) (3 * m + k) := by
        rw [kr_arc_c cs N m _ _ hm hk2]; left; omega
      exact hind _ (hxa ▸ hx) _ hu (by omega) this
    · exact hind _ hu _ hx (by omega) ((kr_arc_c cs N m k x hm hk).2 (Or.inr hxa))
  refine ⟨fun i => decide (3 * M + 2 * i ∈ K), fun c hc => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
  have hcm : cs.getD m [] = cs[m] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; rfl
  obtain ⟨x, hx, hxa⟩ := hdom (3 * m + 0) (by omega) (hnc m 0 hm (by omega))
  rw [kr_arc_c cs N m 0 x hm (by omega)] at hxa
  rcases hxa with hxa | ⟨hxM, hxa⟩
  · exact (hnc m 1 hm (by omega) (by simpa [hxa] using hx)).elim
  rw [hcm] at hxa
  have hxl := hKlt x hx
  rcases ssr_mem _ _ hxa with ⟨he, hs⟩ | ⟨he, hs⟩
  · refine ⟨(x - 3 * M) / 2, ssr_lt (by rw [hs]; decide), ?_⟩
    rw [hs]; simp only [litTrue, decide_eq_true_eq]
    rw [show 3 * M + 2 * ((x - 3 * M) / 2) = x by omega]; exact hx
  · have hl := ssr_lt (c := cs[m]) (i := (x - 3 * M) / 2) (by rw [hs]; decide)
    refine ⟨(x - 3 * M) / 2, hl, ?_⟩
    rw [hs]; simp only [litTrue, decide_eq_false_iff_not]
    intro hy
    have hiN : (x - 3 * M) / 2 < N :=
      lt_of_lt_of_le hl (Pnp.Karp.SetSplit.ssr_len w _ (List.getElem_mem _))
    have hx' : x = 3 * M + 2 * ((x - 3 * M) / 2) + 1 := by omega
    have ha := (kr_arc_l1 cs N _ (3 * M + 2 * ((x - 3 * M) / 2)) hiN).2 rfl
    rw [← hx'] at ha
    exact hind x hx _ hy (by omega) ha

theorem sat_iff_ker (w : List SatSym) : SATLang w ↔ KerLang (kerT w) := by
  rw [clauses_sat_iff]
  exact ⟨fun ⟨a, ha⟩ => kr_fwd w a ha, kr_bwd w⟩

end Pnp.Karp.Kernel
