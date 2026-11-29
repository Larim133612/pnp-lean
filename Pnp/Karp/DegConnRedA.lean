import Pnp.Karp.DegConn

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH: graph lemmas for the reduction

Abstract facts about an edge set `E` of ordered pairs `(a, b)`, `a < b < n`:

* `dcr_sum_deg`: the degrees sum to `2 |E|`;
* `dcr_two_nbrs`: degree `≥ 2` gives two distinct neighbours;
* `dcr_three_nbrs`: three distinct neighbours give degree `≥ 3`;
* `dcr_ham_of_regular`: if every degree is `≥ 2` and `≤ 2` and `E` connects all of `[0, n)`,
  then some ordering of `[0, n)` is a cycle along `link E` (a longest path closes up).
-/

namespace Pnp.Karp.DegConn

theorem dcr_link_irrefl {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2) (v : ℕ) :
    ¬ link E v v := by
  rintro (h | h) <;> exact absurd (hE _ h) (lt_irrefl _)

theorem dcr_link_symm {E : Finset (ℕ × ℕ)} {a b : ℕ} (h : link E a b) : link E b a :=
  Or.symm h

theorem dcr_rtg_symm {E : Finset (ℕ × ℕ)} {a b : ℕ} (h : Relation.ReflTransGen (link E) a b) :
    Relation.ReflTransGen (link E) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (dcr_link_symm hbc) ih

theorem dcr_sum_deg {E : Finset (ℕ × ℕ)} {n : ℕ} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    ∑ v ∈ Finset.range n, deg E v = 2 * E.card := by
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ e ∈ E, (∑ v ∈ Finset.range n, if e.1 = v ∨ e.2 = v then 1 else 0) = 2 := by
    intro e he
    obtain ⟨h1, h2⟩ := hE e he
    have hs : ∀ v, (if e.1 = v ∨ e.2 = v then 1 else 0) =
        (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
      intro v; split_ifs <;> omega
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range]
    rw [if_pos (by omega), if_pos h2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

theorem dcr_two_nbrs {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2) {v : ℕ}
    (h : 2 ≤ deg E v) : ∃ a b, a ≠ b ∧ link E v a ∧ link E v b := by
  unfold deg at h
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.1 h
  rw [Finset.mem_filter] at he hf
  have oth : ∀ g : ℕ × ℕ, g ∈ E → (g.1 = v ∨ g.2 = v) →
      link E v (if g.1 = v then g.2 else g.1) := by
    rintro ⟨g1, g2⟩ hg hv
    simp only at hv ⊢
    split_ifs with h1
    · subst h1; exact Or.inl hg
    · have : g2 = v := hv.resolve_left h1
      subst this; exact Or.inr hg
  refine ⟨_, _, ?_, oth e he.1 he.2, oth f hf.1 hf.2⟩
  intro heq
  apply hef
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  have he' := hE _ he.1
  have hf' := hE _ hf.1
  simp only at he hf he' hf' heq
  rcases he with ⟨-, he⟩
  rcases hf with ⟨-, hf⟩
  split_ifs at heq with h1 h2 h2 <;> (rw [Prod.mk.injEq]; omega)

theorem dcr_three_nbrs {E : Finset (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2) {v a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : link E v a) (hb : link E v b) (hc : link E v c) : 3 ≤ deg E v := by
  have mem : ∀ w, link E v w → (min v w, max v w) ∈ E.filter fun e => e.1 = v ∨ e.2 = v := by
    intro w hw
    rw [Finset.mem_filter]
    rcases hw with hw | hw
    · have := hE _ hw
      simp only at this
      rw [min_eq_left this.le, max_eq_right this.le]
      exact ⟨hw, Or.inl rfl⟩
    · have := hE _ hw
      simp only at this
      rw [min_eq_right this.le, max_eq_left this.le]
      exact ⟨hw, Or.inr rfl⟩
  have inj : ∀ w w', w ≠ w' → (min v w, max v w) ≠ (min v w', max v w') := by
    intro w w' hw h
    rw [Prod.mk.injEq] at h
    omega
  unfold deg
  have hsub : ({(min v a, max v a), (min v b, max v b), (min v c, max v c)} : Finset (ℕ × ℕ)) ⊆
      E.filter fun e => e.1 = v ∨ e.2 = v := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    exacts [mem a ha, mem b hb, mem c hc]
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_eq_three.2 ⟨_, _, _, inj a b hab, inj a c hac, inj b c hbc, rfl⟩] at h3
  exact h3

/-- A path along `link E` through distinct vertices `< n`. -/
def dcr_IsPath (E : Finset (ℕ × ℕ)) (n : ℕ) (P : List ℕ) : Prop :=
  P.Nodup ∧ (∀ x ∈ P, x < n) ∧ ∀ i, i + 1 < P.length → link E (P.getD i 0) (P.getD (i + 1) 0)

theorem dcr_path_length_le {E : Finset (ℕ × ℕ)} {n : ℕ} {P : List ℕ} (h : dcr_IsPath E n P) :
    P.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.1]
  calc P.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun x hx => Finset.mem_range.2 (h.2.1 x (List.mem_toFinset.1 hx))
    _ = n := Finset.card_range n

theorem dcr_path_append {E : Finset (ℕ × ℕ)} {n : ℕ} {P : List ℕ} (h : dcr_IsPath E n P)
    (hP : P ≠ []) {w : ℕ} (hw : w < n) (hwP : w ∉ P)
    (hl : link E (P.getD (P.length - 1) 0) w) : dcr_IsPath E n (P ++ [w]) := by
  have hlen : 0 < P.length := List.length_pos_iff.2 hP
  refine ⟨List.nodup_append.2 ⟨h.1, List.nodup_singleton w, ?_⟩, ?_, ?_⟩
  · intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; exact fun e => hwP (e ▸ ha)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.2.1 x hx
    · rw [List.mem_singleton.1 hx]; exact hw
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [List.getD_append _ _ _ _ (by omega)]
    by_cases hi' : i + 1 < P.length
    · rw [List.getD_append _ _ _ _ hi']; exact h.2.2 i hi'
    · rw [List.getD_append_right _ _ _ _ (by omega), show i + 1 - P.length = 0 by omega,
        show i = P.length - 1 by omega]
      exact hl

theorem dcr_path_cons {E : Finset (ℕ × ℕ)} {n : ℕ} {P : List ℕ} (h : dcr_IsPath E n P)
    {w : ℕ} (hw : w < n) (hwP : w ∉ P)
    (hl : link E w (P.getD 0 0)) : dcr_IsPath E n (w :: P) := by
  refine ⟨List.nodup_cons.2 ⟨hwP, h.1⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact h.2.1 x hx
  · intro i hi
    cases i with
    | zero => simpa using hl
    | succ i =>
      simp only [List.getD_cons_succ]
      exact h.2.2 i (by simp at hi; omega)

theorem dcr_getD_mem {P : List ℕ} {i : ℕ} (hi : i < P.length) : P.getD i 0 ∈ P := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem dcr_getD_inj {P : List ℕ} (hn : P.Nodup) {i j : ℕ} (hi : i < P.length)
    (hj : j < P.length) (h : P.getD i 0 = P.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff hn).1 h

theorem dcr_mem_getD {P : List ℕ} {x : ℕ} (h : x ∈ P) : ∃ j < P.length, P.getD j 0 = x := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 h
  exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj, e]⟩

theorem dcr_succ_mod {i k : ℕ} (hi : i < k) : (i + 1) % k = if i + 1 = k then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem dcr_link_lt {E : Finset (ℕ × ℕ)} {n : ℕ} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n)
    {v w : ℕ} (h : link E v w) : w < n := by
  rcases h with h | h
  · exact (hE _ h).2
  · have := hE _ h; simp only at this; omega

/-- A connected graph with all degrees exactly `2` on `n ≥ 1` vertices has a Hamiltonian cycle
along `link E`. -/
theorem dcr_ham_of_regular {E : Finset (ℕ × ℕ)} {n : ℕ} (hn : 1 ≤ n)
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (hd2 : ∀ v < n, deg E v ≤ 2)
    (hd1 : ∀ v < n, 2 ≤ deg E v)
    (hcon : ∀ u < n, ∀ v < n, Relation.ReflTransGen (link E) u v) :
    ∃ σ : List ℕ, σ.Perm (List.range n) ∧
      ∀ i < σ.length, link E (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0) := by
  classical
  have hE1 : ∀ e ∈ E, e.1 < e.2 := fun e he => (hE e he).1
  let Q : ℕ → Prop := fun k => ∃ P, P.length = k ∧ dcr_IsPath E n P
  have hQ1 : Q 1 := ⟨[0], rfl, List.nodup_singleton 0,
    fun x hx => by rw [List.mem_singleton.1 hx]; exact hn, fun i hi => by simp at hi⟩
  obtain ⟨P, hPl, hP⟩ : Q (Nat.findGreatest Q n) := Nat.findGreatest_spec hn hQ1
  set k := Nat.findGreatest Q n with hk
  have hk1 : 1 ≤ k := Nat.le_findGreatest hn hQ1
  have hmax : ¬ Q (k + 1) := fun hq => by
    obtain ⟨P', hl', hP'⟩ := hq
    have := dcr_path_length_le hP'
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (by omega) ⟨P', hl', hP'⟩
  have hPne : P ≠ [] := fun e => by rw [e] at hPl; simp at hPl; omega
  have hlt : ∀ x ∈ P, x < n := hP.2.1
  have hgl : ∀ i < k, P.getD i 0 < n := fun i hi => hlt _ (dcr_getD_mem (by omega))
  have hinj : ∀ i j, i < k → j < k → P.getD i 0 = P.getD j 0 → i = j :=
    fun i j hi hj h => dcr_getD_inj hP.1 (by omega) (by omega) h
  have hpath : ∀ i, i + 1 < k → link E (P.getD i 0) (P.getD (i + 1) 0) :=
    fun i hi => hP.2.2 i (by omega)
  -- neighbours of the ends are in `P` (maximality)
  have hlast : ∀ w, link E (P.getD (k - 1) 0) w → w ∈ P := by
    intro w hw
    by_contra hwP
    exact hmax ⟨P ++ [w], by simp [hPl],
      dcr_path_append hP hPne (dcr_link_lt hE hw) hwP (by rw [hPl]; exact hw)⟩
  have hfirst : ∀ w, link E (P.getD 0 0) w → w ∈ P := by
    intro w hw
    by_contra hwP
    exact hmax ⟨w :: P, by simp [hPl],
      dcr_path_cons hP (dcr_link_lt hE hw) hwP (dcr_link_symm hw)⟩
  -- an interior vertex has no third neighbour
  have hthree : ∀ i, 0 < i → i + 1 < k → ∀ w, link E (P.getD i 0) w →
      w = P.getD (i - 1) 0 ∨ w = P.getD (i + 1) 0 := by
    intro i hi0 hik w hw
    by_contra hc
    rw [not_or] at hc
    have h1 : link E (P.getD i 0) (P.getD (i - 1) 0) := by
      have := hpath (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      exact dcr_link_symm this
    have hne : P.getD (i - 1) 0 ≠ P.getD (i + 1) 0 := fun e => by
      have := hinj _ _ (by omega) (by omega) e; omega
    have := dcr_three_nbrs hE1 hne (Ne.symm hc.1) (Ne.symm hc.2) h1 (hpath i hik) hw
    have := hd2 _ (hgl i (by omega)); omega
  have hclosed : ∀ x ∈ P, ∀ w, link E x w → w ∈ P := by
    intro x hx w hw
    obtain ⟨i, hi, rfl⟩ := dcr_mem_getD hx
    rw [hPl] at hi
    by_cases h0 : i = 0
    · subst h0; exact hfirst w hw
    by_cases hl : i = k - 1
    · subst hl; exact hlast w hw
    rcases hthree i (by omega) (by omega) w hw with rfl | rfl
    · exact dcr_getD_mem (by omega)
    · exact dcr_getD_mem (by omega)
  -- `P` contains every vertex
  have hall : ∀ v < n, v ∈ P := by
    intro v hv
    have hr := hcon _ (hgl 0 (by omega)) v hv
    clear hv
    induction hr with
    | refl => exact dcr_getD_mem (by omega)
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  have hperm : P.Perm (List.range n) :=
    (List.perm_ext_iff_of_nodup hP.1 List.nodup_range).2 fun a =>
      ⟨fun ha => List.mem_range.2 (hlt a ha), fun ha => hall a (List.mem_range.1 ha)⟩
  -- the last vertex is linked to the first
  obtain ⟨a, b, hab, ha, hb⟩ := dcr_two_nbrs hE1 (hd1 _ (hgl (k - 1) (by omega)))
  have hk2 : 2 ≤ k := by
    by_contra hc
    have hk1' : k = 1 := by omega
    obtain ⟨j, hj, rfl⟩ := dcr_mem_getD (hlast a ha)
    rw [hPl] at hj
    have : j = k - 1 := by omega
    rw [this] at ha; exact dcr_link_irrefl hE1 _ ha
  obtain ⟨q, hq, hqne⟩ : ∃ q, link E (P.getD (k - 1) 0) q ∧ q ≠ P.getD (k - 2) 0 := by
    by_cases h : a = P.getD (k - 2) 0
    · exact ⟨b, hb, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  have hcyc : link E (P.getD (k - 1) 0) (P.getD 0 0) := by
    obtain ⟨j, hj, rfl⟩ := dcr_mem_getD (hlast q hq)
    rw [hPl] at hj
    have hj1 : j ≠ k - 1 := fun e => by rw [e] at hq; exact dcr_link_irrefl hE1 _ hq
    have hj2 : j ≠ k - 2 := fun e => hqne (by rw [e])
    by_cases hj0 : j = 0
    · subst hj0; exact hq
    exfalso
    rcases hthree j (by omega) (by omega) _ (dcr_link_symm hq) with e | e
    · have := hinj _ _ (by omega) (by omega) e; omega
    · have := hinj _ _ (by omega) (by omega) e; omega
  refine ⟨P, hperm, fun i hi => ?_⟩
  rw [hPl] at hi ⊢
  rw [dcr_succ_mod hi]
  split_ifs with h
  · rw [show i = k - 1 by omega]; exact hcyc
  · exact hpath i (by omega)

end Pnp.Karp.DegConn
