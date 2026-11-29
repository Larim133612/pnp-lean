import Pnp.Karp.PartIsoVerD
import Pnp.Karp.PartTriNP

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS ∈ NP (official definition)

The checking relation is `pix_res w y = true` (`Pnp/Karp/PartIsoVerC.lean`,
`Pnp/Karp/PartIsoVerD.lean`): with `h = |hr|` and `n = |G|`, the certificate is read as `n`
blocks of `n` bits, the one-hot codes of an ordering `σ` of the vertices of `G`; the classes are
the consecutive groups `σ_{t h}, …, σ_{t h + h - 1}` and the position of `σ_{t h + a}` is `a`.

* `pix_lang_iff`: `PILang w ↔ ∃ y, |y| ≤ |w|^2 ∧ pix_res w y`.  For `→`, list the classes one
  after the other, each ordered by position (`pix_pick`); for `←`, the class of the vertex `σ_v`
  is `v / h` and its position `v % h`;
* `pi_in_np`: `PILang ∈ NP`, via `pix_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.PartIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Ham
  Pnp.Karp.PartTri

/-! ## Arithmetic and list facts -/

theorem pix_divmod {h : ℕ} (t a : ℕ) (ha : a < h) : (t * h + a) / h = t ∧ (t * h + a) % h = a := by
  have hh : 0 < h := by omega
  rw [Nat.mul_comm]
  exact ⟨by rw [Nat.mul_add_div hh, Nat.div_eq_of_lt ha, Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩

theorem pix_cnt {h : ℕ} (hh : 0 < h) (t : ℕ) : ∀ n : ℕ,
    ((List.range n).filter (fun i => decide (i / h = t))).length = min (n - t * h) h
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, pix_cnt hh t n]
    have h1 := Nat.div_mul_le_self n h
    have h2 := Nat.lt_div_mul_add (a := n) hh
    by_cases e : n / h = t
    · simp only [e, decide_true, List.filter_cons_of_pos, List.filter_nil, List.length_singleton]
      rw [e] at h1 h2
      omega
    · simp only [e, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.filter_nil, List.length_nil]
      have : ¬ (t * h ≤ n ∧ n < t * h + h) := fun ⟨a, b⟩ =>
        e (Nat.div_eq_of_lt_le a (by rw [Nat.succ_mul]; exact b))
      omega

theorem pix_len_le {l₁ l₂ : List ℕ} (h1 : l₁.Nodup) (h2 : l₁ ⊆ l₂) : l₁.length ≤ l₂.length :=
  (List.subperm_of_subset h1 h2).length_le

/-! ## From a partition to a certificate -/

/-- The vertex of class `t` at position `a`. -/
def pix_pick (n : ℕ) (c g : ℕ → ℕ) (t a : ℕ) : ℕ :=
  ((List.range n).filter (fun u => c u = t ∧ g u = a)).headD 0

theorem pix_getD_flatMap (h : ℕ) (p : ℕ → ℕ → ℕ) : ∀ (D : List ℕ) (v : ℕ), v < h * D.length →
    (D.flatMap (fun t => (List.range h).map (p t))).getD v 0 = p (D.getD (v / h) 0) (v % h)
  | [], v, hv => by simp at hv
  | t :: D, v, hv => by
    have hh : 0 < h := by rcases Nat.eq_zero_or_pos h with e | e <;> simp_all
    rw [List.flatMap_cons]
    by_cases hv' : v < h
    · rw [List.getD_append _ _ _ _ (by simpa using hv')]
      simp [List.getD_eq_getElem?_getD, hv', Nat.div_eq_of_lt hv', Nat.mod_eq_of_lt hv']
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [pix_getD_flatMap h p D (v - h) (by simp at hv; rw [Nat.mul_succ] at hv; omega)]
      have e1 : v / h = (v - h) / h + 1 := by
        conv_lhs => rw [show v = (v - h) + h by omega]
        rw [Nat.add_div_right _ hh]
      have e2 : v % h = (v - h) % h := by
        conv_lhs => rw [show v = (v - h) + h by omega]
        rw [Nat.add_mod_right]
      rw [e1, e2]; rfl

theorem pix_headD_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : l.headD 0 ∈ l := by
  cases l <;> simp_all

/-- One-hot certificate of an ordering `sg` of `[0, n)` (as for PARTITION INTO TRIANGLES). -/
theorem pix_cert (n : ℕ) (sg : ℕ → ℕ) (hsg : ∀ i < n, sg i < n)
    (hinj : ∀ i < n, ∀ j < n, sg i = sg j → i = j) :
    ∃ y : Str, y.length = n * n ∧ (∀ i < n, ∀ v, (hv_B n y i).getD v false = true ↔ v = sg i) ∧
      ∀ i < n, hv_permOk (hv_B n y i) (hv_Sacc n y i) = true := by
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
  refine ⟨y, by simp [y], fun i hi v => by rw [hB i hi]; simp, fun i hi => ?_⟩
  rw [hv_permOk_iff]
  refine ⟨sg i, hB i hi, ?_⟩
  rcases h : (hv_Sacc n y i).getD (sg i) false
  · rfl
  · obtain ⟨i', hi', h'⟩ := (hv_Sacc_bit n y i (sg i)).1 h
    rw [hB i' (by omega), decide_eq_true_iff] at h'
    have := hinj i hi i' (by omega) h'
    omega

theorem pix_fwd (rest : List (List SatSym)) (h : ℕ) (c g : ℕ → ℕ)
    (hcnt : ∀ i < (rest.drop h).length,
      ((List.range (rest.drop h).length).filter (fun j => c j = c i)).length = h)
    (hg : ∀ i < (rest.drop h).length, g i < h)
    (hinj : ∀ i < (rest.drop h).length, ∀ j < (rest.drop h).length, i ≠ j → c i = c j →
      g i ≠ g j)
    (hadj : ∀ i < (rest.drop h).length, ∀ j < (rest.drop h).length, i ≠ j → c i = c j →
      Adj (rest.take h) (g i) (g j) → Adj (rest.drop h) i j) :
    ∃ y : Str, y.length ≤ (rest.drop h).length * (rest.drop h).length ∧
      ((h = 0 ∧ (rest.drop h).length = 0) ∨ (0 < h ∧ (rest.drop h).length % h = 0 ∧
        ∀ t, t * h < (rest.drop h).length → pix_GOk rest (rest.drop h).length h y (t * h))) := by
  classical
  set G := rest.drop h
  set n := G.length
  by_cases hh : h = 0
  · have hn : n = 0 := by
      by_contra hn
      have h1 := hcnt 0 (by omega)
      have hmem : 0 ∈ (List.range n).filter (fun j => decide (c j = c 0)) := by simp; omega
      rw [hh] at h1
      exact (List.length_pos_of_mem hmem).ne' h1
    exact ⟨[], by simp, Or.inl ⟨hh, hn⟩⟩
  have hh0 : 0 < h := by omega
  set D := ((List.range n).map c).dedup with hD
  set pk := pix_pick n c g
  have hpk : ∀ t ∈ D, ∀ a < h, pk t a < n ∧ c (pk t a) = t ∧ g (pk t a) = a := by
    intro t ht a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ht)
    have hi' := List.mem_range.1 hi
    set K := (List.range n).filter (fun j => decide (c j = c i))
    have hK : K.length = h := hcnt i hi'
    have hKm : ∀ u ∈ K, u < n ∧ c u = c i := fun u hu => by
      simp only [K, List.mem_filter, List.mem_range, decide_eq_true_eq] at hu; exact hu
    have hnd : (K.map g).Nodup := by
      refine List.Nodup.map_on (fun u hu u' hu' e => ?_) (List.nodup_range.filter _)
      by_contra hne
      exact hinj u (hKm u hu).1 u' (hKm u' hu').1 hne ((hKm u hu).2.trans (hKm u' hu').2.symm) e
    have hsub : K.map g ⊆ List.range h := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      exact List.mem_range.2 (hg u (hKm u hu).1)
    have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [hK])
    obtain ⟨u, hu, hgu⟩ := List.mem_map.1 (hperm.mem_iff.2 (List.mem_range.2 ha))
    have hmem : u ∈ (List.range n).filter (fun u => decide (c u = c i ∧ g u = a)) := by
      simp [(hKm u hu).1, (hKm u hu).2, hgu]
    have := pix_headD_mem hmem
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hcD : ∀ u < n, c u ∈ D := fun u hu =>
    List.mem_dedup.2 (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)
  have hpu : ∀ u < n, pk (c u) (g u) = u := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hpk (c u) (hcD u hu) (g u) (hg u hu)
    by_contra hne
    exact hinj _ h1 u hu hne h2 h3
  set sg : ℕ → ℕ := fun v => pk (D.getD (v / h) 0) (v % h) with hsgd
  set N := h * D.length
  have hdl : ∀ v < N, v / h < D.length := fun v hv =>
    (Nat.div_lt_iff_lt_mul hh0).2 (by rw [Nat.mul_comm]; exact hv)
  have hsg : ∀ v < N, sg v < n ∧ c (sg v) = D.getD (v / h) 0 ∧ g (sg v) = v % h := fun v hv =>
    hpk _ (ptv_getD_mem (hdl v hv)) _ (Nat.mod_lt _ hh0)
  have hDnd : D.Nodup := List.nodup_dedup _
  have hinjN : ∀ v < N, ∀ v' < N, sg v = sg v' → v = v' := by
    intro v hv v' hv' e
    obtain ⟨-, c1, g1⟩ := hsg v hv
    obtain ⟨-, c2, g2⟩ := hsg v' hv'
    have hq : v / h = v' / h := by
      have e1 : D.getD (v / h) 0 = D.getD (v' / h) 0 := by rw [← c1, ← c2, e]
      rw [List.getD_eq_getElem _ _ (hdl v hv), List.getD_eq_getElem _ _ (hdl v' hv')] at e1
      exact (hDnd.getElem_inj_iff).1 e1
    have hr : v % h = v' % h := by rw [← g1, ← g2, e]
    rw [← Nat.div_add_mod v h, ← Nat.div_add_mod v' h, hq, hr]
  have hsurj : ∀ u < n, ∃ v < N, sg v = u := by
    intro u hu
    have hk := List.idxOf_lt_length_of_mem (hcD u hu)
    set k := D.idxOf (c u)
    have hgu := hg u hu
    obtain ⟨d1, d2⟩ := pix_divmod (h := h) k (g u) hgu
    refine ⟨k * h + g u, ?_, ?_⟩
    · have : (k + 1) * h ≤ D.length * h := Nat.mul_le_mul_right _ (by omega)
      simp only [N]; rw [Nat.add_mul] at this; rw [Nat.mul_comm h]; omega
    · simp only [sg, d1, d2]
      rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf]
      exact hpu u hu
  have hN : N = n := by
    apply le_antisymm
    · have := pix_len_le (l₁ := (List.range N).map sg) (l₂ := List.range n)
        (List.Nodup.map_on (fun a ha b hb e => hinjN a (List.mem_range.1 ha) b
          (List.mem_range.1 hb) e) List.nodup_range)
        (fun x hx => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
          exact List.mem_range.2 (hsg v (List.mem_range.1 hv)).1)
      simpa using this
    · have := pix_len_le (l₁ := List.range n) (l₂ := (List.range N).map sg) List.nodup_range
        (fun u hu => by
          obtain ⟨v, hv, e⟩ := hsurj u (List.mem_range.1 hu)
          exact List.mem_map.2 ⟨v, List.mem_range.2 hv, e⟩)
      simpa using this
  obtain ⟨y, hyl, hbit, hp⟩ := pix_cert n sg (fun v hv => (hsg v (by omega)).1)
    (fun v hv v' hv' e => hinjN v (by omega) v' (by omega) e)
  refine ⟨y, hyl.le, Or.inr ⟨hh0, by rw [← hN]; exact Nat.mul_mod_right _ _, fun t ht => ?_⟩⟩
  have hN' : n = D.length * h := by rw [← hN, Nat.mul_comm]
  have hlt : ∀ a < h, t * h + a < n := by
    intro a ha
    have htD : t < D.length := Nat.lt_of_mul_lt_mul_right (a := h) (by rw [← hN']; exact ht)
    have : (t + 1) * h ≤ D.length * h := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this; omega
  intro a ha
  refine ⟨hp _ (hlt a ha), fun a' ha' hne hent => ?_⟩
  obtain ⟨-, c1, g1⟩ := hsg (t * h + a) (by rw [hN]; exact hlt a ha)
  obtain ⟨-, c2, g2⟩ := hsg (t * h + a') (by rw [hN]; exact hlt a' ha')
  rw [(pix_divmod t a ha).1] at c1
  rw [(pix_divmod t a ha).2] at g1
  rw [(pix_divmod t a' ha').1] at c2
  rw [(pix_divmod t a' ha').2] at g2
  refine (ptv_edgeB_adj G _ _ (sg (t * h + a)) (sg (t * h + a')) (hbit _ (hlt a ha))
    (hbit _ (hlt a' ha'))).2 ?_
  have hlt1 := hlt a ha
  have hlt2 := hlt a' ha'
  refine hadj _ (hsg _ (by rw [hN]; exact hlt1)).1 _ (hsg _ (by rw [hN]; exact hlt2)).1 (fun e => hne ?_) (c1.trans c2.symm) ?_
  · rw [← g1, ← g2, e]
  · rw [g1, g2]; exact Or.inl hent

/-! ## From a certificate to a partition -/

theorem pix_bwd (rest : List (List SatSym)) (h : ℕ) (y : Str)
    (H : (h = 0 ∧ (rest.drop h).length = 0) ∨ (0 < h ∧ (rest.drop h).length % h = 0 ∧
        ∀ t, t * h < (rest.drop h).length → pix_GOk rest (rest.drop h).length h y (t * h))) :
    ∃ c g : ℕ → ℕ,
      (∀ i < (rest.drop h).length,
        ((List.range (rest.drop h).length).filter (fun j => c j = c i)).length = h) ∧
      (∀ i < (rest.drop h).length, g i < h) ∧
      (∀ i < (rest.drop h).length, ∀ j < (rest.drop h).length, i ≠ j → c i = c j → g i ≠ g j) ∧
      ∀ i < (rest.drop h).length, ∀ j < (rest.drop h).length, i ≠ j → c i = c j →
        Adj (rest.take h) (g i) (g j) → Adj (rest.drop h) i j := by
  classical
  set G := rest.drop h
  set n := G.length
  rcases H with ⟨-, hn⟩ | ⟨hh0, hmod, H⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega)⟩
  have htn : ∀ v < n, v / h * h < n := fun v hv =>
    lt_of_le_of_lt (Nat.div_mul_le_self v h) hv
  have hvt : ∀ v, v / h * h + v % h = v := fun v => Nat.div_add_mod' v h
  have hall : ∀ v < n, hv_permOk (hv_B n y v) (hv_Sacc n y v) = true := by
    intro v hv
    have := (H (v / h) (htn v hv) (v % h) (Nat.mod_lt _ hh0)).1
    rwa [hvt] at this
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
    intro i hi j hj h'
    by_contra hne
    wlog hij : j < i generalizing i j
    · exact this j hj i hi h'.symm (Ne.symm hne) (by omega)
    have hb : (hv_B n y j).getD (sg i) false = true := by rw [hsg1 j hj, h']; simp
    have := (hv_Sacc_bit n y i (sg i)).2 ⟨j, hij, hb⟩
    rw [hsg2 i hi] at this
    exact absurd this (by simp)
  have hbit : ∀ i < n, ∀ v, (hv_B n y i).getD v false = true ↔ v = sg i := by
    intro i hi v; rw [hsg1 i hi]; simp
  have hperm : ((List.range n).map sg).Perm (List.range n) := by
    have hnd : ((List.range n).map sg).Nodup :=
      List.Nodup.map_on (fun a ha b hb e => hinj a (List.mem_range.1 ha) b
        (List.mem_range.1 hb) e) List.nodup_range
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
  let inv : ℕ → ℕ := fun u => if hx : ∃ i, i < n ∧ sg i = u then Nat.find hx else 0
  have hinv : ∀ i < n, inv (sg i) = i := by
    intro i hi
    have hex' : ∃ j, j < n ∧ sg j = sg i := ⟨i, hi, rfl⟩
    simp only [inv, dif_pos hex']
    have := Nat.find_spec hex'
    exact hinj _ this.1 _ hi this.2
  have heq : ∀ i < n, ∀ j < n, i / h = j / h → i % h = j % h → i = j := by
    intro i _ j _ e1 e2; rw [← hvt i, ← hvt j, e1, e2]
  refine ⟨fun u => inv u / h, fun u => inv u % h, fun u hu => ?_, fun u _ => Nat.mod_lt _ hh0,
    fun u hu u' hu' hne hc hg => ?_, fun u hu u' hu' hne hc hA => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hsurj u hu
    simp only [hinv i hi]
    have e1 := (hperm.symm.filter (fun j => decide (inv j / h = i / h))).length_eq
    rw [e1, List.filter_map, List.length_map]
    have e2 : (List.range n).filter ((fun j => decide (inv j / h = i / h)) ∘ sg) =
        (List.range n).filter (fun j => decide (j / h = i / h)) := by
      refine List.filter_congr (fun j hj => ?_)
      simp only [Function.comp, hinv j (List.mem_range.1 hj)]
    rw [e2, pix_cnt hh0]
    have hq : i / h < n / h := (Nat.div_lt_iff_lt_mul hh0).2 (by
      rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)]; exact hi)
    have h3 : (i / h + 1) * h ≤ n / h * h := Nat.mul_le_mul_right _ hq
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod), Nat.add_mul] at h3
    omega
  · obtain ⟨i, hi, rfl⟩ := hsurj u hu
    obtain ⟨i', hi', rfl⟩ := hsurj u' hu'
    simp only [hinv i hi, hinv i' hi'] at hc hg
    exact hne (by rw [heq i hi i' hi' hc hg])
  · obtain ⟨i, hi, rfl⟩ := hsurj u hu
    obtain ⟨i', hi', rfl⟩ := hsurj u' hu'
    simp only [hinv i hi, hinv i' hi'] at hc hA
    have hne' : i % h ≠ i' % h := fun e => hne (by rw [heq i hi i' hi' hc e])
    set t := i / h
    have hti : t * h + i % h = i := hvt i
    have hti' : t * h + i' % h = i' := by rw [hc]; exact hvt i'
    have Ht := H t (htn i hi)
    have A := fun a b (ha : a < n) (hb : b < n)
        (e : hv_edgeB G (hv_B n y a) (hv_B n y b) = true) =>
      (ptv_edgeB_adj G _ _ (sg a) (sg b) (hbit a ha) (hbit b hb)).1 e
    rcases hA with e | e
    · have := (Ht (i % h) (Nat.mod_lt _ hh0)).2 (i' % h) (Nat.mod_lt _ hh0) hne' e
      rw [hti, hti'] at this
      exact A _ _ hi hi' this
    · have := (Ht (i' % h) (Nat.mod_lt _ hh0)).2 (i % h) (Nat.mod_lt _ hh0) (Ne.symm hne') e
      rw [hti, hti'] at this
      exact ptv_adj_symm (A _ _ hi' hi this)

/-! ## Short certificates -/

theorem pix_lang_iff (w : List SatSym) :
    PILang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ pix_res w y = true := by
  have hcl := Clique.length_clauses_le w
  unfold PILang
  simp only [pix_res_iff]
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · simp
  rw [hc] at hcl
  have hn : (rest.drop hr.length).length ≤ w.length := by simp at hcl ⊢; omega
  show (∃ c g : ℕ → ℕ, _) ↔ _
  constructor
  · rintro ⟨c, g, h1, h2, h3, h4⟩
    obtain ⟨y, hy, hres⟩ := pix_fwd rest hr.length c g h1 h2 h3 h4
    exact ⟨y, le_trans hy (by rw [sq]; exact Nat.mul_le_mul hn hn), hr, rest, rfl, hres⟩
  · rintro ⟨y, -, hr', rest', e, hres⟩
    injection e with e1 e2
    subst e1 e2
    exact pix_bwd rest hr.length y hres

/-! ## Transfer to the official class -/

/-- **PARTITION INTO ISOMORPHIC SUBGRAPHS ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem pi_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      PILang := by
  classical
  have hrun := fun z => ((pix_exec_ver z).mono (pix_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg pix_ver) (tb 15 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg pix_ver, 15, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => pix_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => pix_res w y = true, 2, hR, fun w => ?_⟩
  rw [pix_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.PartIso
