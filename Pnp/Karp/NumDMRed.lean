import Pnp.Karp.NumDMRedA

/-!
# Unary NUMERICAL 3DM: correctness of the reduction instance

`sat_iff_ndm`: a formula `w` is satisfiable iff `NDI w ∈ NDMLang`.  For `q ≥ 2` and triples in
range, `NDW q ts` is a yes-instance iff the M64 instance `TPUW q ts` is (`sat_iff_tpu`):
* a 3-PARTITION solution `f` gives `f ∘ π` (`π = ndr_map ndr_PT`, `els3[i] = els[π i]`); each
  group is an intended group (`tpu_sum_iff`), whose items have distinct classes, and the item
  at position `i` of `els3` has class `i % 3`, so the solution is injective on each class;
* a NUMERICAL 3DM solution `f` gives the 3-PARTITION solution `f ∘ π⁻¹`.
-/

namespace Pnp.Karp.NumDM

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.BinPacking
  Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

theorem ndr_lsum (n : ℕ) (P : ℕ → Bool) (h : ℕ → ℕ) :
    (((List.range n).filter P).map h).sum = ∑ i ∈ Finset.range n, if P i then h i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    cases hP : P n <;> simp [List.filter, hP]

/-- Reindexing a grouping along a bijection of the positions. -/
theorem ndr_reidx (A B : List (List SatSym)) (n : ℕ) (hA : A.length = n) (hB : B.length = n)
    (σ τ : ℕ → ℕ) (hσ : ∀ i < n, σ i < n) (hτ : ∀ i < n, τ i < n)
    (h1 : ∀ i < n, τ (σ i) = i) (h2 : ∀ i < n, σ (τ i) = i)
    (hAB : ∀ i < n, (A.getD i []).length = (B.getD (σ i) []).length) (f : ℕ → ℕ) (g : ℕ) :
    unSum A (fun i => f (σ i)) g = unSum B f g := by
  rw [tpu_unSum_eq, tpu_unSum_eq, hA, hB, ndr_lsum, ndr_lsum]
  refine Finset.sum_nbij' σ τ ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; exact hσ i hi
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; exact hτ i hi
  · intro i hi; simp only [Finset.mem_range] at hi; exact h1 i hi
  · intro i hi; simp only [Finset.mem_range] at hi; exact h2 i hi
  · intro i hi
    simp only [Finset.mem_range] at hi
    rw [hAB i hi]

/-- The items of an intended group have pairwise distinct classes. -/
theorem ndr_pat_nodup {G : List El} (h : IsPat G) : (G.map cls).Nodup := by
  rcases h with ⟨c, e, t, s, hp⟩ | ⟨t, s, hp⟩
  · rw [(hp.map cls).nodup_iff]; simp [cls]; omega
  · rw [(hp.map cls).nodup_iff]; simp [cls]

theorem ndr_row (E : List El) (v : El → ℕ) (d : El) {i : ℕ} (hi : i < E.length) :
    ((E.map fun x => uRow (v x)).getD i []).length = v (E.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi, tpu_uRow_len]

theorem ndr_cl (E : List El) (v : El → ℕ) (b : ℕ) :
    clauses (((E.map fun x => uRow (v x)) ++ [uRow b]).flatMap (· ++ [sep])) =
      (E.map fun x => uRow (v x)) ++ [uRow b] := by
  apply clauses_flatMap
  intro r hr
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ⟨x, -, hx⟩ | hx
  · rw [← hx]; exact tpu_sep_nmem _
  · rw [hx]; exact tpu_sep_nmem _

/-- Every group of a 3-PARTITION solution of `TPUW` is an intended group. -/
theorem ndr_grp (q : ℕ) (hq : 2 ≤ q) (ts : List (ℕ × ℕ × ℕ))
    (hts : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) (f : ℕ → ℕ) (g : ℕ)
    (hs : unSum ((els q ts).map fun x => uRow (uval q (mT q ts) x)) f g = uB (mT q ts)) :
    IsPat (tpb_G (els q ts) f g) := by
  have hqM : q ≤ mT q ts := by unfold mT; omega
  have hn := tpb_len q ts
  rw [tpu_unSum_eq, List.length_map] at hs
  refine (tpu_sum_iff q (mT q ts) hq hqM _ fun x hx => ?_).1 ?_
  · obtain ⟨k, hk, -, rfl⟩ := tpb_mem_G.1 hx
    exact tpb_ok q (by omega) ts hts _ (by omega)
  · rw [← hs, tpb_G, List.map_map]
    refine congrArg List.sum ?_
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_filter, List.mem_range] at hi
    simp [List.getD_eq_getElem?_getD, hi.1, Function.comp, tpu_uRow_len]

theorem ndr_ndm_of_tpu (q : ℕ) (hq : 2 ≤ q) (ts : List (ℕ × ℕ × ℕ))
    (hts : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) (h : TPULang (TPUW q ts)) :
    NDMLang (NDW q ts) := by
  obtain ⟨items, Bv, hc, -, -, f, hf, hsum⟩ := h
  have hn := tpb_len q ts
  have hn3 := ndr_len3 q ts
  have hq0 : 0 < q := by omega
  unfold TPUW at hc
  rw [ndr_cl] at hc
  have hij := List.append_inj' hc.symm (by rw [List.length_singleton, List.length_singleton])
  have hi : items = (els q ts).map (fun x => uRow (uval q (mT q ts) x)) := hij.1
  have hBv : Bv = uRow (uB (mT q ts)) := (List.cons.inj hij.2).1
  subst hi
  rw [hBv, tpu_uRow_len] at hsum
  rw [List.length_map, hn] at hf hsum
  have hinv := fun i (hi : i < 12 * ts.length + 9 * q) => ndr_inv (K := ts.length) hq0 hi
  unfold NDMLang NDW
  refine ⟨(els3 q ts).map (fun x => uRow (uval q (mT q ts) x)), uRow (uB (mT q ts)),
    ndr_cl _ _ _, ?_, fun i => f (ndr_map ndr_PT ts.length q i), ?_, ?_, ?_⟩
  · rw [List.length_map, hn3]; omega
  · intro i hi
    rw [List.length_map, hn3] at hi ⊢
    exact hf _ (hinv i hi).1
  · intro i hi j hj hij hfij
    rw [List.length_map, hn3] at hi hj
    by_contra hne
    have hne' : ndr_map ndr_PT ts.length q i ≠ ndr_map ndr_PT ts.length q j := by
      intro e
      apply hne
      rw [← (hinv i hi).2.1, ← (hinv j hj).2.1, e]
    have hg := hf _ (hinv i hi).1
    have hP := ndr_pat_nodup (ndr_grp q hq ts hts f _ (hsum _ hg))
    rw [tpb_G, List.map_map] at hP
    apply hne'
    refine List.inj_on_of_nodup_map hP ?_ ?_ ?_
    · exact List.mem_filter.2 ⟨List.mem_range.2 (by rw [hn]; exact (hinv i hi).1),
        decide_eq_true rfl⟩
    · exact List.mem_filter.2 ⟨List.mem_range.2 (by rw [hn]; exact (hinv j hj).1),
        decide_eq_true hfij.symm⟩
    · simp only [Function.comp]
      rw [← ndr_eq q hq0 ts _ hi, ← ndr_eq q hq0 ts _ hj, ndr_cls q hq0 ts _ hi,
        ndr_cls q hq0 ts _ hj, hij]
  · intro g hg
    rw [List.length_map, hn3] at hg
    rw [tpu_uRow_len, ← hsum g hg]
    refine ndr_reidx _ _ (12 * ts.length + 9 * q) (by rw [List.length_map, hn3])
      (by rw [List.length_map, hn]) _ (ndr_map ndr_QT ts.length q)
      (fun i hi => (hinv i hi).1) (fun i hi => (hinv i hi).2.2.1) (fun i hi => (hinv i hi).2.1)
      (fun i hi => (hinv i hi).2.2.2) ?_ f g
    intro i hi
    rw [ndr_row _ _ (.cp 0 0 false) (by rw [hn3]; exact hi),
      ndr_row _ _ (.cp 0 0 false) (by rw [hn]; exact (hinv i hi).1), ndr_eq q hq0 ts _ hi]

theorem ndr_tpu_of_ndm (q : ℕ) (hq : 2 ≤ q) (ts : List (ℕ × ℕ × ℕ))
    (hts : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) (h : NDMLang (NDW q ts)) :
    TPULang (TPUW q ts) := by
  obtain ⟨items, Bv, hc, -, f, hf, -, hsum⟩ := h
  have hqM : q ≤ mT q ts := by unfold mT; omega
  have hn := tpb_len q ts
  have hn3 := ndr_len3 q ts
  have hq0 : 0 < q := by omega
  unfold NDW at hc
  rw [ndr_cl] at hc
  have hij := List.append_inj' hc.symm (by rw [List.length_singleton, List.length_singleton])
  have hi : items = (els3 q ts).map (fun x => uRow (uval q (mT q ts) x)) := hij.1
  have hBv : Bv = uRow (uB (mT q ts)) := (List.cons.inj hij.2).1
  subst hi
  rw [hBv, tpu_uRow_len] at hsum
  rw [List.length_map, hn3] at hf hsum
  have hinv := fun i (hi : i < 12 * ts.length + 9 * q) => ndr_inv (K := ts.length) hq0 hi
  unfold TPULang TPUW
  refine ⟨(els q ts).map (fun x => uRow (uval q (mT q ts) x)), uRow (uB (mT q ts)),
    ndr_cl _ _ _, ?_, ?_, fun i => f (ndr_map ndr_QT ts.length q i), ?_, ?_⟩
  · rw [List.length_map, hn]; omega
  · intro r hr
    rw [List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    simpa [uRow] using tpu_el_bounds q _ hqM x (tpf_ok q hq ts hts x hx)
  · intro i hi
    rw [List.length_map, hn] at hi ⊢
    exact hf _ (hinv i hi).2.2.1
  · intro g hg
    rw [List.length_map, hn] at hg
    rw [tpu_uRow_len, ← hsum g hg]
    refine ndr_reidx _ _ (12 * ts.length + 9 * q) (by rw [List.length_map, hn])
      (by rw [List.length_map, hn3]) _ (ndr_map ndr_PT ts.length q)
      (fun i hi => (hinv i hi).2.2.1) (fun i hi => (hinv i hi).1) (fun i hi => (hinv i hi).2.2.2)
      (fun i hi => (hinv i hi).2.1) ?_ f g
    intro i hi
    have hi' := (hinv i hi).2.2.1
    rw [ndr_row _ _ (.cp 0 0 false) (by rw [hn]; exact hi),
      ndr_row _ _ (.cp 0 0 false) (by rw [hn3]; exact hi'), ndr_eq q hq0 ts _ hi',
      (hinv i hi).2.2.2]

theorem ndr_empty : NDMLang (NDW 0 []) := by
  have : els3 0 [] = [] := by simp [els3]
  refine ⟨[], uRow (uB (mT 0 [])), ?_, rfl, fun _ => 0, by simp, by simp, by simp⟩
  simp only [NDW, this, List.map_nil, List.nil_append]
  rw [clauses_flatMap]
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  simp [uRow]

/-- **Correctness of the reduction**: `w` is satisfiable iff `NDI w` is a yes-instance of
unary NUMERICAL 3DM. -/
theorem sat_iff_ndm (w : List SatSym) : SATLang w ↔ NDMLang (NDI w) := by
  rw [sat_iff_tpu]
  unfold TPUI NDI
  by_cases hm : mC w = 0
  · have hq : qB w = 0 := by simp [qB, hm]
    have ht : tris w = [] := by simp [tris, hm, hq]
    rw [ht, hq]
    exact ⟨fun _ => ndr_empty, fun _ => tpu_empty 0 rfl⟩
  · have hN : 1 ≤ NV w := by unfold NV; omega
    have hq : 2 ≤ qB w := by
      unfold qB
      rw [Nat.mul_assoc]
      have : 1 ≤ NV w * mC w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hm)
      omega
    exact ⟨ndr_ndm_of_tpu _ hq _ (dr_tris_lt w), ndr_tpu_of_ndm _ hq _ (dr_tris_lt w)⟩

end Pnp.Karp.NumDM
