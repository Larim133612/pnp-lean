import Pnp.Karp.NumDMNPA

/-!
# Unary NUMERICAL 3DM ∈ NP (official definition)

The checking relation is `ndv_vres w y = true` (`Pnp/Karp/NumDMVerA.lean`, program in
`Pnp/Karp/NumDMVer.lean`).  Groupings are handled as labelled item lists, as for unary
3-PARTITION (`Pnp/Karp/ThreePartUNP.lean`), split into the three classes (`ndv_spl`):

* `ndv_fwd`: the certificate `ndv_cert` of three labelled lists with pairwise distinct labels in
  each list and group sums `B` is accepted;
* `ndv_bwd`: an accepted certificate gives such labelled lists;
* `ndv_lang_iff`: `NDMLang w ↔ ∃ y, |y| ≤ |w|² ∧ ndv_vres w y`;
* `ndm_in_np`: `NDMLang ∈ NP`, via `ndv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.NumDM

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack Pnp.Karp.BinPacking Pnp.Karp.ThreePart
  Pnp.Karp.ThreePartU

/-! ## Grouping → certificate -/

/-- The certificate of three labelled lists (groups `b₀, …, b₀ + k - 1`). -/
def ndv_cert : ℕ → ℕ → List (List SatSym × ℕ) → List (List SatSym × ℕ) →
    List (List SatSym × ℕ) → Str
  | _, 0, _, _, _ => []
  | b₀, k + 1, A, B, C => A.map (fun p => decide (p.2 = b₀)) ++
      (B.map (fun p => decide (p.2 = b₀)) ++ (C.map (fun p => decide (p.2 = b₀)) ++
        ndv_cert (b₀ + 1) k (A.filter (fun p => !decide (p.2 = b₀)))
          (B.filter (fun p => !decide (p.2 = b₀))) (C.filter (fun p => !decide (p.2 = b₀)))))

theorem ndv_cnt_cert (b₀ : ℕ) (R' : Str) : ∀ L : List (List SatSym × ℕ),
    ndv_cnt (L.map Prod.fst) (L.map (fun p => decide (p.2 = b₀)) ++ R') =
      (L.map Prod.snd).count b₀
  | [] => by simp [ndv_cnt]
  | p :: L => by
    have ih := ndv_cnt_cert b₀ R' L
    by_cases h : p.2 = b₀ <;> simp [ndv_cnt, h, ih, List.count_cons] <;> omega

theorem ndv_cert_length : ∀ (k b₀ : ℕ) (A B C : List (List SatSym × ℕ)),
    (ndv_cert b₀ k A B C).length ≤ k * (A.length + B.length + C.length)
  | 0, _, _, _, _ => by simp [ndv_cert]
  | k + 1, b₀, A, B, C => by
    have ih := ndv_cert_length k (b₀ + 1) (A.filter (fun p => !decide (p.2 = b₀)))
      (B.filter (fun p => !decide (p.2 = b₀))) (C.filter (fun p => !decide (p.2 = b₀)))
    have hA := List.length_filter_le (fun p : List SatSym × ℕ => !decide (p.2 = b₀)) A
    have hB := List.length_filter_le (fun p : List SatSym × ℕ => !decide (p.2 = b₀)) B
    have hC := List.length_filter_le (fun p : List SatSym × ℕ => !decide (p.2 = b₀)) C
    have := Nat.mul_le_mul_left k (Nat.add_le_add (Nat.add_le_add hA hB) hC)
    simp only [ndv_cert, List.length_append, List.length_map]
    nlinarith

theorem ndv_nodup_filter (b₀ : ℕ) (L : List (List SatSym × ℕ)) (h : (L.map Prod.snd).Nodup) :
    ((L.filter (fun p => !decide (p.2 = b₀))).map Prod.snd).Nodup :=
  h.sublist ((List.filter_sublist).map _)

theorem ndv_fwd (c : ℕ) : ∀ (m b₀ : ℕ) (A B C : List (List SatSym × ℕ)),
    (∀ p ∈ A, b₀ ≤ p.2 ∧ p.2 < b₀ + m) → (∀ p ∈ B, b₀ ≤ p.2 ∧ p.2 < b₀ + m) →
    (∀ p ∈ C, b₀ ≤ p.2 ∧ p.2 < b₀ + m) →
    (A.map Prod.snd).Nodup → (B.map Prod.snd).Nodup → (C.map Prod.snd).Nodup →
    (∀ b, b₀ ≤ b → b < b₀ + m → tpuv_ls C b + (tpuv_ls B b + tpuv_ls A b) = c) →
    ndv_go c m (A.map Prod.fst) (B.map Prod.fst) (C.map Prod.fst) (ndv_cert b₀ m A B C) = true
  | 0, b₀, A, B, C, hA, hB, hC, _, _, _, _ => by
    have eA : A = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
      have := hA p hp; omega
    have eB : B = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
      have := hB p hp; omega
    have eC : C = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
      have := hC p hp; omega
    subst eA eB eC
    rfl
  | m + 1, b₀, A, B, C, hA, hB, hC, nA, nB, nC, hs => by
    simp only [ndv_go, ndv_cert]
    simp only [bpv_rest_cert, bpv_U_cert, tpuv_sel_cert, ndv_cnt_cert]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨List.nodup_iff_count_le_one.1 nA b₀, List.nodup_iff_count_le_one.1 nB b₀,
      List.nodup_iff_count_le_one.1 nC b₀, hs b₀ le_rfl (by omega), ?_⟩
    have hf : ∀ L : List (List SatSym × ℕ), (∀ p ∈ L, b₀ ≤ p.2 ∧ p.2 < b₀ + (m + 1)) →
        ∀ p ∈ L.filter (fun p => !decide (p.2 = b₀)), b₀ + 1 ≤ p.2 ∧ p.2 < b₀ + 1 + m := by
      intro L hL p hp
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      have := hL p hp.1
      omega
    refine ndv_fwd c m (b₀ + 1) _ _ _ (hf A hA) (hf B hB) (hf C hC) (ndv_nodup_filter b₀ A nA)
      (ndv_nodup_filter b₀ B nB) (ndv_nodup_filter b₀ C nC) ?_
    intro b hb1 hb2
    rw [tpuv_ls_filter b₀ A b (by omega), tpuv_ls_filter b₀ B b (by omega),
      tpuv_ls_filter b₀ C b (by omega)]
    exact hs b (by omega) (by omega)

/-! ## Certificate → grouping -/

theorem ndv_lab_count : ∀ (rows : List (List SatSym)) (R : Str)
    (L' : List (List SatSym × ℕ)), L'.map Prod.fst = bpv_U rows R →
    ((bpv_lab rows R L').map Prod.snd).count 0 = ndv_cnt rows R ∧
      ∀ b, ((bpv_lab rows R L').map Prod.snd).count (b + 1) = (L'.map Prod.snd).count b
  | [], R, L', hL => by
    have : L' = [] := by simpa [bpv_U] using hL
    subst this
    simp [bpv_lab, ndv_cnt]
  | r :: rs, R, L', hL => by
    by_cases h : R.headD false = true
    · have h' : R.head?.getD false = true := by simpa using h
      simp only [bpv_U, h, if_true] at hL
      obtain ⟨h3, h4⟩ := ndv_lab_count rs R.tail L' hL
      refine ⟨by simp [bpv_lab, h', ndv_cnt, h3, List.count_cons]; omega, ?_⟩
      intro b
      simp [bpv_lab, h', h4, List.count_cons]
    · have h' : R.head?.getD false = false := by simpa using h
      simp only [bpv_U, h, Bool.false_eq_true, if_false] at hL
      rcases L' with _ | ⟨q, L''⟩
      · simp at hL
      · simp only [List.map_cons, List.cons.injEq] at hL
        obtain ⟨hq, hL⟩ := hL
        obtain ⟨h3, h4⟩ := ndv_lab_count rs R.tail L'' hL
        refine ⟨by simp [bpv_lab, h', ndv_cnt, h3, List.count_cons], ?_⟩
        intro b
        simp [bpv_lab, h', h4, List.count_cons]

theorem ndv_lab_nodup (rows : List (List SatSym)) (R : Str) (L' : List (List SatSym × ℕ))
    (hL : L'.map Prod.fst = bpv_U rows R) (hn : (L'.map Prod.snd).Nodup)
    (hc : ndv_cnt rows R ≤ 1) : ((bpv_lab rows R L').map Prod.snd).Nodup := by
  obtain ⟨h0, hs⟩ := ndv_lab_count rows R L' hL
  rw [List.nodup_iff_count_le_one]
  intro a
  rcases a with _ | b
  · rw [h0]; exact hc
  · rw [hs]; exact List.nodup_iff_count_le_one.1 hn b

theorem ndv_bwd (c : ℕ) : ∀ (k : ℕ) (W X Y : List (List SatSym)) (R : Str),
    ndv_go c k W X Y R = true →
    ∃ A B C : List (List SatSym × ℕ), A.map Prod.fst = W ∧ B.map Prod.fst = X ∧
      C.map Prod.fst = Y ∧ (∀ p ∈ A, p.2 < k) ∧ (∀ p ∈ B, p.2 < k) ∧ (∀ p ∈ C, p.2 < k) ∧
      (A.map Prod.snd).Nodup ∧ (B.map Prod.snd).Nodup ∧ (C.map Prod.snd).Nodup ∧
      ∀ b < k, tpuv_ls C b + (tpuv_ls B b + tpuv_ls A b) = c
  | 0, W, X, Y, R, h => by
    simp only [ndv_go, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], [], [], rfl, rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp,
      fun b hb => by omega⟩
  | k + 1, W, X, Y, R, h => by
    simp only [ndv_go, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c1, c2, c3, hsum, hg⟩ := h
    obtain ⟨A', B', C', hA, hB, hC, bA, bB, bC, nA, nB, nC, hs⟩ := ndv_bwd c k _ _ _ _ hg
    obtain ⟨gA1, gA2, -, -⟩ := bpv_lab_spec k W R A' hA bA
    obtain ⟨gB1, gB2, -, -⟩ := bpv_lab_spec k X _ B' hB bB
    obtain ⟨gC1, gC2, -, -⟩ := bpv_lab_spec k Y _ C' hC bC
    obtain ⟨sA0, sA⟩ := tpuv_lab_ls W R A' hA
    obtain ⟨sB0, sB⟩ := tpuv_lab_ls X _ B' hB
    obtain ⟨sC0, sC⟩ := tpuv_lab_ls Y _ C' hC
    refine ⟨_, _, _, gA1, gB1, gC1, gA2, gB2, gC2, ndv_lab_nodup W R A' hA nA c1,
      ndv_lab_nodup X _ B' hB nB c2, ndv_lab_nodup Y _ C' hC nC c3, fun b hb => ?_⟩
    rcases b with _ | b
    · rw [sA0, sB0, sC0]; exact hsum
    · rw [sA, sB, sC]; exact hs b (by omega)

/-! ## The language -/

theorem ndv_vres_iff (w : List SatSym) (y : Str) :
    ndv_vres w y = true ↔ ∃ items Bv, clauses w = items ++ [Bv] ∧ items.length % 3 = 0 ∧
      ndv_go Bv.length (items.length / 3) (ndv_spl items).1 (ndv_spl items).2.1
        (ndv_spl items).2.2 y = true := by
  unfold ndv_vres
  have key : ∀ items Bv, clauses w = items ++ [Bv] →
      (clauses w).reverse = Bv :: items.reverse := by
    intro items Bv h; rw [h]; simp
  rcases h : (clauses w).reverse with _ | ⟨Bv, rr⟩
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro items Bv hc; rw [key items Bv hc] at h; simp at h
  · constructor
    · intro hg
      rw [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact ⟨rr.reverse, Bv, by rw [← List.reverse_reverse (clauses w), h]; simp, hg⟩
    · rintro ⟨items, Bv', hc, h3, hg⟩
      rw [key items Bv' hc] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.reverse_reverse] at hg ⊢
      simp [h3, hg]

theorem ndv_cp_lt {L : List (List SatSym × ℕ)} {m : ℕ} (h : ∀ p ∈ L, p.2 < m) (k : ℕ)
    (hk : k < 3) : ∀ p ∈ ndv_cp k (ndv_spl L), 0 ≤ p.2 ∧ p.2 < 0 + m :=
  fun p hp => ⟨Nat.zero_le _, by simpa using h p (ndv_mem_of_spl hk hp)⟩

theorem ndv_lang_iff (w : List SatSym) :
    NDMLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ ndv_vres w y = true := by
  constructor
  · rintro ⟨items, Bv, hc, h3, f, hf, hinj, hs⟩
    set L := bpv_labF items f
    set m := items.length / 3
    have hL : L.length = items.length := by
      rw [← List.length_map (f := Prod.fst), bpv_labF_fst]
    have hP : ndv_P L := by
      intro i hi j hj hm he
      rw [hL] at hi hj
      rw [ndv_labF_getD items f i hi, ndv_labF_getD items f j hj] at he
      exact hinj i hi j hj hm he
    have hN := ndv_nodup_of_P L hP
    have hlt : ∀ p ∈ L, p.2 < m := bpv_labF_lt m items f hf
    have hsl : ndv_spl items = ndv_spl (L.map Prod.fst) := by rw [bpv_labF_fst]
    rw [ndv_spl_map] at hsl
    have hlen : (ndv_spl L).1.length + (ndv_spl L).2.1.length + (ndv_spl L).2.2.length =
        items.length := by
      have := ndv_spl_sz (L.map Prod.fst)
      rw [bpv_labF_fst] at this
      have h2 := ndv_ls_spl L 0
      -- lengths via the sizes are awkward; count directly
      clear h2 this
      have : ∀ L : List (List SatSym × ℕ), (ndv_spl L).1.length + (ndv_spl L).2.1.length +
          (ndv_spl L).2.2.length = L.length := by
        intro L
        induction L using ndv_spl.induct with
        | case1 a b c rs ih => simp [ndv_spl]; omega
        | case2 a b => rfl
        | case3 a => rfl
        | case4 => rfl
      rw [this, hL]
    refine ⟨ndv_cert 0 m (ndv_spl L).1 (ndv_spl L).2.1 (ndv_spl L).2.2, ?_,
      (ndv_vres_iff w _).2 ⟨items, Bv, hc, h3, ?_⟩⟩
    · have h1 := ndv_cert_length m 0 (ndv_spl L).1 (ndv_spl L).2.1 (ndv_spl L).2.2
      have h2 := length_clauses_le w
      rw [hc] at h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h2
      have : m * items.length ≤ w.length * w.length :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two]; rw [hlen] at h1; omega
    · rw [hsl]
      exact ndv_fwd Bv.length m 0 _ _ _ (ndv_cp_lt hlt 0 (by norm_num))
        (ndv_cp_lt hlt 1 (by norm_num)) (ndv_cp_lt hlt 2 (by norm_num)) (hN 0 (by norm_num))
        (hN 1 (by norm_num)) (hN 2 (by norm_num)) (fun b _ hb => by
          rw [← ndv_ls_spl, ← tpuv_unSum_labF]; exact hs b (by omega))
  · rintro ⟨y, -, hy⟩
    obtain ⟨items, Bv, hc, h3, hg⟩ := (ndv_vres_iff w y).1 hy
    obtain ⟨A, B, C, hA, hB, hC, bA, bB, bC, nA, nB, nC, hs⟩ :=
      ndv_bwd Bv.length _ _ _ _ _ hg
    obtain ⟨L, hL, hsp⟩ := ndv_join Prod.fst items A B C hA.symm hB.symm hC.symm
    subst hL
    have hN : ∀ k < 3, ((ndv_cp k (ndv_spl L)).map Prod.snd).Nodup := by
      intro k hk
      rcases k with _ | _ | _ | k
      · simpa [ndv_cp, hsp] using nA
      · simpa [ndv_cp, hsp] using nB
      · simpa [ndv_cp, hsp] using nC
      · omega
    have hP := ndv_P_of_nodup L hN
    have hlt : ∀ p ∈ L, p.2 < (L.map Prod.fst).length / 3 := by
      intro p hp
      obtain ⟨k, hk, hp'⟩ := ndv_spl_of_mem hp
      rcases k with _ | _ | _ | k
      · exact bA p (by simpa [ndv_cp, hsp] using hp')
      · exact bB p (by simpa [ndv_cp, hsp] using hp')
      · exact bC p (by simpa [ndv_cp, hsp] using hp')
      · omega
    refine ⟨L.map Prod.fst, Bv, hc, h3, fun i => (L.getD i ([], 0)).2, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < L.length := by simpa using hi
      show (L.getD i ([], 0)).2 < _
      rw [List.getD_eq_getElem _ _ hi']
      exact hlt _ (List.getElem_mem hi')
    · intro i hi j hj hm he
      simp only [List.length_map] at hi hj
      exact hP i hi j hj hm he
    · intro b hb'
      rw [tpuv_unSum_labF, bpv_labF_getD, ndv_ls_spl, hsp]
      exact hs b hb'

/-! ## Transfer to the official class -/

/-- **Unary NUMERICAL 3-DIMENSIONAL MATCHING ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem ndm_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      NDMLang := by
  classical
  have hrun := fun z => ((ndv_exec_ver z).mono (ndv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg ndv_ver) (tb 8 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ndv_ver, 8, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => ndv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => ndv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [ndv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.NumDM
