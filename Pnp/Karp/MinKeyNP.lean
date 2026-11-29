import Pnp.Karp.MinKeyVerD
import Pnp.Karp.UFVSNP

/-!
# MINIMUM CARDINALITY KEY ∈ NP (official definition)

The checking relation is `mkv_vres w y = true` (`Pnp/Karp/MinKeyVerC.lean`); the certificate is
a sequence of blocks (`ufv_cert`), alternately one per attribute `t` and one per row `j`
(`Pnp/Karp/MinKeyVerA.lean`).

* `mkv_sound`: an accepted certificate gives the key `K = {t < N | π t = 0}`; every claimed
  attribute is derivable (strong induction on its rank: its row `π t - 1` is used, has `neg` at
  `t`, a smaller rank, and all its `pos` entries are claimed with even smaller ranks);
* `mkv_complete`: for a key `K`, the derivable attributes `t` get `π t = 0` (`t ∈ K`) or
  `π t = 1 + mkv_wit t` and rank `2 · mkv_cnt (mkv_d t) + 2`, the rows whose `pos` entries are
  all derivable are used with rank `2 · mkv_cnt (mkv_mx j + 1) + 1`;
* `mk_in_np`: `MKLang ∈ NP`.
-/

namespace Pnp.Karp.MinKey

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.FeedbackVS Pnp.Karp.UFVS

theorem mkv_nx2_iter : ∀ (t : ℕ) (Y : Str), mkv_nx2^[t] Y = ufv_nx^[2 * t] Y
  | 0, _ => rfl
  | t + 1, Y => by
    rw [iterate_succ_apply, mkv_nx2_iter t, show 2 * (t + 1) = 2 * t + 2 by ring,
      iterate_add_apply]
    rfl

/-! ## Soundness -/

theorem mkv_sound (w : List SatSym) (y : Str) (hv : mkv_vres w y = true) : MKLang w := by
  classical
  unfold mkv_vres at hv
  unfold MKLang
  rcases hc : clauses w with _ | ⟨mr, _ | ⟨nr, fds⟩⟩
  · rw [hc] at hv; exact absurd hv (by simp)
  · rw [hc] at hv; exact absurd hv (by simp)
  rw [hc] at hv
  simp only [Bool.and_eq_true, mkv_go_iff, mkv_fin_iff, mkv_fz_iff] at hv
  obtain ⟨hgo, hN, hcnt, hfz⟩ := hv
  have hπ : ∀ t, (mkv_nx2^[t] y).head? = some false → fvv_rk (mkv_nx2^[t] y) ≠ 0 →
      fvv_rk (mkv_nx2^[t] y) < fds.length + 1 := by
    intro t ht h0
    by_cases htN : t < nr.length
    · exact (hN t htN).2 h0
    · have := hfz (t - nr.length)
      rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
      exact (this ht).2
  have hge : ∀ t, nr.length ≤ t → (mkv_nx2^[t] y).head? = some false →
      fvv_rk (mkv_nx2^[t] y) ≠ 0 := by
    intro t htN ht
    have := hfz (t - nr.length)
    rw [← iterate_add_apply, Nat.sub_add_cancel htN] at this
    have := (this ht).1
    omega
  have hP2 : ∀ t, (mkv_nx2^[t] y).head? = some false → ∀ j < fds.length,
      fvv_rk (mkv_nx2^[t] y) = 1 + j →
      (ufv_nx (mkv_nx2^[j] y)).head? = some false ∧ (fds.getD j []).getD t zero = neg ∧
        fvv_rk (ufv_nx (mkv_nx2^[j] y)) < ufv_pa (mkv_nx2^[t] y) := by
    intro t ht j hj he
    have hr := hgo j hj
    unfold mkv_rowR at hr
    split_ifs at hr with hu
    · refine ⟨hu, ?_⟩
      rw [mkv_rowOk, Bool.and_eq_true, mkv_rowC_iff, mkv_tl_iff] at hr
      obtain ⟨h1, h2⟩ := hr
      by_cases htl : t < (fds.getD j []).length
      · have hb := h1 t htl
        cases hs : (fds.getD j []).getD t zero with
        | pos => rw [hs] at hb; simp [mkv_bad, ht, he] at hb
        | neg => rw [hs] at hb; simp [mkv_bad, ht, he] at hb; exact ⟨rfl, hb⟩
        | zero => rw [hs] at hb; simp [mkv_bad, mkv_zb, ht, he] at hb
        | sep => rw [hs] at hb; simp [mkv_bad, mkv_zb, ht, he] at hb
      · have := h2 (t - (fds.getD j []).length)
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
        simp [mkv_zb, ht, he] at this
    · rw [mkv_tl_iff] at hr
      have := hr t
      simp [mkv_zb, ht, he] at this
  have hP1 : ∀ j < fds.length, (ufv_nx (mkv_nx2^[j] y)).head? = some false →
      ∀ b, (fds.getD j []).getD b zero = pos → (mkv_nx2^[b] y).head? = some false ∧
        ufv_pa (mkv_nx2^[b] y) < fvv_rk (ufv_nx (mkv_nx2^[j] y)) := by
    intro j hj hu b hb
    have hr := hgo j hj
    unfold mkv_rowR at hr
    rw [if_pos hu, mkv_rowOk, Bool.and_eq_true, mkv_rowC_iff] at hr
    have hbl := mkv_lt_of_getD (f := fds.getD j []) (b := b) (by rw [hb]; decide)
    have h1 := hr.1 b hbl
    rw [hb] at h1
    simp only [mkv_bad, decide_eq_false_iff_not, not_not] at h1
    exact ⟨h1.1, h1.2.2⟩
  let K : Finset ℕ := (Finset.range nr.length).filter fun t => fvv_rk (mkv_nx2^[t] y) = 0
  have hder : ∀ n t, ufv_pa (mkv_nx2^[t] y) = n → (mkv_nx2^[t] y).head? = some false →
      Derivable fds K t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t hn ht
      by_cases h0 : fvv_rk (mkv_nx2^[t] y) = 0
      · have htN : t < nr.length := by
          by_contra h; exact hge t (by omega) ht h0
        exact .base (Finset.mem_filter.2 ⟨Finset.mem_range.2 htN, h0⟩)
      · have hlt := hπ t ht h0
        obtain ⟨j, hj⟩ : ∃ j, fvv_rk (mkv_nx2^[t] y) = 1 + j := ⟨fvv_rk (mkv_nx2^[t] y) - 1, by omega⟩
        have hjm : j < fds.length := by omega
        obtain ⟨hu, hneg, hrk⟩ := hP2 t ht j hjm hj
        refine .step (fds.getD j []) (mkv_getD_mem hjm) hneg (fun b hb => ?_)
        obtain ⟨hb1, hb2⟩ := hP1 j hjm hu b hb
        exact ih _ (by omega) b rfl hb1
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [Finset.card_filter]
    simp only [mkv_z0] at hcnt
    exact hcnt
  · intro a ha
    exact Finset.mem_range.1 (Finset.mem_filter.1 ha).1
  · intro a ha
    exact hder _ a rfl (hN a ha).1


/-! ## Completeness -/

theorem mkv_complete (w : List SatSym) (h : MKLang w) :
    ∃ y : Str, y.length ≤ w.length ^ 4 ∧ mkv_vres w y = true := by
  classical
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  unfold MKLang at h
  unfold mkv_vres
  rcases hc : clauses w with _ | ⟨mr, _ | ⟨nr, fds⟩⟩
  · rw [hc] at h; exact h.elim
  · rw [hc] at h; exact h.elim
  rw [hc] at h hsum
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  obtain ⟨K, hKc, hKN, hall⟩ := h
  set m := fds.length with hm
  set N := nr.length with hN
  set L := N + (fds.map List.length).sum + m with hL
  have hfL : ∀ j < m, (fds.getD j []).length ≤ L := by
    intro j hj
    have := List.le_sum_of_mem (show (fds.getD j []).length ∈ fds.map List.length from
      List.mem_map.2 ⟨_, mkv_getD_mem hj, rfl⟩)
    omega
  have hW : ∀ t, Derivable fds K t → t ∉ K →
      mkv_wit fds K t < m ∧ (fds.getD (mkv_wit fds K t) []).getD t zero = neg ∧
        ∀ b, (fds.getD (mkv_wit fds K t) []).getD b zero = pos → Derivable fds K b := by
    intro t hd hK
    obtain ⟨h1, h2, h3⟩ := mkv_wit_spec hd hK
    exact ⟨h1, h2, fun b hb => mkv_der_of_S (h3 b hb)⟩
  have hderL : ∀ t, Derivable fds K t → t < L := by
    intro t hd
    by_cases hK : t ∈ K
    · have := hKN t hK; omega
    · obtain ⟨h1, h2, -⟩ := hW t hd hK
      have := mkv_lt_of_getD (f := fds.getD (mkv_wit fds K t) []) (b := t) (by rw [h2]; decide)
      have := hfL _ h1
      omega
  -- the certificate
  let π : ℕ → ℕ := fun t => if t ∈ K then 0 else mkv_wit fds K t + 1
  let ra : ℕ → ℕ := fun t => 2 * mkv_cnt fds K L (mkv_d fds K t) + 2
  let used : ℕ → Prop := fun j => ∀ b, (fds.getD j []).getD b zero = pos → Derivable fds K b
  let ρ : ℕ → ℕ := fun j => 2 * mkv_cnt fds K L (mkv_mx fds K j + 1) + 1
  let attrE : ℕ → Bool × ℕ × ℕ := fun t =>
    if Derivable fds K t then (false, π t, ra t) else (true, 0, 0)
  let rowE : ℕ → Bool × ℕ × ℕ := fun j => if used j then (false, ρ j, 0) else (true, 0, 0)
  let Lst : List (Bool × ℕ × ℕ) := (List.range (2 * L)).map fun k =>
    if k % 2 = 0 then attrE (k / 2) else rowE (k / 2)
  have hLst : Lst.length = 2 * L := by simp [Lst]
  have hB : ∀ t < L, mkv_nx2^[t] (ufv_cert Lst) = ufv_cert (attrE t :: Lst.drop (2 * t + 1)) := by
    intro t ht
    rw [mkv_nx2_iter, ufv_iter_cert, List.drop_eq_getElem_cons (by omega)]
    simp [Lst]
  have hBge : ∀ t, L ≤ t → mkv_nx2^[t] (ufv_cert Lst) = [] := by
    intro t ht
    rw [mkv_nx2_iter, ufv_iter_cert, List.drop_eq_nil_of_le (by omega)]
    rfl
  have hR : ∀ j < L, ufv_nx (mkv_nx2^[j] (ufv_cert Lst)) =
      ufv_cert (rowE j :: Lst.drop (2 * j + 2)) := by
    intro j hj
    rw [mkv_nx2_iter, ← iterate_succ_apply' ufv_nx, ufv_iter_cert,
      List.drop_eq_getElem_cons (by omega)]
    simp only [Lst, List.getElem_map, List.getElem_range]
    rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]
  have hcert : ∀ (p : Bool × ℕ × ℕ) (L' : List (Bool × ℕ × ℕ)),
      (ufv_cert (p :: L')).head? = some p.1 := by
    intro p L'; simp [ufv_cert]
  set y := ufv_cert Lst with hy
  have hcl : ∀ t, (mkv_nx2^[t] y).head? = some false ↔ Derivable fds K t := by
    intro t
    by_cases ht : t < L
    · rw [hB t ht, hcert]
      simp only [attrE]
      split_ifs with hd <;> simp [hd]
    · rw [hBge t (by omega)]
      simp only [List.head?_nil, reduceCtorEq, false_iff]
      exact fun hd => ht (hderL t hd)
  have hπv : ∀ t, Derivable fds K t → fvv_rk (mkv_nx2^[t] y) = π t := by
    intro t hd
    rw [hB t (hderL t hd), ufv_rk_cert]
    simp [attrE, hd]
  have hrav : ∀ t, Derivable fds K t → ufv_pa (mkv_nx2^[t] y) = ra t := by
    intro t hd
    rw [hB t (hderL t hd), ufv_pa_cert]
    simp [attrE, hd]
  have hRh : ∀ j < m, (ufv_nx (mkv_nx2^[j] y)).head? = some false ↔ used j := by
    intro j hj
    rw [hR j (by omega), hcert]
    simp only [rowE]
    split_ifs with hu <;> simp [hu]
  have hRρ : ∀ j < m, used j → fvv_rk (ufv_nx (mkv_nx2^[j] y)) = ρ j := by
    intro j hj hu
    rw [hR j (by omega), ufv_rk_cert]
    simp [rowE, hu]
  have hclaim : ∀ t j, (mkv_nx2^[t] y).head? = some false → fvv_rk (mkv_nx2^[t] y) = 1 + j →
      Derivable fds K t ∧ t ∉ K ∧ mkv_wit fds K t = j := by
    intro t j hh he
    have hd := (hcl t).1 hh
    rw [hπv t hd] at he
    simp only [π] at he
    split_ifs at he with hK
    · omega
    · exact ⟨hd, hK, by omega⟩
  refine ⟨y, ?_, ?_⟩
  · -- the length
    rw [hy]
    have hle := ufv_cert_length (2 * L + 2) Lst (by
      intro p hp
      simp only [Lst, List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hc1 := mkv_cnt_le (fds := fds) (K := K) L
      split_ifs
      · simp only [attrE]
        split_ifs with hd
        · simp only [π, ra]
          refine ⟨?_, by have := hc1 (mkv_d fds K (k / 2)); omega⟩
          split_ifs with hK
          · omega
          · have := (hW _ hd hK).1; omega
        · simp
      · simp only [rowE]
        split_ifs
        · simp only [ρ]; have := hc1 (mkv_mx fds K (k / 2) + 1); omega
        · simp)
    rw [hLst] at hle
    have h4 : 2 * L * (2 * (2 * L + 2) + 3) ≤ (L + 2) ^ 4 := by nlinarith
    have h5 : (L + 2) ^ 4 ≤ w.length ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  rw [Bool.and_eq_true, mkv_go_iff, mkv_fin_iff, mkv_fz_iff]
  refine ⟨fun j hj => ?_, fun t ht => ?_, ?_, fun k hk => ?_⟩
  · -- the rows
    unfold mkv_rowR
    by_cases hu : used j
    · rw [if_pos ((hRh j hj).2 hu), hRρ j hj hu, mkv_rowOk, Bool.and_eq_true, mkv_rowC_iff,
        mkv_tl_iff]
      refine ⟨fun t ht => ?_, fun k => ?_⟩
      · cases hs : (fds.getD j []).getD t zero with
        | pos =>
          have hd := hu t hs
          simp only [mkv_bad, decide_eq_false_iff_not, not_not]
          refine ⟨(hcl t).2 hd, fun he => ?_, ?_⟩
          · obtain ⟨-, hK, hwj⟩ := hclaim t j ((hcl t).2 hd) he
            have := (hW t hd hK).2.1
            rw [hwj, hs] at this
            exact absurd this (by decide)
          · rw [hrav t hd]
            exact mkv_rk_pos L hs hd (hfL j hj)
        | neg =>
          simp only [mkv_bad, decide_eq_false_iff_not]
          rintro ⟨hh, he, hlt⟩
          obtain ⟨hd, hK, hwj⟩ := hclaim t j hh he
          apply hlt
          rw [hrav t hd]
          have := mkv_rk_wit L hd hK
          rw [hwj] at this
          exact this
        | zero =>
          simp only [mkv_bad, mkv_zb, decide_eq_false_iff_not]
          rintro ⟨hh, he⟩
          obtain ⟨hd, hK, hwj⟩ := hclaim t j hh he
          have := (hW t hd hK).2.1
          rw [hwj, hs] at this
          exact absurd this (by decide)
        | sep =>
          simp only [mkv_bad, mkv_zb, decide_eq_false_iff_not]
          rintro ⟨hh, he⟩
          obtain ⟨hd, hK, hwj⟩ := hclaim t j hh he
          have := (hW t hd hK).2.1
          rw [hwj, hs] at this
          exact absurd this (by decide)
      · rw [← iterate_add_apply]
        simp only [mkv_zb, decide_eq_false_iff_not]
        rintro ⟨hh, he⟩
        obtain ⟨hd, hK, hwj⟩ := hclaim _ j hh he
        have := (hW _ hd hK).2.1
        rw [hwj, List.getD_eq_default _ _ (by omega)] at this
        exact absurd this (by decide)
    · rw [if_neg (by rwa [hRh j hj]), mkv_tl_iff]
      intro k
      simp only [mkv_zb, decide_eq_false_iff_not]
      rintro ⟨hh, he⟩
      obtain ⟨hd, hK, hwj⟩ := hclaim k j hh he
      have := (hW k hd hK).2.2
      rw [hwj] at this
      exact hu this
  · -- the first `N` attributes
    have hd := hall t ht
    refine ⟨(hcl t).2 hd, fun h0 => ?_⟩
    rw [hπv t hd] at h0 ⊢
    simp only [π] at h0 ⊢
    split_ifs with hK
    · simp [hK] at h0
    · have := (hW t hd hK).1; omega
  · -- the budget
    have e : ∀ t ∈ Finset.range N, mkv_z0 (mkv_nx2^[t] y) = if t ∈ K then 1 else 0 := by
      intro t ht
      have hd := hall t (Finset.mem_range.1 ht)
      simp only [mkv_z0, hπv t hd, π]
      by_cases hK : t ∈ K <;> simp [hK]
    rw [Finset.sum_congr rfl e, ← Finset.card_filter]
    have : (Finset.range N).filter (· ∈ K) = K := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨hKN a h, h⟩⟩
    rw [this]
    exact hKc
  · -- the remaining attributes
    rw [← iterate_add_apply] at hk ⊢
    have hd := (hcl _).1 hk
    have hK : k + N ∉ K := fun h => by have := hKN _ h; omega
    rw [hπv _ hd]
    simp only [π]
    rw [if_neg hK]
    have := (hW _ hd hK).1
    omega

/-! ## Transfer to the official class -/

theorem mkv_lang_iff (w : List SatSym) :
    MKLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 4 ∧ mkv_vres w y = true :=
  ⟨mkv_complete w, fun ⟨y, _, hy⟩ => mkv_sound w y hy⟩

/-- **MINIMUM CARDINALITY KEY ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem mk_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      MKLang := by
  classical
  have hrun := fun z => ((mkv_exec_ver z).mono (mkv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg mkv_ver) (tb 10 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg mkv_ver, 10, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => mkv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => mkv_vres w y = true, 4, hR, fun w => ?_⟩
  rw [mkv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.MinKey
