import Pnp.Karp.BiConnVerG

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP (official definition)

The checking relation is `bcv_res w y = true` (`Pnp/Karp/BiConnVerE.lean`).  For the rows
`br :: M` of `w` (`B = |br|`, `n = |M|`, `l` the symbols of the rows of `M`) the certificate `y`
is read as
1. `|l|` bits choosing the entries of a matrix `B'` among the `pos` entries of `M`
   (`mdv_rowsB`); an entry `(u, v)` of `B'` stands for the edge `{u, v}`;
2. for every vertex `z < n`, a spanning tree of the graph of `B'` without the vertex `z`
   (`bcv_del z B'`, `n - 1` vertices) in the format of DEGREE-CONSTRAINED SPANNING TREE
   (`Pnp/Karp/DegTreeVer.lean`, degree bound `n - 1`), `bcv_cl (n - 1) (n - 1)` bits each.
The verifier checks `#B' ≤ B`, `3 ≤ n` and the `n` spanning trees.  The edge set is the set of
the pairs `(min u v, max u v)` of the entries `(u, v)` of `B'` with `u ≠ v`, `u, v < n`.

* `bcv_lang_iff`: `BCLang w ↔ ∃ y, |y| ≤ |w|^6 ∧ bcv_res w y`;
* `bc_in_np`: `BCLang ∈ NP`, via `bcv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.HamComp
  Pnp.Karp.DegTree Pnp.Karp.DegConn

theorem bcv_cert_bound (n l L : ℕ) (hn : n + 1 ≤ L) (hl : l ≤ L) (h3 : 3 ≤ n) :
    l + n * bcv_cl (n - 1) (n - 1) ≤ L ^ 6 := by
  unfold bcv_cl
  set m := n - 1
  have hm : m + 2 ≤ L := by omega
  have h1 : m + (m - 1) * (2 * (m * m)) ≤ L + 2 * (L * (L * L)) := by
    have a : (m - 1) * (2 * (m * m)) ≤ L * (2 * (L * L)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega)))
    nlinarith
  have h2 : n * (m + (m - 1) * (2 * (m * m))) ≤ L * (L + 2 * (L * (L * L))) :=
    Nat.mul_le_mul (by omega) h1
  have hL : 4 ≤ L := by omega
  have e6 : L ^ 6 = (L * L) * (L * (L * L * L)) := by ring
  have h16 : 4 ≤ L * L := by nlinarith
  have h4 : L * (L * L * L) * 4 ≤ L ^ 6 := by
    rw [e6, Nat.mul_comm (L * (L * L * L)) 4]; exact Nat.mul_le_mul_right _ h16
  have e2 : L * (L + 2 * (L * (L * L))) = L * L + 2 * (L * (L * L * L)) := by ring
  have h5 : L * L ≤ L * (L * L * L) := Nat.mul_le_mul_left _ (by nlinarith)
  have h6 : L ≤ L * (L * L * L) := by nlinarith
  omega

theorem bcv_lang_iff (w : List SatSym) :
    BCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 6 ∧ bcv_res w y = true := by
  classical
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  have hsep := sep_not_mem_clauses w
  unfold BCLang bcv_res
  rcases hc : clauses w with _ | ⟨br, M⟩
  · simp [bcv_resR]
  dsimp only [bcv_resR]
  rw [hc] at hsum hsep
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set n := M.length with hn
  set l := M.flatMap (· ++ [sep]) with hl
  have hlM := sum_length_le M
  rw [← hl] at hlM
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  have hlw : l.length + br.length + 1 ≤ w.length := by omega
  have hnl : n ≤ l.length := by omega
  constructor
  · rintro ⟨h3, E, hE, hK, hconn⟩
    set ch : ℕ × ℕ → ℕ × ℕ := fun f =>
      if (M.getD f.1 []).getD f.2 zero = pos then f else (f.2, f.1) with hch
    set Bs := E.image ch
    have hchpos : ∀ f ∈ E, (M.getD (ch f).1 []).getD (ch f).2 zero = pos := by
      intro f hf
      simp only [ch]
      split_ifs with h
      · exact h
      · rcases (hE f hf).2.2 with h' | h'
        · exact absurd h' h
        · exact h'
    have hchends : ∀ f, (ch f = f) ∨ ch f = (f.2, f.1) := by
      intro f; simp only [ch]; split_ifs <;> simp
    have hinj : Set.InjOn ch E := by
      intro f hf f' hf' h
      have h1 := (hE f hf).1; have h2 := (hE f' hf').1
      rcases hchends f with e1 | e1 <;> rcases hchends f' with e2 | e2 <;>
        rw [e1, e2] at h <;> simp only [Prod.ext_iff] at h <;> ext <;> omega
    set y1 := mdv_mask Bs 0 M with hy1
    have hy1l : y1.length = l.length := mdv_length_mask Bs 0 M
    set B := mdv_rowsB M y1 with hB
    have hent : ∀ i j, (B.getD i []).getD j zero = pos ↔ (i, j) ∈ Bs := by
      intro i j
      rw [hB, hy1, mdv_rowsB_mask, Nat.zero_add, mdv_bsym_pos]
      constructor
      · rintro ⟨-, h⟩; simpa using h
      · intro h
        refine ⟨?_, by simp [h]⟩
        obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 h
        have := hchpos f hf; rw [hfe] at this; exact this
    have hsB : ∀ r ∈ B, sep ∉ r := mdv_rowsB_sep M y1 hsM
    obtain ⟨hBl0, -⟩ := mdv_rowsB_len M y1
    have hBl : B.length = n := hBl0
    set l' := B.flatMap (· ++ [sep]) with hl'
    set pp := dcv_pp l' 0 0
    have hppm : ∀ e, e ∈ pp ↔ e ∈ Bs := by
      intro e; rw [dcv_pp_rows_mem B hsB e, hent]
    have hppS : pp.toFinset = Bs := by ext e; rw [List.mem_toFinset, hppm]
    have hcnt : pp.length = (mdv_bl l y1).count pos :=
      (dcv_pp_len _ _ _).trans (congrArg _ (mdv_bl_rows M y1).symm)
    have hpc : pp.length = E.card := by
      rw [← List.toFinset_card_of_nodup (dcv_pp_nodup _ _ _), hppS,
        Finset.card_image_of_injOn hinj]
    have hlinkB : ∀ a b, link E a b → a < n ∧ b < n ∧ adjR B a b := by
      intro a b hab
      have key : ∀ f ∈ E, (f = (a, b) ∨ f = (b, a)) → a < n ∧ b < n ∧ adjR B a b := by
        intro f hf hfe
        have hfE := hE f hf
        have hcB : (B.getD (ch f).1 []).getD (ch f).2 zero = pos :=
          (hent _ _).2 (Finset.mem_image_of_mem ch hf)
        refine ⟨by rcases hfe with rfl | rfl <;> simp only at hfE ⊢ <;> omega,
          by rcases hfe with rfl | rfl <;> simp only at hfE ⊢ <;> omega, ?_⟩
        unfold adjR entR
        rcases hfe with rfl | rfl <;> rcases hchends (_, _) with h | h <;> rw [h] at hcB <;>
          first | exact Or.inl hcB | exact Or.inr hcB
      rcases hab with h | h
      · exact key _ h (Or.inl rfl)
      · exact key _ h (Or.inr rfl)
    have hex : ∀ z, ∃ yz : Str, yz.length = bcv_cl (n - 1) (n - 1) ∧
        (z < n → bcv_coreF (bcv_del z B) (n - 1) yz = true) := by
      intro z
      by_cases hz : z < n
      · have hDl : (bcv_del z B).length = n - 1 := by rw [bcv_del_len z B (by omega), hBl]
        have hcc := bcv_conn_comp B E n z hz hlinkB (hconn z hz)
        rw [← hDl] at hcc
        obtain ⟨yz, hyl, hyz⟩ := dcv_dt_comp _ _ hcc
        refine ⟨yz, ?_, fun _ => ?_⟩
        · rw [hyl, hDl, bcv_cl]; ring
        · rw [← hDl, bcv_coreF_dt _ _ (by omega)]; exact hyz
      · exact ⟨List.replicate (bcv_cl (n - 1) (n - 1)) false, by simp, fun h => absurd h hz⟩
    choose g hg1 hg2 using hex
    refine ⟨y1 ++ bcv_cat g 0 n, ?_, ?_⟩
    · rw [List.length_append, hy1l, bcv_length_cat g _ hg1]
      exact bcv_cert_bound n l.length w.length (by omega) (by omega) h3
    · rw [mdv_bl_prefix l y1 _ hy1l.ge, mdv_rowsB_prefix M y1 _ hy1l.ge, List.drop_left' hy1l,
        ← hB, ← hcnt, hpc, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hK, h3⟩, bcv_zF_cat B n g hg1 hBl (by omega) hg2 0 n (by omega)⟩
  · rintro ⟨y, -, hy⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨⟨hK, h3⟩, hy⟩ := hy
    have hsB : ∀ r ∈ mdv_rowsB M y, sep ∉ r := mdv_rowsB_sep M y hsM
    obtain ⟨hBl, -⟩ := mdv_rowsB_len M y
    set B := mdv_rowsB M y with hB
    set l' := B.flatMap (· ++ [sep]) with hl'
    set pp := dcv_pp l' 0 0 with hpp
    have hppm : ∀ e, e ∈ pp ↔ (B.getD e.1 []).getD e.2 zero = pos := dcv_pp_rows_mem B hsB
    have hppM : ∀ e ∈ pp, (M.getD e.1 []).getD e.2 zero = pos :=
      fun e he => mdv_rowsB_pos M y _ _ ((hppm e).1 he)
    have hcnt : pp.length = (mdv_bl l y).count pos :=
      (dcv_pp_len _ _ _).trans (congrArg _ (mdv_bl_rows M y).symm)
    set qq := pp.filter (fun e => decide (e.1 ≠ e.2 ∧ e.1 < n ∧ e.2 < n)) with hqq
    set f : ℕ × ℕ → ℕ × ℕ := fun e => (min e.1 e.2, max e.1 e.2) with hf
    set E := qq.toFinset.image f with hEdef
    refine ⟨h3, E, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      rw [List.mem_toFinset, hqq, List.mem_filter, decide_eq_true_eq] at hp
      obtain ⟨hp, hab, ha, hb⟩ := hp
      have hM := hppM _ hp
      simp only at hab ha hb hM
      simp only [hf]
      refine ⟨by omega, by omega, ?_⟩
      unfold adjM
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]; exact Or.inl hM
      · rw [min_eq_right h, max_eq_left h]; exact Or.inr hM
    · refine le_trans Finset.card_image_le (le_trans (List.toFinset_card_le _) ?_)
      refine le_trans (List.length_filter_le _ _) ?_
      rw [hcnt]; exact hK
    · have hlk : ∀ x y, x < n → y < n → x ≠ y → adjR B x y → link E x y := by
        intro x y hx hy hxy hadj
        have key : ∀ a b, (a, b) ∈ pp → a ≠ b → a < n → b < n →
            (min a b, max a b) ∈ E := by
          intro a b hp hab ha hb
          exact Finset.mem_image.2 ⟨(a, b), by
            rw [List.mem_toFinset, hqq, List.mem_filter, decide_eq_true_eq]
            exact ⟨hp, hab, ha, hb⟩, rfl⟩
        have hm : (min x y, max x y) ∈ E := by
          rcases hadj with h | h
          · exact key x y ((hppm (x, y)).2 h) hxy hx hy
          · have := key y x ((hppm (y, x)).2 h) (Ne.symm hxy) hy hx
            rwa [min_comm, max_comm] at this
        unfold link
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h] at hm; exact Or.inl hm
        · rw [min_eq_right h, max_eq_left h] at hm; exact Or.inr hm
      intro z hz
      have hcore := (bcv_zF_iff B n n 0 _).1 hy z hz
      rw [Nat.zero_add] at hcore
      have hDl : (bcv_del z B).length = n - 1 := by rw [bcv_del_len z B (by omega), hBl]
      rw [← hDl, bcv_coreF_dt _ _ (by omega)] at hcore
      have hs := bcv_dt_sound _ _ _ hcore
      rw [hDl] at hs
      exact bcv_conn_sound B E n z hz hlk hs

/-! ## MINIMUM 2-CONNECTED SUBGRAPH ∈ NP -/

theorem bc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BCLang := by
  classical
  have hrun := fun z => ((bcv_exec_ver z).mono (bcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg bcv_ver) (tb 14 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg bcv_ver, 14, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => bcv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => bcv_res w y = true, 6, hR, fun w => ?_⟩
  rw [bcv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.BiConn
