import Pnp.Karp.DegConnVerF

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP (official definition)

The checking relation is `dcv_res w y = true` (`Pnp/Karp/DegConnVerC.lean`).  For the rows
`dr :: kr :: M` of `w` (`d = |dr|`, `K = |kr|`, `n = |M|`, `l` the symbols of the rows of `M`)
the certificate `y` is read as

1. `|l|` bits choosing the entries of `B` among the `pos` entries of `M` (`mdv_rowsB`); an entry
   `(u, v)` of `B` stands for the edge `{u, v}`;
2. for every chosen entry `(u, v)` (row-major order) two slot blocks of `n d` bits, a slot of
   `u` and a slot of `v` (slot `x d + c`, `c < d`, belongs to `x`); all slots must be distinct;
3. a spanning tree of the graph of `B` in the format of DEGREE-CONSTRAINED SPANNING TREE
   (`Pnp/Karp/DegTreeVer.lean`, degree bound `n`).

The verifier checks `K ≤ #B`, that every chosen entry lies in a column `< n`, that `B` has no
pair of entries `(u, v)`, `(v, u)` (in particular no loop), the slot blocks, and the spanning
tree.

* `dcv_lang_iff`: `DCLang w ↔ ∃ y, |y| ≤ |w|^6 ∧ dcv_res w y`;
* `dc_in_np`: `DCLang ∈ NP`, via `dcv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.HamComp

/-! ## Counting -/

theorem dcv_countP_or (P Q : ℕ × ℕ → Bool) : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, ¬ (P e ∧ Q e)) →
    l.countP P + l.countP Q = l.countP (fun e => P e || Q e)
  | [], _ => rfl
  | e :: l, h => by
    have ih := dcv_countP_or P Q l (fun e' he' => h e' (by simp [he']))
    have he := h e (by simp)
    simp only [List.countP_cons, Bool.or_eq_true]
    split_ifs <;> simp_all <;> omega

theorem dcv_inc_card (pp : List (ℕ × ℕ)) (hnd : pp.Nodup) (hne : ∀ e ∈ pp, e.1 ≠ e.2) (x : ℕ) :
    dcv_inc pp x = (pp.toFinset.filter fun e => e.1 = x ∨ e.2 = x).card := by
  unfold dcv_inc
  rw [dcv_countP_or _ _ pp (fun e he h => by
    simp only [decide_eq_true_eq] at h; exact hne e he (h.1.trans h.2.symm))]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]
  congr 1; ext e; simp

theorem dcv_card_filter_image (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ) (x : ℕ)
    (hg : ∀ e ∈ s, ((f e).1 = x ∨ (f e).2 = x) ↔ (e.1 = x ∨ e.2 = x)) (hinj : Set.InjOn f s) :
    ((s.image f).filter fun e => e.1 = x ∨ e.2 = x).card =
      (s.filter fun e => e.1 = x ∨ e.2 = x).card := by
  have e : ((s.image f).filter fun e => e.1 = x ∨ e.2 = x) =
      (s.filter fun e => e.1 = x ∨ e.2 = x).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, h⟩; exact ⟨e, ⟨he, (hg e he).1 h⟩, rfl⟩
    · rintro ⟨e, ⟨he, h⟩, rfl⟩; exact ⟨⟨e, he, rfl⟩, (hg e he).2 h⟩
  rw [e, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]

theorem dcv_pp_rows_mem (B : List (List SatSym)) (hs : ∀ r ∈ B, sep ∉ r) (e : ℕ × ℕ) :
    e ∈ dcv_pp (B.flatMap (· ++ [sep])) 0 0 ↔ (B.getD e.1 []).getD e.2 zero = pos := by
  have := dcv_pp_mem B 0 hs e.1 e.2
  rwa [Nat.zero_add] at this

theorem dcv_row_lt (B : List (List SatSym)) (i j : ℕ) (h : (B.getD i []).getD j zero = pos) :
    i < B.length := by
  by_contra hc
  rw [List.getD_eq_default B [] (by omega : B.length ≤ i)] at h
  simp at h

/-! ## Short certificates -/

theorem dcv_lang_iff (w : List SatSym) :
    DCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 6 ∧ dcv_res w y = true := by
  classical
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  have hsep := sep_not_mem_clauses w
  unfold DCLang dcv_res
  rcases hc : clauses w with _ | ⟨dr, _ | ⟨kr, M⟩⟩
  · simp [dcv_resR]
  · simp [dcv_resR]
  dsimp only [dcv_resR]
  rw [hc] at hsum hsep
  have hsM : ∀ r ∈ M, sep ∉ r := fun r hr => hsep r (by simp [hr])
  set n := M.length with hn
  set d := dr.length
  set l := M.flatMap (· ++ [sep]) with hl
  have hlM := sum_length_le M
  rw [← hl] at hlM
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  have hlw : l.length + 2 ≤ w.length := by omega
  have hnl : n ≤ l.length := by omega
  have hdw : d ≤ w.length := by omega
  constructor
  · rintro ⟨E, hE, hK, hdeg, hconn⟩
    -- the chosen entries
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
    obtain ⟨hBl, hBs⟩ := mdv_rowsB_len M y1
    set l' := B.flatMap (· ++ [sep]) with hl'
    set pp := dcv_pp l' 0 0
    have hppm : ∀ e, e ∈ pp ↔ e ∈ Bs := by
      intro e; rw [dcv_pp_rows_mem B hsB e, hent]
    have hBsE : ∀ e ∈ Bs, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      have := hE f hf
      rcases hchends f with h | h <;> rw [h] <;> (try simp only) <;> omega
    have hnsym : ∀ e ∈ Bs, (e.2, e.1) ∉ Bs := by
      intro e he he'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨f', hf', hff⟩ := Finset.mem_image.1 he'
      have h1 := (hE f hf).1; have h2 := (hE f' hf').1
      have hf'f : f' = f := by
        rcases hchends f with e1 | e1 <;> rcases hchends f' with e2 | e2 <;>
          rw [e1, e2] at hff <;> simp only [Prod.ext_iff] at hff <;> ext <;> omega
      subst hf'f
      rcases hchends f' with e1 | e1 <;> rw [e1] at hff <;> simp only [Prod.ext_iff] at hff <;>
        omega
    -- the slot part
    have hppS : pp.toFinset = Bs := by ext e; rw [List.mem_toFinset, hppm]
    have hdeg' : ∀ x, 0 + dcv_inc pp x ≤ d := by
      intro x
      rw [Nat.zero_add, dcv_inc_card pp (dcv_pp_nodup _ _ _)
        (fun e he => ((hBsE e ((hppm e).1 he)).2.2)) x, hppS, dcv_card_filter_image E ch x
        (fun f _ => by rcases hchends f with h | h <;> rw [h] <;> (try simp only) <;> tauto) hinj]
      by_cases hx : x < n
      · exact hdeg x hx
      · rw [Finset.card_eq_zero.2]; · exact Nat.zero_le _
        rw [Finset.filter_eq_empty_iff]
        intro f hf h
        have := (hE f hf).1; have := (hE f hf).2.1
        omega
    have hentries : ∀ e ∈ pp, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧
        ¬ (B.getD e.2 []).getD e.1 zero = pos := by
      intro e he
      have he' := (hppm e).1 he
      obtain ⟨a, b, c⟩ := hBsE e he'
      exact ⟨a, b, c, fun h => hnsym e he' ((hent _ _).1 h)⟩
    -- the tree part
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
    obtain ⟨y3, hy3l, hy3⟩ := dcv_dt_comp B n
      (fun u hu v hv => (hconn u hu v hv).mono hlinkB)
    set y2 := dcv_cert n d pp (fun _ => 0) with hy2
    have hy2l : y2.length = pp.length * (2 * (n * d)) := dcv_length_cert n d pp _
    obtain ⟨SS', hoF⟩ := dcv_oF_comp B n d l' 0 0 n (fun _ => 0) [] y3 (by omega)
      (dcv_rep_nil n d) hentries hdeg'
    have hcnt : pp.length = (mdv_bl l y1).count pos :=
      (dcv_pp_len _ _ _).trans (congrArg _ (mdv_bl_rows M y1).symm)
    have hpc : pp.length = E.card := by
      rw [← List.toFinset_card_of_nodup (dcv_pp_nodup _ _ _), hppS,
        Finset.card_image_of_injOn hinj]
    refine ⟨y1 ++ (y2 ++ y3), ?_, ?_⟩
    · have hl'l : l'.length = l.length := by
        have := sum_length_le B
        rw [← hl'] at this
        rw [← hB] at hBl hBs
        omega
      have hpl : pp.length ≤ w.length := by
        have h1 : pp.length = l'.count pos := dcv_pp_len _ _ _
        have h2 : l'.count pos ≤ l'.length := List.count_le_length (l := l') (a := pos)
        omega
      rw [List.length_append, List.length_append, hy1l, hy2l, hy3l]
      have hnw : n ≤ w.length := by omega
      generalize w.length = L at hlw hpl hnw hdw ⊢
      have h1 : pp.length * (2 * (n * d)) ≤ L * (2 * (L * L)) :=
        Nat.mul_le_mul hpl (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hnw hdw))
      have h2 : 2 * (n - 1) * (n * n) ≤ 2 * L * (L * L) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (Nat.mul_le_mul hnw hnw)
      have hL : 2 ≤ L := by omega
      have h3 : L * (L * L) * 8 ≤ L ^ 6 := by
        have e : L ^ 6 = (L * (L * L)) * (L * (L * L)) := by ring
        rw [e]; exact Nat.mul_le_mul_left _ (by nlinarith)
      have h4 : L ≤ L * (L * L) := by nlinarith
      have e1 : L * (2 * (L * L)) = 2 * (L * (L * L)) := by ring
      have e2 : 2 * L * (L * L) = 2 * (L * (L * L)) := by ring
      rw [e1] at h1; rw [e2] at h2
      generalize L * (L * L) = C at h1 h2 h3 h4
      omega
    · rw [mdv_bl_prefix l y1 _ hy1l.ge, mdv_rowsB_prefix M y1 _ hy1l.ge, List.drop_left' hy1l,
        ← hB, hoF, ← hcnt, hpc]
      simp only [hy3, Bool.and_true, decide_eq_true_eq]
      exact hK
  · rintro ⟨y, -, hy⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hK, hy⟩ := hy
    have hsB : ∀ r ∈ mdv_rowsB M y, sep ∉ r := mdv_rowsB_sep M y hsM
    obtain ⟨hBl, -⟩ := mdv_rowsB_len M y
    set B := mdv_rowsB M y with hB
    set l' := B.flatMap (· ++ [sep]) with hl'
    set pp := dcv_pp l' 0 0 with hpp
    rcases hoF : dcv_oF B n d l' 0 0 n (y.drop l.length) [] with _ | ⟨y2, SS'⟩
    · rw [hoF] at hy; simp at hy
    rw [hoF] at hy
    simp only at hy
    obtain ⟨hpp1, hS⟩ := dcv_oF_sound B n d l' 0 0 n _ [] _ _ (by omega) (by simp) hoF
    have hppm : ∀ e, e ∈ pp ↔ (B.getD e.1 []).getD e.2 zero = pos := dcv_pp_rows_mem B hsB
    have hppM : ∀ e ∈ pp, (M.getD e.1 []).getD e.2 zero = pos :=
      fun e he => mdv_rowsB_pos M y _ _ ((hppm e).1 he)
    have hpp1n : ∀ e ∈ pp, e.1 < n := fun e he => by
      have := dcv_row_lt B _ _ ((hppm e).1 he); omega
    have hne : ∀ e ∈ pp, e.1 ≠ e.2 := by
      rintro ⟨a, b⟩ he (h : a = b)
      subst h
      exact (hpp1 _ he).2 ((hppm _).1 he)
    set f : ℕ × ℕ → ℕ × ℕ := fun e => (min e.1 e.2, max e.1 e.2) with hf
    have hinj : Set.InjOn f pp.toFinset := by
      rintro ⟨a, b⟩ ha ⟨c, e⟩ hc h
      simp only [Finset.mem_coe, List.mem_toFinset] at ha hc
      simp only [hf, Prod.ext_iff] at h
      have hab := hne _ ha
      simp only at hab
      by_cases h1 : a = c ∧ b = e
      · rw [h1.1, h1.2]
      · exfalso
        have h2 : a = e ∧ b = c := by omega
        obtain ⟨rfl, rfl⟩ := h2
        exact (hpp1 _ ha).2 ((hppm _).1 hc)
    have hcnt : pp.length = (mdv_bl l y).count pos :=
      (dcv_pp_len _ _ _).trans (congrArg _ (mdv_bl_rows M y).symm)
    refine ⟨pp.toFinset.image f, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 he
      rw [List.mem_toFinset] at hp
      have ha := hpp1n _ hp
      have hb := (hpp1 _ hp).1
      have hab := hne _ hp
      have hM := hppM _ hp
      simp only at ha hb hab hM
      simp only [hf]
      refine ⟨by omega, by omega, ?_⟩
      unfold adjM
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]; exact Or.inl hM
      · rw [min_eq_right h, max_eq_left h]; exact Or.inr hM
    · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (dcv_pp_nodup _ _ _),
        hcnt]
      exact hK
    · intro x hx
      unfold deg
      rw [dcv_card_filter_image _ f x (fun e _ => by simp only [hf]; omega) hinj,
        ← dcv_inc_card pp (dcv_pp_nodup _ _ _) hne x]
      have h1 : dcv_sl d x SS' = 0 + dcv_inc pp x := by rw [← dcv_sl_nil d x]; exact hS x
      have h2 := dcv_sl_le d x SS'
      omega
    · have key : ∀ a b, (a, b) ∈ pp → link (pp.toFinset.image f) a b ∧
          link (pp.toFinset.image f) b a := by
        intro a b hp
        have hm : f (a, b) ∈ pp.toFinset.image f :=
          Finset.mem_image_of_mem f (List.mem_toFinset.2 hp)
        unfold link
        rcases le_total a b with h | h
        · have e : f (a, b) = (a, b) := by simp only [hf, min_eq_left h, max_eq_right h]
          rw [e] at hm; exact ⟨Or.inl hm, Or.inr hm⟩
        · have e : f (a, b) = (b, a) := by simp only [hf, min_eq_right h, max_eq_left h]
          rw [e] at hm; exact ⟨Or.inr hm, Or.inl hm⟩
      have hlk : ∀ a b, adjR B a b → link (pp.toFinset.image f) a b := by
        intro a b hab
        rcases hab with h | h
        · exact (key a b ((hppm (a, b)).2 h)).1
        · exact (key b a ((hppm (b, a)).2 h)).2
      intro u hu v hv
      exact (dcv_dt_sound B n y2 hy u hu v hv).mono hlk

/-! ## DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP -/

theorem dc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      DCLang := by
  classical
  have hrun := fun z => ((dcv_exec_ver z).mono (dcv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg dcv_ver) (tb 20 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg dcv_ver, 20, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => dcv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => dcv_res w y = true, 6, hR, fun w => ?_⟩
  rw [dcv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.DegConn
