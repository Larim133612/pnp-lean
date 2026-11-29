import Pnp.Karp.GraphHomVerC
import Pnp.Karp.SubIsoNP

/-!
# GRAPH HOMOMORPHISM ∈ NP (official definition)

The checking relation is `ghx_res w y = true` (`Pnp/Karp/GraphHomVerC.lean`): for
`clauses w = hr :: rest`, `m = |hr|`, `H = rest.take m`, `G = rest.drop m`, `L = |enc rest|`,
the certificate is read as `L` blocks `B_i` of `L` bits (the one-hot codes of the images `f i`);
the verifier checks that every block has at most one `true` bit and that every `pos` entry
`(i, j)` of `G` (`i, j < L`) is joined to a `pos` entry of `H` from the bit of `B_i` to the bit
of `B_j` or back (`ghx_res_iff`).  Every `pos` entry of a matrix `M` has both indices below
`|enc M|` (`ghx_ent_lt`), so `L` bounds all relevant vertices of `G` and `H`.

* `ghx_lang_iff`: `HomLang w ↔ ∃ y, |y| ≤ |w|^4 ∧ ghx_res w y`;
* `hom_in_np`: `HomLang ∈ NP`, via `ghx_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.GraphHom

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem ghx_inF_iff (Hs : List (List SatSym)) (n : ℕ) (X : Str) (o : Option (List SatSym))
    (y : Str) : ∀ k j : ℕ,
    ghx_inF Hs n X k (y.drop (j * n)) (o.map (List.drop j)) = true ↔
      ∀ t < k, ghx_okE Hs (o.map (List.drop (j + t))) X (hv_B n y (j + t)) = true
  | 0, j => by simp [ghx_inF]
  | k + 1, j => by
    have e3 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
    rw [ghx_inF, Bool.and_eq_true, e3, siv_drop_succ, siv_map_drop',
      ghx_inF_iff Hs n X o y k (j + 1)]
    constructor
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · simpa using h0
      · have := h t (by omega)
        rwa [show j + 1 + t = j + (t + 1) by ring] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show j + 1 + t = j + (t + 1) by ring]

theorem ghx_outF_iff (Hs : List (List SatSym)) (n : ℕ) (C y : Str)
    (rest : List (List SatSym)) : ∀ m i : ℕ,
    ghx_outF Hs n C m (y.drop (i * n)) (rest.drop i) = true ↔
      ∀ t < m, hv_zok (hv_B n y (i + t)) [] false = true ∧
        ghx_inF Hs n (hv_B n y (i + t)) n C (rest.drop (i + t)).head? = true
  | 0, i => by simp [ghx_outF]
  | m + 1, i => by
    have e3 : hv_tk n (y.drop (i * n)) = hv_B n y i := rfl
    rw [ghx_outF, Bool.and_eq_true, Bool.and_eq_true, siv_drop_succ, List.tail_drop, e3,
      ghx_outF_iff Hs n C y rest m (i + 1)]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩ t ht
      rcases t with _ | t
      · exact ⟨by simpa using h0, by simpa using h1⟩
      · have := h t (by omega)
        rwa [show i + 1 + t = i + (t + 1) by ring] at this
    · intro h
      refine ⟨⟨by simpa using (h 0 (by omega)).1, by simpa using (h 0 (by omega)).2⟩,
        fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show i + 1 + t = i + (t + 1) by ring]

theorem ghx_resR_iff (hr : List SatSym) (rest : List (List SatSym)) (y : Str) :
    ghx_resR (hr :: rest) y = true ↔
      ∀ i < (enc rest).length,
        hv_zok (hv_B (enc rest).length y i) [] false = true ∧
        ∀ j < (enc rest).length,
          ((rest.drop hr.length).getD i []).getD j zero = pos →
          hv_edgeB (rest.take hr.length) (hv_B (enc rest).length y i)
            (hv_B (enc rest).length y j) = true := by
  simp only [ghx_resR]
  set L := (enc rest).length
  set Gs := rest.drop hr.length
  set Hs := rest.take hr.length
  have := ghx_outF_iff Hs L y y Gs L 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at this
  rw [this]
  refine forall_congr' fun i => forall_congr' fun hi => and_congr Iff.rfl ?_
  have hin := ghx_inF_iff Hs L (hv_B L y i) (Gs.drop i).head? y L 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at hin
  have e1 : ((Gs.drop i).head?).map (List.drop 0) = (Gs.drop i).head? := by
    rcases (Gs.drop i).head? <;> rfl
  rw [e1] at hin
  rw [hin]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [ghx_okE, siv_hd_entry, Bool.or_eq_true, Bool.not_eq_true']
  generalize (Gs.getD i []).getD j zero = x
  cases x <;> simp [isPos]

theorem ghx_zok_iff : ∀ X : Str, hv_zok X [] false = true ↔
    ∀ u v, X.getD u false = true → X.getD v false = true → u = v
  | [] => by simp [hv_zok]
  | false :: X => by
    have e : hv_zok (false :: X) [] false = hv_zok X [] false := rfl
    rw [e, ghx_zok_iff X]
    constructor
    · intro h u v hu hv
      rcases u with _ | u
      · simp at hu
      rcases v with _ | v
      · simp at hv
      exact congrArg (· + 1) (h u v (by simpa using hu) (by simpa using hv))
    · intro h u v hu hv
      have := h (u + 1) (v + 1) (by simpa using hu) (by simpa using hv)
      omega
  | true :: X => by
    have e : hv_zok (true :: X) [] false = hv_zok X [] true := by
      simp [hv_zok]
    rw [e, hv_zok_true]
    constructor
    · intro h u v hu hv
      have hu0 : u = 0 := by
        rcases u with _ | u
        · rfl
        · rw [List.getD_cons_succ, h] at hu; exact absurd hu (by simp)
      have hv0 : v = 0 := by
        rcases v with _ | v
        · rfl
        · rw [List.getD_cons_succ, h] at hv; exact absurd hv (by simp)
      omega
    · intro h v
      cases hb : X.getD v false
      · rfl
      · have := h 0 (v + 1) (by simp) (by simpa using hb)
        omega

/-- A `pos` entry of `M` has both indices below `|enc M|`. -/
theorem ghx_ent_lt (M : List (List SatSym)) (a b : ℕ)
    (h : (M.getD a []).getD b zero = pos) : a < (enc M).length ∧ b < (enc M).length := by
  have hlen := siv_length_enc M
  have ha : a < M.length := by
    by_contra hc
    rw [List.getD_eq_default M [] (by omega)] at h
    simp at h
  have hmem : M.getD a [] ∈ M := by
    rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
  have hb : b < (M.getD a []).length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at h
    cases h
  have hle : (M.getD a []).length ≤ (M.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hmem)
  omega

theorem ghx_lang_iff (w : List SatSym) :
    HomLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 4 ∧ ghx_res w y = true := by
  classical
  have htw : (trunc w).length ≤ w.length := length_trunc_le w
  have hen : (enc (clauses w)).length = 2 * (trunc w).length := by
    simp only [enc, trunc, length_flatMap_ic]
  unfold HomLang ghx_res
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · simp [ghx_resR]
  rw [hc] at hen
  simp only [ghx_resR_iff, GraphHom.ent]
  set m := hr.length
  set Hs := rest.take m
  set Gs := rest.drop m
  set L := (enc rest).length
  have hHL : (enc Hs).length ≤ L := ghx_length_enc_take rest m
  have hGL : (enc Gs).length ≤ L := siv_length_enc_drop rest m
  have hLw : L ≤ w.length ^ 2 := by
    have := siv_length_enc_cons hr rest
    nlinarith
  have hLL : L * L ≤ w.length ^ 4 := by
    have := Nat.mul_le_mul hLw hLw
    rw [← pow_add] at this
    simpa using this
  constructor
  · rintro ⟨f, hf⟩
    set y : Str := (List.range (L * L)).map fun p => decide (f (p / L) = p % L) with hy
    have hB : ∀ i < L, ∀ v, (hv_B L y i).getD v false = (decide (v < L) && decide (v = f i)) := by
      intro i hi v
      rw [hv_B_bit]
      by_cases hv : v < L
      · have hp' : i * L + v < L * L := by nlinarith
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp',
          Option.map_some, Option.getD_some]
        have hn0 : 0 < L := by omega
        rw [show (i * L + v) / L = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
            show (i * L + v) % L = v by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
        simp [hv, eq_comm]
      · simp [hv]
    refine ⟨y, by simpa [y] using hLL, fun i hi => ⟨?_, fun j hj hp => ?_⟩⟩
    · rw [ghx_zok_iff]
      intro u v hu hv
      rw [hB i hi] at hu hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu hv
      omega
    · rw [hv_edgeB_iff]
      rcases hf i j hp with h1 | h1
      · have hb := ghx_ent_lt Hs _ _ h1
        refine ⟨f i, f j, h1, Or.inl ⟨?_, ?_⟩⟩
        · rw [hB i hi]; simp; omega
        · rw [hB j hj]; simp; omega
      · have hb := ghx_ent_lt Hs _ _ h1
        refine ⟨f j, f i, h1, Or.inr ⟨?_, ?_⟩⟩
        · rw [hB j hj]; simp; omega
        · rw [hB i hi]; simp; omega
  · rintro ⟨y, -, H⟩
    let f : ℕ → ℕ := fun i =>
      if h : ∃ u, (hv_B L y i).getD u false = true then Classical.choose h else 0
    have hf : ∀ i < L, ∀ u, (hv_B L y i).getD u false = true → f i = u := by
      intro i hi u hu
      have hex : ∃ u, (hv_B L y i).getD u false = true := ⟨u, hu⟩
      have hs := Classical.choose_spec hex
      simp only [f, dif_pos hex]
      exact (ghx_zok_iff _).1 (H i hi).1 _ _ hs hu
    refine ⟨f, fun i j hp => ?_⟩
    have hij := ghx_ent_lt Gs i j hp
    have hi : i < L := by omega
    have hj : j < L := by omega
    obtain ⟨u, v, he, h⟩ := (hv_edgeB_iff _ _ _).1 ((H i hi).2 j hj hp)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [hf i hi u h1, hf j hj v h2]; exact he
    · right; rw [hf j hj u h1, hf i hi v h2]; exact he

/-! ## Transfer to the official class -/

/-- **GRAPH HOMOMORPHISM ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem hom_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      HomLang := by
  classical
  have hrun := fun z => ((ghx_exec_ver z).mono (ghx_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg ghx_ver) (tb 14 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg ghx_ver, 14, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => ghx_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => ghx_res w y = true, 4, hR, fun w => ?_⟩
  rw [ghx_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.GraphHom
