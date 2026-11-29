import Pnp.Karp.BetweenVerD

/-!
# BETWEENNESS ∈ NP (official definition)

The checking relation is `btv_res w y = true` (`Pnp/Karp/BetweenVerC.lean`): for
`clauses w = hr :: T`, `n = |hr|`, the certificate `y` is read as segments `true^{v} false`, the
value `btv_val y a` of element `a` the length of segment `a`; the verifier checks `3 ∣ |T|` and,
for every triple, that its elements are `< n` and that their values are in betweenness order.
Injectivity is not checked: `n · v a + a` is injective on `[0, n)` and keeps all strict
inequalities of the values `v`.

* `btv_go_iff`: the main loop in numbers;
* `bt_lang_iff`: `BTLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ btv_res w y` (for `→` the certificate lists the
  ranks `#{j < n | f j < f i} < n`);
* `bt_in_np`: `BTLang ∈ NP`, via `btv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.Between

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## The main loop in numbers -/

theorem btv_trip_zero (a b c : List SatSym) (T : List (List SatSym)) :
    trip (a :: b :: c :: T) 0 = (a.length, b.length, c.length) := by
  simp [trip]

theorem btv_trip_succ (a b c : List SatSym) (T : List (List SatSym)) (i : ℕ) :
    trip (a :: b :: c :: T) (i + 1) = trip T i := by
  simp only [trip, List.getD_eq_getElem?_getD, show 3 * (i + 1) = 3 * i + 2 + 1 by ring,
    List.getElem?_cons_succ]

theorem btv_go_iff (n : ℕ) (y : Str) : ∀ T : List (List SatSym),
    btv_go n y T = true ↔ T.length % 3 = 0 ∧ ∀ i < T.length / 3,
      (trip T i).1 < n ∧ (trip T i).2.1 < n ∧ (trip T i).2.2 < n ∧
        btv_bw (btv_val y (trip T i).1) (btv_val y (trip T i).2.1)
          (btv_val y (trip T i).2.2) = true
  | [] => by simp [btv_go]
  | [a] => by simp [btv_go]
  | [a, b] => by simp [btv_go]
  | a :: b :: c :: T => by
    rw [btv_go, Bool.and_eq_true, btv_go_iff n y T]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons]
    rw [show (T.length + 1 + 1 + 1) % 3 = T.length % 3 by omega,
      show (T.length + 1 + 1 + 1) / 3 = T.length / 3 + 1 by omega]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h3, fun i hi => ?_⟩
      rcases i with _ | i
      · rw [btv_trip_zero]; exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
      · rw [btv_trip_succ]; exact h4 i (by omega)
    · rintro ⟨h3, h4⟩
      have h0 := h4 0 (by omega)
      rw [btv_trip_zero] at h0
      exact ⟨⟨⟨h0.1, h0.2.1, h0.2.2.1⟩, h0.2.2.2⟩, h3, fun i hi => by
        have := h4 (i + 1) (by omega); rwa [btv_trip_succ] at this⟩

/-! ## Certificates from values -/

/-- The segment of a value. -/
def btv_seg (v : ℕ) : Str := List.replicate v true ++ [false]

theorem btv_sk_seg (v : ℕ) (r : Str) : btv_sk (btv_seg v ++ r) = r := by
  induction v with
  | zero => simp [btv_seg, btv_sk]
  | succ v ih => simpa [btv_seg, List.replicate_succ, btv_sk] using ih

theorem btv_hd_seg (v : ℕ) (r : Str) : btv_hd (btv_seg v ++ r) = v := by
  induction v with
  | zero => simp [btv_seg, btv_hd]
  | succ v ih => simp [btv_seg, List.replicate_succ, btv_hd] at ih ⊢; exact ih

theorem btv_skn_nil : ∀ a : ℕ, btv_sk^[a] [] = []
  | 0 => rfl
  | a + 1 => by rw [Function.iterate_succ_apply]; exact btv_skn_nil a

theorem btv_val_seg : ∀ (vs : List ℕ) (a : ℕ), btv_val (vs.flatMap btv_seg) a = vs.getD a 0
  | [], a => by simp [btv_val, btv_skn_nil, btv_hd]
  | v :: vs, 0 => by simp [btv_val, btv_hd_seg]
  | v :: vs, a + 1 => by
    have := btv_val_seg vs a
    simp only [btv_val, List.flatMap_cons, Function.iterate_succ_apply, btv_sk_seg] at this ⊢
    simpa using this

theorem btv_length_seg (vs : List ℕ) : (vs.flatMap btv_seg).length = (vs.map (· + 1)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih => simp [btv_seg, ih]; ring

/-! ## The language -/

theorem bt_lang_iff (w : List SatSym) :
    BTLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ btv_res w y = true := by
  classical
  unfold BTLang btv_res
  rcases hc : clauses w with _ | ⟨hr, T⟩
  · simp [btv_resR]
  have hn : hr.length ≤ w.length := btv_length_mem_clauses w hr (by simp [hc])
  simp only [btv_resR, btv_go_iff]
  set n := hr.length
  constructor
  · rintro ⟨hmod, f, -, hT⟩
    let g : ℕ → ℕ := fun i => ((Finset.range n).filter (fun j => f j < f i)).card
    have hg : ∀ i < n, g i < n := by
      intro i hi
      have := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_range.2 hi,
        lt_irrefl _⟩ : (Finset.range n).filter (fun j => f j < f i) ⊂ Finset.range n)
      simpa using this
    have hmono : ∀ a < n, ∀ b < n, f a < f b → g a < g b := by
      intro a ha b _ hab
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨a, ?_, ?_⟩)
      · intro j hj
        simp only [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.trans hab⟩
      · simp [Finset.mem_filter, ha, hab]
      · simp [Finset.mem_filter]
    refine ⟨((List.range n).map g).flatMap btv_seg, ?_, hmod, fun i hi => ?_⟩
    · rw [btv_length_seg]
      have := List.sum_le_card_nsmul (((List.range n).map g).map (· + 1)) n (by
        intro x hx
        simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact hg i hi)
      simp only [List.length_map, List.length_range, smul_eq_mul] at this
      have := Nat.mul_le_mul hn hn
      nlinarith
    · obtain ⟨h1, h2, h3, hb⟩ := hT i hi
      have hv : ∀ a < n, btv_val (((List.range n).map g).flatMap btv_seg) a = g a := by
        intro a ha
        rw [btv_val_seg]
        simp [List.getD_eq_getElem?_getD, ha]
      refine ⟨h1, h2, h3, ?_⟩
      rw [hv _ h1, hv _ h2, hv _ h3, btv_bw, decide_eq_true_eq]
      rcases hb with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
      · exact Or.inl ⟨hmono _ h1 _ h2 hab, hmono _ h2 _ h3 hbc⟩
      · exact Or.inr ⟨hmono _ h3 _ h2 hcb, hmono _ h2 _ h1 hba⟩
  · rintro ⟨y, -, hmod, hT⟩
    refine ⟨hmod, fun i => n * btv_val y i + i, fun i hi j hj hij => ?_, fun i hi => ?_⟩
    · simp only [Set.mem_Iio] at hi hj
      have := congrArg (· % n) hij
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
      exact this
    · obtain ⟨h1, h2, h3, hb⟩ := hT i hi
      refine ⟨h1, h2, h3, ?_⟩
      rw [btv_bw, decide_eq_true_eq] at hb
      have key : ∀ a < n, ∀ b < n, btv_val y a < btv_val y b →
          n * btv_val y a + a < n * btv_val y b + b := by
        intro a ha b _ hab
        have := Nat.mul_le_mul_left n (show btv_val y a + 1 ≤ btv_val y b by omega)
        rw [Nat.mul_add, mul_one] at this
        omega
      unfold Btw
      rcases hb with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
      · exact Or.inl ⟨key _ h1 _ h2 hab, key _ h2 _ h3 hbc⟩
      · exact Or.inr ⟨key _ h3 _ h2 hcb, key _ h2 _ h1 hba⟩

/-! ## Transfer to the official class -/

/-- **BETWEENNESS ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem bt_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      BTLang := by
  classical
  have hrun := fun z => ((btv_exec_ver z).mono (btv_Tver_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg btv_ver) (tb 11 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg btv_ver, 11, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => btv_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => btv_res w y = true, 2, hR, fun w => ?_⟩
  rw [bt_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.Between
