import Pnp.Karp.ConnVCVerD

/-!
# CONNECTED VERTEX COVER ∈ NP (official definition)

The checking relation is `cvv_vres w y = true` (`Pnp/Karp/ConnVCVerB.lean`).  For an instance
with rows `kr :: rows` (`n = |rows|`) the certificate `y` interleaves two bit strings: its even
bits `Q` are the indicator list of the complement of the cover `C` (checked by the VERTEX COVER
verifier `vresI true`: `|C| ≤ |kr|` and every edge has an end in `C`), its odd bits `L` list the
vertices of a set `A` in an order where each vertex is adjacent to an earlier one (checked by the
STEINER TREE verifier on the graph of `w` with the terminals `C` and the budget `|kr| - 1`).  Then
`A ⊇ C` is a cover with at most `|kr|` vertices that is connected inside itself.

* `cvv_lang_iff`: `CVCLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ cvv_vres w y`;
* `cvc_in_np`: `CVCLang ∈ NP`, via `cvv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.ConnVC

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.TFIS

/-! ## Interleaving -/

/-- The certificate with the even bits `Q` and the odd bits `L` (padded to `m` with `false`). -/
def cvv_mix (m : ℕ) (Q L : Str) : Str :=
  (List.range m).flatMap fun i => [Q.getD i false, L.getD i false]

theorem cvv_ev_pairs (f g : ℕ → Bool) : ∀ l : List ℕ,
    cvv_ev (l.flatMap fun i => [f i, g i]) = l.map f
  | [] => rfl
  | a :: l => by simp [cvv_ev, cvv_ev_pairs f g l]

theorem cvv_od_pairs (f g : ℕ → Bool) : ∀ l : List ℕ,
    cvv_od (l.flatMap fun i => [f i, g i]) = l.map g
  | [] => rfl
  | a :: l => by simp [cvv_od, cvv_od_pairs f g l]

theorem cvv_length_mix (m : ℕ) (Q L : Str) : (cvv_mix m Q L).length = 2 * m := by
  unfold cvv_mix
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, ih]; omega

theorem cvv_map_getD : ∀ L : Str, (List.range L.length).map (fun i => L.getD i false) = L := by
  intro L
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h2]

/-! ## Walks -/

theorem cvv_chain_mem {rows : List (List SatSym)} {A : Finset ℕ} : ∀ (l : List ℕ) (a : ℕ),
    List.IsChain (cvv_G rows A) (a :: l) → a ∈ A → ∀ x ∈ a :: l, x ∈ A
  | [], a, _, ha => by simpa using ha
  | b :: l, a, h, ha => by
    rw [List.isChain_cons_cons] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact cvv_chain_mem l b h.2 h.1.2.2 x hx

theorem cvv_walk_rtg {rows : List (List SatSym)} {C : Finset ℕ} : ∀ (l : List ℕ) (a : ℕ),
    List.IsChain (tAdj rows) (a :: l) → (∀ x ∈ a :: l, x ∈ C) →
    Relation.ReflTransGen (cvv_G rows C) a ((a :: l).getLast (List.cons_ne_nil _ _))
  | [], a, _, _ => by simpa using Relation.ReflTransGen.refl
  | b :: l, a, h, hC => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons_cons]
    exact Relation.ReflTransGen.head ⟨h.1, hC a (by simp), hC b (by simp)⟩
      (cvv_walk_rtg l b h.2 fun x hx => hC x (List.mem_cons_of_mem _ hx))

theorem cvv_restF_nt (rows : List (List SatSym)) (n : ℕ) (P : Str) (c m : ℕ) :
    Pnp.Karp.Steiner.stv_restF rows n P c ((List.range m).map fun _ => false) =
      Pnp.Karp.Steiner.stv_tc P (List.replicate n false) := by
  rcases m with _ | m
  · rfl
  · rw [List.range_succ_eq_map, List.map_cons]
    rfl

/-! ## Correctness -/

theorem cvv_lang_iff (w : List SatSym) :
    CVCLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ cvv_vres w y = true := by
  classical
  have hcl := length_clauses_le w
  unfold CVCLang
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp only [false_iff, not_exists, not_and]
    intro y _
    simp [cvv_vres, Pnp.Karp.IndSet.vresI, hc]
  obtain ⟨a, rest, hw, ha, hkr, hrest⟩ := cvv_split w [] kr rows hc
  simp only [List.reverse_nil, List.nil_append] at hkr
  subst hkr
  rw [hc] at hcl
  simp only [List.length_cons] at hcl
  set n := rows.length
  have hst : ∀ y L, Pnp.Karp.Steiner.stv_vres (cvv_w2 w y) L =
      Pnp.Karp.Steiner.stv_restF rows n ((cvv_tr w y).map isPos) kr.tail.length L := by
    intro y L
    unfold Pnp.Karp.Steiner.stv_vres
    rw [cvv_clauses_w2 hw ha, hrest]
  have hM : n ≤ (w.flatMap ec).length := by have := cvv_length_ec_ge w; omega
  have hterm : ∀ y t, t < n → ((((cvv_tr w y).map isPos).getD t false = true) ↔
      (cvv_ev y).getD t false = false) := by
    intro y t ht
    rw [Pnp.Karp.Steiner.stv_getD_isPos]
    exact cvv_getD_tr _ _ _ (by omega)
  constructor
  · rintro ⟨C, hcard, hCn, hcov, hconn⟩
    set Q : Str := (List.range n).map fun i => decide (i ∉ C)
    have hQ : ∀ i, Q.getD i false = true ↔ i < n ∧ i ∉ C := by
      intro i
      rw [Pnp.Karp.Steiner.stv_getD_range]
      simp
    have hvc : ∀ Q' : Str, (∀ i, Q'.getD i false = Q.getD i false) →
        Pnp.Karp.IndSet.vresI true w Q' = true := by
      intro Q' hQ'
      rw [cvv_vc_iff hc]
      refine ⟨fun j hj => ((hQ j).1 (by rwa [← hQ'])).1, ?_, ?_⟩
      · refine le_trans (Finset.card_le_card fun i hi => ?_) hcard
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        by_contra hc'
        have := (hQ i).2 ⟨hi.1, hc'⟩
        rw [← hQ', hi.2] at this
        exact absurd this (by decide)
      · intro i hi hyi j hji hyj he
        rw [hQ', hQ] at hyi hyj
        rcases hcov i hi j hyj.1 ⟨Ne.symm hji, Or.inl he⟩ with h | h
        · exact hyi.2 h
        · exact hyj.2 h
    by_cases hC0 : C = ∅
    · refine ⟨cvv_mix n Q [], ?_, ?_⟩
      · rw [cvv_length_mix]
        have : n + 1 ≤ w.length := by omega
        have h3 : (n + 1) ^ 3 ≤ w.length ^ 3 := Nat.pow_le_pow_left this 3
        have h4 : 2 * n ≤ (n + 1) ^ 3 := by
          have : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by ring
          rw [this]; nlinarith
        linarith
      · unfold cvv_vres
        rw [Bool.and_eq_true]
        refine ⟨hvc _ fun i => ?_, ?_⟩
        · rw [cvv_mix.eq_1, cvv_ev_pairs, Pnp.Karp.Steiner.stv_getD_range]
          by_cases hi : i < n
          · simp [hi]
          · simp only [hi, decide_false, Bool.false_and]
            rw [List.getD_eq_default _ _ (by simp [Q]; omega)]
        · rw [hst, cvv_mix.eq_1, cvv_od_pairs]
          simp only [List.getD_nil]
          rw [cvv_restF_nt, Pnp.Karp.Steiner.stv_tc_iff]
          intro t ht hPt
          rw [List.length_replicate] at ht
          rw [hterm _ t ht, cvv_ev_pairs, Pnp.Karp.Steiner.stv_getD_range] at hPt
          have : Q.getD t false = true := (hQ t).2 ⟨ht, by simp [hC0]⟩
          simp only [ht, decide_true, Bool.true_and] at hPt
          rw [this] at hPt
          exact absurd hPt (by decide)
    · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.2 hC0
      have hconn' : ∀ v ∈ C, Relation.ReflTransGen (cvv_G rows C) t0 v := by
        intro v hv
        obtain ⟨p, hp1, hp2, hp3, hp4⟩ := hconn t0 ht0 v hv
        rcases p with _ | ⟨b, l⟩
        · simp at hp1
        · simp only [List.head?_cons, Option.some.injEq] at hp1
          subst hp1
          have := cvv_walk_rtg l b hp4 hp3
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hp2
          rwa [hp2] at this
      have hCa : 1 ≤ C.card := Finset.card_pos.2 ⟨t0, ht0⟩
      obtain ⟨L, hL1, hL2, hL3⟩ := cvv_rest_complete rows kr.tail.length C t0 ht0 hCn
        (by rw [List.length_tail]; omega) hconn'
      have hn1 : 1 ≤ n := by have := hCn t0 ht0; omega
      refine ⟨cvv_mix L.length Q L, ?_, ?_⟩
      · rw [cvv_length_mix]
        have : n + 1 ≤ w.length := by omega
        have h3 : (n + 1) ^ 3 ≤ w.length ^ 3 := Nat.pow_le_pow_left this 3
        have h4 : 2 * (1 + n * (n + 1)) ≤ (n + 1) ^ 3 := by
          have : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by ring
          rw [this]; nlinarith
        linarith
      · unfold cvv_vres
        rw [Bool.and_eq_true]
        refine ⟨hvc _ fun i => ?_, ?_⟩
        · rw [cvv_mix.eq_1, cvv_ev_pairs, Pnp.Karp.Steiner.stv_getD_range]
          by_cases hi : i < L.length
          · simp [hi]
          · simp only [hi, decide_false, Bool.false_and]
            rw [List.getD_eq_default _ _ (by simp [Q]; omega)]
        · rw [hst, cvv_mix.eq_1, cvv_od_pairs, cvv_map_getD]
          refine hL3 _ fun t ht hPt => ?_
          rw [hterm _ t ht, cvv_ev_pairs, Pnp.Karp.Steiner.stv_getD_range] at hPt
          by_contra hc'
          have : Q.getD t false = true := (hQ t).2 ⟨ht, hc'⟩
          simp only [show t < L.length by omega, decide_true, Bool.true_and] at hPt
          rw [this] at hPt
          exact absurd hPt (by decide)
  · rintro ⟨y, -, hy⟩
    unfold cvv_vres at hy
    rw [Bool.and_eq_true] at hy
    obtain ⟨hv, hs⟩ := hy
    rw [cvv_vc_iff hc] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    set Q := cvv_ev y
    set C := (Finset.range n).filter fun i => Q.getD i false = false
    have hcov : ∀ u < n, ∀ v < n, tAdj rows u v → u ∈ C ∨ v ∈ C := by
      intro u hu v hv ⟨huv, he⟩
      by_contra hcon
      simp only [not_or, C, Finset.mem_filter, Finset.mem_range, not_and, Bool.not_eq_false]
        at hcon
      have hQu := hcon.1 hu
      have hQv := hcon.2 hv
      rcases he with he | he
      · exact h3 u hu hQu v (Ne.symm huv) hQv he
      · exact h3 v hv hQv u huv hQu he
    have hempty : C = ∅ → ∃ C : Finset ℕ, C.card ≤ kr.length ∧ (∀ u ∈ C, u < n) ∧
        (∀ u < n, ∀ v < n, tAdj rows u v → u ∈ C ∨ v ∈ C) ∧
        ∀ u ∈ C, ∀ v ∈ C, ∃ p : List ℕ, p.head? = some u ∧ p.getLast? = some v ∧
          (∀ x ∈ p, x ∈ C) ∧ p.IsChain (tAdj rows) := by
      intro hC
      refine ⟨∅, by simp, by simp, fun u hu v hv huv => ?_, by simp⟩
      rcases hcov u hu v hv huv with h | h <;> simp [hC] at h
    rw [hst] at hs
    rcases cvv_rest_sound rows _ _ _ hs with hnt | ⟨A, hA1, hA2, hA3, hA4⟩
    · apply hempty
      ext t
      simp only [C, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro ht hQt
      have := (hterm y t ht).2 hQt
      rw [hnt t ht] at this
      exact absurd this (by decide)
    · by_cases ha0 : kr = []
      · apply hempty
        subst ha0
        exact Finset.card_eq_zero.1 (by simpa using h2)
      · have hal : 1 ≤ kr.length := by
          rcases kr with _ | _
          · exact absurd rfl ha0
          · simp
        refine ⟨A, by rw [List.length_tail] at hA1; omega, hA2, fun u hu v hv huv => ?_,
          fun u hu v hv => ?_⟩
        · have hCA : ∀ t ∈ C, t ∈ A := by
            intro t ht
            simp only [C, Finset.mem_filter, Finset.mem_range] at ht
            exact hA3 t ht.1 ((hterm y t ht.1).2 ht.2)
          rcases hcov u hu v hv huv with h | h
          · exact Or.inl (hCA u h)
          · exact Or.inr (hCA v h)
        · obtain ⟨l, hl1, hl2⟩ := List.exists_isChain_cons_of_relationReflTransGen (hA4 u hu v hv)
          refine ⟨u :: l, rfl, ?_, cvv_chain_mem l u hl1 hu, hl1.imp fun _ _ h => h.1⟩
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl2]

/-! ## Transfer to the official class -/

/-- **CONNECTED VERTEX COVER ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem cvc_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      CVCLang := by
  classical
  have hrun := fun z => ((cvv_exec_ver z).mono (cvv_T_le z.length)).runFor_toProg
  let S : Set Str :=
    {z | runFor ∅ (toProg cvv_ver) (tb 30 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg cvv_ver, 30, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => cvv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => cvv_vres w y = true, 3, hR, fun w => ?_⟩
  rw [cvv_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.ConnVC
