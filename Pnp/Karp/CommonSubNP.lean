import Pnp.Karp.CommonSubVerD

/-!
# LARGEST COMMON SUBGRAPH ∈ NP (official definition)

The checking relation is `cs_res w y = true` (`Pnp/Karp/CommonSubVer*.lean`).  For
`clauses w = kr :: nr :: rest`, `n = |nr|`, the certificate is
`y = u.flatMap ec ++ [false, false] ++ Y`: the rows `P = clauses u` of a *pattern* matrix
(`pos` entries `(i, j)` mark the chosen edges, in both directions) and `2n` blocks of `n` bits
(`Y`): the first `n` blocks the one-hot codes of a map `g`, the next `n` those of `f`.  The
verifier checks that `|rest| = 2n`, that `g` and `f` are injective maps of `[0, n)` into
itself, that every counted entry (`pos`, `(i, j)`, `i ≠ j < n`) of `P` is sent to an edge
`{g i, g j}` of `G₁ = rest.take n` and to an edge `{f i, f j}` of `G₂ = rest.drop n`, and that
there are at least `2 |kr|` counted entries.  The common subgraph is then
`E = {{g i, g j}}` with the map `f ∘ g⁻¹` (`cs_lang_iff`; at most two counted entries per
edge, `cs_card_image`).

* `cs_lang_iff`: `CSLang w ↔ ∃ y, |y| ≤ |w|^3 ∧ cs_res w y`;
* `cs_in_np`: `CSLang ∈ NP`, via `cs_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.CommonSub

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem cs_length_ec_le : ∀ u : List SatSym, (u.flatMap ec).length ≤ 3 * u.length
  | [] => by simp
  | s :: u => by
    have := cs_length_ec_le u
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    cases s <;> simp only [ec, List.length_cons, List.length_nil] <;> omega

theorem cs_lang_iff (w : List SatSym) :
    CSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 3 ∧ cs_res w y = true := by
  classical
  unfold CSLang
  rcases hc : clauses w with _ | ⟨kr, _ | ⟨nr, rest⟩⟩
  · simp [cs_res_iff, hc]
  · simp [cs_res_iff, hc]
  simp only
  set n := nr.length
  constructor
  · rintro ⟨hlen, f, hf, hinj, E, hk, hE⟩
    have hE' : ∀ p ∈ E, p.1 < p.2 ∧ p.2 < n := fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩
    set P := cs_pat n E
    set u := P.flatMap (· ++ [sep])
    set Y := cs_blk n id ++ cs_blk n f
    have hu : clauses u = P := clauses_flatMap P (cs_pat_sep n E)
    refine ⟨u.flatMap ec ++ false :: false :: Y, ?_, ?_⟩
    · have htw : (trunc w).length ≤ w.length := length_trunc_le w
      have ht : trunc w = (kr :: nr :: rest).flatMap (· ++ [sep]) := by simp [trunc, hc]
      have hn2 : n + 2 ≤ w.length := by
        rw [ht] at htw; simp at htw; omega
      have hul : u.length = n * (n + 1) := cs_length_pat_word n E
      have hec := cs_length_ec_le u
      have hY : Y.length = 2 * (n * n) := by simp [Y, cs_length_blk]; ring
      have hpow : (n + 2) ^ 3 ≤ w.length ^ 3 := Nat.pow_le_pow_left hn2 3
      simp only [List.length_append, List.length_cons]
      have : 3 * (n * (n + 1)) + 2 * (n * n) + 2 ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
      omega
    · rw [cs_res_iff]
      simp only [dec_code]
      rw [hu]
      refine ⟨kr, nr, rest, hc, by simp only [List.length_drop]; omega, ?_, ?_, ?_⟩
      · refine cs_runOK_of_map id (fun i _ j _ e => e) (cs_blk_bit n id (fun i hi => hi) _)
          fun i hi j hj hne hp => ?_
        rw [cs_ent_pat] at hp
        split_ifs at hp with hcnd
        obtain ⟨-, -, h1 | h1⟩ := hcnd
        · exact (cs_adj_take rest n i j hi hj).1 (hE _ h1).2.2.1
        · exact (cs_adj_comm _ _ _).1 ((cs_adj_take rest n j i hj hi).1 (hE _ h1).2.2.1)
      · rw [show Y.drop (n * n) = cs_blk n f from List.drop_left' (cs_length_blk n id)]
        refine cs_runOK_of_map f hinj (fun i hi v => by
            have := cs_blk_bit n f hf [] i hi v; simpa using this)
          fun i hi j hj hne hp => ?_
        rw [cs_ent_pat] at hp
        split_ifs at hp with hcnd
        obtain ⟨-, -, h1 | h1⟩ := hcnd
        · exact (hE _ h1).2.2.2
        · exact (cs_adj_comm _ _ _).1 (hE _ h1).2.2.2
      · rw [cs_cnt_pat n E hE']; omega
  · rintro ⟨y, -, H⟩
    rw [cs_res_iff] at H
    obtain ⟨kr', nr', rest', e, hlen, h1, h2, hcnt⟩ := H
    rw [hc] at e
    injection e with e1 e2; injection e2 with e2 e3; subst e1 e2 e3
    set P := clauses (dec y).1
    obtain ⟨g, hg, ginj, gadj⟩ := cs_map_of_runOK h1
    obtain ⟨f, hf, finj, fadj⟩ := cs_map_of_runOK h2
    obtain ⟨h, hh, hgh⟩ := cs_inv n g hg ginj
    have hD : ∀ p ∈ cs_D n P, p.1 < n ∧ p.2 < n ∧ p.2 ≠ p.1 ∧ ent P p.1 p.2 = pos := by
      intro p hp
      simp only [cs_D, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
    have hcnt' : 4 * kr.length < 2 * cs_cnt n P + 1 := hcnt
    have hcard := cs_card_image n (cs_D n P) g ginj (fun p hp => ⟨(hD p hp).1, (hD p hp).2.1⟩)
    rw [← cs_cnt_eq_card] at hcard
    refine ⟨by simp only [List.length_drop] at hlen; omega, fun v => f (h v),
      fun v hv => hf _ (hh v hv).1, fun a ha b hb e => ?_,
      (cs_D n P).image fun p => (min (g p.1) (g p.2), max (g p.1) (g p.2)), by omega,
      fun q hq => ?_⟩
    · have := finj _ (hh a ha).1 _ (hh b hb).1 e
      rw [← (hh a ha).2, ← (hh b hb).2, this]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨hp1, hp2, hne, hpos⟩ := hD p hp
      have ga := gadj p.1 hp1 p.2 hp2 hne hpos
      have fa := fadj p.1 hp1 p.2 hp2 hne hpos
      have gne : g p.1 ≠ g p.2 := fun e => hne (ginj _ hp1 _ hp2 e).symm
      have hg1 := hg _ hp1
      have hg2 := hg _ hp2
      rcases le_total (g p.1) (g p.2) with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle, hgh _ hp1, hgh _ hp2]
        exact ⟨by omega, hg2, (cs_adj_take rest n _ _ hg1 hg2).2 ga, fa⟩
      · simp only [min_eq_right hle, max_eq_left hle, hgh _ hp1, hgh _ hp2]
        exact ⟨by omega, hg1, (cs_adj_take rest n _ _ hg2 hg1).2 ((cs_adj_comm _ _ _).1 ga),
          (cs_adj_comm _ _ _).1 fa⟩

/-! ## Transfer to the official class -/

/-- **LARGEST COMMON SUBGRAPH ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem cs_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      CSLang := by
  classical
  have hrun := fun z => ((cs_exec_ver z).mono (cs_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg cs_ver) (tb 20 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg cs_ver, 20, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => cs_res w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => cs_res w y = true, 3, hR, fun w => ?_⟩
  rw [cs_lang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.CommonSub
