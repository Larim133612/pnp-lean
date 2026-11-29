import Pnp.Karp.SplitDSRedA

/-!
# Split DOMINATING SET: correctness of the reduction from VERTEX COVER

`vc_iff_sds`: `VCLang x ↔ SDSLang (SDI x)`.  With `n = |rows|`, `z = n`, `z' = n + 1 + n²`,
the adjacency of `sdrR rows` is `sdrE` in either direction (`sdr_adj`); the split colouring is
`u ↦ (u ≤ n)`.

* (→) a vertex cover `C` gives `C ∪ {z}`: `u ≤ n` and the non-edge pairs and `z'` by `z`, an
  edge pair `n + 1 + p` by the end of `p` in `C`;
* (←) `z'` forces `z` or `z'` into `D`; the image of `D \ {z, z'}` under
  `u ↦ u` (`u < n`), `n + 1 + p ↦ p / n` is a vertex cover of size `≤ k`.
-/

namespace Pnp.Karp.SplitDS
open Pnp.CookLevin SatSym Pnp.Karp.DomSet Pnp.Karp.TFIS Pnp.Karp.VertexCover

theorem sdr_adj (rows : List (List SatSym)) (a b : ℕ) :
    dAdj (sdrR rows) a b ↔ sdrE rows a b ∨ sdrE rows b a := by
  unfold dAdj; rw [sdr_ent, sdr_ent]

/-- The pair code of `a < b < n` is an edge pair iff `a, b` are adjacent. -/
theorem sdr_tE_code (rows : List (List SatSym)) (a b : ℕ) (hab : a < b) (hb : b < rows.length) :
    tE rows (a * rows.length + b) ↔ tAdj rows a b := by
  unfold tE
  rw [Pnp.Karp.POKnap.pkr_div _ _ _ hb, Pnp.Karp.POKnap.pkr_mod _ _ _ hb]
  exact ⟨fun h => h.2, fun h => ⟨hab, h⟩⟩

theorem sdr_tE_lt (rows : List (List SatSym)) (p : ℕ) (hp : p < rows.length * rows.length) :
    p / rows.length < rows.length ∧ p % rows.length < rows.length := by
  have hn : 0 < rows.length := by
    rcases Nat.eq_zero_or_pos rows.length with h | h
    · rw [h] at hp; simp at hp
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul hp, Nat.mod_lt _ hn⟩

theorem sdr_tAdj_pos (rows : List (List SatSym)) (i j : ℕ) (hij : i ≠ j)
    (h : (rows.getD i []).getD j zero = pos) : tAdj rows i j ∧ tAdj rows j i := by
  unfold tAdj
  exact ⟨⟨hij, Or.inl h⟩, ⟨hij.symm, Or.inr h⟩⟩

/-- **VERTEX COVER ≤ split DOMINATING SET**: correctness of the instance `SDI x`. -/
theorem vc_iff_sds (x : List SatSym) : VCLang x ↔ SDSLang (SDI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have hB : SDI x = [] := by simp only [SDI, hx]
    rw [hB]
    unfold VCLang; rw [hx]
    simp only [false_iff]
    rintro ⟨-, kr, rows, he, -⟩; cases he
  have hc := sdr_clauses hx
  unfold SDSLang DSLang VCLang
  rw [hc, hx]
  constructor
  · rintro ⟨C, hcard, hlt, hcov⟩
    refine ⟨⟨fun a => decide (a ≤ rows.length), ?_, ?_⟩, _, _, rfl,
      insert rows.length C, ?_, ?_, ?_⟩
    · rw [sdr_len]; intro u _ v _ huv hcu hcv
      simp only [decide_eq_true_eq] at hcu hcv
      rw [sdr_adj]; unfold sdrE
      rcases Nat.lt_or_ge u rows.length with h | h
      · exact Or.inl (Or.inl ⟨h, hcv, Ne.symm huv⟩)
      · exact Or.inr (Or.inl ⟨by omega, hcu, huv⟩)
    · rw [sdr_len]; intro u _ v _ hcu hcv
      simp only [decide_eq_false_iff_not] at hcu hcv
      rw [sdr_adj]; unfold sdrE
      rintro ((⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩)) <;> omega
    · rw [List.length_replicate]; exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [sdr_len]; intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · omega
      · have := hlt u hu; omega
    · rw [sdr_len]; intro v hv
      by_cases h1 : v ≤ rows.length
      · by_cases h0 : v = rows.length
        · exact Or.inl (h0 ▸ Finset.mem_insert_self _ _)
        · exact Or.inr ⟨_, Finset.mem_insert_self _ _, (sdr_adj _ _ _).2
            (Or.inr (Or.inl ⟨by omega, le_refl _, by omega⟩))⟩
      by_cases h2 : v = rows.length + 1 + rows.length * rows.length
      · exact Or.inr ⟨_, Finset.mem_insert_self _ _, (sdr_adj _ _ _).2
          (Or.inl (Or.inr (Or.inl ⟨rfl, Or.inl h2⟩)))⟩
      by_cases ht : tE rows (v - (rows.length + 1))
      · have hp : v - (rows.length + 1) < rows.length * rows.length := by omega
        obtain ⟨hi, hj⟩ := sdr_tE_lt rows _ hp
        obtain ⟨-, hne, hij⟩ := id ht
        have hC : (v - (rows.length + 1)) / rows.length ∈ C ∨
            (v - (rows.length + 1)) % rows.length ∈ C := by
          rcases hij with h | h
          · exact hcov _ hi _ hj hne h
          · exact (hcov _ hj _ hi (Ne.symm hne) h).symm
        rcases hC with h | h
        · exact Or.inr ⟨_, Finset.mem_insert_of_mem h, (sdr_adj _ _ _).2
            (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hi, ht, Or.inl rfl⟩)))⟩
        · exact Or.inr ⟨_, Finset.mem_insert_of_mem h, (sdr_adj _ _ _).2
            (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hj, ht, Or.inr rfl⟩)))⟩
      · exact Or.inr ⟨_, Finset.mem_insert_self _ _, (sdr_adj _ _ _).2
          (Or.inl (Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega, ht⟩⟩)))⟩
  · rintro ⟨-, kr', rows', he, D, hcard, hlt, hdom⟩
    simp only [List.cons.injEq] at he
    obtain ⟨hk, rfl⟩ := he
    subst hk
    rw [sdr_len] at hlt hdom
    rw [List.length_replicate] at hcard
    -- `z` or `z'` is in `D`
    obtain ⟨z, hz, hz2⟩ : ∃ z ∈ D,
        z = rows.length ∨ z = rows.length + 1 + rows.length * rows.length := by
      rcases hdom (rows.length + 1 + rows.length * rows.length) (by omega) with hin | ⟨a, ha, hadj⟩
      · exact ⟨_, hin, Or.inr rfl⟩
      · rw [sdr_adj] at hadj; unfold sdrE at hadj
        refine ⟨a, ha, ?_⟩
        rcases hadj with (⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -⟩) | (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
        all_goals first | exact Or.inl h | omega
    refine ⟨(D.filter fun a => a ≠ rows.length ∧
        a ≠ rows.length + 1 + rows.length * rows.length).image
      fun a => if a < rows.length then a else (a - (rows.length + 1)) / rows.length, ?_, ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      have hsub : (D.filter fun a => a ≠ rows.length ∧
          a ≠ rows.length + 1 + rows.length * rows.length) ⊆ D.erase z := by
        intro a ha
        rw [Finset.mem_filter] at ha
        exact Finset.mem_erase.2 ⟨by omega, ha.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hz] at this
      omega
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_filter] at ha
      have := hlt a ha.1
      split
      · assumption
      · exact (sdr_tE_lt rows _ (by omega)).1
    · have memC : ∀ u ∈ D, u < rows.length → u ∈ (D.filter fun a => a ≠ rows.length ∧
          a ≠ rows.length + 1 + rows.length * rows.length).image
          fun a => if a < rows.length then a else (a - (rows.length + 1)) / rows.length :=
        fun u hu hun => Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, by omega, by omega⟩,
          by rw [if_pos hun]⟩
      have key : ∀ a b, a < b → b < rows.length → tAdj rows a b →
          a ∈ (D.filter fun a => a ≠ rows.length ∧
            a ≠ rows.length + 1 + rows.length * rows.length).image
            (fun a => if a < rows.length then a else (a - (rows.length + 1)) / rows.length) ∨
          b ∈ (D.filter fun a => a ≠ rows.length ∧
            a ≠ rows.length + 1 + rows.length * rows.length).image
            (fun a => if a < rows.length then a else (a - (rows.length + 1)) / rows.length) := by
        intro a b hab hb ht
        have hp := Pnp.Karp.POKnap.pkr_code_lt rows.length a b (by omega) hb
        have hte := (sdr_tE_code rows a b hab hb).2 ht
        have hq : rows.length + 1 + (a * rows.length + b) - (rows.length + 1) =
          a * rows.length + b := by omega
        rcases hdom (rows.length + 1 + (a * rows.length + b)) (by omega) with hin | ⟨u, hu, hadj⟩
        · left
          refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hin, by omega, by omega⟩, ?_⟩
          rw [if_neg (by omega), hq, Pnp.Karp.POKnap.pkr_div _ _ _ hb]
        · rw [sdr_adj] at hadj; unfold sdrE at hadj
          rw [hq, Pnp.Karp.POKnap.pkr_div _ _ _ hb, Pnp.Karp.POKnap.pkr_mod _ _ _ hb] at hadj
          rcases hadj with (⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, -, h, -⟩) |
            (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hu', -, h⟩)
          · omega
          · rcases h with h | ⟨-, -, h⟩
            · omega
            · exact absurd hte h
          · omega
          · omega
          · omega
          · rcases h with rfl | rfl
            · exact Or.inl (memC _ hu hu')
            · exact Or.inr (memC _ hu hu')
      intro i hi j hj hij hent
      obtain ⟨t1, t2⟩ := sdr_tAdj_pos rows i j hij hent
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact key i j h hj t1
      · exact (key j i h hi t2).symm

end Pnp.Karp.SplitDS
