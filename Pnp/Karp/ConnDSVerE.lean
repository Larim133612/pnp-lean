import Pnp.Karp.ConnDSVerD

/-!
# CONNECTED DOMINATING SET verifier: facts for reuse

* `cdv_ex_tail`: the main part `cdv_main` on the parsed state of a word `w`;
* `cdv_sound`: an accepting certificate of any length gives `CDSLang w`.
-/

namespace Pnp.Karp.ConnDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.KCenter

theorem cdv_ex_tail (w : List SatSym) (y : Str) :
    ExecLe cdv_main (kcv_st y (enc (clauses w)) [] [] [] [] [] [] [] [] [] [])
      (.halt (cdv_vres w y)) (200 * (y.length + (trunc w).length + 2) ^ 2) := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have := cdv_ex_main y (clauses w) (sep_not_mem_clauses w)
  rw [show y.length + ((clauses w).map List.length).sum + (clauses w).length + 2 =
    y.length + (trunc w).length + 2 by omega] at this
  exact this

theorem cdv_sound (w : List SatSym) (y : Str) (h : cdv_vres w y = true) : CDSLang w := by
  unfold CDSLang
  unfold cdv_vres at h
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · rw [hc] at h; simp [cdv_lres] at h
  · rw [hc] at h
    simp only [cdv_lres, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hcnt, hall⟩ := h
    set n := rows.length
    set P := hsv_pad y n
    have hPl : P.length = n := hsv_pad_length _ _
    set t := (y.drop n).length
    obtain ⟨s, hinv⟩ := cdv_inv_first rows P hPl
    obtain ⟨hRl, hRP, hRc⟩ := cdv_inv_rit rows P hPl s t _ hinv
    set Rch := cdv_rit rows P t (cdv_first false P)
    have hmem : ∀ p, p ∈ (Finset.range n).filter (fun p => Rch.getD p false = true) ↔
        Rch.getD p false = true := by
      intro p
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro h; have := kcv_lt_of_getD h; omega
    refine ⟨kr, rows, rfl, (Finset.range n).filter (fun p => Rch.getD p false = true),
      ?_, ?_, ?_, ?_⟩
    · refine le_trans (Finset.card_le_card (t := (Finset.range n).filter
        (fun p => y.getD p false = true)) ?_) ?_
      · intro p hp
        have h := hRP p ((hmem p).1 hp)
        rw [hsv_pad_getD, Bool.and_eq_true, decide_eq_true_eq] at h
        simpa [Finset.mem_filter] using h
      · rw [← hsv_count_pad]; exact hcnt
    · intro u hu; simpa using (Finset.mem_filter.1 hu).1
    · intro v hv
      rw [kcv_all_iff, kcv_step_length] at hall
      have h := hall v hv
      rw [kcv_step_getD _ _ hRl] at h
      rcases h.2 with h | ⟨u, hu, hadj⟩
      · exact Or.inl ((hmem v).2 h)
      · exact Or.inr ⟨u, (hmem u).2 hu, hadj⟩
    · intro u hu v hv
      have hu' := (hmem u).1 hu
      have hv' := (hmem v).1 hv
      have huv := (cdv_rel_symm (hRc u hu')).trans (hRc v hv')
      obtain ⟨p, h1, h2, h3, h4⟩ := cdv_walk_of_rel huv hu'
      exact ⟨p, h1, h2, fun x hx => (hmem x).2 (h3 x hx), h4⟩

end Pnp.Karp.ConnDS
