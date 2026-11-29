import Pnp.Karp.ConnDSVerC

/-!
# CONNECTED DOMINATING SET ∈ NP: correctness of the checking relation

`cdv_lang_iff`: `CDSLang w ↔ ∃ y, |y| ≤ |w|² ∧ cdv_vres w y`.  The certificate of a connected
dominating set `D` is its indicator on the `n` vertices followed by `n` round marks.
-/

namespace Pnp.Karp.ConnDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.KCenter

theorem cdv_rows_le (w : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hc : clauses w = kr :: rows) : rows.length + 1 ≤ w.length := by
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  have htr := length_trunc_le w
  rw [hc] at hsum
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
  omega

theorem cdv_nodup_length {σ : List ℕ} {n : ℕ} (hd : σ.Nodup) (hl : ∀ v ∈ σ, v < n) :
    σ.length ≤ n := by
  classical
  rw [← List.toFinset_card_of_nodup hd]
  calc σ.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card (fun v hv => by simpa using hl v (List.mem_toFinset.1 hv))
    _ = n := Finset.card_range n

/-- Completeness of the rounds: a connected set `D` (the mask) is reached by `n` rounds from
its first vertex. -/
theorem cdv_reach (rows : List (List SatSym)) (D : Finset ℕ)
    (hD : ∀ u ∈ D, u < rows.length)
    (hconn : ∀ u ∈ D, ∀ v ∈ D, ∃ p : List ℕ, p.head? = some u ∧ p.getLast? = some v ∧
      (∀ x ∈ p, x ∈ D) ∧ p.IsChain (dAdj rows)) (v : ℕ) (hv : v ∈ D) :
    (cdv_rit rows (kcv_cert rows.length D) rows.length
      (cdv_first false (kcv_cert rows.length D))).getD v false = true := by
  set n := rows.length
  set P := kcv_cert n D
  have hPl : P.length = n := by simp [P, kcv_cert]
  have hPg : ∀ p, P.getD p false = decide (p ∈ D) := by
    intro p
    have := kcv_cert_pad n D hD p
    rwa [show hsv_pad P n = P by rw [← hPl]; exact cdv_pad_self P] at this
  have hPm : ∀ p, P.getD p false = true ↔ p ∈ D := fun p => by rw [hPg]; simp
  set V0 := cdv_first false P
  have hV0 : V0.length = n := by rw [cdv_first_length, hPl]
  have hV0P : ∀ u, V0.getD u false = true → P.getD u false = true :=
    fun u hu => (cdv_first_getD _ _ _ hu).1
  obtain ⟨s, hs⟩ := cdv_first_exists P v ((hPm v).2 hv)
  have hsD : s ∈ D := (hPm s).1 (hV0P s hs)
  obtain ⟨p, h1, h2, h3, h4⟩ := hconn s hsD v hv
  have hrel := cdv_rel_of_walk (W := P) p s v h1 h2 (fun x hx => (hPm x).2 (h3 x hx)) h4
  have hr : ∀ x y, cdv_rel rows P x y → x < n ∧ y < n := fun x y hxy =>
    ⟨hPl ▸ kcv_lt_of_getD hxy.2.1, hPl ▸ kcv_lt_of_getD hxy.2.2⟩
  obtain ⟨σ, hh, hlast, hnd, hlt, hadj⟩ := MinEqDi.mdv_simple _ n v hr (hD v hv) hrel
  have hσne : σ ≠ [] := by rintro rfl; simp at hh
  have h0 : σ.getD 0 0 = s := by
    rcases σ with _ | ⟨a, σ⟩
    · simp at hh
    · simpa using hh
  have hlay := cdv_path_layer rows P hPl V0 hV0 hV0P σ (by rw [h0]; exact hs)
    (fun i hi => ⟨(hadj i hi).1, (hadj i hi).2.2, hr _ _ (hadj i hi) |>.2⟩)
    (σ.length - 1) (by have := List.length_pos_of_ne_nil hσne; omega)
  have hvl : σ.getD (σ.length - 1) 0 = v := by
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getD_eq_getElem?_getD, hlast]; rfl
  rw [hvl] at hlay
  have hlen := cdv_nodup_length hnd hlt
  have := cdv_rit_mono rows P hPl V0 hV0 hV0P (σ.length - 1) (n - (σ.length - 1)) v hlay
  rwa [show σ.length - 1 + (n - (σ.length - 1)) = n by omega] at this

theorem cdv_lang_iff (w : List SatSym) :
    CDSLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ cdv_vres w y = true := by
  unfold CDSLang cdv_vres
  rcases hc : clauses w with _ | ⟨kr, rows⟩
  · simp [cdv_lres]
  · have hle := cdv_rows_le w kr rows hc
    simp only [cdv_lres, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq]
    set n := rows.length
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, D, hcard, hD, hdom, hconn⟩
      set P := kcv_cert n D
      have hPl : P.length = n := by simp [P, kcv_cert]
      have hpP : hsv_pad P n = P := by rw [← hPl]; exact cdv_pad_self P
      refine ⟨P ++ List.replicate n true, ?_, ?_⟩
      · simp only [List.length_append, hPl, List.length_replicate]
        nlinarith
      have hpad : hsv_pad (P ++ List.replicate n true) n = P := by
        rw [← hPl]; exact kcv_pad_app P _
      have hdrop : (P ++ List.replicate n true).drop n = List.replicate n true := by
        rw [← hPl, List.drop_left]
      rw [hpad, hdrop, List.length_replicate]
      refine ⟨?_, ?_⟩
      · have := kcv_cert_count n D hD
        rw [show kcv_cert n D = P from rfl, hpP] at this
        rw [this]; exact hcard
      have hPg : ∀ p, P.getD p false = true ↔ p ∈ D := by
        intro p
        have := kcv_cert_pad n D hD p
        rw [show kcv_cert n D = P from rfl, hpP] at this
        rw [this]; simp
      have hRl := cdv_rit_length rows P hPl n (cdv_first false P) (by rw [cdv_first_length, hPl])
      rw [kcv_all_iff, kcv_step_length]
      intro v hv
      rw [kcv_step_getD _ _ hRl]
      refine ⟨hv, ?_⟩
      rcases hdom v hv with h | ⟨u, hu, hadj⟩
      · exact Or.inl (cdv_reach rows D hD hconn v h)
      · exact Or.inr ⟨u, cdv_reach rows D hD hconn u hu, hadj⟩
    · rintro ⟨y, -, hcnt, hall⟩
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
      refine ⟨kr, rows, ⟨rfl, rfl⟩, (Finset.range n).filter (fun p => Rch.getD p false = true),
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
