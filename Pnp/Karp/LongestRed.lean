import Pnp.Karp.Longest
import Pnp.Karp.HPathRed

/-!
# LONGEST CIRCUIT and LONGEST PATH: correctness of the reductions from HAMILTONIAN CYCLE

* `uham_iff_lc`: `w ∈ UHamLang ↔ lcT w ∈ LCLang` (a circuit through `n` distinct vertices
  among `n` is Hamiltonian).
* `uham_iff_lp`: `w ∈ UHamLang ↔ LPI w ∈ LPLang` (a simple path with `m` distinct vertices among
  `m` from `m - 2` to `m - 1` is a Hamiltonian path of `hpI w` between its pendants).
-/

namespace Pnp.Karp.Longest

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham

/-- A duplicate-free list of at least `n` numbers below `n` is a permutation of `[0, n)`. -/
theorem lr_perm {n : ℕ} {σ : List ℕ} (hd : σ.Nodup) (hlt : ∀ x ∈ σ, x < n)
    (hl : n ≤ σ.length) : σ.Perm (List.range n) :=
  (hd.subperm fun x hx => List.mem_range.2 (hlt x hx)).perm_of_length_le (by simpa using hl)

theorem lr_of_perm {n : ℕ} {σ : List ℕ} (hp : σ.Perm (List.range n)) :
    σ.Nodup ∧ (∀ x ∈ σ, x < n) ∧ σ.length = n :=
  ⟨hp.nodup_iff.2 List.nodup_range, fun x hx => List.mem_range.1 (hp.subset hx),
    by simpa using hp.length_eq⟩

theorem lr_rows_sep (w : List SatSym) (L : List (List SatSym)) (hL : ∀ c ∈ L, sep ∉ c) :
    ∀ c ∈ L ++ clauses w, sep ∉ c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact hL c h
  · exact sep_not_mem_clauses w c h

theorem lr_rep_sep (k : ℕ) : sep ∉ List.replicate k zero := by
  simp [List.mem_replicate]

theorem lr_clauses_lc (w : List SatSym) :
    clauses (lcT w) = List.replicate (clauses w).length zero :: clauses w :=
  clauses_flatMap _ (lr_rows_sep w [_] (by simp))

theorem lr_clauses_lp (x : List SatSym) :
    clauses (lpT x) = List.replicate ((clauses x).length - 1) zero ::
      List.replicate ((clauses x).length - 2) zero ::
      List.replicate ((clauses x).length - 1) zero :: clauses x :=
  clauses_flatMap _ (lr_rows_sep x [_, _, _] (by simp))

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → LONGEST CIRCUIT. -/
theorem uham_iff_lc (w : List SatSym) : UHamLang w ↔ LCLang (lcT w) := by
  unfold LCLang
  rw [lr_clauses_lc]
  simp only [List.length_replicate]
  constructor
  · rintro ⟨h3, σ, hp, hc⟩
    obtain ⟨hd, hlt, hl⟩ := lr_of_perm hp
    exact ⟨σ, hd, hlt, by omega, by omega, hc⟩
  · rintro ⟨σ, hd, hlt, h3, hl, hc⟩
    have hp := lr_perm hd hlt hl
    have := (lr_of_perm hp).2.2
    exact ⟨by omega, σ, hp, hc⟩

/-- `LPLang (lpT x)` is a Hamiltonian path of `x` from `m - 2` to `m - 1`. -/
theorem lr_lp_iff (x : List SatSym) (hm : 2 ≤ (clauses x).length) :
    LPLang (lpT x) ↔ ∃ σ, IsHamPath (clauses x).length (adjU x) σ ∧
      σ.head? = some ((clauses x).length - 2) ∧ σ.getLast? = some ((clauses x).length - 1) := by
  unfold LPLang
  rw [lr_clauses_lp]
  simp only [List.length_replicate]
  constructor
  · rintro ⟨σ, hd, hlt, hh, ht, hl, hc⟩
    exact ⟨σ, ⟨lr_perm hd hlt (by omega), hc⟩, hh, ht⟩
  · rintro ⟨σ, ⟨hp, hc⟩, hh, ht⟩
    obtain ⟨hd, hlt, hl⟩ := lr_of_perm hp
    exact ⟨σ, hd, hlt, hh, ht, by omega, hc⟩

/-- **Correctness of the reduction** HAMILTONIAN CYCLE → LONGEST PATH. -/
theorem uham_iff_lp (w : List SatSym) : UHamLang w ↔ LPLang (LPI w) := by
  unfold LPI
  by_cases h : 3 ≤ (clauses w).length
  · have hlen := hr_length w h
    rw [lr_lp_iff _ (by omega), hlen]
    have hAB : ∀ u < (clauses w).length + 3, ∀ v < (clauses w).length + 3,
        adjU (hpI w) u v ↔ hr_B w u v := fun u hu v hv => hr_adj w h hu hv
    have hA : ∀ u v, adjU w u v → adjU w v u := fun _ _ => Or.symm
    simp only [hr_path_iff hAB]
    constructor
    · rintro ⟨-, σ, hσ⟩
      have h0 : 0 ∈ σ := hσ.1.symm.subset (List.mem_range.2 (by omega))
      obtain ⟨l, hl, hc⟩ := hr_rot h0 (hr_chain_of_cycle hσ)
      refine ⟨_, hr_fwd hA (hr_B_n1 w) (hr_B_n2 w) (fun u v hu hv => hr_B_lt w hu hv)
        (fun z hz => hr_B_n w hz) h (hl.trans hσ.1) hc, ?_, ?_⟩
      · simp
      · rw [List.getLast?_eq_some_iff]
        exact ⟨((clauses w).length + 1) :: 0 :: l ++ [(clauses w).length], by simp⟩
    · rintro ⟨P, hP, -, -⟩
      exact ⟨h, hr_bwd (hr_B_symm w) hA (hr_B_n1 w) (hr_B_n2 w)
        (fun u v hu hv => hr_B_lt w hu hv) (fun z hz => hr_B_n w hz) h hP⟩
  · have hc : clauses (hpI w) = [[], []] := by
      unfold hpI; rw [if_pos (by omega)]; rfl
    rw [lr_lp_iff _ (by rw [hc]; simp)]
    exact iff_of_false (fun hw => h hw.1)
      (fun ⟨σ, hσ, _, _⟩ => hr_small w h ⟨σ, hσ⟩)

end Pnp.Karp.Longest
