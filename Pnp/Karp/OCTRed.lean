import Pnp.Karp.OCT
import Pnp.Karp.UFVSRed
import Pnp.Karp.UFVSProgA

/-!
# VERTEX COVER ↔ ODD CYCLE TRANSVERSAL on `UFI x`

`vc_iff_oct`: a vertex cover `C` leaves a bipartite graph (originals colored `false`, triangle
vertices `true`); conversely a set `F` with `G' - F` bipartite meets every triangle
`{i, j, n + p}`, and mapping `n + p ↦ p / n` gives a vertex cover.  `oct_ufp` transfers the
language to the printed word `ufp_T x`.
-/

namespace Pnp.Karp.OCT

open Pnp.CookLevin SatSym Pnp.Karp.HamComp Pnp.Karp.VertexCover Pnp.Karp.UFVS
open Pnp.Karp.Clique

theorem ocr_tri (col : ℕ → Bool) (x y z : ℕ) (hxy : col x ≠ col y) (hxz : col x ≠ col z)
    (hyz : col y ≠ col z) : False := by
  cases hx : col x <;> cases hy : col y <;> cases hz : col z <;> simp_all

theorem vc_iff_oct (x : List SatSym) : VCLang x ↔ OCTLang (UFI x) := by
  classical
  unfold VCLang OCTLang
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have : UFI x = [] := by unfold UFI; rw [hx]
    rw [this]; simp [clauses, clausesAux]
  rw [ufr_clauses x kr rows hx]
  simp only
  set n := rows.length with hn
  have hlen : (ufRows rows).length = n + n * n := ufr_length rows
  constructor
  · rintro ⟨C, hCk, hC, hvc⟩
    refine ⟨C, hCk, fun i hi => by have := hC i hi; omega, fun v => decide (n ≤ v), ?_⟩
    intro u hu v hv huC hvC huv hadj
    rw [hlen] at hu hv
    by_cases hun : u < n <;> by_cases hvn : v < n
    · exfalso
      rw [ufr_adj_orig rows u v hun hvn] at hadj
      rcases hadj with h | h
      · rcases hvc u hun v hvn huv h with h' | h'
        · exact huC h'
        · exact hvC h'
      · rcases hvc v hvn u hun (Ne.symm huv) h with h' | h'
        · exact hvC h'
        · exact huC h'
    · simp [Nat.not_le.2 hun, Nat.le_of_not_lt hvn]
    · simp [Nat.not_le.2 hvn, Nat.le_of_not_lt hun]
    · exfalso
      obtain ⟨p, rfl⟩ : ∃ p, u = n + p := ⟨u - n, by omega⟩
      obtain ⟨q, rfl⟩ : ∃ q, v = n + q := ⟨v - n, by omega⟩
      exact ufr_adj_tt rows p q hadj
  · rintro ⟨F, hFk, hF, col, hcol⟩
    let g : ℕ → ℕ := fun v => if v < n then v else (v - n) / n
    refine ⟨F.image g, le_trans Finset.card_image_le hFk, ?_, ?_⟩
    · intro i hi
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      have := hF v hv
      simp only [g]
      split_ifs with h
      · exact h
      · exact Nat.div_lt_of_lt_mul (by omega)
    · intro i hi j hj hij he
      have hnpos : 0 < n := by omega
      set p := i * n + j with hpdef
      have hpi : p / n = i := by
        rw [hpdef, Nat.add_comm, Nat.add_mul_div_right _ _ hnpos, Nat.div_eq_of_lt hj]; simp
      have hpj : p % n = j := by
        rw [hpdef, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have hp : p < n * n := by
        have : i * n + j < i * n + n := by omega
        have : i * n + n = (i + 1) * n := by ring
        have : (i + 1) * n ≤ n * n := by rw [Nat.mul_comm n n]; exact Nat.mul_le_mul_right _ hi
        omega
      have he' : ent rows i j = pos := he
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨hiC, hjC⟩ := hcon
      have hiF : i ∉ F := fun h => hiC (Finset.mem_image.2 ⟨i, h, by simp [g, hi]⟩)
      have hjF : j ∉ F := fun h => hjC (Finset.mem_image.2 ⟨j, h, by simp [g, hj]⟩)
      have htF : n + p ∉ F := fun h => hiC (Finset.mem_image.2 ⟨n + p, h, by
        simp only [g]; rw [if_neg (by omega), Nat.add_sub_cancel_left, hpi]⟩)
      have hcond : p / n ≠ p % n ∧ ent rows (p / n) (p % n) = pos := by
        rw [hpi, hpj]; exact ⟨hij, he'⟩
      refine ocr_tri col i j (n + p) ?_ ?_ ?_
      · exact hcol i (by omega) j (by omega) hiF hjF hij
          ((ufr_adj_orig rows i j hi hj).2 (Or.inl he'))
      · exact hcol i (by omega) (n + p) (by omega) hiF htF (by omega)
          ((ufr_adj_tri rows i p hi hp).2 ⟨hcond.1, hcond.2, Or.inl hpi.symm⟩)
      · exact hcol j (by omega) (n + p) (by omega) hjF htF (by omega)
          ((ufr_adj_tri rows j p hj hp).2 ⟨hcond.1, hcond.2, Or.inr hpj.symm⟩)

/-- The printed word is equivalent to the reduction instance. -/
theorem oct_ufp (x : List SatSym) : OCTLang (ufp_T x) ↔ OCTLang (UFI x) := by
  unfold ufp_T UFI
  rcases hc : clauses x with _ | ⟨kr, rows⟩
  · exact Iff.rfl
  · have hrs : ∀ c ∈ rows, sep ∉ c := fun c h => sep_not_mem_clauses x c (by simp [hc, h])
    have hkr : sep ∉ kr := sep_not_mem_clauses x kr (by simp [hc])
    have e1 : clauses ((List.replicate kr.length zero ++ [sep]) ++
        (ufp_M rows).flatMap (· ++ [sep])) = List.replicate kr.length zero :: ufp_M rows := by
      have := clauses_flatMap (List.replicate kr.length zero :: ufp_M rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · simp
        · exact ufp_sep_M rows c h)
      simpa using this
    have e2 : clauses ((kr ++ [sep]) ++ (ufRows rows).flatMap (· ++ [sep])) =
        kr :: ufRows rows := by
      have := clauses_flatMap (kr :: ufRows rows) (by
        intro c h
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact hkr
        · exact ufp_sep_uf rows hrs c h)
      simpa using this
    unfold OCTLang
    rw [e1, e2]
    simp only [List.length_replicate, ufp_adjM, ufp_length_M]

end Pnp.Karp.OCT
