import Pnp.Karp.UFVSRedA

/-!
# VERTEX COVER ↔ UNDIRECTED FEEDBACK VERTEX SET on `UFI x`

`vc_iff_uf`: a vertex cover `C` is a feedback vertex set of the graph with a triangle on every
edge (ranks `r v = v`); conversely a feedback vertex set meets every triangle `{i, j, n + p}`,
and mapping `n + p ↦ p / n` gives a vertex cover.
-/

namespace Pnp.Karp.UFVS

open Pnp.CookLevin SatSym Pnp.Karp.HamComp Pnp.Karp.VertexCover

theorem ufr_noSep (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) : ∀ c ∈ kr :: ufRows rows, sep ∉ c := by
  have hs := Pnp.Karp.Clique.sep_not_mem_clauses x
  rw [hx] at hs
  intro c hc
  simp only [List.mem_cons, ufRows, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ⟨l, hl, rfl⟩ | ⟨p, _, rfl⟩
  · exact hs _ (List.mem_cons_self ..)
  · exact fun e => hs l (List.mem_cons_of_mem _ hl) (List.mem_of_mem_take e)
  · unfold triRow; split_ifs
    · simp only [tRow, List.mem_map, not_exists, not_and]
      intro k _ h; split_ifs at h
    · simp

theorem ufr_clauses (x : List SatSym) (kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) : clauses (UFI x) = kr :: ufRows rows := by
  have h := Pnp.Karp.Clique.clauses_flatMap _ (ufr_noSep x kr rows hx)
  simp only [List.flatMap_cons] at h
  unfold UFI; rw [hx]; exact h

theorem ufr_len_le_one (l : List ℕ) (w : ℕ) (hl : l.Nodup) (h : ∀ u ∈ l, u = w) :
    l.length ≤ 1 := by
  have := List.eq_replicate_iff.2 ⟨rfl, h⟩
  rw [this] at hl; exact List.nodup_replicate.1 hl

theorem ufr_two_le (l : List ℕ) (a b : ℕ) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    2 ≤ l.length := by
  match l, ha, hb with
  | [x], ha, hb => simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

theorem ufr_forward (rows : List (List SatSym)) (C : Finset ℕ)
    (hvc : ∀ i < rows.length, ∀ j < rows.length, i ≠ j →
      (rows.getD i []).getD j zero = pos → i ∈ C ∨ j ∈ C) (v : ℕ)
    (hv : v < (ufRows rows).length) (hvC : v ∉ C) :
    ((List.range (ufRows rows).length).filter
      (fun u => decide (u ∉ C ∧ u ≠ v ∧ adjM (ufRows rows) u v ∧ u < v))).length ≤ 1 := by
  set n := rows.length with hn
  have hlen : (ufRows rows).length = n + n * n := ufr_length rows
  rw [hlen] at hv ⊢
  by_cases hvn : v < n
  · refine le_trans (le_of_eq ?_) zero_le_one
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u _ hu
    simp only [decide_eq_true_eq] at hu
    obtain ⟨huC, huv, hadj, hlt⟩ := hu
    rw [ufr_adj_orig rows u v (by omega) hvn] at hadj
    rcases hadj with h | h
    · rcases hvc u (by omega) v hvn huv h with h' | h'
      · exact huC h'
      · exact hvC h'
    · rcases hvc v hvn u (by omega) (Ne.symm huv) h with h' | h'
      · exact hvC h'
      · exact huC h'
  · obtain ⟨p, rfl⟩ : ∃ p, v = n + p := ⟨v - n, by omega⟩
    have hp : p < n * n := by omega
    have key : ∀ u ∈ (List.range (n + n * n)).filter
        (fun u => decide (u ∉ C ∧ u ≠ n + p ∧ adjM (ufRows rows) u (n + p) ∧ u < n + p)),
        u ∉ C ∧ p / n ≠ p % n ∧ ent rows (p / n) (p % n) = pos ∧ (u = p / n ∨ u = p % n) := by
      intro u hu
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
      obtain ⟨_, huC, _, hadj, _⟩ := hu
      by_cases hun : u < n
      · exact ⟨huC, (ufr_adj_tri rows u p hun hp).1 hadj⟩
      · obtain ⟨q, rfl⟩ : ∃ q, u = n + q := ⟨u - n, by omega⟩
        exact absurd hadj (ufr_adj_tt rows q p)
    have hnd := (List.nodup_range (n := n + n * n)).filter
      (fun u => decide (u ∉ C ∧ u ≠ n + p ∧ adjM (ufRows rows) u (n + p) ∧ u < n + p))
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h] at hp; simp at hp
      · exact h
    by_cases hiC : p / n ∈ C
    · refine ufr_len_le_one _ (p % n) hnd fun u hu => ?_
      obtain ⟨huC, -, -, h⟩ := key u hu
      rcases h with rfl | h
      · exact absurd hiC huC
      · exact h
    · refine ufr_len_le_one _ (p / n) hnd fun u hu => ?_
      obtain ⟨huC, hij, he, h⟩ := key u hu
      rcases h with h | rfl
      · exact h
      · rcases hvc (p / n) (Nat.div_lt_of_lt_mul hp) (p % n) (Nat.mod_lt _ hnpos) hij he
          with h' | h'
        · exact absurd h' hiC
        · exact absurd h' huC

theorem ufr_backward (rows : List (List SatSym)) (F : Finset ℕ)
    (r : ℕ → ℕ) (hr : ∀ u < (ufRows rows).length, ∀ v < (ufRows rows).length, u ∉ F → v ∉ F →
      u ≠ v → r u ≠ r v)
    (hdeg : ∀ v < (ufRows rows).length, v ∉ F →
      ((List.range (ufRows rows).length).filter
        (fun u => decide (u ∉ F ∧ u ≠ v ∧ adjM (ufRows rows) u v ∧ r u < r v))).length ≤ 1)
    (x y z : ℕ) (hx : x < (ufRows rows).length) (hy : y < (ufRows rows).length)
    (hz : z < (ufRows rows).length) (hxF : x ∉ F) (hyF : y ∉ F) (hzF : z ∉ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (axy : adjM (ufRows rows) x y)
    (axz : adjM (ufRows rows) x z) (ayz : adjM (ufRows rows) y z) : False := by
  have top : ∀ a b c, a < (ufRows rows).length → b < (ufRows rows).length →
      c < (ufRows rows).length → a ∉ F → b ∉ F → c ∉ F → a ≠ b → a ≠ c → b ≠ c →
      adjM (ufRows rows) a c → adjM (ufRows rows) b c → r a < r c → r b < r c → False := by
    intro a b c ha hb hc haF hbF hcF hab hac hbc aac abc rac rbc
    refine absurd (hdeg c hc hcF) (not_le.2 (ufr_two_le _ a b ?_ ?_ hab))
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨ha, haF, hac, aac, rac⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hb, hbF, hbc, abc, rbc⟩
  have rxy := hr x hx y hy hxF hyF hxy
  have rxz := hr x hx z hz hxF hzF hxz
  have ryz := hr y hy z hz hyF hzF hyz
  have ayx := (ufr_adj_symm _ _ _).1 axy
  have azx := (ufr_adj_symm _ _ _).1 axz
  have azy := (ufr_adj_symm _ _ _).1 ayz
  rcases Nat.lt_or_gt_of_ne rxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne rxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne ryz with h3 | h3
  · exact top x y z hx hy hz hxF hyF hzF hxy hxz hyz axz ayz h2 h3
  · exact top x z y hx hz hy hxF hzF hyF hxz hxy (Ne.symm hyz) axy azy h1 h3
  · omega
  · exact top x z y hx hz hy hxF hzF hyF hxz hxy (Ne.symm hyz) axy azy h1 h3
  · exact top x y z hx hy hz hxF hyF hzF hxy hxz hyz axz ayz h2 h3
  · omega
  · exact top y z x hy hz hx hyF hzF hxF hyz (Ne.symm hxy) (Ne.symm hxz) ayx azx h1 h2
  · exact top y z x hy hz hx hyF hzF hxF hyz (Ne.symm hxy) (Ne.symm hxz) ayx azx h1 h2

theorem vc_iff_uf (x : List SatSym) : VCLang x ↔ UFLang (UFI x) := by
  classical
  unfold VCLang UFLang
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have : UFI x = [] := by unfold UFI; rw [hx]
    rw [this]; simp [clauses, clausesAux]
  rw [ufr_clauses x kr rows hx]
  simp only
  set n := rows.length with hn
  have hlen : (ufRows rows).length = n + n * n := ufr_length rows
  constructor
  · rintro ⟨C, hCk, hC, hvc⟩
    refine ⟨C, hCk, fun i hi => by have := hC i hi; omega, id, ?_, ?_⟩
    · intro u _ v _ _ _ huv; exact huv
    · intro v hv hvC
      exact ufr_forward rows C hvc v hv hvC
  · rintro ⟨F, hFk, hF, r, hr, hdeg⟩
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
      refine ufr_backward rows F r hr hdeg i j (n + p) (by omega) (by omega) (by omega)
        hiF hjF htF hij (by omega) (by omega) ?_ ?_ ?_
      · exact (ufr_adj_orig rows i j hi hj).2 (Or.inl he')
      · exact (ufr_adj_tri rows i p hi hp).2 ⟨hcond.1, hcond.2, Or.inl hpi.symm⟩
      · exact (ufr_adj_tri rows j p hj hp).2 ⟨hcond.1, hcond.2, Or.inr hpj.symm⟩

end Pnp.Karp.UFVS
