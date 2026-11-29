import Pnp.Karp.MinKey
import Pnp.Karp.CliqueRed

/-!
# VERTEX COVER ↔ MINIMUM CARDINALITY KEY on `MKI x`

`vc_iff_mk`: a vertex cover `C` is a key (vertex rows derive the edge attributes, `nRow` the
non-edge attributes, `lRow` the vertices); conversely, for a key `K` the set
`C = {a ∈ K | a < n} ∪ {(a - n) / n | a ∈ K, n ≤ a}` is a vertex cover, since for an uncovered
edge `(u, v)` none of `u`, `v`, `n + u·n + v` is derivable.
-/

namespace Pnp.Karp.MinKey

open Pnp.CookLevin SatSym Pnp.Karp.VertexCover

theorem mkr_getD_map (N : ℕ) (g : ℕ → SatSym) (a : ℕ) :
    ((List.range N).map g).getD a zero = if a < N then g a else zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem mkr_sep_map (N : ℕ) (g : ℕ → SatSym) (hg : ∀ a, g a ≠ sep) :
    sep ∉ (List.range N).map g := by
  simp only [List.mem_map, not_exists, not_and]
  exact fun a _ h => hg a h

section
variable (rows : List (List SatSym))

theorem mkr_vRow_pos (i b : ℕ) (h : (vRow rows i).getD b zero = pos) : b = i := by
  unfold vRow at h; rw [mkr_getD_map] at h
  split_ifs at h; assumption

theorem mkr_vRow_neg (i b : ℕ) (h : (vRow rows i).getD b zero = neg) :
    rows.length ≤ b ∧ isEdge rows (b - rows.length) ∧
      ((b - rows.length) / rows.length = i ∨ (b - rows.length) % rows.length = i) := by
  unfold vRow at h; rw [mkr_getD_map] at h
  split_ifs at h with h1 h2 h3; exact h3

theorem mkr_vRow_neg_of (i b : ℕ) (hi : i < rows.length) (hb : b < rows.length +
    rows.length * rows.length) (hnb : rows.length ≤ b) (he : isEdge rows (b - rows.length))
    (hc : (b - rows.length) / rows.length = i ∨ (b - rows.length) % rows.length = i) :
    (vRow rows i).getD b zero = neg := by
  unfold vRow; rw [mkr_getD_map, if_pos hb, if_neg (by omega), if_pos ⟨hnb, he, hc⟩]

theorem mkr_nRow_pos (b : ℕ) : (nRow rows).getD b zero ≠ pos := by
  unfold nRow; rw [mkr_getD_map]; split_ifs <;> simp

theorem mkr_nRow_neg (b : ℕ) (h : (nRow rows).getD b zero = neg) :
    rows.length ≤ b ∧ ¬ isEdge rows (b - rows.length) := by
  unfold nRow at h; rw [mkr_getD_map] at h
  split_ifs at h with h1 h2; exact h2

theorem mkr_nRow_neg_of (b : ℕ) (hb : b < rows.length + rows.length * rows.length)
    (hnb : rows.length ≤ b) (he : ¬ isEdge rows (b - rows.length)) :
    (nRow rows).getD b zero = neg := by
  unfold nRow; rw [mkr_getD_map, if_pos hb, if_pos ⟨hnb, he⟩]

theorem mkr_lRow (b : ℕ) : (lRow rows).getD b zero =
    if b < rows.length + rows.length * rows.length then
      (if rows.length ≤ b then pos else neg) else zero := by
  unfold lRow; rw [mkr_getD_map]

end

theorem mkr_noSep (x kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) :
    ∀ c ∈ kr :: List.replicate (rows.length + rows.length * rows.length) zero :: mkRows rows,
      sep ∉ c := by
  have hs := Pnp.Karp.Clique.sep_not_mem_clauses x
  rw [hx] at hs
  intro c hc
  simp only [List.mem_cons, mkRows, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | ⟨i, _, rfl⟩ | rfl | rfl
  · exact hs _ (List.mem_cons_self ..)
  · simp [List.mem_replicate]
  · exact mkr_sep_map _ _ fun a => by split_ifs <;> simp
  · exact mkr_sep_map _ _ fun a => by split_ifs <;> simp
  · exact mkr_sep_map _ _ fun a => by split_ifs <;> simp

theorem mkr_clauses (x kr : List SatSym) (rows : List (List SatSym))
    (hx : clauses x = kr :: rows) :
    clauses (MKI x) = kr :: List.replicate (rows.length + rows.length * rows.length) zero ::
      mkRows rows := by
  have h := Pnp.Karp.Clique.clauses_flatMap _ (mkr_noSep x kr rows hx)
  unfold MKI; rw [hx]; exact h

theorem mkr_pair_div (n i j : ℕ) (hj : j < n) : (i * n + j) / n = i := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, zero_add]

theorem mkr_pair_mod (n i j : ℕ) (hj : j < n) : (i * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- A vertex cover derives every pair attribute. -/
theorem mkr_pair_der (rows : List (List SatSym)) (C : Finset ℕ)
    (hvc : ∀ i < rows.length, ∀ j < rows.length, i ≠ j →
      (rows.getD i []).getD j zero = pos → i ∈ C ∨ j ∈ C) (b : ℕ)
    (hb : b < rows.length + rows.length * rows.length) (hnb : rows.length ≤ b) :
    Derivable (mkRows rows) C b := by
  set n := rows.length with hn
  have hp : b - n < n * n := by omega
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hp; simp at hp
    · exact h
  have hu : (b - n) / n < n := Nat.div_lt_of_lt_mul hp
  have hv : (b - n) % n < n := Nat.mod_lt _ hn0
  by_cases he : isEdge rows (b - n)
  · have he' := he
    obtain ⟨hne, hent⟩ := he'
    have hcov := hvc _ hu _ hv hne hent
    have key : ∀ w, w < n → w ∈ C → ((b - n) / n = w ∨ (b - n) % n = w) →
        Derivable (mkRows rows) C b := by
      intro w hw hwC hc
      refine Derivable.step (vRow rows w) ?_ (mkr_vRow_neg_of rows w b hw hb hnb he hc) ?_
      · unfold mkRows
        exact List.mem_append_left _ (List.mem_map.2 ⟨w, List.mem_range.2 hw, rfl⟩)
      · intro c hc'
        rw [mkr_vRow_pos rows w c hc']
        exact Derivable.base hwC
    rcases hcov with h | h
    · exact key _ hu h (Or.inl rfl)
    · exact key _ hv h (Or.inr rfl)
  · refine Derivable.step (nRow rows) (by unfold mkRows; simp)
      (mkr_nRow_neg_of rows b hb hnb he) ?_
    intro c hc; exact absurd hc (mkr_nRow_pos rows c)

/-- For an edge `(i, j)` with `i, j ∉ C`, none of `i`, `j`, `n + i·n + j` is derivable. -/
theorem mkr_not_der (rows : List (List SatSym)) (K : Finset ℕ) (i j : ℕ)
    (hi : i < rows.length) (hj : j < rows.length)
    (hiK : ∀ a ∈ K, a < rows.length → a ≠ i ∧ a ≠ j)
    (hqK : ∀ a ∈ K, rows.length ≤ a → (a - rows.length) / rows.length ≠ i ∧
      (a - rows.length) / rows.length ≠ j)
    (he : isEdge rows (i * rows.length + j)) :
    ∀ a, Derivable (mkRows rows) K a →
      a ≠ i ∧ a ≠ j ∧ a ≠ rows.length + (i * rows.length + j) := by
  set n := rows.length with hn
  have hdiv := mkr_pair_div n i j hj
  have hmod := mkr_pair_mod n i j hj
  have hq : n + (i * n + j) < n + n * n := by
    have : i * n + j < n * n := by
      calc i * n + j < i * n + n := by omega
        _ = (i + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right _ hi
    omega
  intro a hd
  induction hd with
  | @base a ha =>
    by_cases han : a < n
    · obtain ⟨h1, h2⟩ := hiK a ha han
      exact ⟨h1, h2, by omega⟩
    · obtain ⟨h1, _⟩ := hqK a ha (by omega)
      refine ⟨by omega, by omega, fun e => h1 ?_⟩
      rw [e, Nat.add_sub_cancel_left, hdiv]
  | @step a f hf hneg _ ih =>
    unfold mkRows at hf
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with ⟨w, hw, rfl⟩ | rfl | rfl
    · obtain ⟨hna, hea, hc⟩ := mkr_vRow_neg rows w a hneg
      refine ⟨by omega, by omega, fun e => ?_⟩
      have hw' := ih w (by unfold vRow; rw [mkr_getD_map, if_pos (by omega), if_pos rfl])
      rw [e, Nat.add_sub_cancel_left, hdiv, hmod] at hc
      rcases hc with rfl | rfl
      · exact hw'.1 rfl
      · exact hw'.2.1 rfl
    · obtain ⟨hna, hea⟩ := mkr_nRow_neg rows a hneg
      refine ⟨by omega, by omega, fun e => hea ?_⟩
      rw [e, Nat.add_sub_cancel_left]; exact he
    · rw [mkr_lRow] at hneg
      have han : a < n := by split_ifs at hneg with h1 h2; omega
      have := ih _ (by rw [mkr_lRow, if_pos hq, if_pos (by omega)])
      exact absurd rfl this.2.2

theorem vc_iff_mk (x : List SatSym) : VCLang x ↔ MKLang (MKI x) := by
  rcases hx : clauses x with _ | ⟨kr, rows⟩
  · have : MKI x = [] := by unfold MKI; rw [hx]
    unfold VCLang MKLang; rw [hx, this]; simp [clauses, clausesAux]
  unfold VCLang MKLang
  rw [hx, mkr_clauses x kr rows hx]
  simp only [List.length_replicate]
  set n := rows.length with hn
  constructor
  · rintro ⟨C, hcard, hC, hvc⟩
    refine ⟨C, hcard, fun a ha => by have := hC a ha; nlinarith, fun a ha => ?_⟩
    by_cases han : n ≤ a
    · exact mkr_pair_der rows C hvc a ha han
    · refine Derivable.step (lRow rows) (by unfold mkRows; simp)
        (by rw [mkr_lRow, if_pos ha, if_neg han]) ?_
      intro b hb
      rw [mkr_lRow] at hb
      split_ifs at hb with h1 h2
      · exact mkr_pair_der rows C hvc b h1 h2
  · rintro ⟨K, hcard, hK, hder⟩
    classical
    refine ⟨K.filter (· < n) ∪ (K.filter (fun a => ¬ a < n)).image (fun a => (a - n) / n),
      ?_, ?_, ?_⟩
    · calc _ ≤ (K.filter (· < n)).card + ((K.filter (fun a => ¬ a < n)).image
            (fun a => (a - n) / n)).card := Finset.card_union_le _ _
        _ ≤ (K.filter (· < n)).card + (K.filter (fun a => ¬ a < n)).card :=
            Nat.add_le_add_left Finset.card_image_le _
        _ = K.card := Finset.card_filter_add_card_filter_not _
        _ ≤ kr.length := hcard
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hi
      rcases hi with ⟨_, h⟩ | ⟨a, ⟨ha, han⟩, rfl⟩
      · exact h
      · have := hK a ha
        exact Nat.div_lt_of_lt_mul (by omega)
    · intro i hi j hj hij hent
      by_contra hc
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or,
        not_exists, not_and] at hc
      obtain ⟨⟨hi1, hi2⟩, hj1, hj2⟩ := hc
      have he : isEdge rows (i * n + j) := by
        unfold isEdge; rw [mkr_pair_div n i j hj, mkr_pair_mod n i j hj]; exact ⟨hij, hent⟩
      have := mkr_not_der rows K i j hi hj
        (fun a ha han => ⟨fun e => hi1 (e ▸ ha) (e ▸ han), fun e => hj1 (e ▸ ha) (e ▸ han)⟩)
        (fun a ha han => ⟨fun e => hi2 a ⟨ha, by omega⟩ e, fun e => hj2 a ⟨ha, by omega⟩ e⟩)
        he i (hder i (by nlinarith))
      exact this.1 rfl

end Pnp.Karp.MinKey
