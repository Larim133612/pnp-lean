import Pnp.Karp.Domatic

/-!
# The DOMATIC NUMBER reduction program, part 1: the printed form of `dmT`

`dmT x` (`Pnp/Karp/Domatic.lean`) is rewritten in the order in which the reduction program
prints it (`dmp_dmT`).  With `R = clauses x`, `m = dmM R`:

* the header `zero zero zero sep` and the clique rows `pos^v sep`, `v < m + 3` (`dmp_clq`);
* for every `i < m` the pair rows of `i` (`dmp_blk m i (R.getD i [])`): for every symbol `s` at
  position `j` of the row `R.getD i []`, the edge row `dmp_eRow` (`pos` at `i` and `j`) if
  `s = pos`, otherwise the non-edge row `dmp_nRow m = zero^m pos pos pos sep`; then
  `m - |row| + 3` non-edge rows;
* the pair rows of the triangle vertices `m, m + 1, m + 2` (`dmp_tail`).
-/

namespace Pnp.Karp.Domatic

open Pnp.CookLevin SatSym

/-- The row of a pair vertex of a non-edge. -/
def dmp_nRow (m : ℕ) : List SatSym := List.replicate m zero ++ [pos, pos, pos, sep]

/-- The symbol at column `u` of the edge row of `(i, j)`. -/
def dmp_es (i j u : ℕ) : SatSym := if u = i ∨ u = j then pos else zero

/-- The row of the pair vertex of an edge `(i, j)` (`M` columns). -/
def dmp_eRow (M i j : ℕ) : List SatSym := (List.range M).map (dmp_es i j) ++ [sep]

/-- The pair rows of the symbols `r` of row `i`, starting at column `j`. -/
def dmp_sym (m i : ℕ) : ℕ → List SatSym → List SatSym
  | _, [] => []
  | j, s :: r => (if s = pos then dmp_eRow (m + 3) i j else dmp_nRow m) ++ dmp_sym m i (j + 1) r

/-- All pair rows of the vertex `i < m` with matrix row `r`. -/
def dmp_blk (m i : ℕ) (r : List SatSym) : List SatSym :=
  dmp_sym m i 0 r ++ (List.replicate (m - r.length) (dmp_nRow m)).flatten ++
    dmp_nRow m ++ dmp_nRow m ++ dmp_nRow m

/-- The clique rows. -/
def dmp_clq (M : ℕ) : List SatSym := (List.range M).flatMap (fun v => List.replicate v pos ++ [sep])

/-- The pair rows of the vertices `i < m`. -/
def dmp_pairs (m : ℕ) (R : List (List SatSym)) : List SatSym :=
  (List.range m).flatMap (fun i => dmp_blk m i (R.getD i []))

/-- The pair rows of the triangle vertices. -/
def dmp_tail (m : ℕ) : List SatSym :=
  (List.replicate (m + 1) (dmp_nRow m)).flatten ++ (List.replicate m zero ++ [pos, pos, zero, sep]) ++
    (List.replicate m zero ++ [pos, zero, pos, sep]) ++ (List.replicate (m + 2) (dmp_nRow m)).flatten ++
    (List.replicate m zero ++ [zero, pos, pos, sep]) ++ (List.replicate (m + 3) (dmp_nRow m)).flatten

/-- The whole printed word. -/
def dmp_out (R : List (List SatSym)) : List SatSym :=
  [zero, zero, zero, sep] ++ dmp_clq (dmM R + 3) ++ dmp_pairs (dmM R) R ++ dmp_tail (dmM R)

/-! ## Bounds of `dmM` -/

theorem dmp_foldr_ge (b : ℕ) : ∀ l : List ℕ, b ≤ l.foldr max b ∧ ∀ a ∈ l, a ≤ l.foldr max b
  | [] => by simp
  | a :: l => by
    have ih := dmp_foldr_ge b l
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨le_trans ih.1 (le_max_right _ _), le_max_left _ _, fun c hc => ?_⟩
    exact le_trans (ih.2 c hc) (le_max_right _ _)

theorem dmp_len_le (R : List (List SatSym)) : R.length ≤ dmM R := (dmp_foldr_ge _ _).1

theorem dmp_row_le (R : List (List SatSym)) (i : ℕ) : (R.getD i []).length ≤ dmM R := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : R[i]? with _ | r
  · simp
  · simp only [Option.getD_some]
    exact (dmp_foldr_ge _ _).2 _ (List.mem_map.2 ⟨r, List.mem_of_getElem? h, rfl⟩)

/-! ## List lemmas -/

theorem dmp_flatMap_const {α : Type} (L : List SatSym) :
    ∀ l : List α, l.flatMap (fun _ => L) = (List.replicate l.length L).flatten
  | [] => rfl
  | a :: l => by simp [List.replicate_succ, dmp_flatMap_const L l]

theorem dmp_range3 (m : ℕ) : List.range (m + 3) = List.range m ++ [m, m + 1, m + 2] := by
  simp [List.range_succ]

theorem dmp_map_range (f : ℕ → SatSym) (m : ℕ) (h : ∀ u < m, f u = zero) :
    (List.range (m + 3)).map f = List.replicate m zero ++ [f m, f (m + 1), f (m + 2)] := by
  rw [dmp_range3, List.map_append]
  congr 1
  · apply List.eq_replicate_iff.2
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
    exact h u (List.mem_range.1 hu)

theorem dmp_sym_eq (m i : ℕ) (F : ℕ → SatSym → List SatSym)
    (hF : ∀ j s, F j s = if s = pos then dmp_eRow (m + 3) i j else dmp_nRow m) :
    ∀ (r : List SatSym) (j : ℕ),
      dmp_sym m i j r = (List.range r.length).flatMap (fun k => F (j + k) (r.getD k zero))
  | [], j => rfl
  | s :: r, j => by
    rw [dmp_sym, dmp_sym_eq m i F hF r (j + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map, hF]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    apply List.flatMap_congr
    intro k _
    rw [show j + (k + 1) = j + 1 + k by omega]

/-! ## The pair rows -/

theorem dmp_pairRow_nonE (R : List (List SatSym)) (i j : ℕ) (h : ¬ dmE R i j) :
    pairRow R i j ++ [sep] = dmp_nRow (dmM R) := by
  unfold pairRow
  rw [dmp_map_range _ _ (fun u hu => by simp [h]; omega)]
  simp [h, dmp_nRow]

theorem dmp_pairRow_E (R : List (List SatSym)) (i j : ℕ) (h : dmE R i j) :
    pairRow R i j ++ [sep] = dmp_eRow (dmM R + 3) i j := by
  unfold pairRow dmp_eRow
  congr 1
  apply List.map_congr_left
  intro u _
  simp [h, dmp_es]

theorem dmp_row_i (R : List (List SatSym)) (i : ℕ) (hi : i < dmM R) :
    (List.range (dmM R + 3)).flatMap (fun j => pairRow R i j ++ [sep]) =
      dmp_blk (dmM R) i (R.getD i []) := by
  set m := dmM R
  set r := R.getD i []
  have hr : r.length ≤ m := dmp_row_le R i
  let F : ℕ → SatSym → List SatSym := fun j s => if s = pos then dmp_eRow (m + 3) i j else dmp_nRow m
  have hm : ∀ j, m ≤ j → ¬ dmE R i j := by intro j hj; unfold dmE; omega
  have hj : ∀ j, j < m → pairRow R i j ++ [sep] = F j (r.getD j zero) := by
    intro j hj
    have e : dmE R i j ↔ r.getD j zero = pos := by
      unfold dmE; simp only [ent]; constructor
      · rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        all_goals omega
      · intro h; exact Or.inl ⟨hi, hj, h⟩
    by_cases hp : r.getD j zero = pos
    · rw [dmp_pairRow_E R i j (e.2 hp)]; simp only [F, if_pos hp]; rfl
    · rw [dmp_pairRow_nonE R i j (fun h => hp (e.1 h))]; simp only [F, if_neg hp]; rfl
  rw [dmp_range3, List.flatMap_append]
  have e1 : (List.range m).flatMap (fun j => pairRow R i j ++ [sep]) =
      (List.range m).flatMap (fun j => F j (r.getD j zero)) :=
    List.flatMap_congr (fun j hj' => hj j (List.mem_range.1 hj'))
  rw [e1, show m = r.length + (m - r.length) by omega, List.range_add, List.flatMap_append,
    List.flatMap_map, ← show m = r.length + (m - r.length) by omega]
  have e2 : (List.range (m - r.length)).flatMap (fun k => F (r.length + k) (r.getD (r.length + k) zero))
      = (List.replicate (m - r.length) (dmp_nRow m)).flatten := by
    have hc := dmp_flatMap_const (dmp_nRow m) (List.range (m - r.length))
    rw [List.length_range] at hc
    rw [← hc]
    apply List.flatMap_congr
    intro k _
    simp [F, List.getD_eq_getElem?_getD]
  have e3 := dmp_sym_eq m i F (fun _ _ => rfl) r 0
  simp only [Nat.zero_add] at e3
  rw [e2, ← e3]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [dmp_pairRow_nonE R i m (hm m le_rfl), dmp_pairRow_nonE R i (m + 1) (hm _ (by omega)),
    dmp_pairRow_nonE R i (m + 2) (hm _ (by omega))]
  simp only [dmp_blk, List.append_assoc]
  rfl

theorem dmp_split3 (m : ℕ) (G : ℕ → List SatSym) :
    (List.range (m + 3)).flatMap G = (List.range m).flatMap G ++ (G m ++ G (m + 1) ++ G (m + 2)) := by
  simp [dmp_range3, List.flatMap_append, List.append_assoc]

theorem dmp_row_tri (R : List (List SatSym)) :
    (List.range (dmM R + 3)).flatMap (fun i => (List.range (dmM R + 3)).flatMap
      (fun j => pairRow R i j ++ [sep])) =
      dmp_pairs (dmM R) R ++ dmp_tail (dmM R) := by
  set m := dmM R
  rw [dmp_split3 m (fun i => (List.range (m + 3)).flatMap (fun j => pairRow R i j ++ [sep]))]
  congr 1
  · unfold dmp_pairs
    apply List.flatMap_congr
    intro i hi
    exact dmp_row_i R i (List.mem_range.1 hi)
  · have hE : ∀ i j, dmE R i j ↔ (i = m ∧ j = m + 1) ∨ (i = m + 1 ∧ j = m + 2) ∨
        (i = m ∧ j = m + 2) ∨ (i < m ∧ j < m ∧ ent R i j = pos) := by
      intro i j; unfold dmE; tauto
    have hn : ∀ i j, m ≤ i → ¬ ((i = m ∧ j = m + 1) ∨ (i = m + 1 ∧ j = m + 2) ∨
        (i = m ∧ j = m + 2)) → pairRow R i j ++ [sep] = dmp_nRow m := by
      intro i j hi h
      exact dmp_pairRow_nonE R i j (fun h' => by rw [hE] at h'; omega)
    have hk : ∀ i k, m ≤ i → (∀ j < k, ¬ ((i = m ∧ j = m + 1) ∨ (i = m + 1 ∧ j = m + 2) ∨
        (i = m ∧ j = m + 2))) →
        (List.range k).flatMap (fun j => pairRow R i j ++ [sep]) =
        (List.replicate k (dmp_nRow m)).flatten := by
      intro i k hi h
      have hc := dmp_flatMap_const (dmp_nRow m) (List.range k)
      rw [List.length_range] at hc
      rw [← hc]
      exact List.flatMap_congr (fun j hj => hn i j hi (h j (List.mem_range.1 hj)))
    have eR : ∀ i j, dmE R i j → (List.range (m + 3)).map (fun u =>
        if (dmE R i j ∧ (u = i ∨ u = j)) ∨ (¬ dmE R i j ∧ m ≤ u) then pos else zero) =
        (List.range (m + 3)).map (dmp_es i j) := by
      intro i j h; apply List.map_congr_left; intro u _; simp [h, dmp_es]
    have eT : ∀ i j, m ≤ i → m ≤ j → dmE R i j →
        pairRow R i j ++ [sep] = List.replicate m zero ++
          [dmp_es i j m, dmp_es i j (m + 1), dmp_es i j (m + 2), sep] := by
      intro i j hi hj h
      unfold pairRow
      rw [eR i j h, dmp_map_range _ _ (fun u hu => by simp [dmp_es]; omega)]
      simp
    have s1 : ∀ i, (List.range (m + 3)).flatMap (fun j => pairRow R i j ++ [sep]) =
        (List.range (m + 1)).flatMap (fun j => pairRow R i j ++ [sep]) ++
          (pairRow R i (m + 1) ++ [sep]) ++ (pairRow R i (m + 2) ++ [sep]) := by
      intro i
      rw [show m + 3 = m + 1 + 1 + 1 by rfl, List.range_succ, List.range_succ]
      simp [List.flatMap_append]
    have s2 : ∀ i, (List.range (m + 3)).flatMap (fun j => pairRow R i j ++ [sep]) =
        (List.range (m + 2)).flatMap (fun j => pairRow R i j ++ [sep]) ++
          (pairRow R i (m + 2) ++ [sep]) := by
      intro i
      rw [show m + 3 = m + 2 + 1 by rfl, List.range_succ]
      simp [List.flatMap_append, List.append_assoc]
    rw [s1 m, s2 (m + 1), hk m (m + 1) le_rfl (fun j hj => by omega),
      hk (m + 1) (m + 2) (by omega) (fun j hj => by omega),
      hk (m + 2) (m + 3) (by omega) (fun j hj => by omega),
      eT m (m + 1) le_rfl (by omega) ((hE _ _).2 (Or.inl ⟨rfl, rfl⟩)),
      eT m (m + 2) le_rfl (by omega) ((hE _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      eT (m + 1) (m + 2) (by omega) (by omega) ((hE _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    simp [dmp_es, dmp_tail, List.append_assoc]

theorem dmp_dmT (x : List SatSym) : dmT x = dmp_out (clauses x) := by
  unfold dmT dmp_out dmRows
  rw [List.flatMap_cons, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  simp only [List.flatMap_map]
  rw [dmp_row_tri]
  simp [dmp_clq, List.append_assoc]

end Pnp.Karp.Domatic
