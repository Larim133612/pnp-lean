import Pnp.Karp.PathForbProgC

/-!
# The PATH WITH FORBIDDEN PAIRS reduction program, part 4: `pfI w` in printing form

`pfp_pfI_eq`: `pfI w` is the concatenation of the outputs of the program phases.
-/

namespace Pnp.Karp.PathForb

open Function Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.Ham

/-! ## Index lemmas -/

theorem pfp_it_aux (F : ℕ → List SatSym → List SatSym) (cs : List (List SatSym)) :
    ∀ (r : List (List SatSym)) (m : ℕ), cs.drop m = r →
    (List.range' m r.length).flatMap (fun k => F k (cs.getD k [])) = pfp_it F m r
  | [], m, _ => by simp [pfp_it]
  | c :: r, m, h => by
    have hm : cs[m]? = some c := by
      have := congrArg (fun l : List (List SatSym) => l[0]?) h
      simpa using this
    have hd : cs.drop (m + 1) = r := by rw [← List.drop_drop, h]; rfl
    rw [List.length_cons, List.range'_succ, List.flatMap_cons, pfp_it_aux F cs r (m + 1) hd]
    simp only [pfp_it, List.getD_eq_getElem?_getD, hm, Option.getD_some]

theorem pfp_it_eq (F : ℕ → List SatSym → List SatSym) (cs : List (List SatSym)) :
    (List.range cs.length).flatMap (fun k => F k (cs.getD k [])) = pfp_it F 0 cs := by
  rw [List.range_eq_range']; exact pfp_it_aux F cs cs 0 rfl

theorem pfp_it_const (g : List SatSym → List SatSym) :
    ∀ (cs : List (List SatSym)) (m : ℕ), pfp_it (fun _ c => g c) m cs = cs.flatMap g
  | [], _ => rfl
  | c :: cs, m => by simp [pfp_it, pfp_it_const g cs]

theorem pfp_key (g : List SatSym → List SatSym) (cs : List (List SatSym)) :
    (List.range cs.length).flatMap (fun k => g (cs.getD k [])) = cs.flatMap g :=
  (pfp_it_eq (fun _ c => g c) cs).trans (pfp_it_const g cs 0)

/-- Symbols indexed from `i`. -/
def pfp_sI {β : Type} (F : ℕ → SatSym → List β) : ℕ → List SatSym → List β
  | _, [] => []
  | i, a :: c => F i a ++ pfp_sI F (i + 1) c

theorem pfp_range_idx {β : Type} (F : ℕ → SatSym → List β) : ∀ (c : List SatSym) (i n : ℕ),
    c.length ≤ n →
    (List.range' i n).flatMap (fun j => F j (c.getD (j - i) zero)) =
      pfp_sI F i c ++ (List.range' (i + c.length) (n - c.length)).flatMap (fun j => F j zero)
  | [], i, n, _ => by simp [pfp_sI]
  | a :: c, i, 0, h => by simp at h
  | a :: c, i, n + 1, h => by
    rw [List.range'_succ, List.flatMap_cons]
    have e : (List.range' (i + 1) n).flatMap (fun j => F j ((a :: c).getD (j - i) zero)) =
        (List.range' (i + 1) n).flatMap (fun j => F j (c.getD (j - (i + 1)) zero)) := by
      refine List.flatMap_congr fun j hj => ?_
      rw [List.mem_range'_1] at hj
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.getD_cons_succ]
    simp only [List.length_cons] at h
    rw [Nat.add_one, e, pfp_range_idx F c (i + 1) n (by omega)]
    simp only [pfp_sI, Nat.sub_self, List.getD_cons_zero, List.length_cons, List.append_assoc]
    rw [show i + 1 + c.length = i + (c.length + 1) by omega,
      show n - c.length = n + 1 - (c.length + 1) by omega]

theorem pfp_const_flat {β : Type} (b : β) : ∀ (n a : ℕ),
    (List.range' a n).flatMap (fun _ => [b]) = List.replicate n b
  | 0, _ => rfl
  | n + 1, a => by
    rw [List.range'_succ, List.flatMap_cons, pfp_const_flat b n (a + 1)]; rfl

theorem pfp_flat_single {β : Type} (b : β) : ∀ n : ℕ,
    (List.replicate n [b]).flatten = List.replicate n b
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, pfp_flat_single b n]

theorem pfp_getD_mem {cs : List (List SatSym)} {k : ℕ} (h : k < cs.length) :
    cs.getD k [] ∈ cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem pfp_len (w : List SatSym) : ∀ c ∈ clauses w, c.length < NV w := by
  intro c hc
  have := hg_len_le_flatMap hc
  simp only [NV, trunc] at this ⊢; omega

/-! ## The phases -/

theorem pfp_A_eq (w : List SatSym) :
    ((List.range (mC w)).map fun k => cRow (mC w) (NV w) k ((clauses w).getD k [])).flatMap
      (· ++ [sep]) = pfp_it (pfp_FA (mC w) (NV w)) 0 (clauses w) := by
  have e : pfp_FA (mC w) (NV w) = fun k c => cRow (mC w) (NV w) k c ++ [sep] := by
    funext k c; simp [pfp_FA, cRow, pfp_lit]
  rw [List.flatMap_map, e, ← pfp_it_eq]; rfl

theorem pfp_C_eq (w : List SatSym) :
    ((List.range (mC w)).flatMap fun k => (List.range (NV w)).map fun j =>
      lRow k (sy w k j)).flatMap (· ++ [sep]) = pfp_it (pfp_FC (NV w)) 0 (clauses w) := by
  rw [List.flatMap_assoc, show mC w = (clauses w).length from rfl, ← pfp_it_eq]
  refine List.flatMap_congr fun k hk => ?_
  have hc := pfp_len w _ (pfp_getD_mem (List.mem_range.1 hk))
  rw [List.flatMap_map]
  have := hg_range_fm (fun s => lRow k s ++ [sep]) ((clauses w).getD k []) (NV w) hc.le
  simp only [sy]; rw [this]; unfold pfp_FC; congr 1
  · refine List.flatMap_congr fun a _ => ?_
    unfold lRow pfp_oC; split_ifs <;> simp [List.append_assoc]
  · simp [lRow, isLit, pfp_flat_single]

theorem pfp_sI_gS (j : ℕ) : ∀ (c : List SatSym) (i : ℕ),
    pfp_sI (fun j' s => [if j' = j ∧ s = neg then pos else zero]) i c = pfp_gS (j + 1 - i) c
  | [], _ => rfl
  | a :: c, i => by
    simp only [pfp_sI, pfp_gS, pfp_sI_gS j c (i + 1), List.singleton_append]
    congr 1
    · by_cases hij : i = j
      · subst hij; simp [pfp_b]
      · rw [if_neg (show ¬ (i = j ∧ a = neg) by tauto), if_neg (show ¬ (j + 1 - i = 1) by omega)]

theorem pfp_G_eq (w : List SatSym) (j : ℕ) :
    ((List.range (mC w)).flatMap fun k' => (List.range (NV w)).map fun j' =>
      if j' = j ∧ sy w k' j' = neg then pos else zero) = pfp_Go (NV w) j (clauses w) := by
  rw [show mC w = (clauses w).length from rfl, pfp_Go, ← pfp_key]
  refine List.flatMap_congr fun k hk => ?_
  have hc := pfp_len w _ (pfp_getD_mem (List.mem_range.1 hk))
  set c := (clauses w).getD k []
  show (List.range (NV w)).map (fun j' => if j' = j ∧ c.getD j' zero = neg then pos else zero) = _
  rw [List.map_eq_flatMap]
  have := pfp_range_idx (fun j' s => [if j' = j ∧ s = neg then pos else zero]) c 0 (NV w) hc.le
  simp only [Nat.sub_zero, Nat.zero_add, ← List.range_eq_range'] at this
  rw [this, pfp_sI_gS]
  congr 1
  simp only [reduceCtorEq, and_false, if_false]
  exact pfp_const_flat zero _ _

theorem pfp_sI_eS (w : List SatSym) : ∀ (c : List SatSym) (i : ℕ),
    pfp_sI (fun j s => fRow w (mC w) (NV w) j s ++ [sep]) i c =
      pfp_eS (mC w) (NV w) (clauses w) i c
  | [], _ => rfl
  | a :: c, i => by
    simp only [pfp_sI, pfp_eS, pfp_sI_eS w c (i + 1)]
    congr 2
    unfold fRow
    rw [pfp_G_eq, List.replicate_succ']

theorem pfp_E_eq (w : List SatSym) :
    ((List.range (mC w)).flatMap fun k => (List.range (NV w)).map fun j =>
      fRow w (mC w) (NV w) j (sy w k j)).flatMap (· ++ [sep]) =
      (clauses w).flatMap (pfp_eC (mC w) (NV w) (clauses w)) := by
  rw [List.flatMap_assoc, show mC w = (clauses w).length from rfl, ← pfp_key]
  refine List.flatMap_congr fun k hk => ?_
  have hc := pfp_len w _ (pfp_getD_mem (List.mem_range.1 hk))
  rw [List.flatMap_map]
  set c := (clauses w).getD k []
  show (List.range (NV w)).flatMap (fun j => fRow w (clauses w).length (NV w) j (c.getD j zero) ++
    [sep]) = _
  have := pfp_range_idx (fun j s => fRow w (mC w) (NV w) j s ++ [sep]) c 0 (NV w) hc.le
  simp only [Nat.sub_zero, Nat.zero_add, ← List.range_eq_range'] at this
  rw [show (clauses w).length = mC w from rfl, this, pfp_sI_eS]
  unfold pfp_eC; congr 1
  simp only [fRow, reduceCtorEq, if_false, List.nil_append]
  exact pfp_const_flat sep _ _

/-- **`pfI w` as printed by the program.** -/
theorem pfp_pfI_eq (w : List SatSym) :
    pfI w = pfp_hdO (mC w) (NV w) ++ pfp_it (pfp_FA (mC w) (NV w)) 0 (clauses w) ++ [sep] ++
      pfp_it (pfp_FC (NV w)) 0 (clauses w) ++ ([sep] ++ List.replicate (mC w) sep) ++
      (clauses w).flatMap (pfp_eC (mC w) (NV w) (clauses w)) := by
  unfold pfI pfRows
  simp only [List.flatMap_cons, List.flatMap_append, pfp_A_eq, pfp_C_eq, pfp_E_eq]
  simp only [pfp_hdO, List.flatMap_replicate, List.flatten_replicate_replicate,
    List.replicate_add, List.append_assoc, List.flatMap_nil, List.nil_append, List.flatten_nil,
    List.append_nil]
  simp [List.replicate_succ, List.append_assoc, Nat.mul_comm]
  rw [List.flatMap_replicate, List.nil_append, pfp_flat_single, ← List.singleton_append,
    ← List.append_assoc, ← List.replicate_succ', List.replicate_succ]
  rfl

end Pnp.Karp.PathForb
