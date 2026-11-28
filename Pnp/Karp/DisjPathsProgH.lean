import Pnp.Karp.DisjPathsProgG

/-!
# The DISJOINT CONNECTING PATHS reduction program, part 8: the rows of `dpI` as printed
-/

namespace Pnp.Karp.DisjPaths

open Pnp.CookLevin SatSym Pnp.Karp.Longest Pnp.Karp.Ham

theorem dpp_ite_and (p : Prop) [Decidable p] (b : Bool) :
    (if p ∧ b = true then pos else zero) = if p then dpp_ent b else zero := by
  by_cases h : p <;> cases b <;> simp [h, dpp_ent]

section Rows
variable (w : List SatSym)

theorem dpp_sy_eq (k j : ℕ) : sy w k j = ((clauses w).getD k []).getD j zero := rfl

/-- An entry of the adjacency matrix. -/
def dpp_e (u v : ℕ) : SatSym := if dEdge w u v ∨ dEdge w v u then pos else zero

theorem dpp_gRow_split (u : ℕ) : gRow w u =
    (List.range (NV w)).flatMap (fun j => [dpp_e w u (2 * j), dpp_e w u (2 * j + 1)]) ++
    (List.range (mC w)).flatMap (fun k =>
      [dpp_e w u (2 * NV w + 2 * k), dpp_e w u (2 * NV w + 2 * k + 1)]) ++
    (List.range (mC w)).flatMap (fun k => (List.range (NV w)).flatMap fun j =>
      [dpp_e w u (ob (NV w) (mC w) k j + 0), dpp_e w u (ob (NV w) (mC w) k j + 1),
       dpp_e w u (ob (NV w) (mC w) k j + 2)]) := by
  unfold gRow nV; rw [dpp_split]; rfl

theorem dpp_gRow_S {j : ℕ} (hj : j < NV w) :
    gRow w (2 * j) ++ [sep] = dpp_oS (NV w) (mC w) j (NV w - 1 - j) (clauses w) := by
  rw [dpp_gRow_split, dpp_oS, dpp_obP_eq]
  have hA := dpp_onehot (NV w) j hj (if mC w = 0 then [zero, pos] else [zero, zero])
    (fun j' => [dpp_e w (2 * j) (2 * j'), dpp_e w (2 * j) (2 * j' + 1)])
    (fun j' hj' => by
      have h0 := dpp_A_VV w hj (b := 0) (by omega) hj' (b' := 0) (by omega)
      have h1 := dpp_A_VV w hj (b := 0) (by omega) hj' (b' := 1) (by omega)
      simp only [Nat.add_zero] at h0 h1
      simp only [dpp_e, h0, h1]
      by_cases e : j' = j
      · subst e; split_ifs <;> simp_all
      · simp [e, Ne.symm e])
  have hB := dpp_zz (mC w)
    (fun k' => [dpp_e w (2 * j) (2 * NV w + 2 * k'), dpp_e w (2 * j) (2 * NV w + 2 * k' + 1)])
    (fun k' hk' => by
      have h0 := dpp_A_VC w hj (b := 0) (by omega) hk' (b' := 0) (by omega)
      have h1 := dpp_A_VC w hj (b := 0) (by omega) hk' (b' := 1) (by omega)
      simp only [Nat.add_zero] at h0 h1
      simp only [dpp_e, h0, h1, if_false])
  rw [hA, hB]
  simp only [List.append_assoc]
  congr 4
  rw [show (clauses w).length = mC w from rfl]
  congr 1
  refine List.flatMap_congr fun k' hk' => List.flatMap_congr fun j' hj' => ?_
  rw [List.mem_range] at hk' hj'
  simp only [dpp_e, dpp_A_SO w hj hk' hj' (show 0 < 3 by omega),
    dpp_A_SO w hj hk' hj' (show 1 < 3 by omega),
    dpp_A_SO w hj hk' hj' (show 2 < 3 by omega), ← dpp_sy_eq, dpp_PR, dpp_tri, dpp_cl, dpp_R1]
  by_cases e1 : k' = 0 <;> by_cases e2 : j' = j <;> simp [e1, e2, dpp_ent] <;> omega

theorem dpp_gRow_T {j : ℕ} (hj : j < NV w) :
    gRow w (2 * j + 1) ++ [sep] = dpp_oT (NV w) (mC w) j (NV w - 1 - j) (clauses w) := by
  rw [dpp_gRow_split, dpp_oT, dpp_obP_eq]
  have hA := dpp_onehot (NV w) j hj (if mC w = 0 then [pos, zero] else [zero, zero])
    (fun j' => [dpp_e w (2 * j + 1) (2 * j'), dpp_e w (2 * j + 1) (2 * j' + 1)])
    (fun j' hj' => by
      have h0 := dpp_A_VV w hj (b := 1) (by omega) hj' (b' := 0) (by omega)
      have h1 := dpp_A_VV w hj (b := 1) (by omega) hj' (b' := 1) (by omega)
      simp only [Nat.add_zero] at h0 h1
      simp only [dpp_e, h0, h1]
      by_cases e : j' = j
      · subst e; split_ifs <;> simp_all
      · simp [e, Ne.symm e])
  have hB := dpp_zz (mC w)
    (fun k' => [dpp_e w (2 * j + 1) (2 * NV w + 2 * k'),
      dpp_e w (2 * j + 1) (2 * NV w + 2 * k' + 1)])
    (fun k' hk' => by
      have h0 := dpp_A_VC w hj (b := 1) (by omega) hk' (b' := 0) (by omega)
      have h1 := dpp_A_VC w hj (b := 1) (by omega) hk' (b' := 1) (by omega)
      simp only [Nat.add_zero] at h0 h1
      simp only [dpp_e, h0, h1, if_false])
  rw [hA, hB]
  simp only [List.append_assoc]
  congr 4
  rw [show (clauses w).length = mC w from rfl]
  congr 1
  refine List.flatMap_congr fun k' hk' => List.flatMap_congr fun j' hj' => ?_
  rw [List.mem_range] at hk' hj'
  simp only [dpp_e, dpp_A_TO w hj hk' hj' (show 0 < 3 by omega),
    dpp_A_TO w hj hk' hj' (show 1 < 3 by omega),
    dpp_A_TO w hj hk' hj' (show 2 < 3 by omega), ← dpp_sy_eq, dpp_PR, dpp_tri, dpp_cl, dpp_R1]
  by_cases e1 : k' + 1 = mC w
  · have e3 : min (mC w + 2 - k') 4 = 3 := by omega
    by_cases e2 : j' = j <;> simp [e1, e2, e3, dpp_ent]
  · have e3 : min (mC w + 2 - k') 4 = 4 := by omega
    simp [e1, e3, dpp_ent]

theorem dpp_gRow_C {k b : ℕ} (hk : k < mC w) (hb : b < 2) :
    gRow w (2 * NV w + 2 * k + b) ++ [sep] = dpp_oC (NV w) (mC w) k (clauses w) := by
  rw [dpp_gRow_split, dpp_oC, dpp_obP_eq]
  have hA := dpp_zz (NV w)
    (fun j' => [dpp_e w (2 * NV w + 2 * k + b) (2 * j'), dpp_e w (2 * NV w + 2 * k + b) (2 * j' + 1)])
    (fun j' hj' => by
      have h0 := dpp_A_VC w hj' (b := 0) (by omega) hk (b' := b) hb
      have h1 := dpp_A_VC w hj' (b := 1) (by omega) hk (b' := b) hb
      simp only [Nat.add_zero] at h0 h1
      rw [or_comm] at h0 h1
      simp only [dpp_e, h0, h1, if_false])
  have hB := dpp_zz (mC w)
    (fun k' => [dpp_e w (2 * NV w + 2 * k + b) (2 * NV w + 2 * k'),
      dpp_e w (2 * NV w + 2 * k + b) (2 * NV w + 2 * k' + 1)])
    (fun k' hk' => by
      have h0 := dpp_A_CC w hk hb hk' (b' := 0) (by omega)
      have h1 := dpp_A_CC w hk hb hk' (b' := 1) (by omega)
      simp only [Nat.add_zero] at h0 h1
      simp only [dpp_e, h0, h1, if_false])
  rw [hA, hB]
  simp only [List.append_assoc]
  congr 2
  rw [show (clauses w).length = mC w from rfl]
  congr 1
  refine List.flatMap_congr fun k' hk' => List.flatMap_congr fun j' hj' => ?_
  rw [List.mem_range] at hk' hj'
  simp only [dpp_e, dpp_A_CO w hk hb hk' hj' (show 0 < 3 by omega),
    dpp_A_CO w hk hb hk' hj' (show 1 < 3 by omega),
    dpp_A_CO w hk hb hk' hj' (show 2 < 3 by omega), ← dpp_sy_eq, dpp_PC, dpp_cl]
  by_cases e1 : k' = k
  · have e3 : min (k + 2 - k') 4 = 2 := by omega
    simp [e1, e3, dpp_ent]
  · have e3 : min (k + 2 - k') 4 ≠ 2 := by omega
    simp [e1, e3]

theorem dpp_gRow_O {k j δ : ℕ} (hk : k < mC w) (hj : j < NV w) (hδ : δ < 3) :
    gRow w (ob (NV w) (mC w) k j + δ) ++ [sep] =
      dpp_oO (NV w) (sy w k j) δ j (NV w - 1 - j) k (mC w - 1 - k) (clauses w) := by
  rw [dpp_gRow_split, dpp_oO, dpp_tO, dpp_obP_eq]
  have hA := dpp_onehot (NV w) j hj
    [if k = 0 then dpp_ent (dpp_R1 (sy w k j) δ) else zero,
     if mC w - 1 - k = 0 then dpp_ent (dpp_R1 (sy w k j) δ) else zero]
    (fun j' => [dpp_e w (ob (NV w) (mC w) k j + δ) (2 * j'),
      dpp_e w (ob (NV w) (mC w) k j + δ) (2 * j' + 1)])
    (fun j' hj' => by
      have h0 := dpp_A_SO w hj' hk hj hδ
      have h1 := dpp_A_TO w hj' hk hj hδ
      rw [or_comm] at h0 h1
      simp only [dpp_e, h0, h1]
      by_cases e : j' = j
      · subst e
        have e4 : (mC w - 1 - k = 0) ↔ (k + 1 = mC w) := by omega
        simp only [true_and, if_pos rfl, dpp_ite_and, e4]
        split_ifs <;> simp_all
      · simp [e, Ne.symm e])
  have hB := dpp_onehot (mC w) k hk [dpp_ent (dpp_c1 (sy w k j) δ), dpp_ent (dpp_c1 (sy w k j) δ)]
    (fun k' => [dpp_e w (ob (NV w) (mC w) k j + δ) (2 * NV w + 2 * k'),
      dpp_e w (ob (NV w) (mC w) k j + δ) (2 * NV w + 2 * k' + 1)])
    (fun k' hk' => by
      have h0 := dpp_A_CO w hk' (b := 0) (by omega) hk hj hδ
      have h1 := dpp_A_CO w hk' (b := 1) (by omega) hk hj hδ
      simp only [Nat.add_zero] at h0 h1
      rw [or_comm] at h0 h1
      simp only [dpp_e, h0, h1]
      by_cases e : k' = k
      · subst e
        by_cases e1 : δ = 0 <;> simp [e1, dpp_c1, dpp_ent]
      · simp [e, Ne.symm e])
  have hC : ((List.range (mC w)).flatMap fun k' => (List.range (NV w)).flatMap fun j' =>
      [dpp_e w (ob (NV w) (mC w) k j + δ) (ob (NV w) (mC w) k' j' + 0),
       dpp_e w (ob (NV w) (mC w) k j + δ) (ob (NV w) (mC w) k' j' + 1),
       dpp_e w (ob (NV w) (mC w) k j + δ) (ob (NV w) (mC w) k' j' + 2)]) =
      (List.range (mC w)).flatMap fun k' => (List.range (NV w)).flatMap fun j' =>
        dpp_PR (dpp_onP (sy w k j) δ) (dpp_onN (sy w k j) δ) (dpp_cl (k + 2 - k'))
          (decide (j' = j)) (((clauses w).getD k' []).getD j' zero) := by
    refine List.flatMap_congr fun k' hk' => List.flatMap_congr fun j' hj' => ?_
    rw [List.mem_range] at hk' hj'
    simp only [dpp_e, dpp_A_OO w hk hj hδ hk' hj' (show 0 < 3 by omega),
      dpp_A_OO w hk hj hδ hk' hj' (show 1 < 3 by omega),
      dpp_A_OO w hk hj hδ hk' hj' (show 2 < 3 by omega), ← dpp_sy_eq, dpp_PR, dpp_tri, dpp_cl]
    by_cases e1 : k' = k + 1 ∨ k = k' + 1
    · have e3 : min (k + 2 - k') 4 = 1 ∨ min (k + 2 - k') 4 = 3 := by omega
      by_cases e2 : j' = j
      · subst e2
        simp only [e1, e3, true_and, decide_true, and_self, if_true]
        simp [dpp_ent]
      · simp [e2, Ne.symm e2]
    · have e3 : ¬ (min (k + 2 - k') 4 = 1 ∨ min (k + 2 - k') 4 = 3) := by omega
      simp [e1, e3]
  rw [hA, hB, hC, show (clauses w).length = mC w from rfl]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem dpp_pRow_V {j : ℕ} (hj : j < NV w) :
    pRow (nV w) (2 * j) (2 * j + 1) ++ [sep] = dpp_rPV (NV w) (mC w) j := by
  unfold pRow nV dpp_rPV
  rw [dpp_split]
  rw [dpp_onehot (NV w) j hj [pos, pos] _ (fun j' hj' => by
      by_cases e : j' = j
      · subst e; simp
      · simp only [e, if_false]; split_ifs <;> first | rfl | omega)]
  rw [dpp_zz (mC w) _ (fun k' hk' => by split_ifs <;> first | rfl | omega)]
  rw [dpp_zzz (mC w) (NV w) _ (fun k' hk' j' hj' => by
      have := dpp_ob_ge (NV w) (mC w) k' j'
      split_ifs <;> first | rfl | omega)]

theorem dpp_pRow_C {k : ℕ} (hk : k < mC w) :
    pRow (nV w) (2 * NV w + 2 * k) (2 * NV w + 2 * k + 1) ++ [sep] = dpp_rPC (NV w) (mC w) k := by
  unfold pRow nV dpp_rPC
  rw [dpp_split]
  rw [dpp_zz (NV w) _ (fun j' hj' => by split_ifs <;> first | rfl | omega)]
  rw [dpp_onehot (mC w) k hk [pos, pos] _ (fun k' hk' => by
      by_cases e : k' = k
      · subst e; simp
      · simp only [e, if_false]; split_ifs <;> first | rfl | omega)]
  rw [dpp_zzz (mC w) (NV w) _ (fun k' hk' j' hj' => by
      have := dpp_ob_ge (NV w) (mC w) k' j'
      split_ifs <;> first | rfl | omega)]
  simp only [List.append_assoc]

end Rows

theorem dpp_flatten_flatMap {α β : Type} (g : α → List (List β)) :
    ∀ l : List α, (l.flatMap g).flatten = l.flatMap fun x => (g x).flatten
  | [] => rfl
  | a :: l => by simp [dpp_flatten_flatMap g l]

/-- **`dpI w` as printed by the program.** -/
theorem dpp_dpI_eq (w : List SatSym) :
    dpI w = dpp_hdO (NV w) (mC w) ++ dpp_oTL (NV w) (mC w) (clauses w) ++
      dpp_oCL (NV w) (mC w) (clauses w) ++ dpp_itO (NV w) (clauses w) 0 (clauses w) ++
      dpp_oPV (NV w) (mC w) ++ dpp_oPC (NV w) (mC w) := by
  have hH : List.replicate (nV w) zero ++ [sep] = dpp_hdO (NV w) (mC w) := by
    unfold nV dpp_hdO
    rw [List.replicate_add, List.replicate_add, show 3 * (mC w * NV w) = mC w * (3 * NV w) by ring]
  have hG : ((List.range (nV w)).map (gRow w)).flatMap (· ++ [sep]) =
      dpp_oTL (NV w) (mC w) (clauses w) ++ dpp_oCL (NV w) (mC w) (clauses w) ++
        dpp_itO (NV w) (clauses w) 0 (clauses w) := by
    rw [List.flatMap_map, List.flatMap_def]
    unfold nV
    rw [dpp_split, List.flatten_append, List.flatten_append, dpp_flatten_flatMap,
      dpp_flatten_flatMap, dpp_flatten_flatMap]
    congr 1
    congr 1
    · unfold dpp_oTL
      refine List.flatMap_congr fun j hj => ?_
      rw [List.mem_range] at hj
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [dpp_gRow_S w hj, dpp_gRow_T w hj]
    · unfold dpp_oCL
      refine List.flatMap_congr fun k hk => ?_
      rw [List.mem_range] at hk
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      have h0 := dpp_gRow_C w hk (b := 0) (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0, dpp_gRow_C w hk (b := 1) (by omega)]
    · rw [dpp_itO_eq, show (clauses w).length = mC w from rfl]
      refine List.flatMap_congr fun k hk => ?_
      rw [List.mem_range] at hk
      rw [dpp_flatten_flatMap, dpp_oCl]
      refine List.flatMap_congr fun j hj => ?_
      rw [List.mem_range] at hj
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, dpp_oP]
      have h0 := dpp_gRow_O w hk hj (δ := 0) (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0, dpp_gRow_O w hk hj (δ := 1) (by omega), dpp_gRow_O w hk hj (δ := 2) (by omega),
        ← dpp_sy_eq, List.append_assoc]
  have hV : ((List.range (NV w)).map fun j => pRow (nV w) (2 * j) (2 * j + 1)).flatMap
      (· ++ [sep]) = dpp_oPV (NV w) (mC w) := by
    rw [List.flatMap_map, dpp_oPV]
    exact List.flatMap_congr fun j hj => dpp_pRow_V w (List.mem_range.1 hj)
  have hC : ((List.range (mC w)).map fun k =>
      pRow (nV w) (2 * NV w + 2 * k) (2 * NV w + 2 * k + 1)).flatMap (· ++ [sep]) =
      dpp_oPC (NV w) (mC w) := by
    rw [List.flatMap_map, dpp_oPC]
    exact List.flatMap_congr fun k hk => dpp_pRow_C w (List.mem_range.1 hk)
  unfold dpI
  rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append, hH, hG, hV, hC]
  simp only [List.append_assoc]

end Pnp.Karp.DisjPaths
