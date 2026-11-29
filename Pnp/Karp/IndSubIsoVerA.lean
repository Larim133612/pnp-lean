import Pnp.Karp.IndSubIsoVerB
import Pnp.Karp.SubIsoVerA

/-!
# INDUCED SUBGRAPH ISOMORPHISM ∈ NP: what the verifier checks

As `Pnp/Karp/SubIsoVerA.lean`: `isv_res_iff`: `isv_res w y` iff for every `i < h` the block
`B_i` has exactly one `true` bit, at a position no earlier block has, and for all `j < h`,
`j ≠ i`, the entry `(i, j)` of the pattern is `pos` iff the host graph has a `pos` entry from
the bit of `B_i` to the bit of `B_j`.
-/

namespace Pnp.Karp.IndSubIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem isv_inF_iff (G : List (List SatSym)) (n : ℕ) (X Dg : Str) (o : Option (List SatSym))
    (y : Str) : ∀ k j : ℕ,
    isv_inF G n X k (y.drop (j * n)) (Dg.drop j) (o.map (List.drop j)) = true ↔
      ∀ t < k, isv_okE (!(Dg.getD (j + t) false)) G (o.map (List.drop (j + t))) X
        (hv_B n y (j + t)) = true
  | 0, j => by simp [isv_inF]
  | k + 1, j => by
    have e3 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
    rw [isv_inF, Bool.and_eq_true, e3, siv_drop_succ, siv_headD_drop, List.tail_drop, siv_map_drop',
      isv_inF_iff G n X Dg o y k (j + 1)]
    constructor
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · simpa using h0
      · have := h t (by omega)
        rwa [show j + 1 + t = j + (t + 1) by ring] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show j + 1 + t = j + (t + 1) by ring]

theorem isv_outF_iff (G : List (List SatSym)) (n h : ℕ) (y : Str) (rest : List (List SatSym)) :
    ∀ m i : ℕ,
    isv_outF G n h y m (y.drop (i * n)) (hv_Sacc n y i) (List.replicate i false ++ [true])
        (rest.drop i) = true ↔
      ∀ t < m, hv_permOk (hv_B n y (i + t)) (hv_Sacc n y (i + t)) = true ∧
        isv_inF G n (hv_B n y (i + t)) h y (List.replicate (i + t) false ++ [true])
          (rest.drop (i + t)).head? = true
  | 0, i => by simp [isv_outF]
  | m + 1, i => by
    have e1 : hv_orV (hv_tk n (y.drop (i * n))) (hv_Sacc n y i) = hv_Sacc n y (i + 1) := rfl
    have e2 : false :: (List.replicate i false ++ [true]) = List.replicate (i + 1) false ++ [true] :=
      by simp [List.replicate_succ]
    have e3 : hv_tk n (y.drop (i * n)) = hv_B n y i := rfl
    rw [isv_outF, Bool.and_eq_true, Bool.and_eq_true, siv_drop_succ, e1, e2, List.tail_drop, e3,
      isv_outF_iff G n h y rest m (i + 1)]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩ t ht
      rcases t with _ | t
      · exact ⟨by simpa using h0, by simpa using h1⟩
      · have := h t (by omega)
        rwa [show i + 1 + t = i + (t + 1) by ring] at this
    · intro h
      refine ⟨⟨by simpa using (h 0 (by omega)).1, by simpa using (h 0 (by omega)).2⟩,
        fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show i + 1 + t = i + (t + 1) by ring]

theorem isv_res_iff (w : List SatSym) (y : Str) :
    isv_res w y = true ↔ ∃ hr rest, clauses w = hr :: rest ∧
      ∀ i < hr.length,
        hv_permOk (hv_B (rest.drop hr.length).length y i)
          (hv_Sacc (rest.drop hr.length).length y i) = true ∧
        ∀ j < hr.length, i ≠ j → (SubIso.ent (rest.take hr.length) i j = pos ↔
          hv_goS (hv_B (rest.drop hr.length).length y j) (rest.drop hr.length)
            (hv_B (rest.drop hr.length).length y i) = true) := by
  unfold isv_res
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · simp [isv_resR]
  refine Iff.trans ?_ ⟨fun p => ⟨hr, rest, rfl, p⟩, fun ⟨a, b, e, p⟩ => by
    injection e with e1 e2; subst e1 e2; exact p⟩
  simp only [isv_resR]
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  have := isv_outF_iff G n h y rest h 0
  simp only [Nat.zero_mul, List.drop_zero, List.replicate_zero, List.nil_append,
    Nat.zero_add] at this
  have e0 : hv_Sacc n y 0 = List.replicate n false := rfl
  rw [e0] at this
  rw [this]
  refine forall_congr' fun i => forall_congr' fun hi => and_congr Iff.rfl ?_
  have hin := isv_inF_iff G n (hv_B n y i) (List.replicate i false ++ [true])
    (rest.drop i).head? y h 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at hin
  have e1 : ((rest.drop i).head?).map (List.drop 0) = (rest.drop i).head? := by
    rcases (rest.drop i).head? <;> rfl
  rw [e1] at hin
  rw [hin]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hent : SubIso.ent (rest.take h) i j = (rest.getD i []).getD j zero := by
    unfold SubIso.ent
    congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
  rw [isv_okE, siv_getD_diag, siv_hd_entry, hent, ← siv_isPos_iff]
  by_cases hij : i = j
  · subst hij; simp
  · have : decide (j = i) = false := by simp [Ne.symm hij]
    rw [this]
    simp only [Bool.not_false, Bool.true_or, ne_eq, hij, not_false_eq_true, forall_const]
    cases isPos ((rest.getD i []).getD j zero) <;> cases hv_goS (hv_B n y j) G (hv_B n y i) <;>
      simp

end Pnp.Karp.IndSubIso
