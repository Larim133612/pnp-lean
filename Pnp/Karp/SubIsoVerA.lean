import Pnp.Karp.SubIsoVer

/-!
# SUBGRAPH ISOMORPHISM ∈ NP: what the verifier checks

For `clauses w = hr :: rest`, `h = |hr|`, `G = rest.drop h`, `n = |G|`, and the blocks
`B_i = hv_B n y i` of the certificate (`Pnp/Karp/HamNP.lean`):

* `siv_res_iff`: `siv_res w y` iff for every `i < h` the block `B_i` has exactly one `true` bit,
  at a position no earlier block has, and for all `j < h`, `j ≠ i`, with a `pos` entry `(i, j)`
  of the pattern, the host graph has a `pos` entry from the bit of `B_i` to the bit of `B_j`.
-/

namespace Pnp.Karp.SubIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

theorem siv_drop_succ (n : ℕ) (y : Str) (j : ℕ) :
    (y.drop (j * n)).drop n = y.drop ((j + 1) * n) := by
  rw [List.drop_drop]; congr 1; ring

theorem siv_headD_drop {α : Type} (l : List α) (d : α) (j : ℕ) :
    (l.drop j).headD d = l.getD j d := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih => cases j <;> simp_all

theorem siv_map_drop' (o : Option (List SatSym)) (j : ℕ) :
    (o.map (List.drop j)).map List.tail = o.map (List.drop (j + 1)) := by
  rcases o with _ | o
  · rfl
  · simp [List.tail_drop]

theorem siv_inF_iff (G : List (List SatSym)) (n : ℕ) (X Dg : Str) (o : Option (List SatSym))
    (y : Str) : ∀ k j : ℕ,
    siv_inF G n X k (y.drop (j * n)) (Dg.drop j) (o.map (List.drop j)) = true ↔
      ∀ t < k, siv_okE (!(Dg.getD (j + t) false)) G (o.map (List.drop (j + t))) X
        (hv_B n y (j + t)) = true
  | 0, j => by simp [siv_inF]
  | k + 1, j => by
    have e3 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
    rw [siv_inF, Bool.and_eq_true, e3, siv_drop_succ, siv_headD_drop, List.tail_drop, siv_map_drop',
      siv_inF_iff G n X Dg o y k (j + 1)]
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

theorem siv_outF_iff (G : List (List SatSym)) (n h : ℕ) (y : Str) (rest : List (List SatSym)) :
    ∀ m i : ℕ,
    siv_outF G n h y m (y.drop (i * n)) (hv_Sacc n y i) (List.replicate i false ++ [true])
        (rest.drop i) = true ↔
      ∀ t < m, hv_permOk (hv_B n y (i + t)) (hv_Sacc n y (i + t)) = true ∧
        siv_inF G n (hv_B n y (i + t)) h y (List.replicate (i + t) false ++ [true])
          (rest.drop (i + t)).head? = true
  | 0, i => by simp [siv_outF]
  | m + 1, i => by
    have e1 : hv_orV (hv_tk n (y.drop (i * n))) (hv_Sacc n y i) = hv_Sacc n y (i + 1) := rfl
    have e2 : false :: (List.replicate i false ++ [true]) = List.replicate (i + 1) false ++ [true] :=
      by simp [List.replicate_succ]
    have e3 : hv_tk n (y.drop (i * n)) = hv_B n y i := rfl
    rw [siv_outF, Bool.and_eq_true, Bool.and_eq_true, siv_drop_succ, e1, e2, List.tail_drop, e3,
      siv_outF_iff G n h y rest m (i + 1)]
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

theorem siv_isPos_iff (x : SatSym) : isPos x = true ↔ x = pos := by
  cases x <;> simp [isPos]

theorem siv_getD_diag (i j : ℕ) :
    (List.replicate i false ++ [true]).getD j false = decide (j = i) := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h, show j ≠ i by omega]
  · rw [List.getD_append_right _ _ _ _ (by simp)]; simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [show j ≠ i by omega, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem siv_hd_entry (rest : List (List SatSym)) (i j : ℕ) :
    siv_hd (((rest.drop i).head?).map (List.drop j)) = (rest.getD i []).getD j zero := by
  rcases h : (rest.drop i).head? with _ | r
  · have : rest.length ≤ i := by
      rw [List.head?_eq_none_iff, List.drop_eq_nil_iff] at h; exact h
    simp [siv_hd, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]
  · have : rest.getD i [] = r := by
      rw [List.head?_drop] at h
      simp [List.getD_eq_getElem?_getD, h]
    simp only [siv_hd, Option.map_some, siv_headD_drop]; rw [this]

theorem siv_res_iff (w : List SatSym) (y : Str) :
    siv_res w y = true ↔ ∃ hr rest, clauses w = hr :: rest ∧
      ∀ i < hr.length,
        hv_permOk (hv_B (rest.drop hr.length).length y i)
          (hv_Sacc (rest.drop hr.length).length y i) = true ∧
        ∀ j < hr.length, i ≠ j → ent (rest.take hr.length) i j = pos →
          hv_goS (hv_B (rest.drop hr.length).length y j) (rest.drop hr.length)
            (hv_B (rest.drop hr.length).length y i) = true := by
  unfold siv_res
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · simp [siv_resR]
  refine Iff.trans ?_ ⟨fun p => ⟨hr, rest, rfl, p⟩, fun ⟨a, b, e, p⟩ => by
    injection e with e1 e2; subst e1 e2; exact p⟩
  simp only [siv_resR]
  set h := hr.length
  set G := rest.drop h
  set n := G.length
  have := siv_outF_iff G n h y rest h 0
  simp only [Nat.zero_mul, List.drop_zero, List.replicate_zero, List.nil_append,
    Nat.zero_add] at this
  have e0 : hv_Sacc n y 0 = List.replicate n false := rfl
  rw [e0] at this
  rw [this]
  refine forall_congr' fun i => forall_congr' fun hi => and_congr Iff.rfl ?_
  have hin := siv_inF_iff G n (hv_B n y i) (List.replicate i false ++ [true])
    (rest.drop i).head? y h 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at hin
  have e1 : ((rest.drop i).head?).map (List.drop 0) = (rest.drop i).head? := by
    rcases (rest.drop i).head? <;> rfl
  rw [e1] at hin
  rw [hin]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hent : ent (rest.take h) i j = (rest.getD i []).getD j zero := by
    unfold ent
    congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
  rw [siv_okE, siv_getD_diag, siv_hd_entry, hent, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_iff, Bool.eq_false_iff,
    ne_eq, siv_isPos_iff]
  constructor
  · rintro (h1 | h1) hne hp
    · exact absurd (h1.elim (fun e => (hne e.symm).elim) (fun e => (e hp).elim)) id
    · exact h1
  · intro H
    by_cases hij : i = j
    · left; left; exact hij.symm
    · by_cases hp : (rest.getD i []).getD j zero = pos
      · right; exact H hij hp
      · left; right; exact hp

end Pnp.Karp.SubIso
