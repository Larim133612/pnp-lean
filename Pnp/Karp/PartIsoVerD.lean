import Pnp.Karp.PartIsoVerC
import Pnp.Karp.SubIsoVerA
import Pnp.Karp.HamNP

/-!
# PARTITION INTO ISOMORPHIC SUBGRAPHS ∈ NP: what the verifier checks

For `clauses w = hr :: rest`, `h = |hr|`, `G = rest.drop h`, `n = |G|` and the blocks
`B_v = hv_B n y v` of the certificate (`Pnp/Karp/HamNP.lean`), `pix_res_iff`: `pix_res w y`
iff either `h = n = 0`, or `h > 0`, `h ∣ n` and for every class `t` (blocks `t h, …, t h + h - 1`)
and positions `a, a' < h`: the block `B_{t h + a}` has exactly one `true` bit, at a position no
earlier block has, and for `a ≠ a'` with a `pos` pattern entry `(a, a')` the blocks
`B_{t h + a}`, `B_{t h + a'}` are joined by a host edge (`hv_edgeB`).
-/

namespace Pnp.Karp.PartIso

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso

theorem pix_B_drop (n : ℕ) (y : Str) (b j : ℕ) : hv_B n (y.drop (b * n)) j = hv_B n y (b + j) := by
  unfold hv_B; rw [List.drop_drop]; congr 2; ring

theorem pix_inF_iff (G : List (List SatSym)) (n : ℕ) (X Dg : Str) (o : Option (List SatSym))
    (y : Str) : ∀ k j : ℕ,
    pix_inF G n X k (y.drop (j * n)) (Dg.drop j) (o.map (List.drop j)) = true ↔
      ∀ t < k, pix_okE (!(Dg.getD (j + t) false)) G (o.map (List.drop (j + t))) X
        (hv_B n y (j + t)) = true
  | 0, j => by simp [pix_inF]
  | k + 1, j => by
    have e3 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
    rw [pix_inF, Bool.and_eq_true, e3, siv_drop_succ, siv_headD_drop, List.tail_drop,
      siv_map_drop', pix_inF_iff G n X Dg o y k (j + 1)]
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

theorem pix_outF_iff (G : List (List SatSym)) (n h : ℕ) (y : Str) (b : ℕ)
    (rest : List (List SatSym)) : ∀ m i : ℕ,
    pix_outF G n h (y.drop (b * n)) m (y.drop ((b + i) * n)) (hv_Sacc n y (b + i))
        (List.replicate i false ++ [true]) (rest.drop i) = true ↔
      ∀ t < m, hv_permOk (hv_B n y (b + i + t)) (hv_Sacc n y (b + i + t)) = true ∧
        pix_inF G n (hv_B n y (b + i + t)) h (y.drop (b * n))
          (List.replicate (i + t) false ++ [true]) (rest.drop (i + t)).head? = true
  | 0, i => by simp [pix_outF]
  | m + 1, i => by
    have e1 : hv_orV (hv_tk n (y.drop ((b + i) * n))) (hv_Sacc n y (b + i)) =
      hv_Sacc n y (b + (i + 1)) := rfl
    have e2 : false :: (List.replicate i false ++ [true]) = List.replicate (i + 1) false ++ [true] :=
      by simp [List.replicate_succ]
    have e3 : hv_tk n (y.drop ((b + i) * n)) = hv_B n y (b + i) := rfl
    have e4 : (y.drop ((b + i) * n)).drop n = y.drop ((b + (i + 1)) * n) := by
      rw [siv_drop_succ]; congr 2
    rw [pix_outF, Bool.and_eq_true, Bool.and_eq_true, e4, e1, e2, List.tail_drop, e3,
      pix_outF_iff G n h y b rest m (i + 1)]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩ t ht
      rcases t with _ | t
      · exact ⟨by simpa using h0, by simpa using h1⟩
      · have := h t (by omega)
        rwa [show b + (i + 1) + t = b + i + (t + 1) by ring,
          show i + 1 + t = i + (t + 1) by ring] at this
    · intro h
      refine ⟨⟨by simpa using (h 0 (by omega)).1, by simpa using (h 0 (by omega)).2⟩,
        fun t ht => ?_⟩
      have := h (t + 1) (by omega)
      rwa [show b + (i + 1) + t = b + i + (t + 1) by ring,
        show i + 1 + t = i + (t + 1) by ring]

/-- The checks of the class starting at block `k`. -/
def pix_GOk (rest : List (List SatSym)) (n h : ℕ) (y : Str) (k : ℕ) : Prop :=
  ∀ a < h, hv_permOk (hv_B n y (k + a)) (hv_Sacc n y (k + a)) = true ∧
    ∀ a' < h, a ≠ a' → PartTri.ent (rest.take h) a a' = pos →
      hv_edgeB (rest.drop h) (hv_B n y (k + a)) (hv_B n y (k + a')) = true

theorem pix_group_iff (rest : List (List SatSym)) (n h : ℕ) (y : Str) (k : ℕ) :
    pix_outF (rest.drop h) n h (y.drop (k * n)) h (y.drop (k * n)) (hv_Sacc n y k) [true] rest =
      true ↔ pix_GOk rest n h y k := by
  have := pix_outF_iff (rest.drop h) n h y k rest h 0
  simp only [Nat.add_zero, List.replicate_zero, List.nil_append, List.drop_zero,
    Nat.zero_add] at this
  rw [this]
  unfold pix_GOk
  refine forall_congr' fun a => forall_congr' fun ha => and_congr Iff.rfl ?_
  have hin := pix_inF_iff (rest.drop h) n (hv_B n y (k + a)) (List.replicate a false ++ [true])
    (rest.drop a).head? (y.drop (k * n)) h 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at hin
  have e1 : ((rest.drop a).head?).map (List.drop 0) = (rest.drop a).head? := by
    rcases (rest.drop a).head? <;> rfl
  rw [e1] at hin
  rw [hin]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hent : PartTri.ent (rest.take h) a j = (rest.getD a []).getD j zero := by
    unfold PartTri.ent
    congr 1
    simp [List.getD_eq_getElem?_getD, ha]
  rw [pix_B_drop, pix_okE, siv_getD_diag, siv_hd_entry, hent, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_iff, Bool.eq_false_iff,
    ne_eq, siv_isPos_iff]
  constructor
  · rintro (h1 | h1) hne hp
    · exact absurd (h1.elim (fun e => (hne e.symm).elim) (fun e => (e hp).elim)) id
    · exact h1
  · intro H
    by_cases hij : a = j
    · left; left; exact hij.symm
    · by_cases hp : (rest.getD a []).getD j zero = pos
      · right; exact H hij hp
      · left; right; exact hp

theorem pix_Sf_eq (n : ℕ) (y : Str) : ∀ (m k : ℕ),
    pix_Sf n m (y.drop (k * n)) (hv_Sacc n y k) = hv_Sacc n y (k + m)
  | 0, k => rfl
  | m + 1, k => by
    rw [pix_Sf, siv_drop_succ]
    exact (pix_Sf_eq n y m (k + 1)).trans (by rw [show k + 1 + m = k + (m + 1) by ring])

theorem pix_grpF_iff (rest : List (List SatSym)) (n h : ℕ) (hh : 1 ≤ h) (y : Str) :
    ∀ (f m k : ℕ), m ≤ f →
    (pix_grpF (rest.drop h) rest n h f m (y.drop (k * n)) (hv_Sacc n y k) = true ↔
      m % h = 0 ∧ ∀ t, t * h < m → pix_GOk rest n h y (k + t * h))
  | 0, m, k, hm => by
    have : m = 0 := by omega
    subst this; simp [pix_grpF]
  | f + 1, 0, k, _ => by simp [pix_grpF]
  | f + 1, m + 1, k, hm => by
    have ih := pix_grpF_iff rest n h hh y f (m + 1 - h) (k + h) (by omega)
    have e1 : (y.drop (k * n)).drop (h * n) = y.drop ((k + h) * n) := by
      rw [List.drop_drop]; congr 1; ring
    simp only [pix_grpF, Nat.add_one_ne_zero, if_false, Bool.and_eq_true, decide_eq_true_eq,
      e1, pix_Sf_eq, pix_group_iff, ih]
    constructor
    · rintro ⟨⟨hm1, h0⟩, hmod, H⟩
      refine ⟨by rw [Nat.mod_eq_sub_mod hm1]; exact hmod, fun t ht => ?_⟩
      rcases t with _ | t
      · simpa using h0
      · have := H t (by rw [Nat.add_mul] at ht; omega)
        rwa [show k + h + t * h = k + (t + 1) * h by ring] at this
    · rintro ⟨hmod, H⟩
      have hm1 : h ≤ m + 1 := by
        by_contra hc
        rw [Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      refine ⟨⟨hm1, by simpa using H 0 (by omega)⟩, by rw [← Nat.mod_eq_sub_mod hm1]; exact hmod,
        fun t ht => ?_⟩
      have := H (t + 1) (by rw [Nat.add_mul]; omega)
      rwa [show k + h + t * h = k + (t + 1) * h by ring]

theorem pix_res_iff (w : List SatSym) (y : Str) :
    pix_res w y = true ↔ ∃ hr rest, clauses w = hr :: rest ∧
      ((hr.length = 0 ∧ (rest.drop hr.length).length = 0) ∨
        (0 < hr.length ∧ (rest.drop hr.length).length % hr.length = 0 ∧
          ∀ t, t * hr.length < (rest.drop hr.length).length →
            pix_GOk rest (rest.drop hr.length).length hr.length y (t * hr.length))) := by
  unfold pix_res
  rcases hc : clauses w with _ | ⟨hr, rest⟩
  · simp [pix_resR]
  refine Iff.trans ?_ ⟨fun p => ⟨hr, rest, rfl, p⟩, fun ⟨a, b, e, p⟩ => by
    injection e with e1 e2; subst e1 e2; exact p⟩
  simp only [pix_resR]
  by_cases hh : hr.length = 0
  · simp [hh]
  · rw [if_neg hh]
    have := pix_grpF_iff rest (rest.drop hr.length).length hr.length (by omega) y
      (rest.drop hr.length).length (rest.drop hr.length).length 0 le_rfl
    simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add] at this
    rw [show List.replicate (rest.drop hr.length).length false =
      hv_Sacc (rest.drop hr.length).length y 0 from rfl, this]
    constructor
    · intro p; exact Or.inr ⟨by omega, p⟩
    · rintro (⟨h1, _⟩ | ⟨_, p⟩)
      · exact absurd h1 hh
      · exact p

end Pnp.Karp.PartIso
