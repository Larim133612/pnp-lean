import Pnp.Karp.ConnDSVerB
import Pnp.Karp.MinEqDiVerD

/-!
# CONNECTED DOMINATING SET ∈ NP: what the verifier checks

* `cdv_rstep_getD`, `cdv_first_getD`: the restricted layers and the start vector;
* `cdv_sound`: the reached set `Rch` (from a single start vertex, inside the mask `P`) is
  connected through itself; if its closed neighbourhood is everything, it is a connected
  dominating set of size `≤ |P|`;
* `cdv_reach`: conversely, for a connected set `D = P`, `n` restricted rounds from the first
  vertex of `D` reach all of `D` (shortest walks, `MinEqDi.mdv_simple`);
* `cdv_lang_iff`: `CDSLang w ↔ ∃ y, |y| ≤ |w|² ∧ cdv_vres w y`.
-/

namespace Pnp.Karp.ConnDS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.HittingSet Pnp.Karp.DomSet Pnp.Karp.KCenter

/-! ## Bits -/

theorem cdv_zip_getD : ∀ (A B : Str) (v : ℕ),
    (List.zipWith (· && ·) A B).getD v false = (A.getD v false && B.getD v false)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: A, b :: B, 0 => by simp
  | a :: A, b :: B, v + 1 => by
    rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
    exact cdv_zip_getD A B v

theorem cdv_rstep_getD (rows : List (List SatSym)) (P V : Str) (v : ℕ) :
    (cdv_rstep rows P V).getD v false = true ↔
      (kcv_step rows V).getD v false = true ∧ P.getD v false = true := by
  rw [cdv_rstep, cdv_zip_getD, Bool.and_eq_true]

theorem cdv_first_getD : ∀ (f : Bool) (X : Str) (i : ℕ),
    (cdv_first f X).getD i false = true →
      X.getD i false = true ∧ f = false ∧ ∀ j < i, X.getD j false = false
  | _, [], i, h => by simp [cdv_first] at h
  | f, x :: X, 0, h => by
    simp only [cdv_first, List.getD_cons_zero, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨by simpa using h.1, h.2, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | f, x :: X, i + 1, h => by
    simp only [cdv_first, List.getD_cons_succ] at h
    obtain ⟨h1, h2, h3⟩ := cdv_first_getD _ X i h
    simp only [Bool.or_eq_false_iff] at h2
    refine ⟨by simpa using h1, h2.1, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h2.2
    · simpa using h3 j (by omega)

theorem cdv_first_exists : ∀ (X : Str) (i : ℕ), X.getD i false = true →
    ∃ j, (cdv_first false X).getD j false = true
  | [], i, h => by simp at h
  | x :: X, i, h => by
    cases x
    · rcases i with _ | i
      · simp at h
      · obtain ⟨j, hj⟩ := cdv_first_exists X i (by simpa using h)
        exact ⟨j + 1, by simpa [cdv_first] using hj⟩
    · exact ⟨0, by simp [cdv_first]⟩

theorem cdv_rit_succ (rows : List (List SatSym)) (P : Str) : ∀ (t : ℕ) (V : Str),
    cdv_rit rows P (t + 1) V = cdv_rstep rows P (cdv_rit rows P t V)
  | 0, _ => rfl
  | t + 1, V => cdv_rit_succ rows P t (cdv_rstep rows P V)

/-! ## Walks inside a set -/

/-- Adjacency inside the vector `W`. -/
def cdv_rel (rows : List (List SatSym)) (W : Str) (a b : ℕ) : Prop :=
  dAdj rows a b ∧ W.getD a false = true ∧ W.getD b false = true

theorem cdv_rel_mono {rows : List (List SatSym)} {W W' : Str}
    (h : ∀ v, W.getD v false = true → W'.getD v false = true) {a b : ℕ} :
    Relation.ReflTransGen (cdv_rel rows W) a b → Relation.ReflTransGen (cdv_rel rows W') a b :=
  Relation.ReflTransGen.mono fun x y hxy => ⟨hxy.1, h _ hxy.2.1, h _ hxy.2.2⟩

theorem cdv_rel_symm {rows : List (List SatSym)} {W : Str} {a b : ℕ}
    (h : Relation.ReflTransGen (cdv_rel rows W) a b) :
    Relation.ReflTransGen (cdv_rel rows W) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih

theorem cdv_walk_of_rel {rows : List (List SatSym)} {W : Str} {a b : ℕ}
    (h : Relation.ReflTransGen (cdv_rel rows W) a b) (ha : W.getD a false = true) :
    ∃ p : List ℕ, p.head? = some a ∧ p.getLast? = some b ∧
      (∀ x ∈ p, W.getD x false = true) ∧ p.IsChain (dAdj rows) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], rfl, rfl, by simpa using ha, List.isChain_singleton _⟩
  | @head x c hxc _ ih =>
    obtain ⟨p, h1, h2, h3, h4⟩ := ih hxc.2.2
    rcases p with _ | ⟨c', p⟩
    · simp at h1
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    refine ⟨x :: c' :: p, rfl, by rw [List.getLast?_cons_cons]; exact h2, ?_,
      List.isChain_cons_cons.2 ⟨hxc.1, h4⟩⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hxc.2.1
    · exact h3 y hy

theorem cdv_rel_of_walk {rows : List (List SatSym)} {W : Str} :
    ∀ (p : List ℕ) (a b : ℕ), p.head? = some a → p.getLast? = some b →
      (∀ x ∈ p, W.getD x false = true) → p.IsChain (dAdj rows) →
      Relation.ReflTransGen (cdv_rel rows W) a b
  | [], _, _, h1, _, _, _ => by simp at h1
  | [x], a, b, h1, h2, _, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1; subst h2; exact .refl
  | x :: c :: p, a, b, h1, h2, h3, h4 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    obtain ⟨hxc, h4⟩ := List.isChain_cons_cons.1 h4
    have ih := cdv_rel_of_walk (c :: p) c b rfl (by rwa [List.getLast?_cons_cons] at h2)
      (fun y hy => h3 y (List.mem_cons_of_mem _ hy)) h4
    exact Relation.ReflTransGen.head ⟨hxc, h3 _ (by simp), h3 _ (by simp)⟩ ih

/-! ## Soundness -/

/-- The invariant of the restricted layers: inside `P`, and every vertex is joined to `s`
inside the layer. -/
def cdv_inv (rows : List (List SatSym)) (P : Str) (s : ℕ) (V : Str) : Prop :=
  V.length = rows.length ∧ (∀ v, V.getD v false = true → P.getD v false = true) ∧
    ∀ v, V.getD v false = true → Relation.ReflTransGen (cdv_rel rows V) s v

theorem cdv_sub_step (rows : List (List SatSym)) (P V : Str) (hV : V.length = rows.length)
    (hVP : ∀ v, V.getD v false = true → P.getD v false = true) (v : ℕ)
    (h : V.getD v false = true) : (cdv_rstep rows P V).getD v false = true := by
  rw [cdv_rstep_getD, kcv_step_getD _ _ hV]
  exact ⟨⟨hV ▸ kcv_lt_of_getD h, Or.inl h⟩, hVP v h⟩

theorem cdv_inv_step (rows : List (List SatSym)) (P : Str) (hP : P.length = rows.length)
    (s : ℕ) (V : Str) (h : cdv_inv rows P s V) : cdv_inv rows P s (cdv_rstep rows P V) := by
  obtain ⟨hV, hVP, hc⟩ := h
  have hsub := cdv_sub_step rows P V hV hVP
  refine ⟨cdv_rstep_length rows P V hP, fun v hv => ((cdv_rstep_getD _ _ _ _).1 hv).2,
    fun v hv => ?_⟩
  have hv' := hv
  rw [cdv_rstep_getD, kcv_step_getD _ _ hV] at hv'
  obtain ⟨⟨-, hv1 | ⟨u, hu, hadj⟩⟩, -⟩ := hv'
  · exact cdv_rel_mono hsub (hc v hv1)
  · exact Relation.ReflTransGen.tail (cdv_rel_mono hsub (hc u hu)) ⟨hadj, hsub u hu, hv⟩

theorem cdv_inv_rit (rows : List (List SatSym)) (P : Str) (hP : P.length = rows.length)
    (s : ℕ) : ∀ (t : ℕ) (V : Str), cdv_inv rows P s V → cdv_inv rows P s (cdv_rit rows P t V)
  | 0, _, h => h
  | t + 1, V, h => cdv_inv_rit rows P hP s t _ (cdv_inv_step rows P hP s V h)

theorem cdv_inv_first (rows : List (List SatSym)) (P : Str) (hP : P.length = rows.length) :
    ∃ s, cdv_inv rows P s (cdv_first false P) := by
  have hl : (cdv_first false P).length = rows.length := by rw [cdv_first_length, hP]
  by_cases hex : ∃ s, (cdv_first false P).getD s false = true
  · obtain ⟨s, hs⟩ := hex
    refine ⟨s, hl, fun v hv => (cdv_first_getD _ _ _ hv).1, fun v hv => ?_⟩
    have : v = s := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := (cdv_first_getD _ _ _ hs).2.2 v h
        rw [(cdv_first_getD _ _ _ hv).1] at this; exact Bool.noConfusion this
      · have := (cdv_first_getD _ _ _ hv).2.2 s h
        rw [(cdv_first_getD _ _ _ hs).1] at this; exact Bool.noConfusion this
    subst this; exact .refl
  · push Not at hex
    exact ⟨0, hl, fun v hv => by simp_all, fun v hv => by simp_all⟩

/-! ## Completeness -/

theorem cdv_rit_subP (rows : List (List SatSym)) (P : Str) (hP : P.length = rows.length) :
    ∀ (t : ℕ) (V : Str), V.length = rows.length →
      (∀ v, V.getD v false = true → P.getD v false = true) →
      (cdv_rit rows P t V).length = rows.length ∧
        ∀ v, (cdv_rit rows P t V).getD v false = true → P.getD v false = true
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | t + 1, V, _, _ => cdv_rit_subP rows P hP t _ (cdv_rstep_length rows P V hP)
      (fun v hv => ((cdv_rstep_getD _ _ _ _).1 hv).2)

theorem cdv_rit_mono (rows : List (List SatSym)) (P : Str) (hP : P.length = rows.length)
    (V : Str) (hV : V.length = rows.length)
    (hVP : ∀ v, V.getD v false = true → P.getD v false = true) (t : ℕ) :
    ∀ (d v : ℕ), (cdv_rit rows P t V).getD v false = true →
      (cdv_rit rows P (t + d) V).getD v false = true
  | 0, _, h => h
  | d + 1, v, h => by
    have ih := cdv_rit_mono rows P hP V hV hVP t d v h
    obtain ⟨h1, h2⟩ := cdv_rit_subP rows P hP (t + d) V hV hVP
    rw [← Nat.add_assoc, cdv_rit_succ]
    exact cdv_sub_step rows P _ h1 h2 v ih

/-- Along a simple path from the start vertex inside `P`, the `i`-th vertex is in layer `i`. -/
theorem cdv_path_layer (rows : List (List SatSym)) (P : Str) (hP : P.length = rows.length)
    (V : Str) (hV : V.length = rows.length)
    (hVP : ∀ v, V.getD v false = true → P.getD v false = true) (σ : List ℕ)
    (h0 : V.getD (σ.getD 0 0) false = true)
    (hσ : ∀ i, i + 1 < σ.length → dAdj rows (σ.getD i 0) (σ.getD (i + 1) 0) ∧
      P.getD (σ.getD (i + 1) 0) false = true ∧ σ.getD (i + 1) 0 < rows.length) :
    ∀ i, i < σ.length → (cdv_rit rows P i V).getD (σ.getD i 0) false = true
  | 0, _ => h0
  | i + 1, hi => by
    have ih := cdv_path_layer rows P hP V hV hVP σ h0 hσ i (by omega)
    obtain ⟨h1, h2⟩ := cdv_rit_subP rows P hP i V hV hVP
    obtain ⟨ha, hp, hlt⟩ := hσ i hi
    rw [cdv_rit_succ, cdv_rstep_getD, kcv_step_getD _ _ h1]
    exact ⟨⟨hlt, Or.inr ⟨_, ih, ha⟩⟩, hp⟩

end Pnp.Karp.ConnDS
