import Pnp.Karp.RPPVerC
import Pnp.Karp.HamNP

/-!
# RURAL POSTMAN (unit lengths) ∈ NP (official definition)

The checking relation is `rv_vres w y = true` (`Pnp/Karp/RPPVerC.lean`).  With
`clauses w = br :: M`, `n = |M|`, the certificate is `B_0 (1 B_1) … (1 B_{L-1}) 0` with one-hot
blocks of `n` bits (the walk `σ`).  `rv_mainF_iff` characterizes the main loop: the verifier
accepts iff the blocks are one-hot, there are at most `|br|` of them, consecutive vertices
(cyclically) are distinct and joined by an edge entry, and every `pos` entry `(u, v)`, `u ≠ v`,
`u, v < n`, of `M` is covered by some step (the diagonal is rewritten first, and each step
rewrites the entries it covers, `pos ↦ neg`, which keeps the edges).

* `rppLang_iff`: `RPPLang w ↔ ∃ y, |y| ≤ |w|^2 ∧ rv_vres w y`;
* `rpp_in_np`: `RPPLang ∈ NP`, via `rv_exec_ver` and `Pnp.TM2Hom.inPolynomialTime_of_code`.
-/

namespace Pnp.Karp.RPP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.HamComp

/-! ## One-hot vectors -/

/-- `X` is the one-hot vector of `a`. -/
def rv_OH (X : Str) (a : ℕ) : Prop := ∀ v, X.getD v false = decide (v = a)

theorem rv_OH_unique {X : Str} {a b : ℕ} (ha : rv_OH X a) (hb : rv_OH X b) : a = b := by
  have h := ha b; rw [hb b] at h; simpa [eq_comm] using h

theorem rv_OH_lt {X : Str} {a : ℕ} (h : rv_OH X a) : a < X.length := by
  by_contra hc
  have := h a
  rw [List.getD_eq_default _ _ (by omega)] at this
  simp at this

theorem rv_getD_rep (a u : ℕ) :
    (List.replicate a false ++ [true]).getD u false = decide (u = a) := by
  rcases lt_trichotomy u a with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_replicate _ h]; simp; omega
  · rw [List.getD_append_right _ _ _ _ (by simp)]; simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp; omega

/-- The one-hot block of `a` (`n` bits). -/
def rv_oh (n a : ℕ) : Str := hv_tk n (List.replicate a false ++ [true])

theorem rv_OH_oh (n a : ℕ) (ha : a < n) : rv_OH (rv_oh n a) a := by
  intro v
  rw [rv_oh, hv_getD_tk, rv_getD_rep]
  by_cases hv : v = a
  · subst hv; simp [ha]
  · simp [hv]

theorem rv_tk_append : ∀ (k : ℕ) (L R : Str), L.length = k → hv_tk k (L ++ R) = L
  | 0, [], _, _ => rfl
  | k + 1, x :: L, R, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [hv_tk, rv_tk_append k L R h]

theorem rv_OH_X {X : Str} {a v : ℕ} (h : rv_OH X a) : X.getD v false = true ↔ v = a := by
  rw [h v]; simp

/-! ## Entries -/

theorem rv_isE_iff (x : SatSym) : rv_isE x = true ↔ x = pos ∨ x = neg := by
  cases x <;> simp [rv_isE]

theorem rv_isE_sym (g c : Bool) (x : SatSym) : rv_isE (rv_sym g c x) = rv_isE x := by
  unfold rv_sym; split_ifs with h
  · cases x <;> simp_all [isPos, rv_isE]
  · rfl

theorem rv_sym_pos (g c : Bool) (x : SatSym) :
    rv_sym g c x = pos ↔ x = pos ∧ ¬ (g = true ∧ c = true) := by
  unfold rv_sym
  cases g <;> cases c <;> cases x <;> simp [isPos]

theorem rv_rwR_getD : ∀ (r : List SatSym) (C : Str) (g : Bool) (v : ℕ),
    (rv_rwR r C g).getD v zero = rv_sym g (C.getD v false) (r.getD v zero)
  | [], C, g, v => by simp [rv_rwR, rv_sym, isPos]
  | x :: r, C, g, 0 => by cases C <;> simp [rv_rwR]
  | x :: r, C, g, v + 1 => by
    simp only [rv_rwR, List.getD_cons_succ, rv_rwR_getD r C.tail g v, hv_getD_tail]

theorem rv_rw_ent (C : Str) : ∀ (W : List (List SatSym)) (RF : Str) (u v : ℕ),
    RPP.ent (rv_rw C W RF) u v = rv_sym (RF.getD u false) (C.getD v false) (RPP.ent W u v)
  | [], RF, u, v => by simp [rv_rw, RPP.ent, rv_sym, isPos]
  | r :: W, RF, 0, v => by
    simp only [rv_rw, RPP.ent, List.getD_cons_zero, rv_rwR_getD]
    cases RF <;> rfl
  | r :: W, RF, u + 1, v => by
    have := rv_rw_ent C W RF.tail u v
    simp only [RPP.ent] at this ⊢
    simp only [rv_rw, List.getD_cons_succ, this, hv_getD_tail]

theorem rv_hitR_iff : ∀ (r : List SatSym) (C : Str) (g : Bool),
    rv_hitR r C g = true ↔ g = true ∧ ∃ v, C.getD v false = true ∧ rv_isE (r.getD v zero) = true
  | [], C, g => by simp [rv_hitR, rv_isE]
  | x :: r, C, g => by
    rw [rv_hitR, Bool.or_eq_true, rv_hitR_iff r C.tail g]
    constructor
    · rintro (h | ⟨hg, v, h1, h2⟩)
      · simp only [Bool.and_eq_true] at h
        refine ⟨h.1.1, 0, ?_, by simpa using h.2⟩
        cases C <;> simp_all
      · exact ⟨hg, v + 1, by rwa [hv_getD_tail] at h1, by simpa using h2⟩
    · rintro ⟨hg, v, h1, h2⟩
      rcases v with _ | v
      · left
        simp only [List.getD_cons_zero] at h2
        cases C <;> simp_all
      · right; exact ⟨hg, v, by rwa [hv_getD_tail], by simpa using h2⟩

theorem rv_hit_iff (C : Str) : ∀ (W : List (List SatSym)) (RF : Str),
    rv_hit C W RF = true ↔ ∃ u v, RF.getD u false = true ∧ C.getD v false = true ∧
      rv_isE (RPP.ent W u v) = true
  | [], RF => by simp [rv_hit, RPP.ent, rv_isE]
  | r :: W, RF => by
    rw [rv_hit, Bool.or_eq_true, rv_hit_iff C W RF.tail, rv_hitR_iff]
    constructor
    · rintro (⟨h1, v, h2, h3⟩ | ⟨u, v, h1, h2, h3⟩)
      · exact ⟨0, v, by cases RF <;> simp_all, h2, by simpa [RPP.ent] using h3⟩
      · exact ⟨u + 1, v, by rwa [hv_getD_tail] at h1, h2, by simpa [RPP.ent] using h3⟩
    · rintro ⟨u, v, h1, h2, h3⟩
      rcases u with _ | u
      · left; exact ⟨by cases RF <;> simp_all, v, h2, by simpa [RPP.ent] using h3⟩
      · right; exact ⟨u, v, by rwa [hv_getD_tail], h2, by simpa [RPP.ent] using h3⟩

theorem rv_E_rw (C : Str) (W : List (List SatSym)) (RF : Str) (u v : ℕ) :
    rv_isE (RPP.ent (rv_rw C W RF) u v) = rv_isE (RPP.ent W u v) := by
  rw [rv_rw_ent, rv_isE_sym]

theorem rv_E_dgF : ∀ (k : ℕ) (X : Str) (W : List (List SatSym)) (u v : ℕ),
    rv_isE (RPP.ent (rv_dgF k X W) u v) = rv_isE (RPP.ent W u v)
  | 0, _, _, _, _ => rfl
  | k + 1, X, W, u, v => by rw [rv_dgF, rv_E_dgF k, rv_E_rw]

theorem rv_P_dgF : ∀ (k a : ℕ) (W : List (List SatSym)) (u v : ℕ),
    RPP.ent (rv_dgF k (List.replicate a false ++ [true]) W) u v = pos ↔
      RPP.ent W u v = pos ∧ ¬ (u = v ∧ a ≤ u ∧ u < a + k)
  | 0, a, W, u, v => by simp [rv_dgF]
  | k + 1, a, W, u, v => by
    rw [rv_dgF, show false :: (List.replicate a false ++ [true]) =
      List.replicate (a + 1) false ++ [true] by simp [List.replicate_succ], rv_P_dgF k (a + 1),
      rv_rw_ent, rv_sym_pos, rv_getD_rep, rv_getD_rep]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun ⟨e1, e2, e3⟩ => by
        rcases Nat.eq_or_lt_of_le e2 with e | e
        · exact h2 ⟨e.symm, by omega⟩
        · exact h3 ⟨e1, by omega, by omega⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun ⟨e1, e2⟩ => h2 ⟨by omega, by omega, by omega⟩⟩,
        fun ⟨e1, e2, e3⟩ => h2 ⟨e1, by omega, by omega⟩⟩

theorem rv_E_stW (W : List (List SatSym)) (X Y : Str) (u v : ℕ) :
    rv_isE (RPP.ent (rv_stW W X Y) u v) = rv_isE (RPP.ent W u v) := by
  rw [rv_stW, rv_E_rw, rv_E_rw]

theorem rv_P_stW (W : List (List SatSym)) {X Y : Str} {a b : ℕ} (hX : rv_OH X a)
    (hY : rv_OH Y b) (u v : ℕ) :
    RPP.ent (rv_stW W X Y) u v = pos ↔
      RPP.ent W u v = pos ∧ ¬ (u = a ∧ v = b) ∧ ¬ (u = b ∧ v = a) := by
  rw [rv_stW, rv_rw_ent, rv_sym_pos, rv_rw_ent, rv_sym_pos, hX u, hY v, hX v, hY u]
  simp only [decide_eq_true_eq]
  tauto

theorem rv_okS_iff (W : List (List SatSym)) (X S : Str) {Y : Str} {b : ℕ} (hY : rv_OH Y b) :
    rv_okS W X S Y = true ↔ ∃ a, rv_OH X a ∧ S.getD a false = false ∧
      (rv_isE (RPP.ent W a b) = true ∨ rv_isE (RPP.ent W b a) = true) := by
  rw [rv_okS, Bool.and_eq_true, hv_permOk_iff, Bool.or_eq_true, rv_hit_iff, rv_hit_iff]
  constructor
  · rintro ⟨⟨a, hXa, hSa⟩, h⟩
    refine ⟨a, hXa, hSa, ?_⟩
    rcases h with ⟨u, v, h1, h2, h3⟩ | ⟨u, v, h1, h2, h3⟩
    · rw [rv_OH_X hXa] at h1; rw [rv_OH_X hY] at h2; subst h1 h2; exact Or.inl h3
    · rw [rv_OH_X hY] at h1; rw [rv_OH_X hXa] at h2; subst h1 h2
      rw [rv_E_rw] at h3; exact Or.inr h3
  · rintro ⟨a, hXa, hSa, h⟩
    refine ⟨⟨a, hXa, hSa⟩, ?_⟩
    rcases h with h | h
    · exact Or.inl ⟨a, b, (rv_OH_X hXa).2 rfl, (rv_OH_X hY).2 rfl, h⟩
    · exact Or.inr ⟨b, a, (rv_OH_X hY).2 rfl, (rv_OH_X hXa).2 rfl, by rw [rv_E_rw]; exact h⟩

theorem rv_getD_repT (n u : ℕ) : (List.replicate n true).getD u false = true ↔ u < n := by
  by_cases h : u < n
  · simp [List.getD_replicate _ h, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [h]

theorem rv_goS_iff (n : ℕ) (W : List (List SatSym)) :
    hv_goS (List.replicate n true) W (List.replicate n true) = true ↔
      ∃ u v, u < n ∧ v < n ∧ RPP.ent W u v = pos := by
  rw [hv_goS_iff]; simp only [rv_getD_repT, RPP.ent]

/-! ## Walks -/

/-- Every step of the list `p` satisfies `f`. -/
def rv_allS (f : ℕ → ℕ → Prop) (p : List ℕ) : Prop :=
  ∀ i, i + 1 < p.length → f (p.getD i 0) (p.getD (i + 1) 0)

/-- Some step of the list `p` satisfies `f`. -/
def rv_anyS (f : ℕ → ℕ → Prop) (p : List ℕ) : Prop :=
  ∃ i, i + 1 < p.length ∧ f (p.getD i 0) (p.getD (i + 1) 0)

theorem rv_allS_cons2 (f : ℕ → ℕ → Prop) (a b : ℕ) (t : List ℕ) :
    rv_allS f (a :: b :: t) ↔ f a b ∧ rv_allS f (b :: t) := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simp at hi ⊢; omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases i with _ | i
    · exact h1
    · exact h2 i (by simp at hi ⊢; omega)

theorem rv_anyS_cons2 (f : ℕ → ℕ → Prop) (a b : ℕ) (t : List ℕ) :
    rv_anyS f (a :: b :: t) ↔ f a b ∨ rv_anyS f (b :: t) := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases i with _ | i
    · exact Or.inl h
    · exact Or.inr ⟨i, by simp at hi ⊢; omega, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact ⟨0, by simp, h⟩
    · exact ⟨i + 1, by simp at hi ⊢; omega, h⟩

theorem rv_anyS_one (f : ℕ → ℕ → Prop) (a : ℕ) : ¬ rv_anyS f [a] := by
  rintro ⟨i, hi, _⟩; simp at hi

/-- A step of the walk on the rows `W`: distinct ends joined by an edge entry. -/
def rv_eS (W : List (List SatSym)) (a b : ℕ) : Prop :=
  a ≠ b ∧ (rv_isE (RPP.ent W a b) = true ∨ rv_isE (RPP.ent W b a) = true)

/-- The step `(a, b)` covers `{u, v}`. -/
def rv_cS (u v a b : ℕ) : Prop := (a = u ∧ b = v) ∨ (a = v ∧ b = u)

/-- Every `pos` entry `(u, v)` (`u, v < n`) of `W` is covered by a step of `p`. -/
def rv_cov (n : ℕ) (W : List (List SatSym)) (p : List ℕ) : Prop :=
  ∀ u v, u < n → v < n → RPP.ent W u v = pos → rv_anyS (rv_cS u v) p

theorem rv_eS_stW (W : List (List SatSym)) (X Y : Str) : rv_eS (rv_stW W X Y) = rv_eS W := by
  funext a b; simp only [rv_eS, rv_E_stW]

/-- `R` encodes the rest `τ` of the walk. -/
def rv_enc (n : ℕ) : Str → List ℕ → Prop
  | R, [] => R.headD false = false
  | R, b :: τ => R.headD false = true ∧ rv_OH (hv_tk n R.tail) b ∧ rv_enc n (R.tail.drop n) τ

/-! ## The main loop -/

theorem rv_mainF_iff (n : ℕ) (Z : Str) : ∀ (k : ℕ) (R X S : Str) (W : List (List SatSym)),
    rv_mainF n Z k R X S W = true ↔ ∃ a τ z, rv_OH X a ∧ S.getD a false = false ∧
      τ.length < k ∧ rv_enc n R τ ∧ rv_OH (hv_tk n Z) z ∧
      rv_allS (rv_eS W) (a :: (τ ++ [z])) ∧ rv_cov n W (a :: (τ ++ [z]))
  | 0, R, X, S, W => by simp [rv_mainF]
  | k + 1, R, X, S, W => by
    unfold rv_mainF
    by_cases hR : R.headD false = true
    · rw [if_pos hR]
      set Y := hv_tk n R.tail
      rw [Bool.and_eq_true, rv_mainF_iff n Z k]
      constructor
      · rintro ⟨h1, b, τ, z, hYb, hXb, hlen, henc, hz, hall, hcov⟩
        obtain ⟨a, hXa, hSa, hE⟩ := (rv_okS_iff W X S hYb).1 h1
        have hab : a ≠ b := by
          rintro rfl; rw [hXa a] at hXb; simp at hXb
        refine ⟨a, b :: τ, z, hXa, hSa, by simp; omega, ⟨hR, hYb, henc⟩, hz, ?_, ?_⟩
        · rw [List.cons_append, rv_allS_cons2]
          rw [rv_eS_stW] at hall
          exact ⟨⟨hab, hE⟩, hall⟩
        · intro u v hu hv hP
          rw [List.cons_append, rv_anyS_cons2]
          by_cases hc : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
          · left; unfold rv_cS; omega
          · right
            exact hcov u v hu hv ((rv_P_stW W hXa hYb u v).2 ⟨hP, by tauto, by tauto⟩)
      · rintro ⟨a, τ, z, hXa, hSa, hlen, henc, hz, hall, hcov⟩
        rcases τ with _ | ⟨b, τ⟩
        · exact absurd (show R.headD false = false from henc) (by rw [hR]; decide)
        obtain ⟨-, hYb, henc⟩ := henc
        rw [List.cons_append, rv_allS_cons2] at hall
        obtain ⟨⟨hab, hE⟩, hall⟩ := hall
        refine ⟨(rv_okS_iff W X S hYb).2 ⟨a, hXa, hSa, hE⟩, b, τ, z, hYb, ?_, by simp at hlen; omega,
          henc, hz, by rw [rv_eS_stW]; exact hall, ?_⟩
        · rw [hXa b]; simp [Ne.symm hab]
        · intro u v hu hv hP
          obtain ⟨hP, h1, h2⟩ := (rv_P_stW W hXa hYb u v).1 hP
          have := hcov u v hu hv hP
          rw [List.cons_append, rv_anyS_cons2] at this
          rcases this with h | h
          · unfold rv_cS at h; omega
          · exact h
    · rw [if_neg hR]
      have hR' : R.headD false = false := by simpa using hR
      set Zt := hv_tk n Z
      unfold rv_finF
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨z, hz, hXz⟩ := (hv_permOk_iff _ _).1 h2
        obtain ⟨a, hXa, hSa, hE⟩ := (rv_okS_iff W X S hz).1 h1
        have haz : a ≠ z := by
          rintro rfl; rw [hXa a] at hXz; simp at hXz
        refine ⟨a, [], z, hXa, hSa, by simp, hR', hz, ?_, ?_⟩
        · simp only [List.nil_append]
          rw [rv_allS_cons2]
          exact ⟨⟨haz, hE⟩, fun i hi => by simp at hi⟩
        · intro u v hu hv hP
          simp only [List.nil_append]
          rw [rv_anyS_cons2]
          by_cases hc : (u = a ∧ v = z) ∨ (u = z ∧ v = a)
          · left; unfold rv_cS; omega
          · exfalso
            have hP' := (rv_P_stW W hXa hz u v).2 ⟨hP, by tauto, by tauto⟩
            have := (rv_goS_iff n _).2 ⟨u, v, hu, hv, hP'⟩
            rw [h3] at this; simp at this
      · rintro ⟨a, τ, z, hXa, hSa, hlen, henc, hz, hall, hcov⟩
        rcases τ with _ | ⟨b, τ⟩
        · simp only [List.nil_append] at hall hcov
          rw [rv_allS_cons2] at hall
          obtain ⟨⟨haz, hE⟩, -⟩ := hall
          refine ⟨⟨(rv_okS_iff W X S hz).2 ⟨a, hXa, hSa, hE⟩, (hv_permOk_iff _ _).2 ⟨z, hz, ?_⟩⟩,
            ?_⟩
          · rw [hXa z]; simp [Ne.symm haz]
          · cases hg : hv_goS (List.replicate n true) (rv_stW W X Zt) (List.replicate n true)
            · rfl
            · exfalso
              obtain ⟨u, v, hu, hv, hP⟩ := (rv_goS_iff n _).1 hg
              obtain ⟨hP, h1, h2⟩ := (rv_P_stW W hXa hz u v).1 hP
              have := hcov u v hu hv hP
              rw [rv_anyS_cons2] at this
              rcases this with h | h
              · unfold rv_cS at h; omega
              · exact rv_anyS_one _ _ h
        · exact absurd henc.1 hR

/-! ## Walks as cyclic lists -/

theorem rv_cyc_getD (σ : List ℕ) (hσ : σ ≠ []) (i : ℕ) (hi : i < σ.length) :
    (σ ++ [σ.getD 0 0]).getD i 0 = σ.getD i 0 ∧
      (σ ++ [σ.getD 0 0]).getD (i + 1) 0 = σ.getD ((i + 1) % σ.length) 0 := by
  refine ⟨List.getD_append _ _ _ _ hi, ?_⟩
  by_cases h : i + 1 < σ.length
  · rw [List.getD_append _ _ _ _ h, Nat.mod_eq_of_lt h]
  · have e : i + 1 = σ.length := by omega
    rw [List.getD_append_right _ _ _ _ (by omega), e, Nat.sub_self, Nat.mod_self]; simp

theorem rv_cyc_all (f : ℕ → ℕ → Prop) (σ : List ℕ) (hσ : σ ≠ []) :
    rv_allS f (σ ++ [σ.getD 0 0]) ↔
      ∀ i < σ.length, f (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0) := by
  unfold rv_allS
  simp only [List.length_append, List.length_singleton, Nat.add_lt_add_iff_right]
  constructor
  · intro h i hi
    have := h i hi
    rwa [(rv_cyc_getD σ hσ i hi).1, (rv_cyc_getD σ hσ i hi).2] at this
  · intro h i hi
    rw [(rv_cyc_getD σ hσ i hi).1, (rv_cyc_getD σ hσ i hi).2]
    exact h i hi

theorem rv_cyc_any (f : ℕ → ℕ → Prop) (σ : List ℕ) (hσ : σ ≠ []) :
    rv_anyS f (σ ++ [σ.getD 0 0]) ↔
      ∃ i < σ.length, f (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0) := by
  unfold rv_anyS
  simp only [List.length_append, List.length_singleton, Nat.add_lt_add_iff_right]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [(rv_cyc_getD σ hσ i hi).1, (rv_cyc_getD σ hσ i hi).2] at h
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [(rv_cyc_getD σ hσ i hi).1, (rv_cyc_getD σ hσ i hi).2]
    exact h

/-! ## Certificates -/

/-- The encoding of the rest `τ` of the walk. -/
def rv_encL (n : ℕ) : List ℕ → Str
  | [] => [false]
  | b :: τ => true :: (rv_oh n b ++ rv_encL n τ)

theorem rv_length_encL (n : ℕ) : ∀ τ : List ℕ, (rv_encL n τ).length = τ.length * (n + 1) + 1
  | [] => by simp [rv_encL]
  | b :: τ => by
    simp only [rv_encL, List.length_cons, List.length_append, rv_oh, hv_length_tk,
      rv_length_encL n τ]
    ring

theorem rv_enc_encL (n : ℕ) : ∀ τ : List ℕ, (∀ b ∈ τ, b < n) → rv_enc n (rv_encL n τ) τ
  | [], _ => by simp [rv_encL, rv_enc]
  | b :: τ, h => by
    have hb : b < n := h b (by simp)
    refine ⟨rfl, ?_, ?_⟩
    · simp only [rv_encL, List.tail_cons]
      rw [rv_tk_append _ _ _ (by simp [rv_oh, hv_length_tk])]
      exact rv_OH_oh n b hb
    · simp only [rv_encL, List.tail_cons]
      rw [List.drop_left' (by simp [rv_oh, hv_length_tk])]
      exact rv_enc_encL n τ (fun x hx => h x (by simp [hx]))

theorem rv_enc_lt (n : ℕ) : ∀ (R : Str) (τ : List ℕ), rv_enc n R τ → ∀ b ∈ τ, b < n
  | _, [], _ => by simp
  | R, b :: τ, ⟨_, h1, h2⟩ => by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := rv_OH_lt h1; rwa [hv_length_tk] at this
    · exact rv_enc_lt n _ τ h2 x hx

/-! ## The characterization -/

theorem rv_isEdge_iff (M : List (List SatSym)) (u v : ℕ) (W : List (List SatSym))
    (hE : ∀ a b, rv_isE (RPP.ent W a b) = rv_isE (RPP.ent M a b)) :
    isEdge M u v ↔ rv_eS W u v := by
  unfold isEdge rv_eS
  rw [hE, hE, rv_isE_iff, rv_isE_iff]
  tauto

/-- The body of `RPPLang` for the rows `br :: M` with `B = |br|`. -/
def rv_Walk (M : List (List SatSym)) (B : ℕ) : Prop :=
  ∃ σ : List ℕ, σ ≠ [] ∧ σ.length ≤ B ∧ (∀ x ∈ σ, x < M.length) ∧
      (∀ i < σ.length, isEdge M (σ.getD i 0) (σ.getD ((i + 1) % σ.length) 0)) ∧
      ∀ u < M.length, ∀ v < M.length, isReq M u v → ∃ i < σ.length,
        (σ.getD i 0 = u ∧ σ.getD ((i + 1) % σ.length) 0 = v) ∨
        (σ.getD i 0 = v ∧ σ.getD ((i + 1) % σ.length) 0 = u)

theorem rv_res_iff (M : List (List SatSym)) (B : ℕ) :
    (rv_Walk M B → ∃ y : Str, y.length ≤ B * (M.length + 1) ∧ rv_res M B y = true) ∧
    ((∃ y : Str, rv_res M B y = true) → rv_Walk M B) := by
  set n := M.length
  set W0 := rv_dgF n [true] M
  have hE0 : ∀ a b, rv_isE (RPP.ent W0 a b) = rv_isE (RPP.ent M a b) :=
    fun a b => rv_E_dgF _ _ _ _ _
  have hP0 : ∀ u v, RPP.ent W0 u v = pos ↔ RPP.ent M u v = pos ∧ ¬ (u = v ∧ u < n) := by
    intro u v
    have := rv_P_dgF n 0 M u v
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add, zero_le, true_and] at this
    exact this
  have hres : ∀ y, rv_res M B y = rv_mainF n (hv_tk n y) B (y.drop n) (hv_tk n y) [] W0 :=
    fun y => rfl
  constructor
  · rintro ⟨σ, hne, hlen, hlt, hedge, hcov⟩
    obtain ⟨a, τ, rfl⟩ : ∃ a τ, σ = a :: τ := List.exists_cons_of_ne_nil hne
    have ha : a < n := hlt a (by simp)
    have hτ : ∀ b ∈ τ, b < n := fun b hb => hlt b (by simp [hb])
    refine ⟨rv_oh n a ++ rv_encL n τ, ?_, ?_⟩
    · simp only [List.length_append, rv_oh, hv_length_tk, rv_length_encL]
      simp only [List.length_cons] at hlen
      nlinarith
    · rw [hres, rv_mainF_iff]
      have htk : hv_tk n (rv_oh n a ++ rv_encL n τ) = rv_oh n a :=
        rv_tk_append _ _ _ (by simp [rv_oh, hv_length_tk])
      have hdr : (rv_oh n a ++ rv_encL n τ).drop n = rv_encL n τ :=
        List.drop_left' (by simp [rv_oh, hv_length_tk])
      rw [htk, hdr, show hv_tk n (rv_oh n a) = rv_oh n a by rw [rv_oh, hv_tk_tk]]
      have hp : a :: (τ ++ [a]) = (a :: τ) ++ [(a :: τ).getD 0 0] := by simp
      refine ⟨a, τ, a, rv_OH_oh n a ha, by simp, by simp at hlen; omega, rv_enc_encL n τ hτ,
        rv_OH_oh n a ha, ?_, ?_⟩
      · rw [hp, rv_cyc_all _ _ hne]
        intro i hi
        exact (rv_isEdge_iff M _ _ W0 hE0).1 (hedge i hi)
      · intro u v hu hv hP
        rw [hP0] at hP
        have hreq : isReq M u v := ⟨fun e => hP.2 ⟨e, hu⟩, Or.inl hP.1⟩
        obtain ⟨i, hi, h⟩ := hcov u hu v hv hreq
        rw [hp, rv_cyc_any _ _ hne]
        exact ⟨i, hi, h⟩
  · rintro ⟨y, hy⟩
    rw [hres, rv_mainF_iff] at hy
    obtain ⟨a, τ, z, hXa, -, hlen, henc, hz, hall, hcov⟩ := hy
    rw [hv_tk_tk] at hz
    obtain rfl := rv_OH_unique hz hXa
    have ha : z < n := by have := rv_OH_lt hXa; rwa [hv_length_tk] at this
    have hne : (z :: τ) ≠ [] := by simp
    have hp : z :: (τ ++ [z]) = (z :: τ) ++ [(z :: τ).getD 0 0] := by simp
    rw [hp] at hall hcov
    refine ⟨z :: τ, hne, by simp; omega, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact rv_enc_lt n _ τ henc x hx
    · intro i hi
      exact (rv_isEdge_iff M _ _ W0 hE0).2 ((rv_cyc_all _ _ hne).1 hall i hi)
    · rintro u hu v hv ⟨huv, hP | hP⟩
      · have := hcov u v hu hv ((hP0 u v).2 ⟨hP, fun e => huv e.1⟩)
        exact (rv_cyc_any _ _ hne).1 this
      · have := hcov v u hv hu ((hP0 v u).2 ⟨hP, fun e => huv e.1.symm⟩)
        obtain ⟨i, hi, h⟩ := (rv_cyc_any _ _ hne).1 this
        exact ⟨i, hi, by unfold rv_cS at h; tauto⟩

theorem rppLang_iff (w : List SatSym) :
    RPPLang w ↔ ∃ y : Str, y.length ≤ w.length ^ 2 ∧ rv_vres w y = true := by
  have hw : (trunc w).length ≤ w.length := length_trunc_le w
  have hsum : ((clauses w).map List.length).sum + (clauses w).length = (trunc w).length :=
    sum_length_le _
  unfold RPPLang rv_vres
  rcases hc : clauses w with _ | ⟨br, M⟩
  · simp [rv_res, rv_mainF]
  · simp only [hc, List.tail_cons, List.headD_cons]
    rw [hc] at hsum
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    constructor
    · intro h
      obtain ⟨y, hy, h⟩ := (rv_res_iff M br.length).1 h
      refine ⟨y, le_trans hy ?_, h⟩
      have h1 : br.length ≤ w.length := by omega
      have h2 : M.length + 1 ≤ w.length := by omega
      rw [sq]; exact Nat.mul_le_mul h1 h2
    · rintro ⟨y, -, h⟩
      exact (rv_res_iff M br.length).2 ⟨y, h⟩

/-! ## Transfer to the official class -/

/-- **RURAL POSTMAN (unit lengths) ∈ NP** for the official class `NP`
(`Millennium.InNondeterministicPolynomialTime`). -/
theorem rpp_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym)
      RPPLang := by
  classical
  have hrun := fun z => ((rv_exec_ver z).mono (rv_Tver_le z.length)).runFor_toProg
  let S : Set Str := {z | runFor ∅ (toProg rv_ver) (tb 15 z.length) (.run (init [z])) = .done true}
  have hS : S ∈ P ∅ := ⟨toProg rv_ver, 15, fun z => ⟨_, hrun z, by
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [z]).stk⟩) = _
    rw [hrun z]; simp⟩⟩
  have hR : Millennium.PolynomialTimeCheckingRelation (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string Bool) (fun w y => rv_vres w y = true) := by
    refine Pnp.TM2Hom.inPolynomialTime_of_code _ pc S hS _ (fun t => ?_)
    obtain ⟨w, y⟩ := t
    erw [flatMap_pair]
    show _ ↔ runFor ∅ _ _ (.run ⟨0, (init [_]).stk⟩) = _
    rw [hrun, dec_code]
    simp only [State.done.injEq]
  refine ⟨Bool, inferInstance, fun w y => rv_vres w y = true, 2, hR, fun w => ?_⟩
  rw [rppLang_iff]
  simp only [Millennium.fin_encoding_string_encode]
  exact Iff.rfl

end Pnp.Karp.RPP
