import Pnp.Karp.MinEqDiVerC
import Pnp.Karp.DHamNP

/-!
# MINIMUM EQUIVALENT DIGRAPH ∈ NP: what the check of one path means

* `mdv_pathF_iff`: the characterization of the check of one path (blocks `hv_B n y i` of the
  certificate rest `y`, unions `hv_Sacc`);
* `mdv_path_sound`: a checked path gives a directed path along the arcs of `B` (`mdv_E`);
* `mdv_path_comp`: conversely, a simple directed path `σ` passes the check with the certificate
  part `mdv_cert n σ`;
* `mdv_simple`: reachability gives a simple path.
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

/-- The arcs of the matrix `rows` on the vertices `< n`. -/
def mdv_E (rows : List (List SatSym)) (n : ℕ) (u v : ℕ) : Prop :=
  u < n ∧ v < n ∧ (rows.getD u []).getD v zero = pos

theorem mdv_inF_iff (rows : List (List SatSym)) (n : ℕ) (y : Str) : ∀ (k j : ℕ) (R2 X2 S2 : Str),
    mdv_inF rows n k (y.drop ((j + 1) * n)) (hv_B n y j) (hv_Sacc n y j) = some (R2, X2, S2) ↔
      (∀ i, j ≤ i → i < j + k → hv_permOk (hv_B n y i) (hv_Sacc n y i) = true ∧
        dv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true) ∧
      R2 = y.drop ((j + k + 1) * n) ∧ X2 = hv_B n y (j + k) ∧ S2 = hv_Sacc n y (j + k)
  | 0, j, R2, X2, S2 => by
    simp only [mdv_inF, Option.some.injEq, Prod.mk.injEq, Nat.add_zero]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; exact ⟨fun i h1 h2 => by omega, rfl, rfl, rfl⟩
    · rintro ⟨-, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  | k + 1, j, R2, X2, S2 => by
    have ih := mdv_inF_iff rows n y k (j + 1) R2 X2 S2
    have e1 : (y.drop ((j + 1) * n)).drop n = y.drop ((j + 1 + 1) * n) := by
      rw [List.drop_drop]; congr 1; ring
    have e2 : hv_tk n (y.drop ((j + 1) * n)) = hv_B n y (j + 1) := rfl
    have e3 : hv_orV (hv_B n y j) (hv_Sacc n y j) = hv_Sacc n y (j + 1) := rfl
    simp only [mdv_inF]
    rw [e1, e2, e3, show j + 1 + k = j + (k + 1) by omega] at *
    by_cases hc : (hv_permOk (hv_B n y j) (hv_Sacc n y j) &&
        dv_edgeB rows (hv_B n y j) (hv_B n y (j + 1))) = true
    · rw [if_pos hc, ih]
      rw [Bool.and_eq_true] at hc
      constructor
      · rintro ⟨h, h2⟩
        refine ⟨fun i hi1 hi2 => ?_, h2⟩
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hi1
        · exact hc
        · exact h i (by omega) (by omega)
      · rintro ⟨h, h2⟩
        exact ⟨fun i hi1 hi2 => h i (by omega) (by omega), h2⟩
    · rw [if_neg hc]
      simp only [reduceCtorEq, false_iff, not_and]
      intro h
      exact absurd (by rw [Bool.and_eq_true]; exact h j le_rfl (by omega)) hc

theorem mdv_pathF_iff (rows : List (List SatSym)) (n a b : ℕ) (R R' : Str) :
    mdv_pathF rows n a b R = some R' ↔
      (hv_B n (lpv_rest R) 0).getD a false = true ∧
      (∀ i < lpv_lead R, hv_permOk (hv_B n (lpv_rest R) i) (hv_Sacc n (lpv_rest R) i) = true ∧
        dv_edgeB rows (hv_B n (lpv_rest R) i) (hv_B n (lpv_rest R) (i + 1)) = true) ∧
      hv_permOk (hv_B n (lpv_rest R) (lpv_lead R)) (hv_Sacc n (lpv_rest R) (lpv_lead R)) = true ∧
      (hv_B n (lpv_rest R) (lpv_lead R)).getD b false = true ∧
      R' = (lpv_rest R).drop ((lpv_lead R + 1) * n) := by
  set y := lpv_rest R
  set m := lpv_lead R
  have e0 : hv_tk n y = hv_B n y 0 := by simp [hv_B]
  have eR : y.drop n = y.drop ((0 + 1) * n) := by simp
  have eS : List.replicate n false = hv_Sacc n y 0 := rfl
  unfold mdv_pathF
  rw [e0, eR, eS]
  by_cases ha : (hv_B n y 0).getD a false = true
  swap
  · rw [if_neg ha]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h; exact absurd h ha
  rw [if_pos ha]
  rcases hF : mdv_inF rows n m (y.drop ((0 + 1) * n)) (hv_B n y 0) (hv_Sacc n y 0) with
    _ | ⟨R2, X2, S2⟩
  · simp only [reduceCtorEq, false_iff, not_and]
    intro _ h
    have := (mdv_inF_iff rows n y m 0 _ _ _).2
      ⟨fun i _ hi => h i (by omega), rfl, rfl, rfl⟩
    rw [hF] at this; simp at this
  obtain ⟨h1, rfl, rfl, rfl⟩ := (mdv_inF_iff rows n y m 0 R2 X2 S2).1 hF
  dsimp only
  rw [Nat.zero_add]
  have hcl : ∀ i < m, hv_permOk (hv_B n y i) (hv_Sacc n y i) = true ∧
      dv_edgeB rows (hv_B n y i) (hv_B n y (i + 1)) = true := fun i hi => h1 i (Nat.zero_le _)
        (by omega)
  by_cases hc : (hv_permOk (hv_B n y m) (hv_Sacc n y m) && (hv_B n y m).getD b false) = true
  · rw [if_pos hc]
    rw [Bool.and_eq_true] at hc
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨ha, hcl, hc.1, hc.2, rfl⟩
    · rintro ⟨-, -, -, -, rfl⟩; rfl
  · rw [if_neg hc]
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ _ h3 h4
    exact absurd (by rw [Bool.and_eq_true]; exact ⟨h3, h4⟩) hc

theorem mdv_dvedge_iff (rows : List (List SatSym)) (X Y : Str) (u v : ℕ)
    (hX : ∀ w, X.getD w false = decide (w = u)) (hY : ∀ w, Y.getD w false = decide (w = v)) :
    dv_edgeB rows X Y = true ↔ (rows.getD u []).getD v zero = pos := by
  rw [dv_edgeB_iff]
  constructor
  · rintro ⟨u', v', he, h1, h2⟩
    rw [hX, decide_eq_true_iff] at h1; rw [hY, decide_eq_true_iff] at h2
    subst h1 h2; exact he
  · intro h
    exact ⟨u, v, h, by rw [hX]; simp, by rw [hY]; simp⟩

theorem mdv_path_sound (rows : List (List SatSym)) (n a b : ℕ) (R R' : Str)
    (h : mdv_pathF rows n a b R = some R') : Relation.ReflTransGen (mdv_E rows n) a b := by
  obtain ⟨ha, hcl, hp, hb, -⟩ := (mdv_pathF_iff rows n a b R R').1 h
  set y := lpv_rest R
  set m := lpv_lead R
  have hP : ∀ i ≤ m, hv_permOk (hv_B n y i) (hv_Sacc n y i) = true := by
    intro i hi
    rcases Nat.lt_or_ge i m with h' | h'
    · exact (hcl i h').1
    · obtain rfl : i = m := by omega
      exact hp
  have hex : ∀ i, i ≤ m → ∃ u, (∀ v, (hv_B n y i).getD v false = decide (v = u)) ∧
      (hv_Sacc n y i).getD u false = false := fun i hi => (hv_permOk_iff _ _).1 (hP i hi)
  choose! sg hsg1 _ using hex
  have hlt : ∀ i ≤ m, sg i < n := by
    intro i hi
    have := hsg1 i hi (sg i)
    rw [hv_B_bit] at this
    simp only [decide_true, Bool.and_eq_true, decide_eq_true_iff] at this
    exact this.1
  have hbit : ∀ i ≤ m, ∀ v, (hv_B n y i).getD v false = true ↔ v = sg i := by
    intro i hi v; rw [hsg1 i hi]; simp
  have h0 : sg 0 = a := ((hbit 0 (Nat.zero_le _) a).1 ha).symm
  have hm : sg m = b := ((hbit m le_rfl b).1 hb).symm
  have hr : ∀ i ≤ m, Relation.ReflTransGen (mdv_E rows n) a (sg i) := by
    intro i
    induction i with
    | zero => intro _; rw [h0]
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ⟨hlt i (by omega), hlt (i + 1) hi, ?_⟩
      exact (mdv_dvedge_iff rows _ _ _ _ (hsg1 i (by omega)) (hsg1 (i + 1) hi)).1
        (hcl i (by omega)).2
  rw [← hm]; exact hr m le_rfl

/-! ## Completeness of one path -/

/-- The blocks of a path `σ`: block `i` is one-hot at `σᵢ`. -/
def mdv_blocks (n : ℕ) (σ : List ℕ) : Str :=
  (List.range (σ.length * n)).map fun p => decide (σ.getD (p / n) 0 = p % n)

/-- The certificate part of a path `σ` (at least one vertex). -/
def mdv_cert (n : ℕ) (σ : List ℕ) : Str :=
  List.replicate (σ.length - 1) true ++ false :: mdv_blocks n σ

theorem mdv_length_cert (n : ℕ) (σ : List ℕ) :
    (mdv_cert n σ).length = σ.length - 1 + 1 + σ.length * n := by
  simp [mdv_cert, mdv_blocks]; omega

/-- A simple directed path from `a` to `b` along `r` on the vertices `< n`. -/
def mdv_SP (r : ℕ → ℕ → Prop) (n a b : ℕ) (σ : List ℕ) : Prop :=
  σ.head? = some a ∧ σ.getLast? = some b ∧ σ.Nodup ∧ (∀ v ∈ σ, v < n) ∧
    ∀ i, i + 1 < σ.length → r (σ.getD i 0) (σ.getD (i + 1) 0)

theorem mdv_path_comp (rows : List (List SatSym)) (n a b : ℕ) (σ : List ℕ) (Rr : Str)
    (hσ : mdv_SP (mdv_E rows n) n a b σ) :
    mdv_pathF rows n a b (mdv_cert n σ ++ Rr) = some Rr := by
  obtain ⟨hhd, hlast, hnd, hlt, hadj⟩ := hσ
  have hL : 1 ≤ σ.length := by
    rcases σ with _ | _
    · simp at hhd
    · simp
  set L := σ.length with hLdef
  set m := L - 1
  set sg : ℕ → ℕ := fun i => σ.getD i 0 with hsgdef
  have hsg : ∀ i < L, sg i < n := fun i hi => by
    have hm : σ.getD i 0 ∈ σ := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact hlt _ hm
  have hinj : ∀ i < L, ∀ j < L, sg i = sg j → i = j := by
    intro i hi j hj h
    simp only [sg, List.getD_eq_getElem _ _ (show i < σ.length by omega),
      List.getD_eq_getElem _ _ (show j < σ.length by omega)] at h
    exact (hnd.getElem_inj_iff).1 h
  have hn0 : 0 < n := by have := hsg 0 (by omega); omega
  set Bs := mdv_blocks n σ with hBs
  have hBl : Bs.length = L * n := by simp [Bs, mdv_blocks, L]
  have hcert : mdv_cert n σ ++ Rr = List.replicate m true ++ false :: (Bs ++ Rr) := by
    simp [mdv_cert, Bs, m, L]
  have hB : ∀ i < L, ∀ v, (hv_B n (Bs ++ Rr) i).getD v false = decide (v = sg i) := by
    intro i hi v
    rw [hv_B_bit]
    by_cases hv : v < n
    · have hp' : i * n + v < σ.length * n := by rw [← hLdef]; nlinarith
      rw [List.getD_append _ _ _ _ (by rw [hBl, hLdef]; exact hp')]
      simp only [Bs, mdv_blocks, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hp', Option.map_some, Option.getD_some]
      rw [show (i * n + v) / n = i by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hv]; simp,
          show (i * n + v) % n = v by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]]
      simp [hv, eq_comm, sg]
    · have := hsg i hi
      simp only [hv, decide_false, Bool.false_and]
      symm; simp only [decide_eq_false_iff_not]; omega
  have hSa : ∀ i < L, ∀ u, (hv_Sacc n (Bs ++ Rr) i).getD u false = true ↔
      ∃ i' < i, u = sg i' := by
    intro i hi u
    rw [hv_Sacc_bit]
    constructor
    · rintro ⟨i', hi', h⟩
      rw [hB i' (by omega), decide_eq_true_iff] at h; exact ⟨i', hi', h⟩
    · rintro ⟨i', hi', rfl⟩
      exact ⟨i', hi', by rw [hB i' (by omega)]; simp⟩
  have hperm : ∀ i < L, hv_permOk (hv_B n (Bs ++ Rr) i) (hv_Sacc n (Bs ++ Rr) i) = true := by
    intro i hi
    rw [hv_permOk_iff]
    refine ⟨sg i, hB i hi, ?_⟩
    rcases h : (hv_Sacc n (Bs ++ Rr) i).getD (sg i) false
    · rfl
    · obtain ⟨i', hi', h'⟩ := (hSa i hi (sg i)).1 h
      have := hinj i hi i' (by omega) h'; omega
  have hs0 : sg 0 = a := by
    rcases σ with _ | ⟨x, σ'⟩
    · simp at hhd
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      simp [sg, hhd]
  have hta : sg m = b := by
    rw [List.getLast?_eq_getElem?] at hlast
    show σ.getD m 0 = _
    rw [List.getD_eq_getElem?_getD, show m = σ.length - 1 by omega, hlast]; rfl
  rw [mdv_pathF_iff, hcert, lpv_lead_rep, lpv_rest_rep]
  refine ⟨?_, fun i hi => ⟨hperm i (by omega), ?_⟩, hperm m (by omega), ?_, ?_⟩
  · rw [hB 0 (by omega), hs0]; simp
  · exact (mdv_dvedge_iff rows _ _ (sg i) (sg (i + 1)) (hB i (by omega))
      (hB (i + 1) (by omega))).2 (hadj i (by omega)).2.2
  · rw [hB m (by omega), hta]; simp
  · rw [List.drop_append_of_le_length (by rw [hBl]; exact le_of_eq (by congr 1; omega))]
    rw [List.drop_eq_nil_of_le (by rw [hBl]; exact le_of_eq (by congr 1; omega)),
      List.nil_append]

/-! ## Simple paths -/

theorem mdv_simple (r : ℕ → ℕ → Prop) (n b : ℕ) (hr : ∀ x y, r x y → x < n ∧ y < n)
    (hb : b < n) {a : ℕ} (h : Relation.ReflTransGen r a b) : ∃ σ, mdv_SP r n a b σ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[b], rfl, rfl, List.nodup_singleton _, by simpa using hb, fun i hi => ?_⟩
    simp at hi
  | @head a c hac _ ih =>
    obtain ⟨σ, hhd, hlast, hnd, hlt, hadj⟩ := ih
    by_cases ha : a ∈ σ
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
      refine ⟨a :: t, rfl, ?_, hnd.sublist (List.sublist_append_right s _),
        fun v hv => hlt v (List.mem_append_right _ hv), fun i hi => ?_⟩
      · rw [List.getLast?_append] at hlast
        rw [← hlast]
        rcases h : (a :: t).getLast? with _ | x
        · simp at h
        · rfl
      · have := hadj (s.length + i) (by simp at hi ⊢; omega)
        rwa [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
          show s.length + i - s.length = i by omega,
          show s.length + i + 1 - s.length = i + 1 by omega] at this
    · rcases σ with _ | ⟨x, σ'⟩
      · simp at hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      refine ⟨a :: x :: σ', rfl, ?_, List.nodup_cons.2 ⟨ha, hnd⟩, ?_, fun i hi => ?_⟩
      · rw [List.getLast?_cons_cons]; exact hlast
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact (hr _ _ hac).1
        · exact hlt v hv
      · rcases i with _ | i
        · simpa using hac
        · have := hadj i (by simp at hi ⊢; omega)
          simpa using this

end Pnp.Karp.MinEqDi
