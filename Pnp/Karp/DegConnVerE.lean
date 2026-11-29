import Pnp.Karp.DegConnVerD

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP: what the loop over the entries means

`dcv_pp l u v`: the `pos` entries of the code `l` (starting at row `u`, column `v`), in the order
of the loop.

* `dcv_oF_sound`: an accepting loop has only columns `< n`, no entry `(u, v)` with a `pos` entry
  `(v, u)`, and every vertex is an end of at most as many entries as it has used slots;
* `dcv_oF_comp`: conversely the certificate `dcv_cert` (the next free slots of both ends of every
  entry) passes the loop if every vertex is an end of at most `d` entries;
* `dcv_pp_mem`, `dcv_pp_nodup`, `dcv_pp_len`: the entries of a matrix.
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

/-- The `pos` entries of the code `l` (row `u`, column `v`). -/
def dcv_pp : List SatSym → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | sep :: l, u, _ => dcv_pp l (u + 1) 0
  | pos :: l, u, v => (u, v) :: dcv_pp l u (v + 1)
  | zero :: l, u, v => dcv_pp l u (v + 1)
  | neg :: l, u, v => dcv_pp l u (v + 1)

/-- The number of entries of `es` with the end `x`. -/
def dcv_inc (es : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  es.countP (fun e => decide (e.1 = x)) + es.countP (fun e => decide (e.2 = x))

theorem dcv_inc_cons (a b : ℕ) (es : List (ℕ × ℕ)) (x : ℕ) :
    dcv_inc ((a, b) :: es) x = dcv_inc es x + (if x = a then 1 else 0) +
      (if x = b then 1 else 0) := by
  unfold dcv_inc
  rw [List.countP_cons, List.countP_cons]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem dcv_oF_sound (B : List (List SatSym)) (n d : ℕ) : ∀ (l : List SatSym) (u v c : ℕ)
    (R SS R' SS' : Str), c = n - v → SS.length ≤ n * d →
    dcv_oF B n d l u v c R SS = some (R', SS') →
    (∀ e ∈ dcv_pp l u v, e.2 < n ∧ ¬ (B.getD e.2 []).getD e.1 zero = pos) ∧
      ∀ x, dcv_sl d x SS' = dcv_sl d x SS + dcv_inc (dcv_pp l u v) x
  | [], u, v, c, R, SS, R', SS', _, _, h => by
    simp only [dcv_oF, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [dcv_pp, dcv_inc]
  | x :: l, u, v, c, R, SS, R', SS', hc, hS, h => by
    cases x with
    | sep => exact dcv_oF_sound B n d l (u + 1) 0 n R SS R' SS' (by omega) hS h
    | zero => exact dcv_oF_sound B n d l u (v + 1) (c - 1) R SS R' SS' (by omega) hS h
    | neg => exact dcv_oF_sound B n d l u (v + 1) (c - 1) R SS R' SS' (by omega) hS h
    | pos =>
      rcases c with _ | c
      · simp [dcv_oF] at h
      · simp only [dcv_oF] at h
        rcases he : dcv_eF B n d u v R SS with _ | ⟨R1, SS1⟩
        · rw [he] at h; simp at h
        rw [he] at h
        dsimp only at h
        obtain ⟨-, hv, hB, hsl, -⟩ := dcv_eF_sound B n d u v R SS R1 SS1 hS he
        obtain ⟨ih1, ih2⟩ := dcv_oF_sound B n d l u (v + 1) c R1 SS1 R' SS' (by omega)
          (by rw [dcv_eF_len B n d u v _ _ _ _ he]) h
        refine ⟨fun e he' => ?_, fun x => ?_⟩
        · simp only [dcv_pp, List.mem_cons] at he'
          rcases he' with rfl | he'
          · exact ⟨hv, hB⟩
          · exact ih1 e he'
        · rw [ih2, hsl, dcv_pp, dcv_inc_cons]; omega

/-- The certificate of the loop: the next free slots of both ends of every entry. -/
def dcv_cert (n d : ℕ) : List (ℕ × ℕ) → (ℕ → ℕ) → Str
  | [], _ => []
  | (a, b) :: es, cnt => dcv_oh (n * d) (a * d + cnt a) ++ (dcv_oh (n * d) (b * d + cnt b) ++
      dcv_cert n d es (fun x => cnt x + (if x = a then 1 else 0) + (if x = b then 1 else 0)))

theorem dcv_length_cert (n d : ℕ) : ∀ (es : List (ℕ × ℕ)) (cnt : ℕ → ℕ),
    (dcv_cert n d es cnt).length = es.length * (2 * (n * d))
  | [], _ => by simp [dcv_cert]
  | (a, b) :: es, cnt => by
    simp only [dcv_cert, List.length_append, dcv_length_oh, dcv_length_cert n d es,
      List.length_cons]
    ring

theorem dcv_oF_comp (B : List (List SatSym)) (n d : ℕ) : ∀ (l : List SatSym) (u v c : ℕ)
    (cnt : ℕ → ℕ) (SS Rr : Str), c = n - v → dcv_rep n d cnt SS →
    (∀ e ∈ dcv_pp l u v, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧
      ¬ (B.getD e.2 []).getD e.1 zero = pos) →
    (∀ x, cnt x + dcv_inc (dcv_pp l u v) x ≤ d) →
    ∃ SS', dcv_oF B n d l u v c (dcv_cert n d (dcv_pp l u v) cnt ++ Rr) SS = some (Rr, SS')
  | [], u, v, c, cnt, SS, Rr, _, _, _, _ => ⟨SS, by simp [dcv_pp, dcv_cert, dcv_oF]⟩
  | x :: l, u, v, c, cnt, SS, Rr, hc, hS, he, hd => by
    cases x with
    | sep => exact dcv_oF_comp B n d l (u + 1) 0 n cnt SS Rr (by omega) hS he hd
    | zero => exact dcv_oF_comp B n d l u (v + 1) (c - 1) cnt SS Rr (by omega) hS he hd
    | neg => exact dcv_oF_comp B n d l u (v + 1) (c - 1) cnt SS Rr (by omega) hS he hd
    | pos =>
      obtain ⟨hu, hv, huv, hB⟩ := he (u, v) (by simp [dcv_pp])
      have hcu : cnt u < d := by
        have := hd u; rw [dcv_pp, dcv_inc_cons] at this; simp at this; omega
      have hcv : cnt v < d := by
        have := hd v; rw [dcv_pp, dcv_inc_cons] at this; simp [Ne.symm huv] at this; omega
      set cnt' : ℕ → ℕ := fun x => cnt x + (if x = u then 1 else 0) + (if x = v then 1 else 0)
      obtain ⟨SS1, hF, hS1⟩ := dcv_eF_comp B n d u v cnt SS
        (dcv_cert n d (dcv_pp l u (v + 1)) cnt' ++ Rr) hu hv huv hcu hcv hB hS
      obtain ⟨SS', h'⟩ := dcv_oF_comp B n d l u (v + 1) (c - 1) cnt' SS1 Rr (by omega) hS1
        (fun e he' => he e (by simp [dcv_pp, he']))
        (fun x => by have := hd x; rw [dcv_pp, dcv_inc_cons] at this; simp only [cnt']; omega)
      refine ⟨SS', ?_⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      simp only [dcv_pp, dcv_cert, List.append_assoc, dcv_oF]
      rw [hF]
      simpa using h'

/-! ## The entries of a matrix -/

theorem dcv_pp_len : ∀ (l : List SatSym) (u v : ℕ), (dcv_pp l u v).length = l.count pos
  | [], _, _ => rfl
  | x :: l, u, v => by
    cases x <;> simp [dcv_pp, dcv_pp_len l]

theorem dcv_pp_ge : ∀ (l : List SatSym) (u v : ℕ), ∀ e ∈ dcv_pp l u v,
    u < e.1 ∨ (u = e.1 ∧ v ≤ e.2)
  | [], _, _ => by simp [dcv_pp]
  | x :: l, u, v => by
    intro e he
    cases x with
    | sep => have := dcv_pp_ge l (u + 1) 0 e he; omega
    | zero => have := dcv_pp_ge l u (v + 1) e he; omega
    | neg => have := dcv_pp_ge l u (v + 1) e he; omega
    | pos =>
      simp only [dcv_pp, List.mem_cons] at he
      rcases he with rfl | he
      · right; exact ⟨rfl, le_rfl⟩
      · have := dcv_pp_ge l u (v + 1) e he; omega

theorem dcv_pp_nodup : ∀ (l : List SatSym) (u v : ℕ), (dcv_pp l u v).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, u, v => by
    cases x with
    | sep => exact dcv_pp_nodup l _ _
    | zero => exact dcv_pp_nodup l _ _
    | neg => exact dcv_pp_nodup l _ _
    | pos =>
      refine List.nodup_cons.2 ⟨fun h => ?_, dcv_pp_nodup l _ _⟩
      have := dcv_pp_ge l u (v + 1) _ h; simp at this

theorem dcv_pp_row (l : List SatSym) (u : ℕ) : ∀ (r : List SatSym) (v : ℕ), sep ∉ r →
    ∀ e, e ∈ dcv_pp (r ++ sep :: l) u v ↔
      (e.1 = u ∧ v ≤ e.2 ∧ r.getD (e.2 - v) zero = pos) ∨ e ∈ dcv_pp l (u + 1) 0
  | [], v, _, e => by
    simp only [List.nil_append, dcv_pp, List.getD_nil]
    constructor
    · exact Or.inr
    · rintro (⟨-, -, h⟩ | h)
      · exact absurd h (by decide)
      · exact h
  | x :: r, v, hs, e => by
    have hs' : sep ∉ r := fun h => hs (List.mem_cons_of_mem _ h)
    have hx : x ≠ sep := fun h => hs (by simp [h])
    have ih := dcv_pp_row l u r (v + 1) hs' e
    have key : (e.1 = u ∧ v ≤ e.2 ∧ (x :: r).getD (e.2 - v) zero = pos) ↔
        (e.1 = u ∧ e.2 = v ∧ x = pos) ∨ (e.1 = u ∧ v + 1 ≤ e.2 ∧ r.getD (e.2 - (v + 1)) zero = pos) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h2 with h | h
        · left; subst h; simp at h3; exact ⟨h1, rfl, h3⟩
        · right
          refine ⟨h1, h, ?_⟩
          rw [show e.2 - v = (e.2 - (v + 1)) + 1 by omega, List.getD_cons_succ] at h3
          exact h3
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by omega, by rw [h2, Nat.sub_self, List.getD_cons_zero, h3]⟩
        · refine ⟨h1, by omega, ?_⟩
          rw [show e.2 - v = (e.2 - (v + 1)) + 1 by omega, List.getD_cons_succ]
          exact h3
    rw [key]
    cases x with
    | sep => exact absurd rfl hx
    | pos =>
      simp only [List.cons_append, dcv_pp, List.mem_cons, ih]
      constructor
      · rintro (rfl | h | h)
        · left; left; simp
        · left; right; exact h
        · right; exact h
      · rintro ((⟨h1, h2, -⟩ | h) | h)
        · left; exact Prod.ext h1 h2
        · right; left; exact h
        · right; right; exact h
    | zero =>
      simp only [List.cons_append, dcv_pp, ih]
      constructor
      · rintro (h | h)
        · left; right; exact h
        · right; exact h
      · rintro ((⟨-, -, h⟩ | h) | h)
        · exact absurd h (by decide)
        · left; exact h
        · right; exact h
    | neg =>
      simp only [List.cons_append, dcv_pp, ih]
      constructor
      · rintro (h | h)
        · left; right; exact h
        · right; exact h
      · rintro ((⟨-, -, h⟩ | h) | h)
        · exact absurd h (by decide)
        · left; exact h
        · right; exact h

theorem dcv_pp_mem : ∀ (rows : List (List SatSym)) (u : ℕ), (∀ r ∈ rows, sep ∉ r) →
    ∀ i j, (u + i, j) ∈ dcv_pp (rows.flatMap (· ++ [sep])) u 0 ↔
      (rows.getD i []).getD j zero = pos
  | [], u, _, i, j => by simp [dcv_pp]
  | r :: rows, u, hs, i, j => by
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      dcv_pp_row _ u r 0 (hs r (by simp))]
    have ih := dcv_pp_mem rows (u + 1) (fun r' h => hs r' (by simp [h]))
    rcases i with _ | i
    · simp only [Nat.add_zero, true_and, Nat.zero_le, Nat.sub_zero, List.getD_cons_zero]
      constructor
      · rintro (h | h)
        · exact h
        · have := dcv_pp_ge _ _ _ _ h; simp at this
      · exact Or.inl
    · simp only [List.getD_cons_succ]
      rw [← ih i j, show u + 1 + i = u + (i + 1) by omega]
      constructor
      · rintro (⟨h, -⟩ | h)
        · omega
        · exact h
      · exact Or.inr

end Pnp.Karp.DegConn
