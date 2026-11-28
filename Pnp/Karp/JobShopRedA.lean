import Pnp.Karp.JobShop
import Pnp.Karp.FlowShopRed

/-!
# Unary two-processor JOB-SHOP: the scheduling core of the reduction

Abstract tasks: items `i < n` have length `a i` on processor `1`, starting a new job; the job
`J₀` has tasks `n + 2j` (`j < m`, length `B`, processor `2`) and `n + 2j + 1` (`j + 1 < m`,
length `1`, processor `1`), all but `n` continuing; deadline `m (B + 1) - 1`.
* `jsr_fwd`: a packing into `m` bins of capacity `B` gives a schedule (via `srr_fwd`);
* `jsr_bwd`: a schedule forces `J₀` to run without delay and gives a packing (via `srr_bwd`).
-/

namespace Pnp.Karp.JobShop

open Pnp.Karp.SeqRD

/-- Abstract job-shop schedule property of the first `N` tasks (lengths `T`, processor flags
`P`, continuation flags `C`, deadline `D`). -/
def JSched (N D : ℕ) (T P C s : ℕ → ℕ) : Prop :=
  (∀ t < N, s t + T t ≤ D) ∧ (∀ t < N, 0 < t → 0 < C t → s (t - 1) + T (t - 1) ≤ s t) ∧
  ∀ t < N, ∀ t' < N, t ≠ t' → (0 < P t ↔ 0 < P t') → s t + T t ≤ s t' ∨ s t' + T t' ≤ s t

theorem jsr_cls (n m t : ℕ) (ht : t < n + (2 * m - 1)) :
    t < n ∨ (∃ j < m, t = n + 2 * j) ∨ (∃ j, j + 1 < m ∧ t = n + 2 * j + 1) := by
  by_cases h : t < n
  · exact Or.inl h
  · right
    rcases Nat.even_or_odd' (t - n) with ⟨j, hj | hj⟩
    · left; exact ⟨j, by omega, by omega⟩
    · right; exact ⟨j, by omega, by omega⟩

/-- (→) A packing gives a schedule. -/
theorem jsr_fwd (n m B : ℕ) (a f : ℕ → ℕ) (hf : ∀ i < n, f i < m)
    (hb : ∀ g < m, srr_ps f g a n ≤ B) (T P C : ℕ → ℕ)
    (hI : ∀ i < n, T i = a i ∧ P i = 0 ∧ C i = 0)
    (hE : ∀ j < m, T (n + 2 * j) = B ∧ 0 < P (n + 2 * j))
    (hO : ∀ j, j + 1 < m → T (n + 2 * j + 1) = 1 ∧ P (n + 2 * j + 1) = 0)
    (hC0 : 0 < m → C n = 0) :
    ∃ s, JSched (n + (2 * m - 1)) (m * (B + 1) - 1) T P C s := by
  have hmul : ∀ x y : ℕ, x ≤ y → x * (B + 1) ≤ y * (B + 1) := fun x y h =>
    Nat.mul_le_mul_right _ h
  have hsucc : ∀ x : ℕ, (x + 1) * (B + 1) = x * (B + 1) + B + 1 := fun x => by ring
  let L : ℕ → ℕ := fun i => if i < n then a i else 1
  let R : ℕ → ℕ := fun i => if i < n then 0 else (i - n + 1) * (B + 1) - 1
  let D : ℕ → ℕ := fun i => if i < n then m * (B + 1) - 1 else (i - n + 1) * (B + 1)
  obtain ⟨s', hs1, hs2⟩ := srr_fwd n m B a f hf hb L R D
    (fun i hi => ⟨by simp only [L, if_pos hi], by simp only [R, if_pos hi],
      by simp only [D, if_pos hi]⟩)
    (fun j hj => ⟨by simp only [L, if_neg (show ¬ n + j < n by omega)],
      by simp only [R, if_neg (show ¬ n + j < n by omega), Nat.add_sub_cancel_left],
      by simp only [D, if_neg (show ¬ n + j < n by omega), Nat.add_sub_cancel_left]⟩)
  have hsI : ∀ i < n, s' i + a i ≤ m * (B + 1) - 1 := fun i hi => by
    have := (hs1 i (by omega)).2; simp only [L, D, if_pos hi] at this; exact this
  have hsS : ∀ j, j + 1 < m → s' (n + j) = j * (B + 1) + B := fun j hj => by
    have := hs1 (n + j) (by omega)
    simp only [L, R, D, if_neg (show ¬ n + j < n by omega), Nat.add_sub_cancel_left] at this
    have := hsucc j; omega
  have hLI : ∀ i < n, L i = a i := fun i hi => by simp only [L, if_pos hi]
  have hLS : ∀ j, L (n + j) = 1 := fun j => by
    simp only [L, if_neg (show ¬ n + j < n by omega)]
  let s : ℕ → ℕ := fun i => if i < n then s' i else
    if (i - n) % 2 = 0 then (i - n) / 2 * (B + 1) else s' (n + (i - n) / 2)
  have eI : ∀ i < n, s i = s' i := fun i hi => by simp only [s, if_pos hi]
  have eE : ∀ j, s (n + 2 * j) = j * (B + 1) := fun j => by
    have h1 : (n + 2 * j - n) % 2 = 0 := by omega
    have h2 : (n + 2 * j - n) / 2 = j := by omega
    simp only [s, if_neg (show ¬ n + 2 * j < n by omega), h1, h2, if_true]
  have eO : ∀ j, s (n + 2 * j + 1) = s' (n + j) := fun j => by
    have h1 : (n + 2 * j + 1 - n) % 2 = 1 := by omega
    have h2 : (n + 2 * j + 1 - n) / 2 = j := by omega
    simp [s, if_neg (show ¬ n + 2 * j + 1 < n by omega), h1, h2]
  refine ⟨s, fun t ht => ?_, fun t ht ht0 hct => ?_, fun t ht t' ht' htt hp => ?_⟩
  · rcases jsr_cls n m t ht with h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [eI t h, (hI t h).1]; exact hsI t h
    · rw [eE, (hE j hj).1]; have := hmul (j + 1) m hj; rw [hsucc] at this; omega
    · rw [eO, (hO j hj).1, hsS j hj]
      have := hmul (j + 1 + 1) m hj; rw [hsucc, hsucc] at this; omega
  · rcases jsr_cls n m t ht with h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [(hI t h).2.2] at hct; omega
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [mul_zero, add_zero] at hct; rw [hC0 hj] at hct; omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        rw [show n + 2 * (k + 1) - 1 = n + 2 * k + 1 by omega, eO, eE, (hO k (by omega)).1,
          hsS k (by omega)]
        have := hsucc k; omega
    · rw [show n + 2 * j + 1 - 1 = n + 2 * j by omega, eO, eE, (hE j (by omega)).1, hsS j hj]
  · rcases jsr_cls n m t ht with h | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      rcases jsr_cls n m t' ht' with h' | ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩
    · have := hs2 t (by omega) t' (by omega) htt
      rw [hLI t h, hLI t' h'] at this
      rwa [eI t h, eI t' h', (hI t h).1, (hI t' h').1]
    · rw [(hI t h).2.1] at hp; exact absurd (hp.2 (hE j' hj').2) (lt_irrefl 0)
    · have := hs2 t (by omega) (n + j') (by omega) (by omega)
      rw [hLI t h, hLS] at this
      rwa [eI t h, eO, (hI t h).1, (hO j' hj').1]
    · rw [(hI t' h').2.1] at hp; exact absurd (hp.1 (hE j hj).2) (lt_irrefl 0)
    · rw [eE, eE, (hE j hj).1, (hE j' hj').1]
      rcases lt_or_gt_of_ne (show j ≠ j' by omega) with hl | hl
      · left; have := hmul (j + 1) j' hl; rw [hsucc] at this; omega
      · right; have := hmul (j' + 1) j hl; rw [hsucc] at this; omega
    · rw [(hO j' hj').2] at hp; exact absurd (hp.1 (hE j hj).2) (lt_irrefl 0)
    · have := hs2 (n + j) (by omega) t' (by omega) (by omega)
      rw [hLI t' h', hLS] at this
      rwa [eI t' h', eO, (hI t' h').1, (hO j hj).1]
    · rw [(hO j hj).2] at hp; exact absurd (hp.2 (hE j' hj').2) (lt_irrefl 0)
    · have := hs2 (n + j) (by omega) (n + j') (by omega) (by omega)
      rw [hLS, hLS] at this
      rwa [eO, eO, (hO j hj).1, (hO j' hj').1]

/-- (←) A schedule gives a packing. -/
theorem jsr_bwd (n m B : ℕ) (a : ℕ → ℕ) (hm : n = 0 ∨ 1 ≤ m) (T P C : ℕ → ℕ)
    (hI : ∀ i < n, T i = a i ∧ P i = 0 ∧ C i = 0)
    (hE : ∀ j < m, T (n + 2 * j) = B ∧ 0 < P (n + 2 * j))
    (hO : ∀ j, j + 1 < m → T (n + 2 * j + 1) = 1 ∧ P (n + 2 * j + 1) = 0)
    (hCE : ∀ j < m, 0 < j → 0 < C (n + 2 * j))
    (hCO : ∀ j, j + 1 < m → 0 < C (n + 2 * j + 1))
    (s : ℕ → ℕ) (hs : JSched (n + (2 * m - 1)) (m * (B + 1) - 1) T P C s) :
    ∃ f : ℕ → ℕ, (∀ i < n, f i < m) ∧ ∀ g < m, srr_ps f g a n ≤ B := by
  obtain ⟨hD, hch, hov⟩ := hs
  have hsucc : ∀ x : ℕ, (x + 1) * (B + 1) = x * (B + 1) + B + 1 := fun x => by ring
  -- lower bounds along the job `J₀`
  have lo : ∀ j, (j < m → j * (B + 1) ≤ s (n + 2 * j)) ∧
      (j + 1 < m → j * (B + 1) + B ≤ s (n + 2 * j + 1)) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ => by simp, fun hj => ?_⟩
      have := hch (n + 2 * 0 + 1) (by omega) (by omega) (hCO 0 hj)
      rw [show n + 2 * 0 + 1 - 1 = n + 2 * 0 by omega, (hE 0 (by omega)).1] at this
      simp only [zero_mul, zero_add]; omega
    | succ k ih =>
      have h1 : k + 1 < m → (k + 1) * (B + 1) ≤ s (n + 2 * (k + 1)) := fun hk => by
        have := hch (n + 2 * (k + 1)) (by omega) (by omega) (hCE (k + 1) hk (by omega))
        rw [show n + 2 * (k + 1) - 1 = n + 2 * k + 1 by omega, (hO k hk).1] at this
        have := ih.2 hk; rw [hsucc]; omega
      refine ⟨h1, fun hk => ?_⟩
      have := hch (n + 2 * (k + 1) + 1) (by omega) (by omega) (hCO (k + 1) hk)
      rw [show n + 2 * (k + 1) + 1 - 1 = n + 2 * (k + 1) by omega,
        (hE (k + 1) (by omega)).1] at this
      have := h1 (by omega); omega
  -- upper bounds, from the end of `J₀`
  have up : ∀ d, (∀ j, j + d + 1 = m → s (n + 2 * j) ≤ j * (B + 1)) ∧
      (∀ j, j + d + 2 = m → s (n + 2 * j + 1) ≤ j * (B + 1) + B) := by
    have hodd : ∀ d, (∀ j, j + d + 1 = m → s (n + 2 * j) ≤ j * (B + 1)) →
        ∀ j, j + d + 2 = m → s (n + 2 * j + 1) ≤ j * (B + 1) + B := fun d he j hj => by
      have := hch (n + 2 * (j + 1)) (by omega) (by omega) (hCE (j + 1) (by omega) (by omega))
      rw [show n + 2 * (j + 1) - 1 = n + 2 * j + 1 by omega, (hO j (by omega)).1] at this
      have := he (j + 1) (by omega); rw [hsucc] at this; omega
    intro d
    induction d with
    | zero =>
      have he : ∀ j, j + 0 + 1 = m → s (n + 2 * j) ≤ j * (B + 1) := fun j hj => by
        have := hD (n + 2 * j) (by omega)
        rw [(hE j (by omega)).1] at this
        have := hsucc j; rw [show j + 1 = m by omega] at this; omega
      exact ⟨he, hodd 0 he⟩
    | succ d ih =>
      have he : ∀ j, j + (d + 1) + 1 = m → s (n + 2 * j) ≤ j * (B + 1) := fun j hj => by
        have := hch (n + 2 * j + 1) (by omega) (by omega) (hCO j (by omega))
        rw [show n + 2 * j + 1 - 1 = n + 2 * j by omega, (hE j (by omega)).1] at this
        have := ih.2 j (by omega); omega
      exact ⟨he, hodd (d + 1) he⟩
  have hsep : ∀ j, j + 1 < m → s (n + 2 * j + 1) = j * (B + 1) + B := fun j hj => by
    have := (lo j).2 hj; have := (up (m - j - 2)).2 j (by omega); omega
  -- the single-machine instance
  let L : ℕ → ℕ := fun i => if i < n then a i else 1
  let R : ℕ → ℕ := fun i => if i < n then 0 else (i - n + 1) * (B + 1) - 1
  let D : ℕ → ℕ := fun i => if i < n then m * (B + 1) - 1 else (i - n + 1) * (B + 1)
  let s'' : ℕ → ℕ := fun i => if i < n then s i else s (n + 2 * (i - n) + 1)
  have e1 : ∀ i < n, s'' i = s i := fun i hi => by simp only [s'', if_pos hi]
  have e2 : ∀ j, s'' (n + j) = s (n + 2 * j + 1) := fun j => by
    simp only [s'', if_neg (show ¬ n + j < n by omega), Nat.add_sub_cancel_left]
  have hLI : ∀ i < n, L i = a i := fun i hi => by simp only [L, if_pos hi]
  have hLS : ∀ j, L (n + j) = 1 := fun j => by
    simp only [L, if_neg (show ¬ n + j < n by omega)]
  refine srr_bwd n m B a hm L R D
    (fun i hi => ⟨by simp only [L, if_pos hi], by simp only [R, if_pos hi],
      by simp only [D, if_pos hi]⟩)
    (fun j hj => ⟨by simp only [L, if_neg (show ¬ n + j < n by omega)],
      by simp only [R, if_neg (show ¬ n + j < n by omega), Nat.add_sub_cancel_left],
      by simp only [D, if_neg (show ¬ n + j < n by omega), Nat.add_sub_cancel_left]⟩) s'' (fun i hi => ?_) (fun i hi i' hi' hii => ?_)
  · by_cases h : i < n
    · simp only [L, R, D, if_pos h, e1 i h]
      have := hD i (by omega); rw [(hI i h).1] at this; omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      simp only [L, R, D, if_neg (show ¬ n + j < n by omega), Nat.add_sub_cancel_left, e2]
      rw [hsep j (by omega)]; have := hsucc j; omega
  · by_cases h : i < n <;> by_cases h' : i' < n
    · have := hov i (by omega) i' (by omega) hii (by rw [(hI i h).2.1, (hI i' h').2.1])
      rw [(hI i h).1, (hI i' h').1] at this
      rwa [hLI i h, hLI i' h', e1 i h, e1 i' h']
    · obtain ⟨j', rfl⟩ : ∃ j, i' = n + j := ⟨i' - n, by omega⟩
      have := hov i (by omega) (n + 2 * j' + 1) (by omega) (by omega)
        (by rw [(hI i h).2.1, (hO j' (by omega)).2])
      rw [(hI i h).1, (hO j' (by omega)).1] at this
      rwa [hLI i h, hLS, e1 i h, e2]
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      have := hov (n + 2 * j + 1) (by omega) i' (by omega) (by omega)
        (by rw [(hI i' h').2.1, (hO j (by omega)).2])
      rw [(hI i' h').1, (hO j (by omega)).1] at this
      rwa [hLI i' h', hLS, e1 i' h', e2]
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j, i' = n + j := ⟨i' - n, by omega⟩
      have := hov (n + 2 * j + 1) (by omega) (n + 2 * j' + 1) (by omega) (by omega)
        (by rw [(hO j (by omega)).2, (hO j' (by omega)).2])
      rw [(hO j (by omega)).1, (hO j' (by omega)).1] at this
      rwa [hLS, hLS, e2, e2]

end Pnp.Karp.JobShop
