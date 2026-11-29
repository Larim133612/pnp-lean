import Pnp.Karp.IndMatchVerA

/-!
# INDUCED MATCHING ∈ NP: the triple loop

`imv_trip p q r` (`p, q, r ∈ {R, N}` = stacks `0`, `4`): for every set bit `u` of the list on
`p`, `x` of the list on `r`, `v` of the list on `q` (one-hot on `X`, `Z`, `Y`), check
`imv_ok rows u v x`: `u, v, x` not pairwise distinct, or not both `u — v` and `u — x`.

* `imv_ex_trip`: halt `false` unless `imv_tripB rows P Q R`, otherwise the state is unchanged;
* `imv_ok_iff`: the meaning of `imv_ok` in terms of `tAdj`.
-/

namespace Pnp.Karp.IndMatch

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.MTsp Pnp.Karp.TFIS

/-- Halt `false` if `X — Y` and `X — Z`. -/
def imv_stp : Cmd := tfv_tst 6 7 (tfv_tst 6 8 (.halt false))

def imv_Tst (Nb : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  2 * (tfv_Tp Nb rows Lm + 2) + 1

theorem imv_ex_stp (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : tfv_Emp rows s) (hX : s.X.length ≤ Nb) (hY : s.Y.length ≤ Nb)
    (hZ : s.Z.length ≤ Nb) :
    ExecLe imv_stp s.st
      (if !(hv_edgeB rows s.X s.Y && hv_edgeB rows s.X s.Z) then .norm s.st else .halt false)
      (imv_Tst Nb rows s.M.length) := by
  have h2 := tfv_ex_tst rows Nb hsep 6 8 (by omega) (by omega) s he hX hZ _ _ _
    (ExecLe.halt false s.st)
  have h1 := tfv_ex_tst rows Nb hsep 6 7 (by omega) (by omega) s he hX hY _ _ _ h2
  simp only [hv_st6, hv_st7, hv_st8] at h1
  refine h1.cast ?_ (by unfold imv_Tst; omega)
  rcases Bool.eq_false_or_eq_true (hv_edgeB rows s.X s.Y) with e1 | e1 <;>
  rcases Bool.eq_false_or_eq_true (hv_edgeB rows s.X s.Z) with e3 | e3 <;> simp [e1, e3]

def imv_body : Cmd := tfv_ne 6 7 (tfv_ne 7 8 (tfv_ne 6 8 imv_stp))

/-- What the body checks for `u` (on `X`), `v` (on `Y`), `x` (on `Z`). -/
def imv_ok (rows : List (List SatSym)) (u v x : ℕ) : Bool :=
  decide (u = v) || (decide (v = x) || (decide (u = x) ||
    !(hv_edgeB rows (mtv_oh u) (mtv_oh v) && hv_edgeB rows (mtv_oh u) (mtv_oh x))))

def imv_Tb (Nb : ℕ) (rows : List (List SatSym)) (Lm : ℕ) : ℕ :=
  imv_Tst Nb rows Lm + 3 * (15 * Nb + 18)

theorem imv_ex_body (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (s : hv_HS) (he : tfv_Emp rows s) (u v x : ℕ) (hX : s.X = mtv_oh u) (hY : s.Y = mtv_oh v)
    (hZ : s.Z = mtv_oh x) (hu : u < Nb) (hv : v < Nb) (hx : x < Nb) :
    ExecLe imv_body s.st (if imv_ok rows u v x then .norm s.st else .halt false)
      (imv_Tb Nb rows s.M.length) := by
  have hX' : s.X.length ≤ Nb := by rw [hX, mtv_length_oh]; omega
  have hY' : s.Y.length ≤ Nb := by rw [hY, mtv_length_oh]; omega
  have hZ' : s.Z.length ≤ Nb := by rw [hZ, mtv_length_oh]; omega
  have h0 := imv_ex_stp rows Nb hsep s he hX' hY' hZ'
  have h1 := tfv_ex_ne _ _ _ Nb 6 8 (by omega) (by omega) s he.hF he.hXC he.hT hX' hZ' h0
  have h2 := tfv_ex_ne _ _ _ Nb 7 8 (by omega) (by omega) s he.hF he.hXC he.hT hY' hZ' h1
  have h3 := tfv_ex_ne _ _ _ Nb 6 7 (by omega) (by omega) s he.hF he.hXC he.hT hX' hY' h2
  simp only [hv_st6, hv_st7, hv_st8, hX, hY, hZ, mtv_length_oh, Nat.add_right_cancel_iff] at h3
  exact h3.cast rfl (by unfold imv_Tb; omega)

/-! ## The three loops -/

def imv_Tl (Nb T : ℕ) : ℕ := Nb * (T + 3) + 7 * Nb + 12

theorem imv_Tl_mono {L Nb T : ℕ} (h : L ≤ Nb) : L * (T + 3) + 7 * L + 12 ≤ imv_Tl Nb T := by
  unfold imv_Tl; have := Nat.mul_le_mul_right (T + 3) h; omega

def imv_in (q : ℕ) : Cmd := imv_sfC q 11 7 imv_body

theorem imv_ex_in (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (q : ℕ) (hq : q = 0 ∨ q = 4) (s : hv_HS) (he : tfv_Emp rows s) (u x : ℕ)
    (hX : s.X = mtv_oh u) (hZ : s.Z = mtv_oh x) (hY : s.Y = []) (hK : s.K = [])
    (hu : u < Nb) (hx : x < Nb) (hQ : (s.st q).length ≤ Nb) :
    ExecLe (imv_in q) s.st
      (if imv_all (fun v => imv_ok rows u v x) 0 (s.st q) then .norm s.st else .halt false)
      (imv_Tl Nb (imv_Tb Nb rows s.M.length)) := by
  have hq' : q ≠ 11 ∧ q ≠ 7 ∧ q ≠ 10 := by omega
  refine (imv_ex_sfC q 11 7 (by decide) (by decide) (by decide) hq'.1 hq'.2.1 hq'.2.2 _ s.st
    _ _ Nb (by simpa using he.hT) (by simpa using hY) (by simpa using hK) hQ
    (fun b V hb => ?_)).cast rfl (imv_Tl_mono hQ)
  rw [hv_u7, hv_u11]
  exact imv_ex_body rows Nb hsep {s with Y := mtv_oh b, K := V}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u b x hX rfl hZ hu hb hx

def imv_mid (q r : ℕ) : Cmd := imv_sfC r 9 8 (imv_in q)

theorem imv_ex_mid (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (q r : ℕ) (hq : q = 0 ∨ q = 4) (hr : r = 0 ∨ r = 4) (s : hv_HS) (he : tfv_Emp rows s)
    (u : ℕ) (hX : s.X = mtv_oh u) (hZ : s.Z = []) (hS : s.S = []) (hY : s.Y = [])
    (hK : s.K = []) (hu : u < Nb) (hQ : (s.st q).length ≤ Nb) (hR : (s.st r).length ≤ Nb) :
    ExecLe (imv_mid q r) s.st
      (if imv_all (fun x => imv_all (fun v => imv_ok rows u v x) 0 (s.st q)) 0 (s.st r) then
        .norm s.st else .halt false) (imv_Tl Nb (imv_Tl Nb (imv_Tb Nb rows s.M.length))) := by
  have hr' : r ≠ 9 ∧ r ≠ 8 ∧ r ≠ 10 := by omega
  refine (imv_ex_sfC r 9 8 (by decide) (by decide) (by decide) hr'.1 hr'.2.1 hr'.2.2 _ s.st
    _ _ Nb (by simpa using he.hT) (by simpa using hZ) (by simpa using hS) hR
    (fun x V hx => ?_)).cast rfl (imv_Tl_mono hR)
  rw [hv_u8, hv_u9]
  have e : ({s with Z := mtv_oh x, S := V} : hv_HS).st q = s.st q := by
    rcases hq with rfl | rfl <;> rfl
  have := imv_ex_in rows Nb hsep q hq {s with Z := mtv_oh x, S := V}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u x hX rfl hY hK hu hx (by rw [e]; exact hQ)
  rw [e] at this
  exact this

def imv_trip (p q r : ℕ) : Cmd := imv_sfC p 5 6 (imv_mid q r)

/-- What the triple loop computes. -/
def imv_tripB (rows : List (List SatSym)) (P Q R : Str) : Bool :=
  imv_all (fun u => imv_all (fun x => imv_all (fun v => imv_ok rows u v x) 0 Q) 0 R) 0 P

theorem imv_ex_trip (rows : List (List SatSym)) (Nb : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (p q r : ℕ) (hp : p = 0 ∨ p = 4) (hq : q = 0 ∨ q = 4) (hr : r = 0 ∨ r = 4) (s : hv_HS)
    (he : tfv_Emp rows s) (hX : s.X = []) (hI : s.I = []) (hZ : s.Z = []) (hS : s.S = [])
    (hY : s.Y = []) (hK : s.K = []) (hP : (s.st p).length ≤ Nb) (hQ : (s.st q).length ≤ Nb)
    (hR : (s.st r).length ≤ Nb) :
    ExecLe (imv_trip p q r) s.st
      (if imv_tripB rows (s.st p) (s.st q) (s.st r) then .norm s.st else .halt false)
      (imv_Tl Nb (imv_Tl Nb (imv_Tl Nb (imv_Tb Nb rows s.M.length)))) := by
  have hp' : p ≠ 5 ∧ p ≠ 6 ∧ p ≠ 10 := by omega
  refine (imv_ex_sfC p 5 6 (by decide) (by decide) (by decide) hp'.1 hp'.2.1 hp'.2.2 _ s.st
    _ _ Nb (by simpa using he.hT) (by simpa using hX) (by simpa using hI) hP
    (fun u V hu => ?_)).cast rfl (imv_Tl_mono hP)
  rw [hv_u6, hv_u5]
  have eq : ({s with X := mtv_oh u, I := V} : hv_HS).st q = s.st q := by
    rcases hq with rfl | rfl <;> rfl
  have er : ({s with X := mtv_oh u, I := V} : hv_HS).st r = s.st r := by
    rcases hr with rfl | rfl <;> rfl
  have := imv_ex_mid rows Nb hsep q r hq hr {s with X := mtv_oh u, I := V}
    (by obtain ⟨⟩ := he; constructor <;> assumption) u rfl hZ hS hY hK hu
    (by rw [eq]; exact hQ) (by rw [er]; exact hR)
  rw [eq, er] at this
  exact this

/-! ## Meaning of the check -/

theorem imv_ok_iff (rows : List (List SatSym)) (u v x : ℕ) :
    imv_ok rows u v x = true ↔ (u ≠ v → v ≠ x → u ≠ x → ¬ (tAdj rows u v ∧ tAdj rows u x)) := by
  unfold imv_ok tAdj
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff]
  have e1 := tfv_edgeB_oh rows u v
  have e3 := tfv_edgeB_oh rows u x
  constructor
  · rintro (h | h | h | h | h) h1 h2 h3 ⟨⟨_, a1⟩, ⟨_, a3⟩⟩
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · rw [h] at e1; exact absurd (e1.2 a1) (by simp)
    · rw [h] at e3; exact absurd (e3.2 a3) (by simp)
  · intro H
    by_cases huv : u = v
    · exact Or.inl huv
    by_cases hvx : v = x
    · exact Or.inr (Or.inl hvx)
    by_cases hux : u = x
    · exact Or.inr (Or.inr (Or.inl hux))
    refine Or.inr (Or.inr (Or.inr ?_))
    by_contra hc
    simp only [not_or, Bool.not_eq_false] at hc
    exact H huv hvx hux ⟨⟨huv, e1.1 hc.1⟩, ⟨hux, e3.1 hc.2⟩⟩

theorem imv_tripB_iff (rows : List (List SatSym)) (P Q R : Str) :
    imv_tripB rows P Q R = true ↔ ∀ u v x, P.getD u false = true → Q.getD v false = true →
      R.getD x false = true → u ≠ v → v ≠ x → u ≠ x → ¬ (tAdj rows u v ∧ tAdj rows u x) := by
  unfold imv_tripB
  simp only [imv_all_iff, Nat.zero_add, imv_ok_iff]
  constructor
  · intro h u v x hu hv hx; exact h u hu x hx v hv
  · intro h u hu x hx v hv; exact h u v x hu hv hx

end Pnp.Karp.IndMatch
