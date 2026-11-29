import Pnp.Karp.HitStrRed
import Pnp.Karp.MonoSatVer

/-!
# HITTING STRING: the row checks of the verifier

* `hsx_f w`: the length `n` of the first row of `w` and the rest `t` after its `sep`
  (`none` if `w` has no `sep`);
* `hsx_c2 t n 0 false`: every finished row of `t` has length `n` (`hsx_c2_iff`);
* the loops `hsx_l1` (reads the first row from stack `3`, one mark per symbol on stack `8`)
  and `hsx_l2` (checks the rows of the code on stack `6`: stack `8` holds the marks left,
  stack `9` the marks used, stack `10` an overflow flag).
-/

namespace Pnp.Karp.HitStr

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym

/-! ## The logical side -/

/-- The length of the first row and the rest of the word after it. -/
def hsx_f : List SatSym → Option (ℕ × List SatSym)
  | [] => none
  | sep :: w => some (0, w)
  | zero :: w => (hsx_f w).map fun p => (p.1 + 1, p.2)
  | pos :: w => (hsx_f w).map fun p => (p.1 + 1, p.2)
  | neg :: w => (hsx_f w).map fun p => (p.1 + 1, p.2)

/-- Row-length check: `r` marks left, `k` used, `o` overflow. -/
def hsx_c2 : List SatSym → ℕ → ℕ → Bool → Bool
  | [], _, _, _ => true
  | sep :: w, r, k, o => ((r == 0) && !o) && hsx_c2 w k 0 false
  | zero :: w, r, k, o => hsx_c2 w (r - 1) (k + 1) (o || r == 0)
  | pos :: w, r, k, o => hsx_c2 w (r - 1) (k + 1) (o || r == 0)
  | neg :: w, r, k, o => hsx_c2 w (r - 1) (k + 1) (o || r == 0)

theorem hsx_f_none : ∀ (w : List SatSym), hsx_f w = none → ∀ cur, clausesAux w cur = []
  | [], _, _ => rfl
  | sep :: w, h, _ => by simp [hsx_f] at h
  | zero :: w, h, cur => by
    simp only [hsx_f, Option.map_eq_none_iff] at h; exact hsx_f_none w h _
  | pos :: w, h, cur => by
    simp only [hsx_f, Option.map_eq_none_iff] at h; exact hsx_f_none w h _
  | neg :: w, h, cur => by
    simp only [hsx_f, Option.map_eq_none_iff] at h; exact hsx_f_none w h _

theorem hsx_f_some : ∀ (w : List SatSym) (n : ℕ) (t : List SatSym), hsx_f w = some (n, t) →
    ∀ cur, t.length < w.length ∧ ∃ h : List SatSym, h.length = n ∧
      clausesAux w cur = (cur.reverse ++ h) :: clausesAux t []
  | [], _, _, h, _ => by simp [hsx_f] at h
  | s :: w, n, t, h, cur => by
    by_cases hs : s = sep
    · subst hs
      simp only [hsx_f, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp, [], rfl, by simp [clausesAux]⟩
    have hm : (hsx_f w).map (fun p => (p.1 + 1, p.2)) = some (n, t) := by
      cases s <;> simp_all [hsx_f]
    obtain ⟨⟨m, t'⟩, hp, he⟩ := Option.map_eq_some_iff.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hl, h', hh, hc⟩ := hsx_f_some w m t' hp (s :: cur)
    refine ⟨by simp; omega, s :: h', by simp [hh], ?_⟩
    have e : clausesAux (s :: w) cur = clausesAux w (s :: cur) := by
      cases s <;> simp_all [clausesAux]
    rw [e, hc]; simp

theorem hsx_c2_iff : ∀ (w cur : List SatSym) (n : ℕ),
    hsx_c2 w (n - cur.length) cur.length (decide (n < cur.length)) = true ↔
      ∀ c ∈ clausesAux w cur, c.length = n
  | [], cur, n => by simp [hsx_c2, clausesAux]
  | s :: w, cur, n => by
    by_cases hs : s = sep
    · subst hs
      have ih := hsx_c2_iff w [] n
      simp only [List.length_nil, Nat.sub_zero, Nat.not_lt_zero, decide_false] at ih
      by_cases hc : cur.length = n
      · simp [hsx_c2, clausesAux, hc, ih]
      · simp only [hsx_c2, clausesAux, List.mem_cons, forall_eq_or_imp, List.length_reverse, hc,
          false_and, iff_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, not_lt, not_and]
        intro h1 h2; omega
    have ih := hsx_c2_iff w (s :: cur) n
    simp only [List.length_cons] at ih
    have e : clausesAux (s :: w) cur = clausesAux w (s :: cur) := by
      cases s <;> simp_all [clausesAux]
    have e1 : n - cur.length - 1 = n - (cur.length + 1) := by omega
    have e2 : (decide (n < cur.length) || (n - cur.length == 0)) = decide (n < cur.length + 1) :=
      Bool.eq_iff_iff.2 (by simp; omega)
    have e3 : hsx_c2 (s :: w) (n - cur.length) cur.length (decide (n < cur.length)) =
        hsx_c2 w (n - cur.length - 1) (cur.length + 1)
          (decide (n < cur.length) || (n - cur.length == 0)) := by
      cases s <;> simp_all [hsx_c2]
    rw [e, e3, e1, e2, ih]

/-- `x` hits `a` at a position `< |a|` iff `a` is satisfied as a clause. -/
theorem hsx_hits_iff (x : ℕ → Bool) (a : List SatSym) : hits a.length x a ↔ ClauseSat x a := by
  unfold hits ClauseSat
  refine exists_congr fun i => and_congr_right fun _ => ?_
  cases a.getD i zero <;> simp [litTrue]

/-- The first-row check of the verifier. -/
def hsx_ok (w : List SatSym) : Bool :=
  match hsx_f w with
  | none => false
  | some p => hsx_c2 p.2 p.1 0 false

/-- The rows after the first one. -/
def hsx_tl (w : List SatSym) : List SatSym :=
  match hsx_f w with
  | none => []
  | some p => p.2

/-- The checking relation of HITTING STRING. -/
def hsx_R (w : List SatSym) (y : List Bool) : Prop := hsx_ok w = true ∧ SatRel (hsx_tl w) y

theorem hsx_lang_iff (w : List SatSym) :
    HSLang w ↔ ∃ y : List Bool, y.length ≤ w.length ∧ hsx_R w y := by
  unfold HSLang hsx_R hsx_ok hsx_tl
  cases hf : hsx_f w with
  | none =>
    have hc : clauses w = [] := hsx_f_none w hf []
    simp [hc]
  | some p =>
    obtain ⟨n, t⟩ := p
    obtain ⟨htl, h, hl, hc⟩ := hsx_f_some w n t hf []
    have hc' : clauses w = h :: clauses t := by simpa [clauses] using hc
    have hok := hsx_c2_iff t [] n
    simp only [List.length_nil, Nat.sub_zero, Nat.not_lt_zero, decide_false] at hok
    rw [hc']
    simp only [hok, hl]
    constructor
    · rintro ⟨hlen, x, hx⟩
      have hs : SATLang t := (clauses_sat_iff t).2 ⟨x, fun c hc => by
        have := hx c hc; rw [← hlen c hc] at this; exact (hsx_hits_iff x c).1 this⟩
      obtain ⟨y, hy, hR⟩ := (satLang_iff t).1 hs
      exact ⟨y, by omega, hlen, hR⟩
    · rintro ⟨y, -, hlen, hy⟩
      refine ⟨hlen, ?_⟩
      obtain ⟨x, hx⟩ := (clauses_sat_iff t).1 ⟨_, hy⟩
      exact ⟨x, fun c hc => by rw [← hlen c hc]; exact (hsx_hits_iff x c).2 (hx c hc)⟩

/-! ## Loop 1: the first row -/

def hsx_B1 : Cmd :=
  .pop 3 (.halt false) (.pop 3 (.halt false) .brk (.push 8 true))
    (.pop 3 (.halt false) (.push 8 true) (.push 8 true))

def hsx_l1 : Cmd := .loop hsx_B1

/-- What `hsx_l1` produces. -/
def hsx_r1 (σ : ℕ → Str) : List SatSym → Res
  | [] => .halt false
  | sep :: w => .norm (update σ 3 (w.flatMap ic))
  | zero :: w => hsx_r1 (update σ 8 (true :: σ 8)) w
  | pos :: w => hsx_r1 (update σ 8 (true :: σ 8)) w
  | neg :: w => hsx_r1 (update σ 8 (true :: σ 8)) w

theorem hsx_r1_upd3 : ∀ (w : List SatSym) (σ : ℕ → Str) (X : Str),
    hsx_r1 (update σ 3 X) w = hsx_r1 σ w
  | [], _, _ => rfl
  | sep :: w, σ, X => by simp [hsx_r1]
  | zero :: w, σ, X => by
    simp only [hsx_r1]
    rw [update_of_ne (by decide), update_comm (by decide), hsx_r1_upd3]
  | pos :: w, σ, X => by
    simp only [hsx_r1]
    rw [update_of_ne (by decide), update_comm (by decide), hsx_r1_upd3]
  | neg :: w, σ, X => by
    simp only [hsx_r1]
    rw [update_of_ne (by decide), update_comm (by decide), hsx_r1_upd3]

theorem hsx_r1_none : ∀ (w : List SatSym) (σ : ℕ → Str), hsx_f w = none →
    hsx_r1 σ w = .halt false
  | [], _, _ => rfl
  | s :: w, σ, h => by
    cases s
    case sep => simp [hsx_f] at h
    all_goals
      simp only [hsx_f, Option.map_eq_none_iff] at h
      simp only [hsx_r1]; exact hsx_r1_none w _ h

theorem hsx_r1_some : ∀ (w : List SatSym) (n : ℕ) (t : List SatSym) (σ : ℕ → Str),
    hsx_f w = some (n, t) →
    hsx_r1 σ w = .norm (update (update σ 8 (List.replicate n true ++ σ 8)) 3 (t.flatMap ic))
  | [], _, _, _, h => by simp [hsx_f] at h
  | s :: w, n, t, σ, h => by
    cases s
    case sep =>
      simp only [hsx_f, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hsx_r1]
    all_goals
      simp only [hsx_f] at h
      obtain ⟨⟨m, t'⟩, hp, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [hsx_r1]
      rw [hsx_r1_some w m t' _ hp, update_idem]
      simp [List.replicate_succ']

theorem hsx_ex_l1 : ∀ (w : List SatSym) (σ : ℕ → Str), σ 3 = w.flatMap ic →
    ExecLe hsx_l1 σ (hsx_r1 σ w) (3 * w.length + 2)
  | [], σ, h3 => (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using h3) (ExecLe.halt false _))).cast
      rfl (by simp)
  | s :: w, σ, h3 => by
    simp only [List.flatMap_cons] at h3
    cases s
    case sep =>
      simp only [ic, List.cons_append, List.nil_append] at h3
      refine (ExecLe.loop_brk (ExecLe.pop_cons h3 (ExecLe.pop_cons (by rw [update_self])
        (by rw [update_idem]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ExecLe.brk _)))).cast (by simp [hsx_r1]) (by simp; omega)
    all_goals
      simp only [ic, List.cons_append, List.nil_append] at h3
      have ih := hsx_ex_l1 w (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8)) (by simp)
      have hb : ExecLe hsx_B1 σ (.norm (update (update σ 3 (w.flatMap ic)) 8 (true :: σ 8))) 3 := by
        refine ExecLe.pop_cons h3 (ExecLe.pop_cons (by rw [update_self]) ?_)
        rw [update_idem]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (ExecLe.push 8 true _).cast (by simp) le_rfl
      refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
      simp only [hsx_r1]
      rw [update_comm (by decide : (3 : ℕ) ≠ 8), hsx_r1_upd3]

end Pnp.Karp.HitStr
