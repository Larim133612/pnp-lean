import Pnp.Karp.RPP
import Pnp.Karp.HamCompVerA

/-!
# RURAL POSTMAN ∈ NP: the verifier, part A (the rewriting scan)

The verifier keeps a working copy `W` of the matrix rows (code on stack `1`, the field `M` of the
HAMILTONIAN CYCLE layout `hv_HS`, `Pnp/Karp/HamVer.lean`).  A *rewriting scan* with row flags
`RF` (stack `15`) and column template `CT` (stack `16`, copied to `CC` for every row) reads the
code of `W` and pushes the code of the rewritten rows (reversed) onto `P` (stack `2`): a flagged
`pos` entry becomes `neg`; it also sets the flag `H` (stack `14`) if some flagged entry is `pos`
or `neg` (an edge).  `rv_rwP a b` runs it with the flags of stack `a` and the columns of `b`,
then moves the result back to `M`.

* `rv_rw`, `rv_hit`: what a rewriting scan computes;
* `rv_ex_rwP`: its execution.
-/

namespace Pnp.Karp.RPP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham

/-! ## Semantics -/

/-- `pos` or `neg` (an edge entry). -/
def rv_isE : SatSym → Bool
  | pos => true
  | neg => true
  | _ => false

/-- The rewritten symbol (row flag `g`, column bit `c`). -/
def rv_sym (g c : Bool) (x : SatSym) : SatSym := if g && c && isPos x then neg else x

/-- The rewritten row. -/
def rv_rwR : List SatSym → Str → Bool → List SatSym
  | [], _, _ => []
  | x :: r, C, g => rv_sym g (C.headD false) x :: rv_rwR r C.tail g

/-- Some flagged entry of the row is an edge entry. -/
def rv_hitR : List SatSym → Str → Bool → Bool
  | [], _, _ => false
  | x :: r, C, g => (g && C.headD false && rv_isE x) || rv_hitR r C.tail g

/-- The rewritten rows. -/
def rv_rw (C : Str) : List (List SatSym) → Str → List (List SatSym)
  | [], _ => []
  | r :: rows, RF => rv_rwR r C (RF.headD false) :: rv_rw C rows RF.tail

/-- Some flagged entry is an edge entry. -/
def rv_hit (C : Str) : List (List SatSym) → Str → Bool
  | [], _ => false
  | r :: rows, RF => rv_hitR r C (RF.headD false) || rv_hit C rows RF.tail

theorem rv_rw_cons_headD (C : Str) (rows : List (List SatSym)) (L : Str) :
    rv_rw C rows (L.headD false :: L.tail) = rv_rw C rows L := by
  cases rows <;> simp [rv_rw]

theorem rv_hit_cons_headD (C : Str) (rows : List (List SatSym)) (L : Str) :
    rv_hit C rows (L.headD false :: L.tail) = rv_hit C rows L := by
  cases rows <;> simp [rv_hit]

theorem rv_sym_ne_sep (g c : Bool) (x : SatSym) (hx : x ≠ sep) : rv_sym g c x ≠ sep := by
  unfold rv_sym; split_ifs <;> simp_all

theorem rv_rwR_sep : ∀ (r : List SatSym) (C : Str) (g : Bool), sep ∉ r → sep ∉ rv_rwR r C g
  | [], _, _, _ => by simp [rv_rwR]
  | x :: r, C, g, h => by
    have hx : x ≠ sep := fun e => h (e ▸ List.mem_cons_self ..)
    have hr : sep ∉ r := fun e => h (List.mem_cons_of_mem _ e)
    simp only [rv_rwR, List.mem_cons, not_or]
    exact ⟨fun e => rv_sym_ne_sep _ _ x hx e.symm, rv_rwR_sep r C.tail g hr⟩

theorem rv_rw_sep (C : Str) : ∀ (rows : List (List SatSym)) (RF : Str), (∀ r ∈ rows, sep ∉ r) →
    ∀ r ∈ rv_rw C rows RF, sep ∉ r
  | [], _, _ => by simp [rv_rw]
  | r :: rows, RF, h => by
    intro r' hr'
    simp only [rv_rw, List.mem_cons] at hr'
    rcases hr' with rfl | hr'
    · exact rv_rwR_sep r C _ (h r (by simp))
    · exact rv_rw_sep C rows RF.tail (fun r'' h'' => h r'' (by simp [h''])) r' hr'

theorem rv_length_rwR : ∀ (r : List SatSym) (C : Str) (g : Bool), (rv_rwR r C g).length = r.length
  | [], _, _ => rfl
  | x :: r, C, g => by simp [rv_rwR, rv_length_rwR r]

theorem rv_length_enc_cons (r : List SatSym) (rows : List (List SatSym)) :
    (enc (r :: rows)).length = 2 * r.length + 2 + (enc rows).length := by
  rw [enc_cons, List.length_append, length_flatMap_ic]; simp; omega

theorem rv_length_enc_rw (C : Str) : ∀ (rows : List (List SatSym)) (RF : Str),
    (enc (rv_rw C rows RF)).length = (enc rows).length
  | [], _ => rfl
  | r :: rows, RF => by
    rw [rv_rw, rv_length_enc_cons, rv_length_enc_cons, rv_length_rwR, rv_length_enc_rw C rows]

theorem rv_length_rw (C : Str) : ∀ (rows : List (List SatSym)) (RF : Str),
    (rv_rw C rows RF).length = rows.length
  | [], _ => rfl
  | r :: rows, RF => by simp [rv_rw, rv_length_rw C rows]

/-! ## Commands -/

/-- Push the code of `x` onto `P` (reversed). -/
def rv_put (x : SatSym) : Cmd := .seq (.push 2 ((ic x).headD false)) (.push 2 ((ic x).getD 1 false))

/-- A `zero` entry: advance the column. -/
def rv_cz : Cmd := .seq (.pop 17 .skip .skip .skip) (rv_put zero)

/-- A `pos` entry. -/
def rv_cp : Cmd :=
  .pop 17 (rv_put pos) (rv_put pos)
    (.pop 18 (rv_put pos) (rv_put pos) (.seq (.push 18 true) (.seq hv_setH (rv_put neg))))

/-- A `neg` entry. -/
def rv_cn : Cmd := .pop 17 (rv_put neg) (rv_put neg) (.seq hv_hitS (rv_put neg))

def rv_scB : Cmd :=
  .pop 1 (.seq hv_endS .brk)
    (.pop 1 (.halt false) (.seq (rv_put sep) (.seq hv_endS hv_srS)) rv_cz)
    (.pop 1 (.halt false) rv_cp rv_cn)

def rv_scL : Cmd := .loop rv_scB

/-- One rewriting scan: row flags `RF`, column template `CT`. -/
def rv_rwCore : Cmd := .seq hv_srS (.seq rv_scL (.seq (drain 15) (.seq (drain 16) (move 2 1))))

def rv_rwP (a b : ℕ) : Cmd := .seq (copyVia a 15 10) (.seq (copyVia b 16 10) rv_rwCore)

/-! ## Execution -/

theorem rv_ex_put (x : SatSym) (s : hv_HS) :
    ExecLe (rv_put x) s.st (.norm {s with P := (ic x).reverse ++ s.P}.st) 2 := by
  refine ((ExecLe.push 2 _ _).seq_norm (ExecLe.push 2 _ _)).cast ?_ le_rfl
  simp only [hv_u2, hv_st2]
  cases x <;> rfl

theorem rv_ex_cz (s : hv_HS) :
    ExecLe rv_cz s.st (.norm {s with CC := s.CC.tail, P := (ic zero).reverse ++ s.P}.st) 4 := by
  have h1 : ExecLe (.pop 17 .skip .skip .skip) s.st (.norm {s with CC := s.CC.tail}.st) 2 := by
    have := hv_pop3 (k := 17) (σ := s.st) (ExecLe.skip _)
    simpa using this
  exact (h1.seq_norm (rv_ex_put zero _)).cast rfl le_rfl

theorem rv_pc {k : ℕ} {cn cf ct : Cmd} {σ : ℕ → Str} {b : Bool} {s : Str} {r : Res} {T T' : ℕ}
    (hk : σ k = b :: s) (h : ExecLe (if b then ct else cf) (update σ k s) r T) (hT : T + 1 ≤ T') :
    ExecLe (.pop k cn cf ct) σ r T' := (ExecLe.pop_cons hk h).mono hT

theorem rv_pn {k : ℕ} {cn cf ct : Cmd} {σ : ℕ → Str} {r : Res} {T T' : ℕ}
    (hk : σ k = []) (h : ExecLe cn σ r T) (hT : T + 1 ≤ T') :
    ExecLe (.pop k cn cf ct) σ r T' := (ExecLe.pop_nil hk h).mono hT

theorem rv_ex_cp (s : hv_HS) (g h : Bool) (hG : s.G = CookLevin.fl g)
    (hH : s.H = CookLevin.fl h) :
    ExecLe rv_cp s.st
      (.norm {s with CC := s.CC.tail, P := (ic (rv_sym g (s.CC.headD false) pos)).reverse ++ s.P,
                     H := CookLevin.fl (h || (g && s.CC.headD false && rv_isE pos))}.st) 8 := by
  rcases hC : s.CC with _ | ⟨_ | _, C'⟩
  · refine rv_pn (by simp [hC]) ((rv_ex_put pos s).cast ?_ le_rfl) (by omega)
    congr 1; cases s; simp_all [rv_sym, rv_isE, isPos]
  · refine rv_pc (b := false) (s := C') (by simp [hC]) ?_ (T := 2) (by omega)
    simp only [hv_u17, ↓reduceIte, Bool.false_eq_true]
    refine (rv_ex_put pos _).cast ?_ le_rfl
    congr 1; cases s; simp_all [rv_sym, rv_isE, isPos]
  · refine rv_pc (b := true) (s := C') (by simp [hC]) ?_ (T := 7) (by omega)
    simp only [hv_u17, ↓reduceIte]
    cases g
    · refine rv_pn (by simp [hG, CookLevin.fl]) ((rv_ex_put pos _).cast ?_ le_rfl) (by omega)
      congr 1; cases s; simp_all [rv_sym, rv_isE, isPos]
    · refine rv_pc (b := true) (s := []) (by simp [hG, CookLevin.fl]) ?_ (T := 6) (by omega)
      simp only [hv_u18, ↓reduceIte]
      have h1 := ExecLe.push 18 true {s with CC := C', G := []}.st
      simp only [hv_u18, hv_st18] at h1
      have h2 := hv_ex_setH {s with CC := C', G := [true]} h hH
      have h3 := rv_ex_put neg {s with CC := C', G := [true], H := CookLevin.fl true}
      refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
      congr 1; cases s; simp_all [rv_sym, rv_isE, isPos, CookLevin.fl]

theorem rv_ex_cn (s : hv_HS) (g h : Bool) (hG : s.G = CookLevin.fl g)
    (hH : s.H = CookLevin.fl h) :
    ExecLe rv_cn s.st
      (.norm {s with CC := s.CC.tail, P := (ic (rv_sym g (s.CC.headD false) neg)).reverse ++ s.P,
                     H := CookLevin.fl (h || (g && s.CC.headD false && rv_isE neg))}.st) 8 := by
  rcases hC : s.CC with _ | ⟨_ | _, C'⟩
  · refine rv_pn (by simp [hC]) ((rv_ex_put neg s).cast ?_ le_rfl) (by omega)
    congr 1; cases s; simp_all [rv_sym, rv_isE, isPos]
  · refine rv_pc (b := false) (s := C') (by simp [hC]) ?_ (T := 2) (by omega)
    simp only [hv_u17, ↓reduceIte, Bool.false_eq_true]
    refine (rv_ex_put neg _).cast ?_ le_rfl
    congr 1; cases s; simp_all [rv_sym, rv_isE, isPos]
  · refine rv_pc (b := true) (s := C') (by simp [hC]) ?_ (T := 7) (by omega)
    simp only [hv_u17, ↓reduceIte]
    have h1 := hv_ex_hitS {s with CC := C'} g h hG hH
    have h2 := rv_ex_put neg {s with CC := C', H := CookLevin.fl (h || g)}
    refine (h1.seq_norm h2).cast ?_ (by omega)
    congr 1; cases s; simp_all [rv_sym, rv_isE, isPos]

/-- One symbol (not `sep`) of a row. -/
theorem rv_ex_sym (x : SatSym) (hx : x ≠ sep) (s : hv_HS) (Q' : Str) (g h : Bool)
    (hM : s.M = ic x ++ Q') (hG : s.G = CookLevin.fl g) (hH : s.H = CookLevin.fl h) :
    ExecLe rv_scB s.st
      (.norm {s with M := Q', CC := s.CC.tail,
                     P := (ic (rv_sym g (s.CC.headD false) x)).reverse ++ s.P,
                     H := CookLevin.fl (h || (g && s.CC.headD false && rv_isE x))}.st) 10 := by
  unfold rv_scB
  cases x with
  | sep => exact absurd rfl hx
  | zero =>
    refine rv_pc (b := false) (s := true :: Q') (by simp [hM, ic]) ?_ (T := 5) (by omega)
    simp only [hv_u1, ↓reduceIte, Bool.false_eq_true]
    refine rv_pc (b := true) (s := Q') (by simp) ?_ (T := 4) (by omega)
    simp only [hv_u1, ↓reduceIte]
    refine (rv_ex_cz {s with M := Q'}).cast ?_ le_rfl
    congr 1; cases s; simp_all [rv_sym, rv_isE, isPos]
  | pos =>
    refine rv_pc (b := true) (s := false :: Q') (by simp [hM, ic]) ?_ (T := 9) (by omega)
    simp only [hv_u1, ↓reduceIte]
    refine rv_pc (b := false) (s := Q') (by simp) ?_ (T := 8) (by omega)
    simp only [hv_u1, ↓reduceIte, Bool.false_eq_true]
    exact (rv_ex_cp {s with M := Q'} g h hG hH).cast rfl le_rfl
  | neg =>
    refine rv_pc (b := true) (s := true :: Q') (by simp [hM, ic]) ?_ (T := 9) (by omega)
    simp only [hv_u1, ↓reduceIte]
    refine rv_pc (b := true) (s := Q') (by simp) ?_ (T := 8) (by omega)
    simp only [hv_u1, ↓reduceIte]
    exact (rv_ex_cn {s with M := Q'} g h hG hH).cast rfl le_rfl

theorem rv_bool_row (a b c d e : Bool) :
    (a || (b && ((c && d) || e))) = ((a || (b && c && d)) || (b && e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem rv_ex_row (C : Str) (Nb : ℕ) (hC : C.length ≤ Nb) (Q' : Str) :
    ∀ (r : List SatSym) (s : hv_HS) (g h h' : Bool) (P' : Str), sep ∉ r →
    s.M = r.flatMap ic ++ false :: false :: Q' → s.CT = C → s.G = CookLevin.fl g →
    s.H = CookLevin.fl h → s.T = [] → s.CC.length ≤ Nb → h' = (h || (g && rv_hitR r s.CC true)) →
    P' = ((rv_rwR r s.CC g).flatMap ic ++ [false, false]).reverse ++ s.P →
    ∀ (res : Res) (T' : ℕ), ExecLe rv_scL
      {s with M := Q', CC := C, G := CookLevin.fl (s.RF.headD false), RF := s.RF.tail,
              H := CookLevin.fl h', P := P'}.st res T' →
    ExecLe rv_scL s.st res (T' + (10 * r.length + 7 * Nb + 20))
  | [], s, g, h, h', P', _, hQ, hCT, hG, hH, hT, hCC, hh, hP, res, T', hk => by
    have hp := rv_ex_put sep {s with M := Q'}
    have he := hv_ex_endS {s with M := Q', P := (ic sep).reverse ++ s.P}
    have hs := hv_ex_srS {s with M := Q', P := (ic sep).reverse ++ s.P, CC := [], G := []} hT
      rfl rfl
    have hGl : s.G.length ≤ 1 := by rw [hG]; cases g <;> simp [CookLevin.fl]
    have hb : ExecLe rv_scB s.st
        (.norm {s with M := Q', CC := C, G := CookLevin.fl (s.RF.headD false), RF := s.RF.tail,
                       H := CookLevin.fl h', P := P'}.st) (7 * Nb + 18) := by
      refine ExecLe.pop_cons (b := false) (s := false :: Q') (by simp [hQ]) ?_
      refine ExecLe.pop_cons (b := false) (s := Q') (by simp) ?_
      simp only [hv_u1, Bool.false_eq_true, if_false]
      refine ((by simpa using hp : ExecLe (rv_put sep) _ _ 2).seq_norm
        (he.seq_norm hs)).cast ?_ (by simp [hCT]; omega)
      simp only [rv_hitR, Bool.and_false, Bool.or_false] at hh
      simp only [rv_rwR, List.flatMap_nil, List.nil_append] at hP
      congr 1; cases s; simp_all [ic]
    exact (ExecLe.loop_norm hb hk).cast rfl (by simp; omega)
  | x :: r, s, g, h, h', P', hr, hQ, hCT, hG, hH, hT, hCC, hh, hP, res, T', hk => by
    have hx : x ≠ sep := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : sep ∉ r := fun e => hr (List.mem_cons_of_mem _ e)
    set Q1 := r.flatMap ic ++ false :: false :: Q'
    have hb := rv_ex_sym x hx s Q1 g h (by simp [hQ, Q1]) hG hH
    have ih := rv_ex_row C Nb hC Q' r
      {s with M := Q1, CC := s.CC.tail,
              P := (ic (rv_sym g (s.CC.headD false) x)).reverse ++ s.P,
              H := CookLevin.fl (h || (g && s.CC.headD false && rv_isE x))} g
      (h || (g && s.CC.headD false && rv_isE x)) h' P' hr' rfl hCT hG rfl hT (by simp; omega)
      (by rw [hh]; simp only [rv_hitR, Bool.true_and]; exact rv_bool_row _ _ _ _ _)
      (by rw [hP]; simp [rv_rwR]) res T' hk
    exact (ExecLe.loop_norm hb ih).cast rfl (by simp; omega)

theorem rv_hitR_g : ∀ (r : List SatSym) (C : Str) (g : Bool), rv_hitR r C g = (g && rv_hitR r C true)
  | [], _, g => by cases g <;> rfl
  | x :: r, C, g => by simp only [rv_hitR, rv_hitR_g r C.tail g]; cases g <;> simp

theorem rv_ex_rows (C : Str) (Nb : ℕ) (hC : C.length ≤ Nb) :
    ∀ (rows : List (List SatSym)) (s : hv_HS) (g h : Bool), (∀ r ∈ rows, sep ∉ r) →
    s.M = enc rows → s.CT = C → s.CC = C → s.G = CookLevin.fl g → s.H = CookLevin.fl h →
    s.T = [] →
    ExecLe rv_scL s.st
      (.norm {s with M := [], CC := [], G := [], RF := s.RF.drop rows.length,
                     P := (enc (rv_rw C rows (g :: s.RF))).reverse ++ s.P,
                     H := CookLevin.fl (h || rv_hit C rows (g :: s.RF))}.st)
      (hv_Tsc Nb rows)
  | [], s, g, h, _, hQ, hCT, hCC, hG, hH, hT => by
    have he := hv_ex_endS s
    have hGl : s.G.length ≤ 1 := by rw [hG]; cases g <;> simp [CookLevin.fl]
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa [enc] using hQ)
      (he.seq_norm (ExecLe.brk _)))).cast ?_ (by simp [hv_Tsc, hCC]; omega)
    simp only [rv_hit, rv_rw, Bool.or_false]
    congr 1; cases s; simp_all [enc]
  | r :: rows, s, g, h, hrows, hQ, hCT, hCC, hG, hH, hT => by
    have hr : sep ∉ r := hrows r (by simp)
    have hrs : ∀ r ∈ rows, sep ∉ r := fun r' h => hrows r' (by simp [h])
    rw [enc_cons] at hQ
    set P1 := ((rv_rwR r C g).flatMap ic ++ [false, false]).reverse ++ s.P
    have ih := (rv_ex_rows C Nb hC rows
        {s with M := enc rows, CC := C, G := CookLevin.fl (s.RF.headD false), RF := s.RF.tail,
                H := CookLevin.fl (h || (g && rv_hitR r C true)), P := P1}
        (s.RF.headD false) (h || (g && rv_hitR r C true)) hrs rfl hCT rfl rfl rfl hT).cast
      (r' := .norm {s with M := [], CC := [], G := [], RF := s.RF.drop (r :: rows).length,
                           P := (enc (rv_rw C (r :: rows) (g :: s.RF))).reverse ++ s.P,
                           H := CookLevin.fl (h || rv_hit C (r :: rows) (g :: s.RF))}.st) ?_ le_rfl
    · exact (rv_ex_row C Nb hC (enc rows) r s g h _ P1 hr hQ hCT hG hH hT (by rw [hCC]; exact hC)
        (by rw [hCC]) (by rw [hCC]) _ _ ih).cast rfl (by simp [hv_Tsc]; omega)
    · simp only [rv_rw_cons_headD, rv_hit_cons_headD]
      have e1 := rv_hitR_g r C g
      simp only [rv_rw, rv_hit, List.headD_cons, List.tail_cons, enc_cons, e1, P1,
        List.drop_tail, List.length_cons, Bool.or_assoc]
      congr 2
      · simp [List.reverse_append, ic]

theorem rv_ex_rwCore (rows : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hP : s.P = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hCT : s.CT.length ≤ Nb) :
    ExecLe rv_rwCore s.st
      (.norm {s with RF := [], CT := [], M := enc (rv_rw s.CT rows s.RF),
                     H := CookLevin.fl (h || rv_hit s.CT rows s.RF)}.st)
      (2 * s.M.length + 7 * Nb + 2 * s.RF.length + hv_Tsc Nb rows + 16) := by
  have h2 := hv_ex_srS s hT hCC hG
  have h3 := rv_ex_rows s.CT Nb hCT rows
    {s with CC := s.CT, G := CookLevin.fl (s.RF.headD false), RF := s.RF.tail}
    (s.RF.headD false) h hsep hM rfl rfl rfl hH hT
  simp only [rv_rw_cons_headD, rv_hit_cons_headD] at h3
  have h4 := hv_ex_drain 15 {s with M := [], CC := [], G := [], RF := s.RF.tail.drop rows.length,
                                    P := (enc (rv_rw s.CT rows s.RF)).reverse ++ s.P,
                                    H := CookLevin.fl (h || rv_hit s.CT rows s.RF)}.st
  simp only [hv_u15, hv_st15] at h4
  have h5 := hv_ex_drain 16 {s with M := [], CC := [], G := [], RF := [],
                                    P := (enc (rv_rw s.CT rows s.RF)).reverse ++ s.P,
                                    H := CookLevin.fl (h || rv_hit s.CT rows s.RF)}.st
  simp only [hv_u16, hv_st16] at h5
  have h6 := exec_move (a := 2) (b := 1) (by decide) _ {s with M := [], CC := [], G := [],
                                                               RF := [], CT := [], P := (enc (rv_rw s.CT rows s.RF)).reverse ++ s.P,
                                                               H := CookLevin.fl (h || rv_hit s.CT rows s.RF)}.st rfl
  simp only [hv_u1, hv_u2, hv_st1, hv_st2] at h6
  refine (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (ExecLe.of h6))))).cast ?_ ?_
  · congr 1; cases s; simp_all
  · simp [hP, rv_length_enc_rw, hM]; omega

theorem rv_ex_rwP (a b : ℕ) (ha : a ≠ 15 ∧ a ≠ 16 ∧ a ≠ 10) (hb : b ≠ 15 ∧ b ≠ 16 ∧ b ≠ 10)
    (rows : List (List SatSym)) (Nb : ℕ) (s : hv_HS) (h : Bool)
    (hsep : ∀ r ∈ rows, sep ∉ r) (hM : s.M = enc rows) (hP : s.P = []) (hCC : s.CC = [])
    (hG : s.G = []) (hT : s.T = []) (hH : s.H = CookLevin.fl h) (hRF : s.RF = [])
    (hCT : s.CT = []) (hab : (s.st a).length ≤ Nb ∧ (s.st b).length ≤ Nb)
    (hb' : {s with RF := s.st a}.st b = s.st b) :
    ExecLe (rv_rwP a b) s.st
      (.norm {s with M := enc (rv_rw (s.st b) rows (s.st a)),
                     H := CookLevin.fl (h || rv_hit (s.st b) rows (s.st a))}.st)
      (2 * s.M.length + 19 * Nb + hv_Tsc Nb rows + 24) := by
  have h1 := hv_ex_copy (a := a) (b := 15) ha.1 ha.2.2 (by decide) s.st (by simpa)
  simp only [hv_st15, hv_u15, hRF, List.append_nil] at h1
  have h2 : ExecLe (copyVia b 16 10) {s with RF := s.st a}.st
      (.norm {s with RF := s.st a, CT := s.st b}.st) (5 * (s.st b).length + 4) := by
    have := hv_ex_copy (a := b) (b := 16) hb.2.1 hb.2.2 (by decide) {s with RF := s.st a}.st
      (by simpa)
    rw [hb'] at this
    simpa [hCT] using this
  have h3 := rv_ex_rwCore rows Nb {s with RF := s.st a, CT := s.st b} h hsep hM hP hCC hG hT
    hH hab.2
  simp only at h3
  refine (h1.seq_norm (h2.seq_norm h3)).cast ?_ (by omega)
  congr 1; cases s; simp_all

end Pnp.Karp.RPP
