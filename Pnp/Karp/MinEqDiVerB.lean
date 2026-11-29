import Pnp.Karp.MinEqDiVerA

/-!
# MINIMUM EQUIVALENT DIGRAPH ∈ NP: building `B`, the outer loop

* `mdv_bld`: reads the code of the matrix `M` (stack `1`) symbol by symbol together with one bit
  of the certificate per symbol (stack `0`), and writes (reversed, on stack `3`) the code of the
  matrix of `B`: `sep` stays `sep`, a `pos` entry with bit `true` stays `pos`, everything else
  becomes `zero` (`mdv_bsym`, `mdv_bl`); it counts the `pos` entries of `B` on stack `2`.
* `mdv_outL`: the outer loop over the symbols of the code of `M` (stack `23`), with the row
  index `u` (stack `21`), the column index `v` (stack `20`), the remaining column budget `c`
  (stack `22`, reset to `n` (stack `19`) at every `sep`); for a `pos` entry with `c > 0` it checks
  a path from `u` to `v` along `B` (`mdv_path`).
-/

namespace Pnp.Karp.MinEqDi

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso

/-! ## Building the matrix of `B` -/

/-- The entry of `B` for the entry `x` of `M` and the certificate bit `b`. -/
def mdv_bsym : SatSym → Bool → SatSym
  | sep, _ => sep
  | pos, true => pos
  | _, _ => zero

/-- The symbols of `B` for the symbols `l` of `M` and the certificate bits `R`. -/
def mdv_bl : List SatSym → Str → List SatSym
  | [], _ => []
  | x :: l, R => mdv_bsym x (R.headD false) :: mdv_bl l R.tail

def mdv_pm : Cmd := .pop 0 .skip .skip .skip

def mdv_wz : Cmd := .seq (.push 3 false) (.push 3 true)

def mdv_bB : Cmd :=
  .pop 1 .brk
    (.pop 1 (.halt false) (.seq mdv_pm (.seq (.push 3 false) (.push 3 false)))
      (.seq mdv_pm mdv_wz))
    (.pop 1 (.halt false)
      (.pop 0 mdv_wz mdv_wz (.seq (.push 3 true) (.seq (.push 3 false) (.push 2 true))))
      (.seq mdv_pm mdv_wz))

def mdv_bld : Cmd := .loop mdv_bB

/-- The state after one symbol. -/
def mdv_bSt (s : hv_HS) (rest : Str) (y : SatSym) : hv_HS :=
  {s with M := rest, R := s.R.tail, Q := (ic y).reverse ++ s.Q, P := (if y = pos then [true] else []) ++ s.P}

theorem mdv_ex_pm (s : hv_HS) : ExecLe mdv_pm s.st (.norm {s with R := s.R.tail}.st) 2 :=
  (hv_pop3 ((ExecLe.skip _).cast (by simp) le_rfl)).cast rfl le_rfl

theorem mdv_ex_wz (s : hv_HS) :
    ExecLe mdv_wz s.st (.norm {s with Q := true :: false :: s.Q}.st) 2 :=
  ((ExecLe.push 3 false _).seq_norm (ExecLe.push 3 true _)).cast (by simp) le_rfl

theorem mdv_ex_bB (x : SatSym) (rest : Str) (s : hv_HS) (hM : s.M = ic x ++ rest) :
    ExecLe mdv_bB s.st (.norm (mdv_bSt s rest (mdv_bsym x (s.R.headD false))).st) 6 := by
  have e : ∀ b : Bool, update (update s.st 1 (b :: rest)) 1 rest = {s with M := rest}.st := by
    intro b; simp
  cases x with
  | sep =>
    have h := ((mdv_ex_pm {s with M := rest}).seq_norm
      ((ExecLe.push 3 false _).seq_norm (ExecLe.push 3 false _))).cast
      (r' := .norm (mdv_bSt s rest (mdv_bsym sep (s.R.headD false))).st)
      (by simp [mdv_bSt, mdv_bsym, ic]) le_rfl
    exact (ExecLe.pop_cons (b := false) (s := false :: rest) (by simp [hM, ic])
      (ExecLe.pop_cons (b := false) (s := rest) (by simp) (e false ▸ h))).cast rfl (by omega)
  | zero =>
    have h := ((mdv_ex_pm {s with M := rest}).seq_norm (mdv_ex_wz _)).cast
      (r' := .norm (mdv_bSt s rest (mdv_bsym zero (s.R.headD false))).st)
      (by simp [mdv_bSt, mdv_bsym, ic]) le_rfl
    exact (ExecLe.pop_cons (b := false) (s := true :: rest) (by simp [hM, ic])
      (ExecLe.pop_cons (b := true) (s := rest) (by simp) (e true ▸ h))).cast rfl (by omega)
  | neg =>
    have h := ((mdv_ex_pm {s with M := rest}).seq_norm (mdv_ex_wz _)).cast
      (r' := .norm (mdv_bSt s rest (mdv_bsym neg (s.R.headD false))).st)
      (by simp [mdv_bSt, mdv_bsym, ic]) le_rfl
    exact (ExecLe.pop_cons (b := true) (s := true :: rest) (by simp [hM, ic])
      (ExecLe.pop_cons (b := true) (s := rest) (by simp) (e true ▸ h))).cast rfl (by omega)
  | pos =>
    rcases hR : s.R with _ | ⟨b, R'⟩
    · have h := (mdv_ex_wz {s with M := rest}).cast
        (r' := .norm (mdv_bSt s rest (mdv_bsym pos (s.R.headD false))).st)
        (by simp [mdv_bSt, mdv_bsym, ic, hR]) le_rfl
      have h2 := ExecLe.pop_nil (k := 0) (cf := mdv_wz)
        (ct := .seq (.push 3 true) (.seq (.push 3 false) (.push 2 true))) (by simp [hR]) h
      exact (ExecLe.pop_cons (b := true) (s := false :: rest) (by simp [hM, ic])
        (ExecLe.pop_cons (b := false) (s := rest) (by simp) (e false ▸ h2))).cast
        (by rw [hR]) (by omega)
    · have e2 : update {s with M := rest}.st 0 R' = {s with M := rest, R := R'}.st := by simp
      cases b
      · have h := (mdv_ex_wz {s with M := rest, R := R'}).cast
          (r' := .norm (mdv_bSt s rest (mdv_bsym pos (s.R.headD false))).st)
          (by simp [mdv_bSt, mdv_bsym, ic, hR]) le_rfl
        have h2 := ExecLe.pop_cons (k := 0) (cn := mdv_wz) (cf := mdv_wz)
          (ct := .seq (.push 3 true) (.seq (.push 3 false) (.push 2 true))) (b := false) (s := R')
          (by simp [hR]) (e2 ▸ h)
        exact (ExecLe.pop_cons (b := true) (s := false :: rest) (by simp [hM, ic])
          (ExecLe.pop_cons (b := false) (s := rest) (by simp) (e false ▸ h2))).cast
          (by rw [hR]) (by omega)
      · have h := ((ExecLe.push 3 true {s with M := rest, R := R'}.st).seq_norm
          ((ExecLe.push 3 false _).seq_norm (ExecLe.push 2 true _))).cast
          (r' := .norm (mdv_bSt s rest (mdv_bsym pos (s.R.headD false))).st)
          (by simp [mdv_bSt, mdv_bsym, ic, hR]) le_rfl
        have h2 := ExecLe.pop_cons (k := 0) (cn := mdv_wz) (cf := mdv_wz)
          (ct := .seq (.push 3 true) (.seq (.push 3 false) (.push 2 true))) (b := true) (s := R')
          (by simp [hR]) (e2 ▸ h)
        exact (ExecLe.pop_cons (b := true) (s := false :: rest) (by simp [hM, ic])
          (ExecLe.pop_cons (b := false) (s := rest) (by simp) (e false ▸ h2))).cast
          (by rw [hR]) (by omega)

theorem mdv_ex_bld : ∀ (l : List SatSym) (s : hv_HS), s.M = l.flatMap ic →
    ExecLe mdv_bld s.st
      (.norm {s with M := [], R := s.R.drop l.length, Q := ((mdv_bl l s.R).flatMap ic).reverse ++ s.Q, P := List.replicate ((mdv_bl l s.R).count pos) true ++ s.P}.st)
      (6 * l.length + 2)
  | [], s, h => (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using h) (ExecLe.brk _))).cast
      (by cases s; simp_all [mdv_bl]) (by simp)
  | x :: l, s, h => by
    have hb := mdv_ex_bB x (l.flatMap ic) s (by simpa using h)
    have ih := mdv_ex_bld l (mdv_bSt s (l.flatMap ic) (mdv_bsym x (s.R.headD false))) rfl
    refine (ExecLe.loop_norm hb ih).cast ?_ (by simp; omega)
    simp only [mdv_bSt, mdv_bl, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.count_cons, List.length_cons]
    congr 2
    rcases mdv_bsym x (s.R.headD false) with _ | _ | _ | _ <;>
      simp [List.replicate_succ']

theorem mdv_length_bl : ∀ (l : List SatSym) (R : Str), (mdv_bl l R).length = l.length
  | [], _ => rfl
  | x :: l, R => by simp [mdv_bl, mdv_length_bl l R.tail]

/-! ## The outer loop -/

/-- What the outer loop computes on the symbols `l` of `M` (row `u`, column `v`, budget `c`). -/
def mdv_oF (rows : List (List SatSym)) (n : ℕ) : List SatSym → ℕ → ℕ → ℕ → Str → Bool
  | [], _, _, _, _ => true
  | sep :: l, u, _, _, R => mdv_oF rows n l (u + 1) 0 n R
  | pos :: l, u, v, c + 1, R =>
    match mdv_pathF rows n u v R with
    | none => false
    | some R' => mdv_oF rows n l u (v + 1) c R'
  | pos :: l, u, v, 0, R => mdv_oF rows n l u (v + 1) 0 R
  | zero :: l, u, v, c, R => mdv_oF rows n l u (v + 1) (c - 1) R
  | neg :: l, u, v, c, R => mdv_oF rows n l u (v + 1) (c - 1) R

def mdv_sepC : Cmd := .seq (.push 21 true) (.seq (drain 20) (.seq (drain 22) (copyVia 19 22 10)))

def mdv_entC : Cmd := .seq (.pop 22 .skip .skip .skip) (.push 20 true)

def mdv_pathC : Cmd := .seq (copyVia 21 2 10) (.seq (copyVia 20 8 10) mdv_path)

def mdv_posC : Cmd :=
  .pop 22 (.push 20 true) (.seq mdv_pathC (.push 20 true)) (.seq mdv_pathC (.push 20 true))

def mdv_oB : Cmd :=
  .pop 23 (.halt true) (.pop 23 (.halt false) mdv_sepC mdv_entC)
    (.pop 23 (.halt false) mdv_posC mdv_entC)

def mdv_outL : Cmd := .loop mdv_oB

/-- The invariant of the outer loop. -/
structure mdv_OI (rows : List (List SatSym)) (n : ℕ) (t : siv_S) : Prop where
  hb : mdv_PI rows n t.b
  hP : t.b.P = []
  hZ : t.b.Z = []
  hNH : t.NH = List.replicate n true

theorem mdv_ok_path : siv_ok 19 mdv_path = true := by decide

theorem mdv_ex_sepC (n u v c : ℕ) (t : siv_S) (hT : t.b.T = []) (hNH : t.NH = List.replicate n true)
    (hu : t.RS = List.replicate u true) (hv : t.C0 = List.replicate v true)
    (hc : t.K2 = List.replicate c true) :
    ExecLe mdv_sepC t.st
      (.norm {t with RS := List.replicate (u + 1) true, C0 := [], K2 := List.replicate n true}.st)
      (2 * v + 2 * c + 5 * n + 9) := by
  have h1 := ExecLe.push 21 true t.st
  simp only [siv_st21, siv_u21] at h1
  set t1 : siv_S := {t with RS := true :: t.RS}
  have h2 := hv_ex_drain 20 t1.st
  simp only [siv_st20, siv_u20] at h2
  set t2 : siv_S := {t1 with C0 := []}
  have h3 := hv_ex_drain 22 t2.st
  simp only [siv_st22, siv_u22] at h3
  set t3 : siv_S := {t2 with K2 := []}
  have h4 := hv_ex_copy (a := 19) (b := 22) (by decide) (by decide) (by decide) t3.st
    (by simpa using hT)
  simp only [siv_st19, siv_st22, siv_u22] at h4
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast ?_ ?_
  · simp [t3, t2, t1, hNH, hu, List.replicate_succ]
  · simp [t3, t2, t1, hNH, hv, hc]; omega

theorem mdv_ex_entC (v c : ℕ) (t : siv_S) (hv : t.C0 = List.replicate v true)
    (hc : t.K2 = List.replicate c true) :
    ExecLe mdv_entC t.st
      (.norm {t with K2 := List.replicate (c - 1) true, C0 := List.replicate (v + 1) true}.st) 3 := by
  have h1 := hv_pop3 (k := 22) (ExecLe.skip (update t.st 22 (t.st 22).tail))
  simp only [siv_st22, siv_u22] at h1
  have h2 := ExecLe.push 20 true {t with K2 := t.K2.tail}.st
  simp only [siv_st20, siv_u20] at h2
  refine (h1.seq_norm h2).cast ?_ le_rfl
  simp [hc, hv, List.tail_replicate, List.replicate_succ]

/-- The result of `mdv_pathC`. -/
def mdv_pcR (t : siv_S) : Option Str → Res
  | none => .halt false
  | some R' => .norm {t with b := {t.b with R := R'}}.st

theorem mdv_ex_pathC (rows : List (List SatSym)) (n u v : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (t : siv_S) (hi : mdv_OI rows n t) (hu : t.RS = List.replicate u true)
    (hv : t.C0 = List.replicate v true) :
    ExecLe mdv_pathC t.st (mdv_pcR t (mdv_pathF rows n u v t.b.R))
      (5 * u + 5 * v + 8 + mdv_Tp n t.b.M.length (hv_Tsc n rows) (lpv_lead t.b.R) t.b.R.length u v) := by
  have hT := hi.hb.hT
  have h1 := hv_ex_copy (a := 21) (b := 2) (by decide) (by decide) (by decide) t.st
    (by simpa using hT)
  simp only [siv_st21, siv_st2, siv_u2] at h1
  set t1 : siv_S := {t with b := {t.b with P := List.replicate u true}}
  have h1' : ExecLe (copyVia 21 2 10) t.st (.norm t1.st) (5 * u + 4) :=
    h1.cast (by simp only [t1]; rw [hu, hi.hP, List.append_nil]) (by rw [hu]; simp)
  have h2 := hv_ex_copy (a := 20) (b := 8) (by decide) (by decide) (by decide) t1.st
    (by simpa [t1] using hT)
  simp only [siv_st20, siv_st8, siv_u8] at h2
  set t2 : siv_S := {t1 with b := {t1.b with Z := List.replicate v true}}
  have h2' : ExecLe (copyVia 20 8 10) t1.st (.norm t2.st) (5 * v + 4) :=
    h2.cast (by simp only [t2, t1]; rw [hv, hi.hZ, List.append_nil]) (by simp [t1, hv])
  have hi2 : mdv_PI rows n t2.b := by obtain ⟨⟨⟩, _, _, _⟩ := hi; constructor <;> assumption
  have h3 := siv_lift mdv_ok_path (s := t2) (mdv_ex_path rows n u v hsep t2.b hi2 rfl rfl)
  have e2 : t2.b.R = t.b.R ∧ t2.b.M = t.b.M := ⟨rfl, rfl⟩
  rw [e2.1, e2.2] at h3
  refine (h1'.seq_norm (h2'.seq_norm h3)).cast ?_ ?_
  · rcases mdv_pathF rows n u v t.b.R with _ | R'
    · rfl
    · simp only [mdv_pRes, siv_glR_norm, mdv_pcR, t2, t1]
      have hP := hi.hP; have hZ := hi.hZ
      rcases t with ⟨b, _, _, _, _, _⟩; cases b; simp only at hP hZ; subst hP hZ; rfl
  · simp only [mdv_Tp]; omega

theorem mdv_lead_rest : ∀ R : Str, lpv_lead R + (lpv_rest R).length ≤ R.length
  | [] => by simp [lpv_lead, lpv_rest]
  | false :: R => by simp [lpv_lead, lpv_rest]
  | true :: R => by have := mdv_lead_rest R; simp [lpv_lead, lpv_rest]; omega

theorem mdv_pathF_some (rows : List (List SatSym)) (n a b : ℕ) (R R' : Str)
    (h : mdv_pathF rows n a b R = some R') : lpv_lead R + R'.length ≤ R.length := by
  unfold mdv_pathF at h
  split_ifs at h
  rcases hF : mdv_inF rows n (lpv_lead R) ((lpv_rest R).drop n) (hv_tk n (lpv_rest R))
    (List.replicate n false) with _ | ⟨R2, X2, S2⟩
  · rw [hF] at h; simp at h
  rw [hF] at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  have h1 := mdv_inF_R rows n _ _ _ _ _ _ _ hF
  have h2 := mdv_lead_rest R
  simp only [List.length_drop] at h1
  omega

theorem mdv_ex_outL (rows : List (List SatSym)) (n : ℕ) (hsep : ∀ r ∈ rows, sep ∉ r)
    (W C Lr0 Lp : ℕ) (hW : W = hv_Tb n (enc rows).length (hv_Tsc n rows) + 2) (hn : n ≤ Lp)
    (hC : 2 * Lr0 + W + 80 * Lp + 100 ≤ C) :
    ∀ (l : List SatSym) (u v c : ℕ) (t : siv_S), mdv_OI rows n t →
    t.RS = List.replicate u true → t.C0 = List.replicate v true → t.K2 = List.replicate c true →
    t.DC = l.flatMap ic → u + l.length ≤ Lp → v + l.length ≤ Lp → c ≤ n → t.b.R.length ≤ Lr0 →
    ExecLe mdv_outL t.st (.halt (mdv_oF rows n l u v c t.b.R))
      ((l.length + 1) * C + t.b.R.length * W)
  | [], u, v, c, t, _, _, _, _, hD, _, _, _, _ => by
    refine (ExecLe.loop_halt (ExecLe.pop_nil (by simpa using hD)
      (ExecLe.halt true _))).cast rfl ?_
    simp only [List.length_nil]; nlinarith
  | x :: l, u, v, c, t, hi, hu, hv, hc, hD, hul, hvl, hcn, hR => by
    set L := l.flatMap ic
    have e : ∀ b : Bool, update (update t.st 23 (b :: L)) 23 L = {t with DC := L}.st := by
      intro b; simp
    set t1 : siv_S := {t with DC := L}
    have hOI : ∀ t' : siv_S, t'.b = t.b → t'.NH = t.NH → mdv_OI rows n t' := by
      intro t' h1 h2
      obtain ⟨a, b, c, d⟩ := hi
      exact ⟨h1 ▸ a, h1 ▸ b, h1 ▸ c, h2 ▸ d⟩
    have hT := hi.hb.hT
    simp only [List.length_cons] at hul hvl ⊢
    have hWC : W ≥ 1 := by omega
    cases x with
    | sep =>
      have hb := mdv_ex_sepC n u v c t1 hT hi.hNH hu hv hc
      set t2 : siv_S := {t1 with RS := List.replicate (u + 1) true, C0 := [], K2 := List.replicate n true}
      have ih := mdv_ex_outL rows n hsep W C Lr0 Lp hW hn hC l (u + 1) 0 n t2 (hOI _ rfl rfl)
        rfl rfl rfl rfl
        (by omega) (by omega) le_rfl hR
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := false :: L) (by simp [hD, ic, L])
        (ExecLe.pop_cons (b := false) (s := L) (by simp) (e false ▸ hb))) ih).cast rfl ?_
      have : 2 * v + 2 * c + 5 * n + 9 + 1 + 1 ≤ C := by omega
      nlinarith
    | zero =>
      have hb := mdv_ex_entC v c t1 hv hc
      have ih := mdv_ex_outL rows n hsep W C Lr0 Lp hW hn hC l u (v + 1) (c - 1)
        {t1 with K2 := List.replicate (c - 1) true, C0 := List.replicate (v + 1) true}
        (hOI _ rfl rfl) hu rfl rfl rfl (by omega) (by omega) (by omega) hR
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := true :: L) (by simp [hD, ic, L])
        (ExecLe.pop_cons (b := true) (s := L) (by simp) (e true ▸ hb))) ih).cast rfl ?_
      nlinarith
    | neg =>
      have hb := mdv_ex_entC v c t1 hv hc
      have ih := mdv_ex_outL rows n hsep W C Lr0 Lp hW hn hC l u (v + 1) (c - 1)
        {t1 with K2 := List.replicate (c - 1) true, C0 := List.replicate (v + 1) true}
        (hOI _ rfl rfl) hu rfl rfl rfl (by omega) (by omega) (by omega) hR
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := true :: L) (by simp [hD, ic, L])
        (ExecLe.pop_cons (b := true) (s := L) (by simp) (e true ▸ hb))) ih).cast rfl ?_
      nlinarith
    | pos =>
      rcases c with _ | c
      · have hb := ExecLe.pop_nil (k := 22) (cf := .seq mdv_pathC (.push 20 true))
          (ct := .seq mdv_pathC (.push 20 true)) (by simpa using hc) (ExecLe.push 20 true t1.st)
        simp only [siv_st20, siv_u20] at hb
        have ih := mdv_ex_outL rows n hsep W C Lr0 Lp hW hn hC l u (v + 1) 0
          {t1 with C0 := true :: t1.C0} (hOI _ rfl rfl) hu
          (by simp [t1, hv, List.replicate_succ]) hc rfl (by omega) (by omega) (by omega) hR
        refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := false :: L)
          (by simp [hD, ic, L]) (ExecLe.pop_cons (b := false) (s := L) (by simp)
            (e false ▸ hb))) ih).cast rfl ?_
        nlinarith
      · set t1' : siv_S := {t1 with K2 := List.replicate c true}
        have e2 : update t1.st 22 (List.replicate c true) = t1'.st := by simp [t1']
        have hp := mdv_ex_pathC rows n u v hsep t1' (hOI _ rfl rfl) hu hv
        have eM : t1'.b.M.length = (enc rows).length := by rw [hi.hb.hM]
        rw [eM] at hp
        have e3 : t1'.b.R = t.b.R := rfl
        try rw [e3] at hp
        have hld := lpv_lead_le t.b.R
        have hcost : ∀ ld, ld ≤ t.b.R.length → 5 * u + 5 * v + 8 +
            mdv_Tp n (enc rows).length (hv_Tsc n rows) ld t.b.R.length u v + 1 + 1 + 1 + 1 ≤
            C + ld * W := by
          intro ld hl
          unfold mdv_Tp
          rw [← hW]
          nlinarith
        rcases hpf : mdv_pathF rows n u v t.b.R with _ | R'
        · rw [hpf] at hp
          have hb := ExecLe.pop_cons (k := 22) (cn := .push 20 true)
            (cf := .seq mdv_pathC (.push 20 true)) (ct := .seq mdv_pathC (.push 20 true))
            (b := true) (s := List.replicate c true) (by simp [t1, hc, List.replicate_succ])
            (e2 ▸ ExecLe.seq_halt (d := .push 20 true) hp)
          refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := false :: L)
            (by simp [hD, ic, L]) (ExecLe.pop_cons (b := false) (s := L) (by simp)
              (e false ▸ hb)))).cast (by simp [mdv_oF, hpf]) ?_
          have := hcost _ hld
          nlinarith
        · rw [hpf] at hp
          simp only [mdv_pcR] at hp
          have hq := ExecLe.push 20 true {t1' with b := {t1'.b with R := R'}}.st
          simp only [siv_st20, siv_u20] at hq
          have hb := ExecLe.pop_cons (k := 22) (cn := .push 20 true)
            (cf := .seq mdv_pathC (.push 20 true)) (ct := .seq mdv_pathC (.push 20 true))
            (b := true) (s := List.replicate c true) (by simp [t1, hc, List.replicate_succ])
            (e2 ▸ hp.seq_norm hq)
          have hRR := mdv_pathF_some rows n u v _ _ hpf
          set t3 : siv_S := {t1' with b := {t1'.b with R := R'}, C0 := true :: t1'.C0}
          have hi3 : mdv_OI rows n t3 := by
            obtain ⟨⟨⟩, h2, h3, h4⟩ := hi; exact ⟨by constructor <;> assumption, h2, h3, h4⟩
          have ih := mdv_ex_outL rows n hsep W C Lr0 Lp hW hn hC l u (v + 1) c t3 hi3 hu
            (by simp [t3, t1', t1, hv, List.replicate_succ]) rfl rfl (by omega) (by omega)
            (by omega) (by simp [t3]; omega)
          refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := false :: L)
            (by simp [hD, ic, L]) (ExecLe.pop_cons (b := false) (s := L) (by simp)
              (e false ▸ hb))) ih).cast (by simp [mdv_oF, hpf, t3]) ?_
          have := hcost _ hld
          have hm := Nat.mul_le_mul_right W hRR
          simp only [t3, Nat.add_mul] at hm ⊢
          nlinarith

end Pnp.Karp.MinEqDi
