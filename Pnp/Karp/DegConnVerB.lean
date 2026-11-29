import Pnp.Karp.DegConnVerA

/-!
# DEGREE-BOUNDED CONNECTED SUBGRAPH ∈ NP: the loop over the chosen entries

`dcv_outL` runs over the symbols of the code of `B` (stack `23`) with the row index `u`
(stack `21`), the column index `v` (stack `20`) and the remaining column budget `c` (stack `22`,
reset to `n` (stack `19`) at every `sep`), as `mdv_outL` (`Pnp/Karp/MinEqDiVerB.lean`).  A `pos`
entry with `c = 0` (a column `≥ n`) is rejected; for a `pos` entry with `c > 0` the check
`dcv_eChk` (`Pnp/Karp/DegConnVerA.lean`) of the entry `(u, v)` runs.  At the end of the code the
counters are cleared.

* `dcv_oF`: what the loop computes;
* `dcv_ex_outL`: the loop halts with `false` or terminates as `dcv_oF` says.
-/

namespace Pnp.Karp.DegConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

/-- What the loop computes on the symbols `l` of `B` (row `u`, column `v`, budget `c`). -/
def dcv_oF (B : List (List SatSym)) (n d : ℕ) :
    List SatSym → ℕ → ℕ → ℕ → Str → Str → Option (Str × Str)
  | [], _, _, _, R, SS => some (R, SS)
  | sep :: l, u, _, _, R, SS => dcv_oF B n d l (u + 1) 0 n R SS
  | pos :: l, u, v, c + 1, R, SS =>
    match dcv_eF B n d u v R SS with
    | none => none
    | some (R', SS') => dcv_oF B n d l u (v + 1) c R' SS'
  | pos :: _, _, _, 0, _, _ => none
  | zero :: l, u, v, c, R, SS => dcv_oF B n d l u (v + 1) (c - 1) R SS
  | neg :: l, u, v, c, R, SS => dcv_oF B n d l u (v + 1) (c - 1) R SS

def dcv_endC : Cmd := .seq (drain 20) (.seq (drain 21) (.seq (drain 22) .brk))

def dcv_pC : Cmd := .seq (copyVia 21 17 10) (.seq (copyVia 20 18 10) dcv_eChk)

def dcv_posC : Cmd :=
  .pop 22 (.halt false) (.seq dcv_pC (.push 20 true)) (.seq dcv_pC (.push 20 true))

def dcv_oB : Cmd :=
  .pop 23 dcv_endC (.pop 23 (.halt false) mdv_sepC mdv_entC)
    (.pop 23 (.halt false) dcv_posC mdv_entC)

def dcv_outL : Cmd := .loop dcv_oB

/-- The invariant of the loop. -/
structure dcv_OI (B : List (List SatSym)) (n d : ℕ) (t : siv_S) : Prop where
  hb : dcv_HI B n d t.b
  hQ : t.b.Q = []
  hCC : t.b.CC = []
  hG : t.b.G = []
  hNH : t.NH = List.replicate n true

/-- The result of the loop as a result of the program. -/
def dcv_oRes (t : siv_S) : Option (Str × Str) → Res
  | none => .halt false
  | some (R, SS) =>
    .norm {t with b := {t.b with R := R, Z := SS}, RS := [], C0 := [], K2 := [], DC := []}.st

theorem dcv_ok_eChk : siv_ok 19 dcv_eChk = true := by decide

theorem dcv_eF_len (B : List (List SatSym)) (n d u v : ℕ) (R SS R' SS' : Str)
    (h : dcv_eF B n d u v R SS = some (R', SS')) : SS'.length = n * d := by
  unfold dcv_eF at h
  split_ifs at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2, hv_length_orV, hv_length_tk]

theorem dcv_ex_pC (B : List (List SatSym)) (n d u v : ℕ) (hsep : ∀ r ∈ B, sep ∉ r)
    (t : siv_S) (hi : dcv_OI B n d t) (hu : t.RS = List.replicate u true)
    (hv : t.C0 = List.replicate v true) :
    ExecLe dcv_pC t.st
      (match dcv_eF B n d u v t.b.R t.b.Z with
        | none => .halt false
        | some (R', SS') => .norm {t with b := {t.b with R := R', Z := SS'}}.st)
      (5 * u + 5 * v + 8 + dcv_Te n d t.b.M.length (hv_Tsc n B) u v) := by
  have hT := hi.hb.hT
  have h1 := hv_ex_copy (a := 21) (b := 17) (by decide) (by decide) (by decide) t.st
    (by simpa using hT)
  simp only [siv_st21] at h1
  rw [siv_u_lo _ _ (by decide), hv_u17, siv_st_lo t (j := 17) (by decide), hv_st17, hi.hCC, hu,
    List.append_nil] at h1
  set t1 : siv_S := {t with b := {t.b with CC := List.replicate u true}}
  have h1' : ExecLe (copyVia 21 17 10) t.st (.norm t1.st) (5 * u + 4) :=
    h1.cast rfl (by simp)
  have h2 := hv_ex_copy (a := 20) (b := 18) (by decide) (by decide) (by decide) t1.st
    (by simpa [t1] using hT)
  simp only [siv_st20] at h2
  rw [siv_u_lo _ _ (by decide), hv_u18, siv_st_lo t1 (j := 18) (by decide), hv_st18] at h2
  set t2 : siv_S := {t1 with b := {t1.b with G := List.replicate v true}}
  have h2' : ExecLe (copyVia 20 18 10) t1.st (.norm t2.st) (5 * v + 4) :=
    h2.cast (by rw [show t1.C0 = List.replicate v true from hv,
      show t1.b.G = [] from hi.hG, List.append_nil]; rfl) (by simp [t1, hv])
  have h3 := siv_lift dcv_ok_eChk (s := t2)
    (dcv_ex_eChk B n d u v hsep t2.b (by obtain ⟨⟨⟩, _, _, _, _⟩ := hi; constructor <;> assumption)
      hi.hQ rfl rfl)
  have e2 : t2.b.R = t.b.R ∧ t2.b.Z = t.b.Z ∧ t2.b.M = t.b.M := ⟨rfl, rfl, rfl⟩
  rw [e2.1, e2.2.1, e2.2.2] at h3
  refine (h1'.seq_norm (h2'.seq_norm h3)).cast ?_ (by omega)
  rcases dcv_eF B n d u v t.b.R t.b.Z with _ | ⟨R', SS'⟩
  · rfl
  · simp only [dcv_eRes, siv_glR_norm, t2, t1]
    have hCC := hi.hCC; have hG := hi.hG
    rcases t with ⟨b, _, _, _, _, _⟩; cases b; simp only at hCC hG; subst hCC hG; rfl

theorem dcv_ex_endC (u v c : ℕ) (t : siv_S) (hu : t.RS = List.replicate u true)
    (hv : t.C0 = List.replicate v true) (hc : t.K2 = List.replicate c true) :
    ExecLe dcv_endC t.st (.brk {t with RS := [], C0 := [], K2 := []}.st)
      (2 * u + 2 * v + 2 * c + 7) := by
  have h1 := hv_ex_drain 20 t.st
  simp only [siv_st20, siv_u20] at h1
  have h2 := hv_ex_drain 21 {t with C0 := []}.st
  simp only [siv_st21, siv_u21] at h2
  have h3 := hv_ex_drain 22 {t with C0 := [], RS := []}.st
  simp only [siv_st22, siv_u22] at h3
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (ExecLe.brk _)))).cast rfl ?_
  rw [hu, hv, hc]; simp; omega

theorem dcv_ex_outL (B : List (List SatSym)) (n d : ℕ) (hsep : ∀ r ∈ B, sep ∉ r)
    (C Lp : ℕ) (hn : n ≤ Lp)
    (hC : dcv_Te n d (enc B).length (hv_Tsc n B) Lp Lp + 20 * Lp + 100 ≤ C) :
    ∀ (l : List SatSym) (u v c : ℕ) (t : siv_S), dcv_OI B n d t →
    t.RS = List.replicate u true → t.C0 = List.replicate v true → t.K2 = List.replicate c true →
    t.DC = l.flatMap ic → u + l.length ≤ Lp → v + l.length ≤ Lp → c ≤ n →
    ExecLe dcv_outL t.st (dcv_oRes t (dcv_oF B n d l u v c t.b.R t.b.Z)) ((l.length + 1) * C)
  | [], u, v, c, t, _, hu, hv, hc, hD, hul, hvl, hcn => by
    have hb := dcv_ex_endC u v c t hu hv hc
    refine (ExecLe.loop_brk (ExecLe.pop_nil (by simpa using hD) hb)).cast ?_ ?_
    · simp only [dcv_oF, dcv_oRes]
      congr 1; cases t; simp_all
    · simp only [List.length_nil] at hul hvl ⊢; omega
  | x :: l, u, v, c, t, hi, hu, hv, hc, hD, hul, hvl, hcn => by
    set L := l.flatMap ic
    have e : ∀ b : Bool, update (update t.st 23 (b :: L)) 23 L = {t with DC := L}.st := by
      intro b; simp
    set t1 : siv_S := {t with DC := L}
    have hOI : ∀ t' : siv_S, t'.b = t.b → t'.NH = t.NH → dcv_OI B n d t' := by
      intro t' h1 h2
      obtain ⟨a, b, c, d, e⟩ := hi
      exact ⟨h1 ▸ a, h1 ▸ b, h1 ▸ c, h1 ▸ d, h2 ▸ e⟩
    have hT := hi.hb.hT
    simp only [List.length_cons] at hul hvl ⊢
    have hC1 : C ≥ 100 := by omega
    cases x with
    | sep =>
      have hb := mdv_ex_sepC n u v c t1 hT hi.hNH hu hv hc
      set t2 : siv_S := {t1 with RS := List.replicate (u + 1) true, C0 := [], K2 := List.replicate n true}
      have ih := dcv_ex_outL B n d hsep C Lp hn hC l (u + 1) 0 n t2 (hOI _ rfl rfl)
        rfl rfl rfl rfl (by omega) (by omega) le_rfl
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := false :: L) (by simp [hD, ic, L])
        (ExecLe.pop_cons (b := false) (s := L) (by simp) (e false ▸ hb))) ih).cast ?_ ?_
      · simp only [dcv_oF]
        rcases dcv_oF B n d l (u + 1) 0 n t.b.R t.b.Z with _ | ⟨R', SS'⟩ <;> rfl
      · have : 2 * v + 2 * c + 5 * n + 9 + 1 + 1 ≤ C := by omega
        nlinarith
    | zero =>
      have hb := mdv_ex_entC v c t1 hv hc
      have ih := dcv_ex_outL B n d hsep C Lp hn hC l u (v + 1) (c - 1)
        {t1 with K2 := List.replicate (c - 1) true, C0 := List.replicate (v + 1) true}
        (hOI _ rfl rfl) hu rfl rfl rfl (by omega) (by omega) (by omega)
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := false) (s := true :: L) (by simp [hD, ic, L])
        (ExecLe.pop_cons (b := true) (s := L) (by simp) (e true ▸ hb))) ih).cast ?_ ?_
      · simp only [dcv_oF]
        rcases dcv_oF B n d l u (v + 1) (c - 1) t.b.R t.b.Z with _ | ⟨R', SS'⟩ <;> rfl
      · nlinarith
    | neg =>
      have hb := mdv_ex_entC v c t1 hv hc
      have ih := dcv_ex_outL B n d hsep C Lp hn hC l u (v + 1) (c - 1)
        {t1 with K2 := List.replicate (c - 1) true, C0 := List.replicate (v + 1) true}
        (hOI _ rfl rfl) hu rfl rfl rfl (by omega) (by omega) (by omega)
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := true :: L) (by simp [hD, ic, L])
        (ExecLe.pop_cons (b := true) (s := L) (by simp) (e true ▸ hb))) ih).cast ?_ ?_
      · simp only [dcv_oF]
        rcases dcv_oF B n d l u (v + 1) (c - 1) t.b.R t.b.Z with _ | ⟨R', SS'⟩ <;> rfl
      · nlinarith
    | pos =>
      rcases c with _ | c
      · have hb := ExecLe.pop_nil (k := 22) (cf := .seq dcv_pC (.push 20 true))
          (ct := .seq dcv_pC (.push 20 true)) (by simpa using hc) (ExecLe.halt false t1.st)
        refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := false :: L)
          (by simp [hD, ic, L]) (ExecLe.pop_cons (b := false) (s := L) (by simp)
            (e false ▸ hb)))).cast (by simp [dcv_oF, dcv_oRes]) ?_
        nlinarith
      · set t1' : siv_S := {t1 with K2 := List.replicate c true}
        have e2 : update t1.st 22 (List.replicate c true) = t1'.st := by simp [t1']
        have hp := dcv_ex_pC B n d u v hsep t1' (hOI _ rfl rfl) hu hv
        have eM : t1'.b.M.length = (enc B).length := by rw [hi.hb.hM]
        rw [eM] at hp
        have hcost : 5 * u + 5 * v + 8 + dcv_Te n d (enc B).length (hv_Tsc n B) u v + 1 + 1 +
            1 + 1 + 1 ≤ C := by
          unfold dcv_Te at hC ⊢; omega
        have e3 : t1'.b.R = t.b.R ∧ t1'.b.Z = t.b.Z := ⟨rfl, rfl⟩
        rw [e3.1, e3.2] at hp
        rcases hpf : dcv_eF B n d u v t.b.R t.b.Z with _ | ⟨R', SS'⟩
        · rw [hpf] at hp
          have hb := ExecLe.pop_cons (k := 22) (cn := .halt false)
            (cf := .seq dcv_pC (.push 20 true)) (ct := .seq dcv_pC (.push 20 true))
            (b := true) (s := List.replicate c true) (by simp [t1, hc, List.replicate_succ])
            (e2 ▸ ExecLe.seq_halt (d := .push 20 true) hp)
          refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) (s := false :: L)
            (by simp [hD, ic, L]) (ExecLe.pop_cons (b := false) (s := L) (by simp)
              (e false ▸ hb)))).cast (by simp [dcv_oF, dcv_oRes, hpf]) ?_
          nlinarith
        · rw [hpf] at hp
          dsimp only at hp
          have hq := ExecLe.push 20 true {t1' with b := {t1'.b with R := R', Z := SS'}}.st
          simp only [siv_st20, siv_u20] at hq
          have hb := ExecLe.pop_cons (k := 22) (cn := .halt false)
            (cf := .seq dcv_pC (.push 20 true)) (ct := .seq dcv_pC (.push 20 true))
            (b := true) (s := List.replicate c true) (by simp [t1, hc, List.replicate_succ])
            (e2 ▸ hp.seq_norm hq)
          set t3 : siv_S := {t1' with b := {t1'.b with R := R', Z := SS'}, C0 := true :: t1'.C0}
          have hi3 : dcv_OI B n d t3 := by
            obtain ⟨⟨⟩, h2, h3, h4, h5⟩ := hi
            refine ⟨by constructor <;> first | assumption | (simp only [t3]; rw [dcv_eF_len B n d u v _ _ _ _ hpf]), h2, h3, h4, h5⟩
          have ih := dcv_ex_outL B n d hsep C Lp hn hC l u (v + 1) c t3 hi3 hu
            (by simp [t3, t1', t1, hv, List.replicate_succ]) rfl rfl (by omega) (by omega)
            (by omega)
          refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) (s := false :: L)
            (by simp [hD, ic, L]) (ExecLe.pop_cons (b := false) (s := L) (by simp)
              (e false ▸ hb))) ih).cast ?_ ?_
          · simp only [dcv_oF, hpf]
            rcases dcv_oF B n d l u (v + 1) c R' SS' with _ | ⟨R'', SS''⟩ <;> rfl
          · nlinarith

end Pnp.Karp.DegConn
