import Pnp.Karp.ShortWtVerA

/-!
# SHORTEST WEIGHT-CONSTRAINED PATH ∈ NP: one pass of the verifier

* `swv_ex_addL`, `swv_ex_addW`: the adder of `Pnp/Karp/SubVer.lean` on the accumulators `AL`
  (stack `5`) and `AW` (stack `10`, by the renaming `swv_π`), framed by `kv_mix`;
* `swv_ex_vst`: the vertex step (compare the endpoints with the current vertex, move);
* `swv_ex_pass`: one pass over the edge rows computes `swv_pass`.
-/

namespace Pnp.Karp.ShortWt

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.SubsetSum Pnp.Karp.Knapsack

/-! ## The adders -/

theorem swv_addL_len : ∀ (c : Bool) (A bs : Str),
    (sv_addL c A bs).length ≤ max A.length bs.length + 1
  | c, A, [] => by have := sv_propL_length c A; simp [sv_addL]; omega
  | c, A, b :: bs => by
    have := swv_addL_len (sv_maj (A.headD false) b c) A.tail bs
    have : A.tail.length = A.length - 1 := by simp
    simp only [sv_addL, List.length_cons] at *; omega

theorem swv_mix_st (s : swv_S) :
    kv_mix kv_F (sv_st s.R s.Q s.K s.AL [] false) s.st = s.st := by
  funext j; by_cases h : j < 19
  · interval_cases j <;> rfl
  · simp only [kv_mix, kv_F, sv_st, CookLevin.fl]
    rw [if_pos (by simp; omega)]

theorem swv_mix_st' (s : swv_S) (Q A : Str) :
    kv_mix kv_F (sv_st s.R Q s.K A [] false) s.st = {s with Q := Q, AL := A}.st := by
  funext j; by_cases h : j < 19
  · interval_cases j <;> rfl
  · simp only [kv_mix, kv_F, sv_st, CookLevin.fl]
    rw [if_pos (by simp; omega), swv_st_big _ _ (by omega), swv_st_big _ _ (by omega)]

theorem swv_ex_addL (s : swv_S) (r : List SatSym) (Q' : Str)
    (hQ : s.Q = r.flatMap ic ++ false :: false :: Q') (hr : sep ∉ r) :
    ExecLe sv_addLoop s.st (.norm {s with Q := Q', AL := sv_addL false s.AL (sv_bits r)}.st)
      (7 * r.length + 8 * (s.AL.length + r.length) + 20) := by
  have h := sv_ex_addRow (R := s.R) (T := s.K) (s.AL.length + r.length) Q' r s.AL [] false hr
    (by simp)
  rw [← hQ] at h
  have h2 := kv_mix_le s.st h kv_av_add
  rw [swv_mix_st] at h2
  refine h2.cast ?_ le_rfl
  simp only [kv_rmap, List.reverse_nil, List.nil_append, swv_mix_st']

/-- The renaming for the accumulator `AW`. -/
def swv_π : Equiv.Perm ℕ := Equiv.swap 5 10

def swv_addW : Cmd := kv_ren swv_π sv_addLoop

theorem swv_ren_st (s : swv_S) (Q A : Str) :
    kv_mix kv_F (sv_st s.R Q s.K A [] false) (s.st ∘ swv_π) ∘ swv_π.symm =
      {s with Q := Q, AW := A}.st := by
  funext j
  simp only [comp_apply, swv_π, Equiv.symm_swap, Equiv.swap_apply_def]
  by_cases h5 : j = 5
  · subst h5; simp [kv_mix, kv_F]
  by_cases h10 : j = 10
  · subst h10; simp [kv_mix, kv_F, sv_st]
  simp only [h5, h10, if_false]
  by_cases h : j < 19
  · interval_cases j <;> first | exact absurd rfl h5 | exact absurd rfl h10 | rfl
  · simp only [kv_mix, kv_F, sv_st, CookLevin.fl, comp_apply, Equiv.swap_apply_def]
    rw [if_pos (by simp; omega), if_neg h5, if_neg h10, swv_st_big _ _ (by omega),
      swv_st_big _ _ (by omega)]

theorem swv_ex_addW (s : swv_S) (r : List SatSym) (Q' : Str)
    (hQ : s.Q = r.flatMap ic ++ false :: false :: Q') (hr : sep ∉ r) :
    ExecLe swv_addW s.st (.norm {s with Q := Q', AW := sv_addL false s.AW (sv_bits r)}.st)
      (7 * r.length + 8 * (s.AW.length + r.length) + 20) := by
  have h := sv_ex_addRow (R := s.R) (T := s.K) (s.AW.length + r.length) Q' r s.AW [] false hr
    (by simp)
  rw [← hQ] at h
  have h2 := kv_mix_le (s.st ∘ swv_π) h kv_av_add
  have h3 := kv_ren_le swv_π h2 kv_nc_add
  have e : s.st = {s with Q := s.Q, AW := s.AW}.st := rfl
  rw [swv_ren_st, ← e] at h3
  refine h3.cast ?_ le_rfl
  simp only [kv_rmap, List.reverse_nil, List.nil_append, swv_ren_st]

/-! ## The vertex step -/

/-- The empty work stacks of the pass. -/
structure swv_Inv (s : swv_S) : Prop where
  X : s.X = []
  Y : s.Y = []
  F : s.F = []
  Tm : s.Tm = []

/-- Compare `|σ k|` with the current vertex (flag on `17`). -/
def swv_cmpC (k : ℕ) : Cmd := .seq (copyVia k 15 18) (.seq (copyVia 8 16 18) (swv_eqF 15 16 17))

theorem swv_ex_cmpC (s : swv_S) (hi : swv_Inv s) (k : ℕ) (hk : k = 9 ∨ k = 11) (m c : ℕ)
    (hm : s.st k = List.replicate m true) (hc : s.C = List.replicate c true) :
    ExecLe (swv_cmpC k) s.st (.norm {s with F := if m = c then [true] else []}.st)
      (10 * (m + c) + 14) := by
  obtain ⟨hX, hY, hF, hT⟩ := hi
  have h1 := exec_copyVia (a := k) (b := 15) (t := 18) (by omega) (by omega) (by decide) s.st
    (by simp [hT])
  set s1 : swv_S := {s with X := List.replicate m true}
  have e1 : update s.st 15 (s.st k ++ s.st 15) = s1.st := by
    rw [hm, swv_st15, hX, List.append_nil, swv_u15]
  rw [e1] at h1
  have h2 := exec_copyVia (a := 8) (b := 16) (t := 18) (by decide) (by decide) (by decide) s1.st
    (by simp [s1, hT])
  set s2 : swv_S := {s1 with Y := List.replicate c true}
  have e2 : update s1.st 16 (s1.st 8 ++ s1.st 16) = s2.st := by
    simp only [swv_st8, swv_st16, s1, hc, hY, List.append_nil, swv_u16, s2]
  rw [e2] at h2
  have h3 := swv_ex_eqF (a := 15) (b := 16) (f := 17) (by decide) (by decide) (by decide)
    (List.replicate m true) (List.replicate c true) s2.st (by simp [s2, s1]) (by simp [s2])
  refine (((ExecLe.of h1).seq_norm ((ExecLe.of h2).seq_norm h3))).cast ?_ ?_
  · simp only [List.length_replicate, swv_u15, swv_u16, swv_u17, swv_st17]
    congr 1; cases s; simp_all [s2, s1]
  · have : (s1.st 8).length = c := by simp [s1, hc]
    rw [this, hm]; simp; omega

def swv_vA : Cmd := .seq (drain 8) (.seq (move 11 8) (drain 9))
def swv_vB2 : Cmd := .seq (drain 8) (.seq (move 9 8) (drain 11))
def swv_vB : Cmd := .seq (swv_cmpC 11) (.pop 17 (.halt false) (.halt false) swv_vB2)
def swv_vst : Cmd := .seq (swv_cmpC 9) (.pop 17 swv_vB (.halt false) swv_vA)

/-- The result of the vertex step. -/
def swv_vres (s : swv_S) (c u v : ℕ) : Res :=
  if u = c then .norm {s with C := List.replicate v true, U := [], V := []}.st
  else if v = c then .norm {s with C := List.replicate u true, U := [], V := []}.st
  else .halt false

theorem swv_ex_vst (s : swv_S) (hi : swv_Inv s) (c u v : ℕ) (hc : s.C = List.replicate c true)
    (hu : s.U = List.replicate u true) (hv : s.V = List.replicate v true) :
    ExecLe swv_vst s.st (swv_vres s c u v) (20 * (u + v + c) + 40) := by
  have hX := hi.X; have hY := hi.Y; have hF0 := hi.F; have hT := hi.Tm
  have h1 := swv_ex_cmpC s hi 9 (by omega) u c (by simp [hu]) hc
  by_cases huc : u = c
  · subst huc
    simp only [if_true] at h1
    set s1 : swv_S := {s with F := [true]}
    have hd1 := exec_drain 8 _ (update s1.st 17 []) rfl
    rw [swv_u17, swv_u8] at hd1
    have hm := exec_move (a := 11) (b := 8) (by decide) _
      {{s1 with F := []} with C := []}.st rfl
    rw [swv_u11, swv_u8] at hm
    have hd2 := exec_drain 9 _ {{{{s1 with F := []} with C := []} with V := []} with
      C := (({{s1 with F := []} with C := []}.st 11).reverse ++ [])}.st rfl
    rw [swv_u9] at hd2
    have hb : ExecLe (.pop 17 swv_vB (.halt false) swv_vA) s1.st
        (swv_vres s u u v) (2 * u + 2 * v + 2 * u + 7) := by
      refine ExecLe.pop_cons (b := true) (s := []) (by simp [s1]) ?_
      rw [if_pos rfl, swv_u17]
      refine ((ExecLe.of hd1).seq_norm ((ExecLe.of hm).seq_norm (ExecLe.of hd2))).cast ?_ ?_
      · simp only [swv_vres, if_true]
        congr 1; cases s; simp_all [s1]
      · simp [s1, hc, hv, hu]; omega
    exact (h1.seq_norm hb).cast rfl (by omega)
  · simp only [huc, if_false] at h1
    have hF : s.F = [] := hi.F
    have e0 : {s with F := ([] : Str)} = s := by cases s; simp_all
    rw [e0] at h1
    have h2 := swv_ex_cmpC s hi 11 (by omega) v c (by simp [hv]) hc
    by_cases hvc : v = c
    · subst hvc
      simp only [if_true] at h2
      set s1 : swv_S := {s with F := [true]}
      have hd1 := exec_drain 8 _ (update s1.st 17 []) rfl
      rw [swv_u17, swv_u8] at hd1
      have hm := exec_move (a := 9) (b := 8) (by decide) _
        {{s1 with F := []} with C := []}.st rfl
      rw [swv_u9, swv_u8] at hm
      have hd2 := exec_drain 11 _ {{{{s1 with F := []} with C := []} with U := []} with
        C := (({{s1 with F := []} with C := []}.st 9).reverse ++ [])}.st rfl
      rw [swv_u11] at hd2
      have hb : ExecLe (.pop 17 (.halt false) (.halt false) swv_vB2) s1.st
          (swv_vres s v u v) (2 * v + 2 * u + 2 * v + 7) := by
        refine ExecLe.pop_cons (b := true) (s := []) (by simp [s1]) ?_
        rw [if_pos rfl, swv_u17]
        refine ((ExecLe.of hd1).seq_norm ((ExecLe.of hm).seq_norm (ExecLe.of hd2))).cast ?_ ?_
        · simp only [swv_vres, huc, if_false, if_true]
          congr 1; cases s; simp_all [s1]
        · simp [s1, hc, hv, hu]; omega
      have hB : ExecLe (.pop 17 swv_vB (.halt false) swv_vA) s.st (swv_vres s v u v)
          (10 * (v + v) + 14 + (2 * v + 2 * u + 2 * v + 7) + 1) :=
        ExecLe.pop_nil (by simp [hF]) (h2.seq_norm hb)
      exact (h1.seq_norm hB).cast rfl (by omega)
    · simp only [hvc, if_false] at h2
      rw [e0] at h2
      have hres : swv_vres s c u v = .halt false := by simp [swv_vres, huc, hvc]
      rw [hres]
      have hB : ExecLe (.pop 17 swv_vB (.halt false) swv_vA) s.st (.halt false)
          (10 * (v + c) + 14 + 2 + 1) :=
        ExecLe.pop_nil (by simp [hF]) (h2.seq_norm (ExecLe.pop_nil (by simp [hF])
          (ExecLe.halt false _)))
      exact (h1.seq_norm hB).cast rfl (by omega)

end Pnp.Karp.ShortWt
