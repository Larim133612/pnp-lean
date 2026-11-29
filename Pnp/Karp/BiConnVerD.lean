import Pnp.Karp.BiConnVerC

/-!
# MINIMUM 2-CONNECTED SUBGRAPH ∈ NP: the loop over the deleted vertices

One iteration `bcv_it` (vertex `z`, unary on stack `20`) copies the code of the chosen matrix `B`
(stack `23`), writes the code of `bcv_del z B` to stack `1` (`bcv_itA`), puts the degree bound
`1^(n-1)` (stack `22`) on stack `2`, runs the spanning tree core (`dcv_pre`, `bcv_mainB`) on the
rest of the certificate, cleans up and increments `z`.  `bcv_zL` repeats it `n` times (counter on
stack `21`).

* `bcv_zF`: what the loop computes;
* `bcv_ex_zH`: the loop followed by `halt true` halts with `bcv_zF`.
-/

namespace Pnp.Karp.BiConn

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.Longest Pnp.Karp.SubIso Pnp.Karp.MinEqDi Pnp.Karp.DegTree

/-- The empty hv-level state with certificate `R`. -/
abbrev bcv_hR (R : Str) : hv_HS :=
  ⟨R, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def bcv_itA : Cmd :=
  .seq (.push 6 false) (.seq (copyVia 11 6 10) (.seq (.push 7 false) (.seq (copyVia 11 7 10)
    (.seq bcv_delL (.seq (drain 6) (.seq (drain 7) (.seq (drain 11) (move 9 1))))))))

theorem bcv_ex_itA (z : ℕ) (B : List (List SatSym)) (hsep : ∀ r ∈ B, sep ∉ r) (R : Str) :
    ExecLe bcv_itA {bcv_hR R with Q := enc B, K := List.replicate z true}.st
      (.norm {bcv_hR R with M := enc (bcv_del z B)}.st)
      (((B.flatMap (· ++ [sep])).length + 1) * (7 * z + 20) + 30 * z +
        4 * (B.flatMap (· ++ [sep])).length + 60) := by
  set l := B.flatMap (· ++ [sep])
  set s0 : hv_HS := {bcv_hR R with Q := enc B, K := List.replicate z true}
  have h1 := ExecLe.push 6 false s0.st
  simp only [hv_st6, hv_u6] at h1
  have h2 := hv_ex_copy (a := 11) (b := 6) (by decide) (by decide) (by decide)
    {s0 with X := [false]}.st rfl
  simp only [hv_st11, hv_st6, hv_u6] at h2
  have h3 := ExecLe.push 7 false {s0 with X := List.replicate z true ++ [false]}.st
  simp only [hv_st7, hv_u7] at h3
  have h4 := hv_ex_copy (a := 11) (b := 7) (by decide) (by decide) (by decide)
    {s0 with X := List.replicate z true ++ [false], Y := [false]}.st rfl
  simp only [hv_st11, hv_st7, hv_u7] at h4
  set s4 : hv_HS := {s0 with X := bcv_czR z, Y := bcv_czR z}
  have h5 := bcv_ex_delL z l s4 (by simp [s4, s0, enc, l]) rfl rfl (by simp [s4, bcv_czR])
  set d := bcv_dF z l (bcv_czR z) (bcv_czR z)
  have hd : d.2.1.length ≤ z + 1 ∧ d.2.2.length ≤ z + 1 := by
    have := bcv_dF_len z l (bcv_czR z) (bcv_czR z) (by simp [bcv_czR])
    have e : (bcv_czR z).length = z + 1 := by simp [bcv_czR]
    rw [e] at this
    exact this
  have hdo : d.1.length ≤ l.length := bcv_dF_olen z l (bcv_czR z) (bcv_czR z)
  simp only [s4] at h5
  have h6 := hv_ex_drain 6 {s4 with Q := [], X := d.2.1, Y := d.2.2, S := (d.1.flatMap ic).reverse ++ s4.S}.st
  simp only [hv_st6, hv_u6] at h6
  have h7 := hv_ex_drain 7 {s4 with Q := [], X := [], Y := d.2.2, S := (d.1.flatMap ic).reverse ++ s4.S}.st
  simp only [hv_st7, hv_u7] at h7
  have h8 := hv_ex_drain 11 {s4 with Q := [], X := [], Y := [], S := (d.1.flatMap ic).reverse ++ s4.S}.st
  simp only [hv_st11, hv_u11] at h8
  have h9 := exec_move (a := 9) (b := 1) (by decide) _
    {s4 with Q := [], X := [], Y := [], K := [], S := (d.1.flatMap ic).reverse ++ s4.S}.st rfl
  simp only [hv_st9, hv_st1, hv_u9, hv_u1] at h9
  have eD : d.1.flatMap ic = enc (bcv_del z B) := by
    simp only [d, l, bcv_dF_rows z B hsep, enc]
  refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5.seq_norm (h6.seq_norm
    (h7.seq_norm (h8.seq_norm (ExecLe.of h9))))))))).cast ?_ ?_
  · simp [s4, s0, eD]
  · simp only [s4, s0, List.length_replicate, List.append_nil, List.length_reverse,
      length_flatMap_ic]
    omega

def bcv_cln : Cmd := .seq (drain 1) (.seq (drain 2) (.seq (drain 4) (.seq (drain 8) (drain 9))))

theorem bcv_ex_cln (R M Kb N S Z : Str) :
    ExecLe bcv_cln {hv_s0 R M with P := Kb, N := N, S := S, Z := Z}.st (.norm (bcv_hR R).st)
      (2 * M.length + 2 * Kb.length + 2 * N.length + 2 * Z.length + 2 * S.length + 10) := by
  have h1 := hv_ex_drain 1 {hv_s0 R M with P := Kb, N := N, S := S, Z := Z}.st
  simp only [hv_st1, hv_u1] at h1
  have h2 := hv_ex_drain 2 {hv_s0 R [] with P := Kb, N := N, S := S, Z := Z}.st
  simp only [hv_st2, hv_u2] at h2
  have h3 := hv_ex_drain 4 {hv_s0 R [] with P := [], N := N, S := S, Z := Z}.st
  simp only [hv_st4, hv_u4] at h3
  have h4 := hv_ex_drain 8 {hv_s0 R [] with P := [], N := [], S := S, Z := Z}.st
  simp only [hv_st8, hv_u8] at h4
  have h5 := hv_ex_drain 9 {hv_s0 R [] with P := [], N := [], S := S, Z := []}.st
  simp only [hv_st9, hv_u9] at h5
  exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm h5)))).cast rfl (by omega)

/-- The state at the head of the vertex loop: certificate `R`, vertex `z`, `k` iterations
left, `n` vertices, the code `D` of the chosen matrix. -/
abbrev bcv_sL (R : Str) (z k n : ℕ) (D : Str) : siv_S :=
  ⟨bcv_hR R, [], List.replicate z true, List.replicate k true, List.replicate (n - 1) true, D⟩

def bcv_it : Cmd :=
  .seq (copyVia 23 3 10) (.seq (copyVia 20 11 10) (.seq bcv_itA (.seq (copyVia 22 2 10)
    (.seq (.seq dcv_pre bcv_mainB) (.seq bcv_cln (.push 20 true))))))

/-- Cost bound of one iteration. -/
def bcv_Tit (B : List (List SatSym)) (n z : ℕ) : ℕ :=
  5 * (enc B).length + 5 * z + 8 + (((B.flatMap (· ++ [sep])).length + 1) * (7 * z + 20) +
    30 * z + 4 * (B.flatMap (· ++ [sep])).length + 60) + (5 * n + 4) +
    bcv_Tcore (bcv_del z B) (n - 1) +
    (2 * (enc (bcv_del z B)).length + 6 * n + 2 * (n * n) + 10) + 1

theorem bcv_del_len (z : ℕ) (B : List (List SatSym)) (hz : z < B.length) :
    (bcv_del z B).length = B.length - 1 := by
  simp [bcv_del, List.length_eraseIdx, hz]

theorem bcv_del_sep (z : ℕ) (B : List (List SatSym)) (hsep : ∀ r ∈ B, sep ∉ r) :
    ∀ r ∈ bcv_del z B, sep ∉ r := by
  intro r hr
  simp only [bcv_del, List.mem_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  exact fun h => hsep r' (List.mem_of_mem_eraseIdx hr') (List.mem_of_mem_eraseIdx h)

theorem bcv_ex_it (B : List (List SatSym)) (hsep : ∀ r ∈ B, sep ∉ r) (n z k : ℕ) (R : Str)
    (hn : B.length = n) (h2 : 2 ≤ n) (hz : z < n) :
    ExecLe bcv_it (bcv_sL R z k n (enc B)).st
      (if bcv_coreF (bcv_del z B) (n - 1) R then
        .norm (bcv_sL (R.drop (bcv_cl (n - 1) (n - 1))) (z + 1) k n (enc B)).st
      else .halt false) (bcv_Tit B n z) := by
  have hBz : (bcv_del z B).length = n - 1 := by rw [bcv_del_len z B (by omega), hn]
  have h1 : ExecLe (copyVia 23 3 10) (bcv_sL R z k n (enc B)).st
      (.norm (⟨{bcv_hR R with Q := enc B}, [], List.replicate z true, List.replicate k true,
        List.replicate (n - 1) true, enc B⟩ : siv_S).st) (5 * (enc B).length + 4) := by
    have h := hv_ex_copy (a := 23) (b := 3) (by decide) (by decide) (by decide)
      (bcv_sL R z k n (enc B)).st rfl
    simp only [siv_st23, siv_st3, siv_u3] at h
    exact h.cast (by simp) le_rfl
  have h2 : ExecLe (copyVia 20 11 10) (⟨{bcv_hR R with Q := enc B}, [], List.replicate z true,
      List.replicate k true, List.replicate (n - 1) true, enc B⟩ : siv_S).st
      (.norm (⟨{bcv_hR R with Q := enc B, K := List.replicate z true}, [], List.replicate z true,
        List.replicate k true, List.replicate (n - 1) true, enc B⟩ : siv_S).st) (5 * z + 4) := by
    have h := hv_ex_copy (a := 20) (b := 11) (by decide) (by decide) (by decide)
      (⟨{bcv_hR R with Q := enc B}, [], List.replicate z true,
      List.replicate k true, List.replicate (n - 1) true, enc B⟩ : siv_S).st rfl
    simp only [siv_st20, siv_st11, bcv_su11] at h
    exact h.cast (by simp) (by simp)
  have h3 := mdv_lift (c := bcv_itA) (by decide)
    (s := (⟨{bcv_hR R with Q := enc B, K := List.replicate z true}, [], List.replicate z true,
        List.replicate k true, List.replicate (n - 1) true, enc B⟩ : siv_S))
    (bcv_ex_itA z B hsep R)
  have h4 : ExecLe (copyVia 22 2 10) (⟨{bcv_hR R with M := enc (bcv_del z B)}, [], List.replicate z true,
      List.replicate k true, List.replicate (n - 1) true, enc B⟩ : siv_S).st
      (.norm (⟨{hv_s0 R (enc (bcv_del z B)) with P := List.replicate (n - 1) true}, [],
        List.replicate z true, List.replicate k true, List.replicate (n - 1) true, enc B⟩ :
        siv_S).st) (5 * n + 4) := by
    have h := hv_ex_copy (a := 22) (b := 2) (by decide) (by decide) (by decide)
      (⟨{bcv_hR R with M := enc (bcv_del z B)}, [], List.replicate z true,
      List.replicate k true, List.replicate (n - 1) true, enc B⟩ : siv_S).st rfl
    simp only [siv_st22, siv_st2, siv_u2] at h
    exact h.cast (by simp) (by simp only [List.length_replicate]; omega)
  obtain ⟨S', Z', hS', hZ', h5⟩ := bcv_ex_core (bcv_del z B) (List.replicate (n - 1) true) R
    (bcv_del_sep z B hsep) (by omega)
  have h5' := siv_lift (c := .seq dcv_pre bcv_mainB) (by decide)
    (s := (⟨{hv_s0 R (enc (bcv_del z B)) with P := List.replicate (n - 1) true}, [],
        List.replicate z true, List.replicate k true, List.replicate (n - 1) true, enc B⟩ :
        siv_S)) h5
  rw [siv_glR_ite] at h5'
  simp only [List.length_replicate, hBz] at h5' hZ' hS'
  set R' := R.drop (bcv_cl (n - 1) (n - 1))
  have h6 := mdv_lift (c := bcv_cln) (by decide)
    (s := (⟨{hv_s0 R' (enc (bcv_del z B)) with P := List.replicate (n - 1) true, N := List.replicate (n - 1) true, S := S', Z := Z'}, [],
        List.replicate z true, List.replicate k true, List.replicate (n - 1) true, enc B⟩ :
        siv_S)) (bcv_ex_cln R' (enc (bcv_del z B)) (List.replicate (n - 1) true)
          (List.replicate (n - 1) true) S' Z')
  have h7 := ExecLe.push 20 true (⟨bcv_hR R', [], List.replicate z true, List.replicate k true,
    List.replicate (n - 1) true, enc B⟩ : siv_S).st
  simp only [siv_st20, siv_u20] at h7
  have hT := Nat.mul_le_mul (show n - 1 ≤ n by omega) (show n - 1 ≤ n by omega)
  have hcost : ∀ T, T ≤ bcv_Tcore (bcv_del z B) (n - 1) →
      5 * (enc B).length + 4 + (5 * z + 4 + ((((B.flatMap (· ++ [sep])).length + 1) *
        (7 * z + 20) + 30 * z + 4 * (B.flatMap (· ++ [sep])).length + 60) + (5 * n + 4 + T))) ≤
      bcv_Tit B n z := by
    intro T hT; unfold bcv_Tit; omega
  by_cases hc : bcv_coreF (bcv_del z B) (n - 1) R = true
  · rw [if_pos hc] at h5'
    rw [if_pos hc]
    simp only [siv_glR_norm] at h5'
    refine (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (h5'.seq_norm
      (h6.seq_norm h7)))))).cast (by simp only [bcv_sL, List.replicate_succ]) ?_
    have := hcost _ le_rfl
    simp only [List.length_replicate] at this ⊢
    unfold bcv_Tit at this ⊢
    simp only [hS'] at *
    nlinarith
  · rw [if_neg hc] at h5'
    rw [if_neg hc]
    exact (h1.seq_norm (h2.seq_norm (h3.seq_norm (h4.seq_norm (ExecLe.seq_halt h5'))))).mono
      (by have := hcost _ le_rfl; omega)

def bcv_zL : Cmd := .loop (.pop 21 .brk bcv_it bcv_it)

/-- What the vertex loop computes (vertex `z`, `k` iterations left, certificate `R`). -/
def bcv_zF (B : List (List SatSym)) (n : ℕ) : ℕ → ℕ → Str → Bool
  | _, 0, _ => true
  | z, k + 1, R => bcv_coreF (bcv_del z B) (n - 1) R &&
      bcv_zF B n (z + 1) k (R.drop (bcv_cl (n - 1) (n - 1)))

theorem bcv_ex_zL (B : List (List SatSym)) (hsep : ∀ r ∈ B, sep ∉ r) (n : ℕ)
    (hn : B.length = n) (h2 : 2 ≤ n) (C : ℕ) (hC : ∀ z < n, bcv_Tit B n z ≤ C) :
    ∀ (k z : ℕ) (R : Str), z + k = n →
    ExecLe bcv_zL (bcv_sL R z k n (enc B)).st
      (if bcv_zF B n z k R then
        .norm (bcv_sL (R.drop (k * bcv_cl (n - 1) (n - 1))) n 0 n (enc B)).st
      else .halt false) (k * (C + 1) + 2)
  | 0, z, R, hz => by
    refine (ExecLe.loop_brk (ExecLe.pop_nil rfl (ExecLe.brk _))).cast ?_ (by omega)
    simp only [bcv_zF, if_true, Nat.zero_mul, List.drop_zero]
    rw [show z = n by omega]
  | k + 1, z, R, hz => by
    have hi := bcv_ex_it B hsep n z k R hn h2 (by omega)
    have hp : (bcv_sL R z (k + 1) n (enc B)).st 21 = true :: List.replicate k true := by
      simp [List.replicate_succ]
    have hu : update (bcv_sL R z (k + 1) n (enc B)).st 21 (List.replicate k true) =
        (bcv_sL R z k n (enc B)).st := by simp
    simp only [bcv_zF]
    by_cases hc : bcv_coreF (bcv_del z B) (n - 1) R = true
    · rw [if_pos hc] at hi
      have ih := bcv_ex_zL B hsep n hn h2 C hC k (z + 1) (R.drop (bcv_cl (n - 1) (n - 1)))
        (by omega)
      simp only [hc, Bool.true_and]
      refine (ExecLe.loop_norm (ExecLe.pop_cons (b := true) hp (by rw [hu]; exact hi))
        ih).cast ?_ ?_
      · split_ifs
        · simp only [List.drop_drop]
          congr 4
          ring
        · rfl
      · have := hC z (by omega)
        rw [Nat.succ_mul]; omega
    · rw [if_neg hc] at hi
      have hc' : bcv_coreF (bcv_del z B) (n - 1) R = false := by simpa using hc
      simp only [hc', Bool.false_and, Bool.false_eq_true, if_false]
      refine (ExecLe.loop_halt (ExecLe.pop_cons (b := true) hp (by rw [hu]; exact hi))).cast
        rfl ?_
      have := hC z (by omega)
      rw [Nat.succ_mul]; omega

end Pnp.Karp.BiConn
