import Pnp.Karp.QAPVerB

/-!
# QUADRATIC ASSIGNMENT ∈ NP: what the verifier checks

For `clauses w = br :: nr :: rest`, `h = |nr|`, `C = rest.take h`, `D = rest.drop h`,
`n = |D|` and the blocks `B_i = hv_B n y i` of the certificate:

* `qv_res_iff`: `qv_res w y` iff every block `B_i`, `i < h`, has exactly one `true` bit, at a
  position no earlier block has, and
  `Σ_{i<h} Σ_{j<h, j ≠ i} uent C i j * |tv_goE B_j D B_i| ≤ |br|`.
-/

namespace Pnp.Karp.QAP

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.SubIso Pnp.Karp.Tsp

theorem qv_sum_succ (f : ℕ → ℕ) (k : ℕ) :
    ((List.range (k + 1)).map f).sum = f 0 + ((List.range k).map fun t => f (t + 1)).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem qv_wchunk_nil' (v : ℕ) : wchunk [] v = [] := by cases v <;> rfl

theorem qv_wchunk_drop : ∀ (r : List SatSym) (v : ℕ), wchunk r (v + 1) = wchunk (qv_drop r) v
  | [], v => by simp [qv_drop, wchunk, qv_wchunk_nil']
  | x :: r, v => by
    by_cases hx : x = neg
    · simp [wchunk, qv_drop, hx]
    · simp only [wchunk, qv_drop, hx, if_false]; exact qv_wchunk_drop r v

theorem qv_wchunk_iter : ∀ (t : ℕ) (r : List SatSym), wchunk (qv_drop^[t] r) 0 = wchunk r t
  | 0, r => rfl
  | t + 1, r => by rw [iterate_succ_apply, qv_wchunk_iter t, qv_wchunk_drop]

theorem qv_inC_eq (D : List (List SatSym)) (n : ℕ) (X Dg : Str) (o : Option (List SatSym))
    (y : Str) : ∀ k j : ℕ,
    qv_inC D n X k (y.drop (j * n)) (Dg.drop j) (qv_nx^[j] o) =
      ((List.range k).map fun t => qv_cc (!(Dg.getD (j + t) false)) D X (hv_B n y (j + t))
        (qv_nx^[j + t] o)).sum
  | 0, j => by simp [qv_inC]
  | k + 1, j => by
    have e3 : hv_tk n (y.drop (j * n)) = hv_B n y j := rfl
    rw [qv_inC, e3, siv_drop_succ, siv_headD_drop, List.tail_drop, ← iterate_succ_apply' qv_nx,
      qv_inC_eq D n X Dg o y k (j + 1), qv_sum_succ]
    simp only [Nat.add_zero, show ∀ t, j + 1 + t = j + (t + 1) from fun t => by ring]

theorem qv_outF_iff (D : List (List SatSym)) (n h : ℕ) (y : Str) (rest : List (List SatSym)) :
    ∀ (m i b : ℕ),
    qv_outF D n h y m (y.drop (i * n)) (hv_Sacc n y i) (List.replicate i false ++ [true])
        (rest.drop i) b = true ↔
      (∀ t < m, hv_permOk (hv_B n y (i + t)) (hv_Sacc n y (i + t)) = true) ∧
        ((List.range m).map fun t => qv_inC D n (hv_B n y (i + t)) h y
          (List.replicate (i + t) false ++ [true]) (rest.drop (i + t)).head?).sum ≤ b
  | 0, i, b => by simp [qv_outF]
  | m + 1, i, b => by
    have e1 : hv_orV (hv_tk n (y.drop (i * n))) (hv_Sacc n y i) = hv_Sacc n y (i + 1) := rfl
    have e2 : false :: (List.replicate i false ++ [true]) = List.replicate (i + 1) false ++ [true] :=
      by simp [List.replicate_succ]
    have e3 : hv_tk n (y.drop (i * n)) = hv_B n y i := rfl
    rw [qv_outF, Bool.and_eq_true, Bool.and_eq_true, siv_drop_succ, e1, e2, List.tail_drop, e3,
      qv_outF_iff D n h y rest m (i + 1), qv_sum_succ, decide_eq_true_iff]
    simp only [Nat.add_zero]
    have e4 : ∀ t, i + 1 + t = i + (t + 1) := fun t => by ring
    simp only [e4]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      refine ⟨fun t ht => ?_, by omega⟩
      rcases t with _ | t
      · simpa using h0
      · exact h2 t (by omega)
    · rintro ⟨h0, h1⟩
      refine ⟨⟨by simpa using h0 0 (by omega), by omega⟩, fun t ht => h0 (t + 1) (by omega),
        by omega⟩

theorem qv_hd_entry (rest : List (List SatSym)) (h i j : ℕ) (hi : i < h) :
    qv_hd (qv_nx^[j] (rest.drop i).head?) = uent (rest.take h) i j := by
  rw [qv_nx_iter]
  have ht : (rest.take h).getD i [] = rest.getD i [] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
  unfold uent
  rw [ht]
  rcases e : (rest.drop i).head? with _ | r
  · have : rest.length ≤ i := by
      rw [List.head?_eq_none_iff, List.drop_eq_nil_iff] at e; exact e
    simp [qv_hd, List.getD_eq_getElem?_getD, List.getElem?_eq_none this, qv_wchunk_nil']
  · have : rest.getD i [] = r := by
      rw [List.head?_drop] at e
      simp [List.getD_eq_getElem?_getD, e]
    simp only [Option.map_some, qv_hd, qv_wchunk_iter, this]

/-- The cost computed by the verifier. -/
def qv_cost (h : ℕ) (C D : List (List SatSym)) (B : ℕ → Str) : ℕ :=
  ((List.range h).map fun i => ((List.range h).map fun j =>
    if i = j then 0 else uent C i j * (tv_goE (B j) D (B i)).length).sum).sum

theorem qv_res_iff (w : List SatSym) (y : Str) :
    qv_res w y = true ↔ ∃ br nr rest, clauses w = br :: nr :: rest ∧
      (∀ i < nr.length,
        hv_permOk (hv_B (rest.drop nr.length).length y i)
          (hv_Sacc (rest.drop nr.length).length y i) = true) ∧
      qv_cost nr.length (rest.take nr.length) (rest.drop nr.length)
        (hv_B (rest.drop nr.length).length y) ≤ br.length := by
  unfold qv_res
  rcases hc : clauses w with _ | ⟨br, _ | ⟨nr, rest⟩⟩
  · simp [qv_resR]
  · simp [qv_resR, qv_resR1]
  refine Iff.trans ?_ ⟨fun p => ⟨br, nr, rest, rfl, p⟩, fun ⟨a, b, c, e, p⟩ => by
    injection e with e1 e2; injection e2 with e2 e3; subst e1 e2 e3; exact p⟩
  simp only [qv_resR, qv_resR1]
  set h := nr.length
  set D := rest.drop h
  set n := D.length
  have := qv_outF_iff D n h y rest h 0 br.length
  simp only [Nat.zero_mul, List.drop_zero, List.replicate_zero, List.nil_append,
    Nat.zero_add] at this
  have e0 : hv_Sacc n y 0 = List.replicate n false := rfl
  rw [e0] at this
  rw [this]
  refine and_congr Iff.rfl ?_
  unfold qv_cost
  suffices hs : ∀ i ∈ List.range h, qv_inC D n (hv_B n y i) h y
      (List.replicate i false ++ [true]) (rest.drop i).head? =
      ((List.range h).map fun j => if i = j then 0 else
        uent (rest.take h) i j * (tv_goE (hv_B n y j) D (hv_B n y i)).length).sum by
    rw [List.map_congr_left hs]
  intro i hi
  rw [List.mem_range] at hi
  have hin := qv_inC_eq D n (hv_B n y i) (List.replicate i false ++ [true])
    (rest.drop i).head? y h 0
  simp only [Nat.zero_mul, List.drop_zero, Nat.zero_add, iterate_zero, id] at hin
  rw [hin]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [siv_getD_diag, qv_cc, qv_hd_entry rest h i j hi]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end Pnp.Karp.QAP
