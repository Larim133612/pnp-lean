import Pnp.Karp.PCSProgC

/-!
# PRECEDENCE CONSTRAINED SCHEDULING, the reduction program (part D): the main phase

`pp_mainA` (for `J ≤ n`, after `J` and `n` are counted into `P` and `N`) prints the header
(`pp_hdr`), the `n²` pair rows (`pp_toutL`), computes the layer sizes (`pp_post1`) and prints the
dummy layers (`pp_post2`).  The printed word is the instance `PCSI` (`pp_word`).
-/

namespace Pnp.Karp.PCS

open Function Pnp.Relativize Pnp.Relativize.Struct Pnp.CookLevin SatSym Pnp.Karp.Clique
  Pnp.Karp.Ham Pnp.Karp.POKnap

/-- The instance word as a function of the rows. -/
def pp_out : List (List SatSym) → List SatSym
  | [] => pcsNo
  | kr :: rows => if rows.length < kr.length then pcsNo else
      (List.replicate (pM rows.length) zero :: [zero, zero, zero] ::
        pcsTasks rows kr.length).flatMap (· ++ [sep])

theorem pp_PCSI (w : List SatSym) : PCSI w = pp_out (clauses w) := by
  unfold PCSI
  rcases clauses w with _ | ⟨kr, rows⟩ <;> rfl

theorem pp_fmr (r : List SatSym) : ∀ k : ℕ,
    (List.replicate k r).flatMap (· ++ [sep]) = (List.replicate k (r ++ [sep])).flatten
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, pp_fmr r k, List.replicate_succ,
      List.flatten_cons]

theorem pp_word (kr : List SatSym) (rows : List (List SatSym))
    (hle : kr.length ≤ rows.length) (f d1 d2 d3 : ℕ)
    (hf : f = rows.length + rows.length * rows.length + (pM rows.length - kr.length))
    (hd1 : d1 = pM rows.length - c1 rows.length kr.length)
    (hd2 : d2 = pM rows.length - c2 rows.length kr.length)
    (hd3 : d3 = pM rows.length - c3 rows.length kr.length) :
    [] ++ pp_hdrW rows.length ++ pp_pRows rows f 0 rows.length ++
      pp_layW (rows.length + rows.length * rows.length) d1 d2 d3 = pp_out (kr :: rows) := by
  subst hf hd1 hd2 hd3
  rw [pp_pRows_eq]
  simp only [pp_out, if_neg (show ¬ rows.length < kr.length by omega), pcsTasks,
    List.flatMap_cons, List.flatMap_append, List.flatMap_map, pp_fmr, pp_hdrW, pp_layW, pp_row2,
    pp_row3, pp_flat1, List.nil_append, List.append_assoc,
    List.replicate_add (rows.length + rows.length * rows.length)
      (pM rows.length - c1 rows.length kr.length)]
  have hp : pM rows.length = rows.length + rows.length * rows.length + 1 := rfl
  rw [hp, List.replicate_succ']
  simp [List.append_assoc, c1]

/-- The cost of the main phase. -/
def pp_TA (L : List (List SatSym)) (n J : ℕ) : ℕ :=
  30 * (n * n) + 60 * n + 60 +
    ((n * (pp_Ptr L n (n + 1) (n + n * n + (n + n * n) + 1 - J) + 1) + 2) +
      (pp_Tp1 (2 * (n + n * n) + 2) + pp_Tp2 (2 * (n + n * n) + 2)))

def pp_mainA : Cmd := .seq pp_hdr (.seq pp_toutL (.seq pp_post1 pp_post2))

theorem pp_ex_mainA (kr : List SatSym) (rows : List (List SatSym))
    (hsep : ∀ r ∈ kr :: rows, sep ∉ r) (hle : kr.length ≤ rows.length) :
    ∃ s' : hv_HS, ExecLe pp_mainA
      {hv_s0 [] (enc (kr :: rows)) with P := List.replicate kr.length true,
                                        N := List.replicate rows.length true}.st
      (.norm s'.st) (pp_TA (kr :: rows) rows.length kr.length) ∧
      s'.R = rv (pp_out (kr :: rows)) := by
  set n := rows.length
  set J := kr.length
  set s0 := hv_s0 [] (enc (kr :: rows))
  set s : hv_HS := {s0 with P := List.replicate J true, N := List.replicate n true}
  have h1 := pp_ex_hdr n J s [] rfl rfl rfl rfl rfl rfl rfl rfl rfl
  set A := n + n * n
  set f := A + A + 1 - J
  set sh : hv_HS := {s with R := rv ([] ++ pp_hdrW n), P := [], F := List.replicate f true, I := List.replicate n true, X := dp_oh 1}
  have h2 := pp_ex_toutL kr rows f hsep n 0 sh ([] ++ pp_hdrW n) (by omega) rfl rfl rfl rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
  set E2 := [] ++ pp_hdrW n ++ pp_pRows rows f 0 n
  set st : hv_HS := {sh with R := rv E2, X := dp_oh (0 + n + 1), I := []}
  set V := 2 * A + 2
  have h3 := pp_ex_post1 n f V st rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by omega) (by omega) (by simp [st, dp_length_oh]; omega)
  dsimp only at h3
  have hJ' : A + 1 - (f - A) = J := by omega
  rw [hJ'] at h3
  have hL : pp_ts 0 J = J * (J - 1) / 2 := pp_ts_zero J
  have hLn : J * (J - 1) / 2 ≤ n * n :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul hle (by omega))
  set sp : hv_HS := {st with X := [], Y := List.replicate A true, F := List.replicate (f - A) true, S := List.replicate J true, XC := List.replicate J true, H := List.replicate (pp_ts 0 J) true, RF := List.replicate (A + 1 - (pp_ts 0 J + (n - J))) true, CT := List.replicate (pp_ts 0 J + (n + 1)) true}
  obtain ⟨s', h4, hR⟩ := pp_ex_post2 A (f - A) (A + 1 - (pp_ts 0 J + (n - J)))
    (pp_ts 0 J + (n + 1)) V sp E2 rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨s', (h1.seq_norm (h2.seq_norm (h3.seq_norm h4))).cast rfl ?_, ?_⟩
  · have hH : n * (5 * n + 5) + 10 * n + 10 + ((n + n * n) * 9 + 6) + 13 + (n * 9 + 6) +
        (5 * (n + n * n) + 4) + (5 * (n + n * n) + 4) + 1 + (3 * J + 2) +
        (2 * (n + n * n) + 2) + (5 * n + 4) + 1 + 1 ≤ 30 * (n * n) + 60 * n + 60 := by
      have e1 : n * (5 * n + 5) = 5 * (n * n) + 5 * n := by ring
      have e2 : (n + n * n) * 9 = 9 * n + 9 * (n * n) := by ring
      rw [e1, e2]
      have hJn : J ≤ n := hle
      clear_value J n
      generalize n * n = q
      omega
    exact Nat.add_le_add_right hH _
  · rw [hR]
    congr 1
    have hJn : kr.length ≤ rows.length := hle
    refine pp_word kr rows hle f _ _ _ ?_ ?_ ?_ ?_
    · simp only [f, A, J, n, pM]; omega
    · simp only [f, A, J, n, pM, c1]; omega
    · simp only [J, n, A, pM, c2, hL]; omega
    · have hLn' : kr.length * (kr.length - 1) / 2 ≤ rows.length * rows.length := hLn
      simp only [J, n, pM, c3, hL]; omega

end Pnp.Karp.PCS
