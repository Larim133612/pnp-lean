import Pnp.Karp.NumDM
import Pnp.Karp.ThreePartURed

/-!
# Unary NUMERICAL 3DM: the reordering of the items (helpers for `NumDMRed.lean`)

`els3 q ts` is `els q ts` with every block permuted: `els3[i] = els[ndr_map ndr_PT K q i]`,
and `ndr_map ndr_QT K q` is the inverse index map.  The item at position `i` of `els3` has
class `i % 3`.
-/

namespace Pnp.Karp.NumDM

open Pnp.CookLevin SatSym Pnp.Karp.Clique Pnp.Karp.SubsetSum Pnp.Karp.BinPacking
  Pnp.Karp.ThreeDM Pnp.Karp.ThreePart Pnp.Karp.ThreePartU

/-- Position in `triBlk` of position `j` of `triBlk3`. -/
def ndr_PT : List ℕ := [3, 5, 7, 4, 6, 8, 2, 0, 1, 10, 11, 9]

/-- The inverse of `ndr_PT`. -/
def ndr_QT : List ℕ := [7, 8, 6, 0, 3, 1, 4, 2, 5, 11, 9, 10]

/-- Position in `gadBlk` of position `j` of `gadBlk3` (an involution). -/
def ndr_PG (c : ℕ) : List ℕ := if c = 0 then [1, 0, 2] else if c = 1 then [2, 1, 0] else [0, 2, 1]

/-- The block-wise index map (triple blocks via `T`, gadget blocks via `ndr_PG`). -/
def ndr_map (T : List ℕ) (K q i : ℕ) : ℕ :=
  if i < 12 * K then 12 * (i / 12) + T.getD (i % 12) 0
  else 12 * K + 3 * ((i - 12 * K) / 3) +
    (ndr_PG ((i - 12 * K) / 3 / q)).getD ((i - 12 * K) % 3) 0

theorem ndr_map_T (T : List ℕ) {K q l j : ℕ} (hl : l < K) (hj : j < 12) :
    ndr_map T K q (12 * l + j) = 12 * l + T.getD j 0 := by
  unfold ndr_map
  rw [if_pos (by omega), show (12 * l + j) / 12 = l by omega, show (12 * l + j) % 12 = j by omega]

theorem ndr_map_G (T : List ℕ) {K q c e j : ℕ} (he : e < q) (hj : j < 3) :
    ndr_map T K q (12 * K + 3 * (c * q + e) + j) = 12 * K + 3 * (c * q + e) + (ndr_PG c).getD j 0 := by
  unfold ndr_map
  rw [if_neg (by omega), show (12 * K + 3 * (c * q + e) + j - 12 * K) / 3 = c * q + e by omega,
    show (12 * K + 3 * (c * q + e) + j - 12 * K) % 3 = j by omega, (tpf_dm q he).1]

theorem ndr_split {K q i : ℕ} (hq : 0 < q) (hi : i < 12 * K + 9 * q) :
    (∃ l j, l < K ∧ j < 12 ∧ i = 12 * l + j) ∨
      ∃ c e j, c < 3 ∧ e < q ∧ j < 3 ∧ i = 12 * K + 3 * (c * q + e) + j := by
  rcases tpb_split hi with h | ⟨u, j, hu, hj, rfl⟩
  · exact Or.inl h
  · obtain ⟨c, e, hc, he, rfl⟩ := tpf_dec hq hu
    exact Or.inr ⟨c, e, j, hc, he, hj, rfl⟩

theorem ndr_inv {K q i : ℕ} (hq : 0 < q) (hi : i < 12 * K + 9 * q) :
    ndr_map ndr_PT K q i < 12 * K + 9 * q ∧ ndr_map ndr_QT K q (ndr_map ndr_PT K q i) = i ∧
      ndr_map ndr_QT K q i < 12 * K + 9 * q ∧ ndr_map ndr_PT K q (ndr_map ndr_QT K q i) = i := by
  rcases ndr_split hq hi with ⟨l, j, hl, hj, rfl⟩ | ⟨c, e, j, hc, he, hj, rfl⟩
  · interval_cases j <;>
      simp (disch := omega) only [ndr_map_T, ndr_PT, ndr_QT, List.getD_cons_zero,
        List.getD_cons_succ] <;> exact ⟨by omega, trivial, by omega, trivial⟩
  · have hce : c * q + e < 3 * q := by interval_cases c <;> omega
    interval_cases c <;> interval_cases j <;>
      simp (disch := omega) only [ndr_map_G, ndr_PG, List.getD_cons_zero,
        List.getD_cons_succ, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one] <;> exact ⟨by omega, trivial, by omega, trivial⟩

theorem ndr_len3 (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    (els3 q ts).length = 12 * ts.length + 9 * q := by
  unfold els3
  rw [List.length_append, tpb_fm_len _ 12 (fun l => by simp [triBlk3]),
    tpb_fm_len _ 3 (fun l => by unfold gadBlk3; split_ifs <;> rfl)]
  ring

theorem ndr_E3T (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) (d : El) {l j : ℕ} (hl : l < ts.length)
    (hj : j < 12) :
    (els3 q ts).getD (12 * l + j) d = (triBlk3 l (ts.getD l (0, 0, 0))).getD j d := by
  unfold els3
  rw [List.getD_append _ _ _ _ (by rw [tpf_len_fm 12 _ (fun l => by simp [triBlk3])]; omega)]
  exact tpf_getD_fm 12 (fun l => triBlk3 l (ts.getD l (0, 0, 0))) (fun l => by simp [triBlk3]) d
    _ l j hl hj

theorem ndr_E3G (q : ℕ) (ts : List (ℕ × ℕ × ℕ)) (d : El) {c e j : ℕ} (hc : c < 3) (he : e < q)
    (hj : j < 3) :
    (els3 q ts).getD (12 * ts.length + 3 * (c * q + e) + j) d =
      (gadBlk3 q ts.length c e).getD j d := by
  unfold els3
  have h1 := tpf_len_fm 12 (fun l => triBlk3 l (ts.getD l (0, 0, 0)))
    (fun l => by simp [triBlk3]) ts.length
  rw [List.getD_append_right _ _ _ _ (by omega), h1,
    show 12 * ts.length + 3 * (c * q + e) + j - 12 * ts.length = 3 * (c * q + e) + j by omega,
    tpf_getD_fm 3 _ (fun u => by unfold gadBlk3; split_ifs <;> rfl) d _ _ _
      (by interval_cases c <;> omega) hj,
    (tpf_dm q he).1, (tpf_dm q he).2]

/-- The items of `els3` are those of `els`, reindexed. -/
theorem ndr_eq (q : ℕ) (hq : 0 < q) (ts : List (ℕ × ℕ × ℕ)) (d : El) {i : ℕ}
    (hi : i < 12 * ts.length + 9 * q) :
    (els3 q ts).getD i d = (els q ts).getD (ndr_map ndr_PT ts.length q i) d := by
  rcases ndr_split hq hi with ⟨l, j, hl, hj, rfl⟩ | ⟨c, e, j, hc, he, hj, rfl⟩
  · rw [ndr_E3T q ts d hl hj, ndr_map_T _ hl hj]
    interval_cases j <;>
      simp only [ndr_PT, List.getD_cons_zero, List.getD_cons_succ] <;>
      rw [tpf_elT q ts d hl (by omega)] <;> rfl
  · rw [ndr_E3G q ts d hc he hj, ndr_map_G _ he hj]
    interval_cases c <;> interval_cases j <;>
      simp only [ndr_PG, List.getD_cons_zero, List.getD_cons_succ, if_true, if_false,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] <;>
      rw [tpf_elG q ts d (by omega) he (by omega)] <;> rfl

/-- The item at position `i` of `els3` has class `i % 3`. -/
theorem ndr_cls (q : ℕ) (hq : 0 < q) (ts : List (ℕ × ℕ × ℕ)) (d : El) {i : ℕ}
    (hi : i < 12 * ts.length + 9 * q) : cls ((els3 q ts).getD i d) = i % 3 := by
  rcases ndr_split hq hi with ⟨l, j, hl, hj, rfl⟩ | ⟨c, e, j, hc, he, hj, rfl⟩
  · rw [ndr_E3T q ts d hl hj]
    interval_cases j <;> simp [triBlk3, cls] <;> omega
  · rw [ndr_E3G q ts d hc he hj]
    interval_cases c <;> interval_cases j <;> simp [gadBlk3, cls] <;> omega

end Pnp.Karp.NumDM
