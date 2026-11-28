import Pnp.Karp.NonTaut
import Pnp.TM2.Compose

/-!
# `flipW` is polynomial-time computable

`ntv_compEquiv`: if a machine computes `f` for the input encoding `ea`, and `ea (g a)` is the
encoding `ea' a` with every symbol renamed by a bijection `ψ` of the alphabets, then the *same*
machine (with its input alphabet identification composed with `ψ`) computes `f ∘ g` for `ea'`, in
the same time.  Applied to the identity machine and `ψ = flipS` (an involution of `SatSym`) this
gives that `flipW` is computable in linear time (`ntv_flipW_computable`), hence `sat_le_nt_of`.
-/

namespace Pnp.Karp.NonTaut

open Pnp.CookLevin SatSym Turing

/-- Renaming input symbols by a bijection is free. -/
def ntv_compEquiv {α α' β αΓ αΓ' βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (ea' : α' → List αΓ') (g : α' → α) (ψ : αΓ' ≃ αΓ)
    (hg : ∀ a, ea (g a) = (ea' a).map ψ) : TM2ComputableInPolyTime ea' eb (f ∘ g) where
  tm := h.tm
  inputAlphabet := h.inputAlphabet.trans ψ.symm
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by
    have H := h.outputsFun (g a)
    rw [hg a, List.map_map, List.length_map] at H
    exact H

/-- `flipS` as a permutation of `SatSym`. -/
def ntv_flipEquiv : SatSym ≃ SatSym where
  toFun := flipS
  invFun := flipS
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

/-- `flipW` is computable in polynomial (constant per symbol) time. -/
noncomputable def ntv_flipW_computable :
    TM2ComputableInPolyTime (Millennium.fin_encoding_string SatSym).encode
      (Millennium.fin_encoding_string SatSym).encode flipW :=
  ntv_compEquiv (idComputableInPolyTime (Millennium.fin_encoding_string SatSym).encode)
    (Millennium.fin_encoding_string SatSym).encode flipW ntv_flipEquiv (fun _ => rfl)

/-- **SAT ≤ₚ DNF NON-TAUTOLOGY**, given the correctness of `flipW`. -/
theorem sat_le_nt_of (h : ∀ w, SATLang w ↔ NTLang (flipW w)) :
    Millennium.PolynomialTimeReducible (Millennium.fin_encoding_string SatSym)
      (Millennium.fin_encoding_string SatSym) SATLang NTLang :=
  ⟨flipW, ntv_flipW_computable, h⟩

end Pnp.Karp.NonTaut
