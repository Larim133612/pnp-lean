import Pnp.Karp.NonTautRed
import Pnp.Karp.NonTautProg

/-!
# DNF NON-TAUTOLOGY is in NP

`ntv_np_of_le`: NP is closed under symbol-wise renamings of the input by a bijection `φ` of the
alphabets: if `L₁ w ↔ L₂ (w.map φ)` and `L₂ ∈ NP`, then `L₁ ∈ NP` (same certificates, same
exponent; the checking machine of `L₂` is reused with a renamed input alphabet, `ntv_compEquiv`).
Since `flipW` is an involution, `NTLang w ↔ SATLang (flipW w)` (`sat_iff_nt`), and `sat_in_np`
gives `nt_in_np`.
-/

namespace Pnp.Karp.NonTaut

open Pnp.CookLevin SatSym Turing

/-- NP is closed under renaming the input symbols by a bijection. -/
theorem ntv_np_of_le {A B : Type} [Fintype A] [Fintype B] (φ : A ≃ B)
    {L₁ : Millennium.Language (List A)} {L₂ : Millennium.Language (List B)}
    (h₂ : Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string B) L₂)
    (h : ∀ w, L₁ w ↔ L₂ (w.map φ)) :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string A) L₁ := by
  obtain ⟨Γ, hΓ, R, k, ⟨fv, comp, hfv⟩, hiff⟩ := h₂
  let g : List A × List Γ → List B × List Γ := fun p => (p.1.map φ, p.2)
  let ψ : A ⊕ Option Γ ≃ B ⊕ Option Γ := Equiv.sumCongr φ (Equiv.refl _)
  have hg : ∀ p, (Millennium.pair_encoding (Millennium.fin_encoding_string B)
      (Millennium.fin_encoding_string Γ)).encode (g p) =
      ((Millennium.pair_encoding (Millennium.fin_encoding_string A)
        (Millennium.fin_encoding_string Γ)).encode p).map ψ := by
    rintro ⟨w, y⟩
    rw [Millennium.pair_encoding.encode_eq, Millennium.pair_encoding.encode_eq]
    show (w.map φ).map (Sum.inl : B → B ⊕ Option Γ) ++ Sum.inr none ::
        y.map (fun b => (Sum.inr (some b) : B ⊕ Option Γ)) =
      (w.map (Sum.inl : A → A ⊕ Option Γ) ++ Sum.inr none ::
        y.map (fun b => (Sum.inr (some b) : A ⊕ Option Γ))).map ψ
    simp [ψ, List.map_map, Function.comp_def]
  refine ⟨Γ, hΓ, fun w y => R (w.map φ) y, k,
    ⟨fv ∘ g, ntv_compEquiv comp _ g ψ hg, fun p => hfv (g p)⟩, fun w => ?_⟩
  rw [h, hiff]
  have hl : ((Millennium.fin_encoding_string B).encode (w.map φ)).length =
      ((Millennium.fin_encoding_string A).encode w).length := List.length_map _
  rw [hl]

/-- **DNF NON-TAUTOLOGY ∈ NP** (official definitions). -/
theorem nt_in_np :
    Millennium.InNondeterministicPolynomialTime (Millennium.fin_encoding_string SatSym) NTLang :=
  ntv_np_of_le ntv_flipEquiv sat_in_np fun w => by
    rw [show w.map ntv_flipEquiv = flipW w from rfl, sat_iff_nt, ntv_flipW_flipW]

end Pnp.Karp.NonTaut
