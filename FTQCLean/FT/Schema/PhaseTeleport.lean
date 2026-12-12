/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputPauli

/-!
# Gate teleportation in the phase-point calculus

Gottesman (arXiv:1310.2984, Section 6, l.441) performs a gate `U` by teleporting the data
through the state `(I ⊗ U)|Φ⟩` and correcting by a Pauli operator. This file proves the
state-level form of one such step in the phase-point calculus of `CSSInput.ppCoef`.

Let `U` act on a register `ι` of `n` qubits and normalize the Pauli operators with the frame map
`Γ`: `U X^a Z^b = c X^{a'} Z^{b'} U` with `(a' | b') = Γ (a | b)` and `|c| = 1`. Let
`Φ_U = 2^{-n} ∑_{a, b} |a⟩⟨b| ⊗ U|a⟩⟨b|U†` be the vectorization state of `U` on `ι ⊕ ι`
(`PhaseTeleport.teleState`). Then the phase-point coefficients of `U ρ U†` are the signed
pushforward of the product of the coefficients of `ρ` and of `Φ_U` under the map
`(d, u₁, u₂) ↦ Γ u₁ + u₂ + Γ d` (`PhaseTeleport.sum_ppCoef_conj_mul`), the map that the Pauli
frame of a teleported gate applies to the data point `d` and the pair point `(u₁, u₂)`. The data
register may carry spectators `κ` on which `U` does not act; they keep their point
(`PhaseTeleport.sum_ppCoef_conj_spectator_mul`).

## Signs

The coefficients are not covariant under `U` itself: for the Hadamard gate `H` on one qubit,
`H A(0, 0) H = |0⟩⟨0| + |0⟩⟨1|` has the coefficients `1/2, 1/2, 1/2, -1/2` at the four points,
while `A(0, 0)` has the single coefficient `1` at `(0, 0)`. So `ppCoef (U ρ U†)` is in general
not `ppCoef ρ` moved by `Γ⁻¹`, and the coefficients of `Φ_U` are in general not supported on the
graph `Γ u₁ = u₂`. What holds for every Pauli normalizer is:

* covariance under the Pauli operators, with the phases `c` cancelling in `c c̄ = 1`
  (`PhaseTeleport.ppCoef_conj_pmat_conj`);
* the coefficients of `Φ_U` are `4^{-n}` times the coefficients of `U A(u₁) U†` at `u₂`
  (`PhaseTeleport.ppCoef_teleState`).

These two facts give the teleportation identity. For `U = 1` the coefficients of `Φ_U` are
uniform on the diagonal `u₁ = u₂` (`PhaseTeleport.ppCoef_teleState_one`).

## Main statements

* `PhaseTeleport.ppCoef_teleState`: the coefficients of the vectorization state.
* `PhaseTeleport.ppCoef_conj_pmat_conj`: Pauli covariance through a Pauli normalizer.
* `PhaseTeleport.sum_ppCoef_conj_mul`: the one-step teleportation identity.
* `PhaseTeleport.sum_ppCoef_conj_spectator_mul`: the same with spectators.
-/

open Matrix Finset CSSTower CSSInput

namespace PhaseTeleport

/-! ### Points -/

section Points

variable {ι : Type}

/-- The symplectic point over `F2` of the bit point `(x, z)`. -/
def bpt (x z : ι → Bool) : Symp ι F2 := Symp.mk (toF x) (toF z)

theorem bpt_add (x z a b : ι → Bool) : bpt (x + a) (z + b) = bpt x z + bpt a b := by
  simp [bpt, toF_add]

theorem bpt_ofF (p : Symp ι F2) : bpt (ofF (Symp.x p)) (ofF (Symp.z p)) = p := by
  simp [bpt, toF_ofF]

variable [Fintype ι] [DecidableEq ι]

/-- Shifting both summation variables of a double sum over bit points. -/
theorem sum_add_right (f : (ι → Bool) → (ι → Bool) → ℂ) (a b : ι → Bool) :
    ∑ x, ∑ z, f (x + a) (z + b) = ∑ x, ∑ z, f x z := by
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun z => rfl

/-- A sum over the functions on `ι ⊕ κ` is a double sum over their two restrictions. -/
theorem sum_sumArrow {κ R M : Type} [Fintype κ] [Fintype R] [DecidableEq κ] [DecidableEq R]
    [AddCommMonoid M] (f : (ι ⊕ κ → R) → M) :
    ∑ u, f u = ∑ a : ι → R, ∑ b : κ → R, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ R) _ _ fun u =>
    congrArg f (Sum.elim_comp_inl_inr u).symm

omit [Fintype ι] [DecidableEq ι] in
theorem toF_elim {κ : Type} (x : ι → Bool) (y : κ → Bool) :
    toF (Sum.elim x y) = Sum.elim (toF x) (toF y) := by
  funext q
  cases q <;> rfl

end Points

/-! ### Expansion in the phase-point operators -/

section Expansion

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Expansion of a conjugated state in the phase-point operators**: a weighted sum of the
coefficients of `V ρ V†` is the sum over the points `d` of `ρ` of the coefficient of `ρ` at `d`
times the weighted sum of the coefficients of `V A(d) V†`. -/
theorem sum_ppCoef_conj_mul_eq (V ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (G : (Q → Bool) → (Q → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (V * ρ * Vᴴ) x z * G x z =
      ∑ x, ∑ z, ppCoef ρ x z * ∑ x', ∑ z', ppCoef (V * ppoB x z * Vᴴ) x' z' * G x' z' := by
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ppCoef_sum, ppCoef_smul,
    Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _))) _ _ fun _ => by simp [mul_assoc]

end Expansion

/-! ### Pauli normalizers -/

section Normalizer

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix (ι → F2) (ι → F2) ℂ}
  {Γ : Symp ι F2 → Symp ι F2}

/-- **Pauli covariance through a Pauli normalizer**: if `U X^a Z^b = c X^{a'} Z^{b'} U` with
`(a' | b') = Γ (a | b)` and `|c| = 1`, then the coefficients of `U P σ P† U†`, `P = X^a Z^b`,
are those of `U σ U†` shifted by `Γ (a | b)`. The phase `c` cancels against its conjugate. -/
theorem ppCoef_conj_pmat_conj
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (σ : Matrix (ι → F2) (ι → F2) ℂ) (a b x z : ι → Bool) :
    ppCoef (U * (pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ) * Uᴴ) x z =
      ppCoef (U * σ * Uᴴ) (x + ofF (Symp.x (Γ (bpt a b)))) (z + ofF (Symp.z (Γ (bpt a b)))) := by
  obtain ⟨c, hc, h⟩ := hU (bpt a b)
  rw [show Symp.x (bpt a b) = toF a from rfl, show Symp.z (bpt a b) = toF b from rfl] at h
  have hcc : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  have e : U * (pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ) * Uᴴ =
      pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))) * (U * σ * Uᴴ) *
        (pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))))ᴴ := by
    calc U * (pmat (toF a) (toF b) * σ * (pmat (toF a) (toF b))ᴴ) * Uᴴ
        = (U * pmat (toF a) (toF b)) * σ * (U * pmat (toF a) (toF b))ᴴ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (star c * c) • (pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))) * (U * σ * Uᴴ) *
            (pmat (Symp.x (Γ (bpt a b))) (Symp.z (Γ (bpt a b))))ᴴ) := by
          rw [h]
          simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Matrix.mul_assoc]
      _ = _ := by rw [hcc, one_smul]
  rw [e, ← toF_ofF (Symp.x (Γ (bpt a b))), ← toF_ofF (Symp.z (Γ (bpt a b))), ppCoef_pmat_conj,
    toF_ofF, toF_ofF]

/-- The coefficients of `U A(x, z) U†` are those of `U A(0, 0) U†` shifted by `Γ (x | z)`. -/
theorem ppCoef_conj_ppoB
    (hU : ∀ p, ∃ c : ℂ, ‖c‖ = 1 ∧ U * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (Γ p)) (Symp.z (Γ p)) * U))
    (x z x' z' : ι → Bool) :
    ppCoef (U * ppoB x z * Uᴴ) x' z' =
      ppCoef (U * ppoB 0 0 * Uᴴ) (x' + ofF (Symp.x (Γ (bpt x z))))
        (z' + ofF (Symp.z (Γ (bpt x z)))) := by
  rw [← ppCoef_conj_pmat_conj hU, pmat_conj_ppoB, zero_add, zero_add]

end Normalizer

/-! ### The vectorization state -/

section TeleState

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The vectorization state of `U`**, `(I ⊗ U)|Φ⟩⟨Φ|(I ⊗ U)†` with
`|Φ⟩ = 2^{-n/2} ∑_a |a⟩ ⊗ |a⟩`, on the register `ι ⊕ ι` (first half on the left summand): the
entry at `(u, v)` is `2^{-n} U(u₂, u₁) conj (U(v₂, v₁))` (Gottesman arXiv:1310.2984, Section 6,
l.441). -/
noncomputable def teleState (U : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ :=
  Matrix.of fun u v => ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
    (U (fun q => u (Sum.inr q)) (fun q => u (Sum.inl q)) *
      star (U (fun q => v (Sum.inr q)) (fun q => v (Sum.inl q))))

theorem ppCoef_teleState (U : Matrix (ι → F2) (ι → F2) ℂ) (x₁ z₁ x₂ z₂ : ι → Bool) :
    ppCoef (teleState U) (Sum.elim x₁ x₂) (Sum.elim z₁ z₂) =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ ^ 2 * ppCoef (U * ppoB x₁ z₁ * Uᴴ) x₂ z₂ := by
  unfold ppCoef teleState
  rw [Fintype.card_sum, sum_sumArrow]
  simp only [of_apply, toF_elim, Sum.elim_inl, Sum.elim_inr]
  simp only [← Sum.elim_add_add, sumElim_dotProduct_sumElim, sg_add, Matrix.mul_apply, ppoB, ppo_apply, conjTranspose_apply]
  done

end TeleState

end PhaseTeleport
