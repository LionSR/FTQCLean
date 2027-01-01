/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.CliffordMenu
import FTQCLean.Quantum.State.SpectralCap

/-!
# A one-shot spectral bound for classical commands

For a known target and shared Bell pairs, the overflow above
`M / D` lower bounds the error with any `M` unitary corrections.
Conversely one can clip at `λ / D` and use a binary linear menu
of `M` tensor product Paulis, with excess trace error at most
`√((λ - 1) / M)`. We retain the finite correction inside the
sharper bound. No efficiency claim is made for the controller
measurement.
-/

open Matrix Finset Pauli
open scoped MatrixOrder ComplexOrder

namespace BellPair

/-- **Spectral converse.** No choice of unitaries or controller
measurement evades the cap imposed by the number of messages. -/
theorem CanPrepare.overflow_le {A Ω : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
    {U : Ω → Matrix A A ℂ} {ρ σ : Matrix A A ℂ}
    (h : CanPrepare U σ) (hp : ρ.PosSemidef) (ht : ρ.trace = σ.trace) :
    overflow ρ ((Fintype.card Ω : ℝ) / Fintype.card A) ≤ traceDistance ρ σ :=
  overflow_le_traceDistance hp.isHermitian h.posSemidef.isHermitian ht h.le_cap

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ} [Nonempty ι]

/-- **Smooth direct bound with a prescribed commutation pattern.**
The target need only be close to a state of bounded eigenvalues.
The symplectic relabeling depends on this smoothed target. -/
theorem exists_pauliMenu_smooth [AddCommGroup Ω] {L : Ω → Symp ι F2}
    (hl : ∀ a b, L (a + b) = L a + L b) (hj : Function.Injective L)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) {r : ℝ} (hr : 1 ≤ r) :
    let D := Fintype.card (ι → F2)
    let g := gapFactor D (Fintype.card Ω) * (r - 1)
    ∃ φ : PauliAut ι, ∃ σ, CanPrepare (pauliMenu fun i => φ.symplecticMatrix *ᵥ L i) σ ∧
      σ.trace = 1 ∧ traceDistance ρ σ ≤ overflow ρ (r / D) + Real.sqrt (g / (1 + g)) := by
  let D := Fintype.card (ι → F2)
  have hd : 1 < D := Fintype.one_lt_card
  have hd' : (0 : ℝ) < D := by positivity
  have hr' := zero_le_one.trans hr
  obtain ⟨ω, hw, hw', hc, hδ⟩ := exists_le_cap hp ht (c := r / D)
    (by positivity) (by rw [div_mul_cancel₀ _ hd'.ne']; exact hr)
  have hc' := purityGap_le_of_cap hw hw' hc
  rw [mul_div_cancel₀ _ hd'.ne'] at hc'
  have hm := Fintype.card_le_of_injective L hj
  rw [(hermBasis ι).card_eq] at hm
  have hg := gapFactor_nonneg hd hm
  obtain ⟨φ, hφ⟩ := exists_pauliMenu_gap hl hj hw hw'
  obtain ⟨σ, hσ, hs, _, he⟩ := prepare_of_gap (pauliMenu_unitary _) hw hw'
    (hφ.trans (mul_le_mul_of_nonneg_left hc' hg))
  refine ⟨φ, σ, hσ, hs, (traceDistance_le_iff_effects hp.isHermitian
    hσ.posSemidef.isHermitian (ht.trans hs.symm)).mpr ?_⟩
  intro P hP hP'
  have h₁ := re_trace_mul_sub_le_traceDistance hp.isHermitian hw.isHermitian
    (ht.trans hw'.symm) hP hP'
  have h₂ := re_trace_mul_sub_le_traceDistance hw.isHermitian hσ.posSemidef.isHermitian
    (hw'.trans hs.symm) hP hP'
  rw [hδ] at h₁
  exact (sub_add_sub_cancel _ (P * ω).trace.re _).ge.trans (add_le_add h₁ (h₂.trans he))

omit [Nonempty ι] [DecidableEq ι] in
private theorem exists_injective_labels {b : ℕ} (hb : b ≤ 2 * Fintype.card ι) :
    ∃ L : (Fin b → F2) →ₗ[F2] Symp ι F2, Function.Injective L := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin b ↪ ι ⊕ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_sum,
      two_mul] using hb)
  let L : (Fin b → F2) →ₗ[F2] Symp ι F2 :=
    { toFun := fun x => Function.extend e x 0
      map_add' := fun x y => by simpa using Function.extend_add e x y (0 : Symp ι F2) 0
      map_smul' := fun r x => by simpa using Function.extend_smul r e x (0 : Symp ι F2) }
  refine ⟨L, fun x y h => funext fun i => ?_⟩
  simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, e.injective.extend_apply] using congrFun h (e i)

omit [Nonempty ι] in
private theorem inj_relabel (φ : PauliAut ι) : Function.Injective φ.symplecticMatrix.mulVec := by
  apply Function.LeftInverse.injective (g := (φ⁻¹).symplecticMatrix.mulVec)
  intro v
  rw [mulVec_mulVec, ← PauliAut.symplecticMatrix_mul, inv_mul_cancel,
    PauliAut.symplecticMatrix_one, one_mulVec]

/-- **Linear Pauli preparation with `b` bits.** Each site's two
control bits are parities of the same `b`-bit reply. -/
theorem prepare_with_bits {b : ℕ} (hb : b ≤ 2 * Fintype.card ι)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ L : (Fin b → F2) →ₗ[F2] Symp ι F2, Function.Injective L ∧
      ∃ σ, CanPrepare (pauliMenu L) σ ∧ σ.trace = 1 ∧
        traceDistance ρ σ ≤ overflow ρ (r / Fintype.card (ι → F2)) +
          Real.sqrt ((r - 1) / 2 ^ b) := by
  obtain ⟨L, hj⟩ := exists_injective_labels hb
  obtain ⟨φ, σ, hσ, hs, he⟩ := exists_pauliMenu_smooth (L := L) (map_add L) hj hp ht hr
  refine ⟨φ.symplecticMatrix.mulVecLin.comp L, (inj_relabel φ).comp hj, σ, hσ, hs,
    he.trans (add_le_add_right (Real.sqrt_le_sqrt ?_) _)⟩
  have hm := Fintype.card_le_of_injective L hj
  rw [(hermBasis ι).card_eq] at hm
  have hd : 1 < Fintype.card (ι → F2) := Fintype.one_lt_card
  have h₀ := mul_nonneg (gapFactor_nonneg hd hm) (sub_nonneg.mpr hr)
  refine (div_le_self h₀ (le_add_of_nonneg_right h₀)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right
    (gapFactor_le_inv (M := Fintype.card (Fin b → F2)) hd Fintype.card_pos) (sub_nonneg.mpr hr)
  simpa only [div_eq_inv_mul, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat] using h₁

end BellPair
