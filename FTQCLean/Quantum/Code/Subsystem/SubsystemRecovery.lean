/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.MajorityCode
import FTQCLean.Quantum.Code.OperatorQEC
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# Operational meaning of subsystem distance

The recovery channel works on all operators, including correlations between the
protected and gauge systems. The error sets and partial traces are those of
FTQCLean. The rectangular version is used in `SubsystemDistance.inverse`.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability

variable {ι A G H : Type} [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- Operators whose matrix elements between the two subspaces act trivially
on the first factor form a linear subspace. -/
theorem rectangular_span (V : Matrix (ι → F2) (A × H) ℂ)
    (W : Matrix (ι → F2) (A × G) ℂ) {S : Set (Matrix (ι → F2) (ι → F2) ℂ)}
    (h : ∀ F ∈ S, ∃ B : Matrix H G ℂ, Vᴴ * F * W = (1 : Matrix A A ℂ) ⊗ₖ B)
    {E : Matrix (ι → F2) (ι → F2) ℂ} (hE : E ∈ Submodule.span ℂ S) :
    ∃ B : Matrix H G ℂ, Vᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ B := by
  induction hE using Submodule.span_induction with
  | mem E he => exact h E he
  | zero => exact ⟨0, by rw [Matrix.mul_zero, Matrix.zero_mul, kronecker_zero]⟩
  | add E F _ _ hE hF =>
    obtain ⟨B, hB⟩ := hE
    obtain ⟨C, hC⟩ := hF
    exact ⟨B + C, by rw [Matrix.mul_add, Matrix.add_mul, hB, hC, kronecker_add]⟩
  | smul a E _ hE =>
    obtain ⟨B, hB⟩ := hE
    exact ⟨a • B, by rw [Matrix.mul_smul, Matrix.smul_mul, hB, kronecker_smul]⟩

/-- The Pauli calculation extends to the entire space of errors, with possibly
different incoming and outgoing gauge spaces. -/
theorem rectangular_siteErrors (V : Matrix (ι → F2) (A × H) ℂ)
    (W : Matrix (ι → F2) (A × G) ℂ) {t : ℕ}
    (h : ∀ P : Pauli ι, P.weight ≤ t → ∃ B : Matrix H G ℂ,
      Vᴴ * P.toMatrix * W = (1 : Matrix A A ℂ) ⊗ₖ B)
    {E : Matrix (ι → F2) (ι → F2) ℂ} (hE : E ∈ siteErrors (fun _ : ι ↦ F2) t) :
    ∃ B : Matrix H G ℂ, Vᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ B := by
  rw [← Pauli.span_toMatrix_weight_le] at hE
  apply rectangular_span V W _ hE
  rintro _ ⟨P, hp, rfl⟩
  exact h P hp

namespace SubsystemDistance

variable [DecidableEq G] {W : Matrix (ι → F2) (A × G) ℂ} {d t : ℕ}

/-- The compression equation for arbitrary operators in the low-weight span. -/
theorem detects (h : SubsystemDistance W d) (ht : t < d)
    {E : Matrix (ι → F2) (ι → F2) ℂ} (he : E ∈ siteErrors (fun _ : ι ↦ F2) t) :
    ∃ B : Matrix G G ℂ, Wᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ B :=
  rectangular_siteErrors W W (fun P hp ↦ h.2 P (hp.trans_lt ht)) he

/-- All faults on the same known set of fewer than d sites have a common decoder. -/
theorem located (h : SubsystemDistance W d) {S : Finset ι} (hS : S.card < d) :
    OQECCondition (m := ι → F2) W (supportedOperators (fun _ : ι ↦ F2) S) := by
  intro E hE F hF
  exact h.detects hS (((Matrix.IsSupportedOn.conjTranspose hE).mul hF).mem_siteErrors le_rfl)

variable [Fintype A] [Fintype G]

/-- A single decoder for every channel whose Kraus operators are in the span
of errors on at most t sites. The sites may be unknown and the gauge may
initially be correlated with the input. -/
theorem recovery [Nonempty A] [Nonempty G] (h : SubsystemDistance W d) (ht : 2 * t < d) :
    ∃ D : KrausFamily (ι → F2) A, D.IsTP ∧
      ∀ N : KrausFamily (ι → F2) (ι → F2), N.IsTP →
      (∀ i, N.op i ∈ siteErrors (fun _ : ι ↦ F2) t) →
      ∀ X : Matrix (A × G) (A × G) ℂ, D.map (N.map (W * X * Wᴴ)) = traceGauge X := by
  let S := siteErrors (fun _ : ι ↦ F2) t
  have hc : OQECCondition (m := ι → F2) W S := by
    intro E hE F hF
    rw [two_mul] at ht
    exact h.detects ht (mul_mem_siteErrors (conjTranspose_mem_siteErrors hE) hF)
  obtain ⟨D, hD⟩ := hc.isSubsystemQECC h.1
  exact ⟨D, hD.1, fun _ hn hm ↦ hD.map_map_eq_traceGauge h.1 hn
    (fun i ↦ Submodule.subset_span (hm i))⟩

end SubsystemDistance
end Reliability
