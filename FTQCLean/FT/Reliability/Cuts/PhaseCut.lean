/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Channel.Capacity
import QICLean.Analysis.Projection.PosSemidefSupport

/-!
# A sum of entanglement fidelities at a cut

Consider Kraus matrices indexed by a transcript and a change of phase at the
cut. Suppose the coefficients in the expansion in orthogonal phase functions
have rank at most r. We prove that the *sum* of the entanglement fidelities,
times the logical dimension, is at most r times the number of phase choices.

The hypotheses concern the family of branch matrices, including trace
preservation for each phase choice. An application to a local adaptive
circuit requires a separate proof of the rank bound on its branches.
-/

open Matrix Capacity Finset
open scoped ComplexConjugate ComplexOrder

namespace Reliability.PhaseCut

noncomputable section

variable {K X Z T : Type} [Fintype K] [Fintype X] [Fintype Z] [Fintype T]

private theorem hs_eq (A : Matrix K K ℂ) : hsNormSq A = (Aᴴ * A).trace.re := by
  apply Complex.ofReal_injective
  rw [hsNormSq, Finset.sum_comm, Complex.ofReal_sum]
  have h : (Aᴴ * A).trace =
      ∑ j, ∑ i, ((Complex.normSq (A i j) : ℝ) : ℂ) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rw [h]
  simp

/-- Only the dimension of the image is charged in trace Cauchy--Schwarz. -/
theorem trace_bound (A : Matrix K K ℂ) :
    Complex.normSq A.trace ≤ A.rank * hsNormSq A := by
  classical
  have hp := posSemidef_self_mul_conjTranspose A
  have h := normSq_trace_mul_le hp.supportProj A
  rw [show hp.supportProj * A = A from supportProj_mul_conjTranspose_mul_self A,
    hs_eq hp.supportProj,
    hp.supportProj_isHermitian.eq, hp.supportProj_idem, hp.supportProj_trace,
    Complex.natCast_re] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast rank_mul_le_left A Aᴴ)
    (hsNormSq_nonneg _))

variable [DecidableEq X]

/-- The characters need only be orthogonal, of squared norm the number of phases. -/
def Orthogonal (χ : Z → X → ℂ) : Prop :=
  ∀ x y, ∑ z, conj (χ z x) * χ z y = if x = y then (Fintype.card Z : ℂ) else 0

variable {χ : Z → X → ℂ}

/-- Parseval for unnormalised phase sums. -/
theorem parseval (hχ : Orthogonal χ) (a : X → ℂ) :
    ∑ z, Complex.normSq (∑ x, χ z x * a x) =
      Fintype.card Z * ∑ x, Complex.normSq (a x) := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.ofReal_mul,
    Complex.ofReal_natCast, map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, (∑ z, conj (χ z x) * χ z y) * (conj (a x) * a y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    _ = _ := by simp [show ∀ x y, ∑ z, conj (χ z x) * χ z y =
        if x = y then (Fintype.card Z : ℂ) else 0 from hχ]

/-- An operation on each transcript for a fixed choice of phase. -/
def channel (χ : Z → X → ℂ) (A : T → X → Matrix K K ℂ) (z : Z) :
    KrausFamily K K :=
  ⟨T, fun t ↦ ∑ x, χ z x • A t x⟩

theorem hs_sum (hχ : Orthogonal χ) (A : X → Matrix K K ℂ) :
    ∑ z, hsNormSq (∑ x, χ z x • A x) =
      Fintype.card Z * ∑ x, hsNormSq (A x) := by
  simp only [hsNormSq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i ↦ ∑ j, Complex.normSq (A x i j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x j ↦ Complex.normSq (A x i j)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ parseval hχ (fun x ↦ A x i j)

theorem one_transcript (hχ : Orthogonal χ) (A : X → Matrix K K ℂ) {r : ℕ}
    (hr : ∀ x, (A x).rank ≤ r) :
    ∑ z, Complex.normSq (∑ x, χ z x • A x).trace ≤
      r * ∑ z, hsNormSq (∑ x, χ z x • A x) := by
  simp only [trace_sum, trace_smul, smul_eq_mul]
  rw [parseval hχ (fun x ↦ (A x).trace), hs_sum hχ A, mul_left_comm (r : ℝ),
    Finset.mul_sum (a := (r : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x _ ↦ (trace_bound _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hr x) (hsNormSq_nonneg _))

variable [DecidableEq K] {A : T → X → Matrix K K ℂ}

/-- Entanglement fidelities summed over phase choices. A bounded amount of quantum
communication in addition to the phase-carrying wires is allowed by the rank bound. -/
theorem sum_entFidelity_mul_card_le (hχ : Orthogonal χ)
    (htp : ∀ z, (channel χ A z).IsTP) {r : ℕ} (hr : ∀ t x, (A t x).rank ≤ r) :
    (∑ z, entFidelity (channel χ A z).map) * Fintype.card K ≤
      (r : ℝ) * Fintype.card Z := by
  have h : ∑ z, ∑ t, Complex.normSq (∑ x, χ z x • A t x).trace ≤
      (r : ℝ) * ∑ z, ∑ t, hsNormSq (∑ x, χ z x • A t x) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs =>
      rhs
      rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ one_transcript hχ (A t) (hr t)
  have hc : ∀ z, ∑ t, hsNormSq (∑ x, χ z x • A t x) = Fintype.card K :=
    fun z ↦ sum_hsNormSq_op (htp z)
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rcases Nat.eq_zero_or_pos (Fintype.card K) with hk | hk
  · rw [hk, Nat.cast_zero, mul_zero]
    positivity
  have hk' : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr hk
  simp only [entFidelity_map, ← Finset.sum_div]
  change ((∑ z, ∑ t, Complex.normSq (∑ x, χ z x • A t x).trace) /
    (Fintype.card K : ℝ) ^ 2) * Fintype.card K ≤ _
  rw [sq, ← div_div, div_mul_cancel₀ _ hk'.ne', div_le_iff₀ hk', mul_assoc]
  exact h

/-- A form for nonuniform noise. The parameter c is arbitrary and can be
chosen at the last retained probability in the decreasing rearrangement. -/
theorem weighted (hχ : Orthogonal χ) (htp : ∀ z, (channel χ A z).IsTP)
    {r : ℕ} (hr : ∀ t x, (A t x).rank ≤ r)
    (p : Z → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ z, p z * entFidelity (channel χ A z).map) * Fintype.card K ≤
      c * (r * (Fintype.card Z : ℝ)) +
        (∑ z, max (p z - c) 0) * Fintype.card K := by
  have h : ∀ z, p z * entFidelity (channel χ A z).map ≤
      c * entFidelity (channel χ A z).map + max (p z - c) 0 := by
    intro z
    have hu := entFidelity_map_le_one (htp z)
    have hl := entFidelity_map_nonneg (channel χ A z)
    rw [← sub_le_iff_le_add', ← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hl).trans
      ((mul_le_mul_of_nonneg_left hu (le_max_right _ _)).trans_eq (mul_one _))
  apply (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun z _ ↦ h z) (Nat.cast_nonneg _)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_entFidelity_mul_card_le hχ htp hr) hc) le_rfl

end

end Reliability.PhaseCut
