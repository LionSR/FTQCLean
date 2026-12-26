/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovian

/-!
# Random rotations about randomly chosen axes give every Pauli channel

Gottesman's Section 15.8.4 compares the two threshold theorems on a stochastic model written as a
system-bath Hamiltonian: at each time step and qubit an environment qutrit selects a Pauli
operator `P ∈ {X, Y, Z}` and the qubit undergoes `e^{± iλP}`, with `+` and `-` equally likely.
"Averaging over the `+` and `-` yields ... performing `P` with probability `sin²(λ)` and `I`
otherwise ... If the qutrit that determines the Pauli is uniformly random, the channel is a
depolarizing channel, but by selecting other distributions for the qutrit, we could get any Pauli
channel."

The single-axis average is `Coherent.average_rotation` in `FTQCLean.FT.Assumptions.NonMarkovian`.
This file adds the random choice of the axis, for any finite family of self-adjoint operators
`P k` chosen with probabilities `q k`:

* `Coherent.sum_average_rotation`: the channel is `ρ ↦ cos²λ ρ + sin²λ ∑ₖ qₖ Pₖ ρ Pₖ`;
* `Coherent.exists_average_rotation_eq`: conversely, for every family of error probabilities
  `pₖ ≥ 0` with `∑ₖ pₖ ≤ 1` there are an angle `λ` and a distribution `q` for which the channel
  is `ρ ↦ (1 - ∑ₖ pₖ) ρ + ∑ₖ pₖ Pₖ ρ Pₖ`. With `P = (X, Y, Z)` these are all the single-qubit
  Pauli channels (Definition 1.4), and the uniform `q` gives the depolarizing channel.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.8.4 (p. 317).
-/

open Finset Matrix

namespace Coherent

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]

/-- **A rotation about a random axis with a random sign** (Gottesman, Section 15.8.4, p. 317):
choosing the self-adjoint operator `P k` with probability `q k` and applying `e^{± iλ P k}` with
equal probabilities gives the channel `ρ ↦ cos²λ ρ + sin²λ ∑ₖ qₖ Pₖ ρ Pₖ`. -/
theorem sum_average_rotation (P : ι → Matrix n n ℂ) (hP : ∀ k, (P k)ᴴ = P k) {q : ι → ℝ}
    (hq : ∑ k, q k = 1) (θ : ℝ) (ρ : Matrix n n ℂ) :
    ∑ k, (q k : ℂ) • ((2⁻¹ : ℂ) • (rotation (P k) θ * ρ * (rotation (P k) θ)ᴴ +
        rotation (P k) (-θ) * ρ * (rotation (P k) (-θ))ᴴ)) =
      ((Real.cos θ : ℂ) ^ 2) • ρ + ((Real.sin θ : ℂ) ^ 2) • ∑ k, (q k : ℂ) • (P k * ρ * P k) := by
  simp_rw [average_rotation (hP _), smul_add, sum_add_distrib, smul_comm (q _ : ℂ),
    ← smul_sum, ← sum_smul]
  rw [← Complex.ofReal_sum, hq, Complex.ofReal_one, one_smul]

/-- **Every Pauli channel arises from random rotations** (Gottesman, Section 15.8.4, p. 317:
"by selecting other distributions for the qutrit, we could get any Pauli channel"). For
self-adjoint operators `P k` and probabilities `p k ≥ 0` with `∑ₖ pₖ ≤ 1`, there are an angle
`λ` and a probability distribution `q` such that choosing `P k` with probability `q k` and
applying `e^{± iλ P k}` with equal probabilities is the channel
`ρ ↦ (1 - ∑ₖ pₖ) ρ + ∑ₖ pₖ Pₖ ρ Pₖ`. -/
theorem exists_average_rotation_eq [Nonempty ι] (P : ι → Matrix n n ℂ) (hP : ∀ k, (P k)ᴴ = P k)
    {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k ≤ 1) :
    ∃ θ : ℝ, ∃ q : ι → ℝ, (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ ∀ ρ : Matrix n n ℂ,
      ∑ k, (q k : ℂ) • ((2⁻¹ : ℂ) • (rotation (P k) θ * ρ * (rotation (P k) θ)ᴴ +
          rotation (P k) (-θ) * ρ * (rotation (P k) (-θ))ᴴ)) =
        ((1 - ∑ k, p k : ℝ) : ℂ) • ρ + ∑ k, (p k : ℂ) • (P k * ρ * P k) := by
  set s := ∑ k, p k with hs_def
  have hs0 : 0 ≤ s := sum_nonneg fun k _ => hp k
  have hsin : Real.sin (Real.arcsin (Real.sqrt s)) ^ 2 = s := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg s])
      (Real.sqrt_le_one.mpr hs), Real.sq_sqrt hs0]
  have hcos : Real.cos (Real.arcsin (Real.sqrt s)) ^ 2 = 1 - s := by
    rw [Real.cos_sq', hsin]
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let q : ι → ℝ := fun k => if s = 0 then (Fintype.card ι : ℝ)⁻¹ else p k / s
  have hsq : ∀ k, s * q k = p k := by
    intro k
    by_cases h0 : s = 0
    · have hpk : p k = 0 :=
        (sum_eq_zero_iff_of_nonneg fun k _ => hp k).mp h0 k (mem_univ k)
      simp [h0, hpk]
    · simp only [q, h0, ↓reduceIte]
      field_simp
  refine ⟨Real.arcsin (Real.sqrt s), q, fun k => ?_, ?_, fun ρ => ?_⟩
  · by_cases h0 : s = 0
    · simp only [q, h0, ↓reduceIte]
      positivity
    · simp only [q, h0, ↓reduceIte]
      exact div_nonneg (hp k) hs0
  · by_cases h0 : s = 0
    · simp only [q, h0, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
      field_simp
    · simp only [q, h0, ↓reduceIte, ← sum_div]
      exact div_self h0
  · have hq1 : ∑ k, q k = 1 := by
      by_cases h0 : s = 0
      · simp only [q, h0, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
        field_simp
      · simp only [q, h0, ↓reduceIte, ← sum_div]
        exact div_self h0
    rw [sum_average_rotation P hP hq1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hsin, hcos,
      smul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul, hsq k]

end Coherent
