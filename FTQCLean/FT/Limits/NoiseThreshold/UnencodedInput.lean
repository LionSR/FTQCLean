/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.NoiseThreshold.UpperBounds
import FTQCLean.Quantum.Channel.ErrorModels

/-!
# The unavoidable error of unencoded inputs and outputs

A computation that receives an unencoded qubit has a first location at which the information is
in one physical qubit, and a computation that returns an unencoded qubit has a last one. If that
location is followed by depolarizing noise of rate `p`, the error probability of the whole
computation is at least `2p/3`, whatever is done afterwards (respectively before): the bound does
not depend on the code, on the size of the circuit, nor on the noise of the other locations.
Starting from a classical description and returning classical bits avoids this error, which is the
setting of the threshold theorems of the library (`StabKit.threshold_gateSet` and its variants).

## Main statements

* `UnencodedInput.four_thirds_mul_le`: for every channel `K` after the first location and every
  effect `M`, the two error probabilities on the inputs `|0⟩`, `|1⟩` add up to at least `4p/3`.
* `UnencodedInput.exists_fidelity_le`: for every isometry `V` that the computation is meant to
  perform (an encoder, or a gate), some input state is sent to a state whose fidelity with the
  intended output is at most `1 - 2p/3`.
* `UnencodedInput.two_thirds_mul_le_output`: whatever state the computation has prepared, a
  returned qubit that passes a last noisy location is read with an error of probability at least
  `2p/3`.

The hypothesis `p ≤ 3/4` says that the noise is not beyond the completely depolarizing channel,
which has `p = 3/4` in the convention of eq. (1.22).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 10.1.4, p. 163.
-/

open Matrix UpperBounds
open scoped ComplexOrder

namespace UnencodedInput

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_single_one (a : ZMod 2) : (Matrix.single a a (1 : ℂ)).trace = 1 :=
    trace_single_eq_same a 1

theorem single_zero_add_single_one :
    Matrix.single (0 : ZMod 2) 0 (1 : ℂ) + Matrix.single (1 : ZMod 2) 1 (1 : ℂ) =
      (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  refine qubit_ext ?_ ?_ ?_ ?_ <;> simp

/-- The depolarizing channel exchanges `|0⟩` and `|1⟩` with probability `2p/3`. -/
theorem map_depolarizing_single {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (a : ZMod 2) :
    (depolarizingChannel p).map (Matrix.single a a (1 : ℂ)) =
      ((1 - 2 * p / 3 : ℝ) : ℂ) • Matrix.single a a (1 : ℂ) +
        ((2 * p / 3 : ℝ) : ℂ) • Matrix.single (a + 1) (a + 1) (1 : ℂ) := by
  have h1 : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) = Matrix.single a a
      (1 : ℂ) + Matrix.single (a + 1) (a + 1) (1 : ℂ) := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rw [zero_add, single_zero_add_single_one]
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl, add_comm, single_zero_add_single_one]
  rw [map_depolarizingChannel' hp hp1, trace_single_one, h1, smul_add, ← add_assoc, ← add_smul]
  congr 2 <;> push_cast <;> ring

/-- The probability of the effect `M` after the channel `K` on the input `ρ`. -/
noncomputable def prob (M : QubitOp ι) (K : KrausFamily (ZMod 2) (ι → ZMod 2))
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) : ℝ :=
  ((M * K.map ρ).trace).re

theorem prob_add_smul (M : QubitOp ι) (K : KrausFamily (ZMod 2) (ι → ZMod 2)) (a b : ℝ)
    (ρ σ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    prob M K ((a : ℂ) • ρ + (b : ℂ) • σ) = a * prob M K ρ + b * prob M K σ := by
  simp [prob, Matrix.mul_add, trace_add, trace_smul, Complex.add_re]

theorem prob_mem {M : QubitOp ι} (hM : IsEffect M) {K : KrausFamily (ZMod 2) (ι → ZMod 2)}
    (hK : K.IsTP) (a : ZMod 2) : 0 ≤ prob M K (Matrix.single a a
      (1 : ℂ)) ∧ prob M K (Matrix.single a a (1 : ℂ)) ≤ 1 := by
  refine hM.re_trace_mul_mem ?_ ?_
  · rw [KrausFamily.map_apply]
    exact posSemidef_sum _ fun i _ ↦ (posSemidef_single_one a).mul_mul_conjTranspose_same (K.op i)
  · rw [KrausFamily.trace_map hK, trace_single_one]

/-- **The error of an unencoded input cannot be removed by a code** (Gottesman, Section 10.1.4,
p. 163). An unencoded qubit in state `|0⟩` or `|1⟩` passes depolarizing noise of rate `p`; then
any channel `K` acts (encoding, fault-tolerant computation with any code, decoding), and an
effect `M` is measured, whose occurrence is to mean "the input was `|0⟩`". The probabilities of
the two errors add up to at least `4p/3`. -/
theorem four_thirds_mul_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 3 / 4) {M : QubitOp ι} (hM : IsEffect M)
    {K : KrausFamily (ZMod 2) (ι → ZMod 2)} (hK : K.IsTP) :
    4 * p / 3 ≤ (1 - prob M K ((depolarizingChannel p).map (Matrix.single 0 0 (1 : ℂ)))) +
      prob M K ((depolarizingChannel p).map (Matrix.single 1 1 (1 : ℂ))) := by
  have h0 := prob_mem hM hK 0
  have h1 := prob_mem hM hK 1
  rw [map_depolarizing_single hp (by linarith), map_depolarizing_single hp (by linarith),
    prob_add_smul, prob_add_smul, zero_add, show (1 : ZMod 2) + 1 = 0 from rfl]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- **A computation with an unencoded input has a minimum error** (Gottesman, Section 10.1.4,
p. 163). If the input qubit passes depolarizing noise of rate `p` before any other operation,
then for every channel `K` that follows and every isometry `V` which the whole computation is
meant to perform, one of the two basis states `|a⟩` is sent to a state whose fidelity with
`V |a⟩` is at most `1 - 2p/3`. -/
theorem exists_fidelity_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 3 / 4)
    {K : KrausFamily (ZMod 2) (ι → ZMod 2)} (hK : K.IsTP)
    {V : Matrix (ι → ZMod 2) (ZMod 2) ℂ} (hV : Vᴴ * V = 1) :
    ∃ a : ZMod 2, prob (V * Matrix.single a a
      (1 : ℂ) * Vᴴ) K ((depolarizingChannel p).map (Matrix.single a a (1 : ℂ))) ≤
      1 - 2 * p / 3 := by
  have hpsd : ∀ a, (V * Matrix.single a a (1 : ℂ) * Vᴴ).PosSemidef := fun a ↦
    (posSemidef_single_one a).mul_mul_conjTranspose_same V
  have hsum : V * Matrix.single (0 : ZMod 2) (0 : ZMod 2) (1 : ℂ) * Vᴴ +
      V * Matrix.single (1 : ZMod 2) (1 : ZMod 2) (1 : ℂ) * Vᴴ = V * Vᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, single_zero_add_single_one, Matrix.mul_one]
  have hVV : (1 - V * Vᴴ).PosSemidef := by
    have hh : (1 - V * Vᴴ)ᴴ = 1 - V * Vᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    have h : (1 - V * Vᴴ) = (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) := by
      have hi : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
        rw [show V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ by simp only [Matrix.mul_assoc], hV,
          Matrix.mul_one]
      rw [hh, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hi, sub_self,
        sub_zero]
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  have hM : IsEffect (V * Matrix.single (0 : ZMod 2) (0 : ZMod 2) (1 : ℂ) * Vᴴ) := by
    refine ⟨hpsd 0, ?_⟩
    have : (1 : QubitOp ι) - V * Matrix.single (0 : ZMod 2) (0 : ZMod 2)
        (1 : ℂ) * Vᴴ = (1 - V * Vᴴ) + V * Matrix.single (1 : ZMod 2) (1 : ZMod 2) (1 : ℂ) * Vᴴ := by
      rw [← hsum]
      abel
    rw [this]
    exact hVV.add (hpsd 1)
  have h := four_thirds_mul_le hp hp1 hM hK
  have hσ : ((K.map ((depolarizingChannel p).map (Matrix.single 1 1 (1 : ℂ)))).PosSemidef) := by
    have h1 : ((depolarizingChannel p).map (Matrix.single 1 1 (1 : ℂ))).PosSemidef := by
      rw [KrausFamily.map_apply]
      exact posSemidef_sum _ fun i _ ↦ (posSemidef_single_one 1).mul_mul_conjTranspose_same _
    rw [KrausFamily.map_apply]
    exact posSemidef_sum _ fun i _ ↦ h1.mul_mul_conjTranspose_same (K.op i)
  have htr : (K.map ((depolarizingChannel p).map (Matrix.single 1 1 (1 : ℂ)))).trace = 1 := by
    rw [KrausFamily.trace_map hK, KrausFamily.trace_map
      (isTP_depolarizingChannel hp (by linarith)), trace_single_one]
  -- the two outcomes exclude each other
  have hle : prob (V * Matrix.single (0 : ZMod 2) (0 : ZMod 2)
      (1 : ℂ) * Vᴴ) K ((depolarizingChannel p).map (Matrix.single
      1 1 (1 : ℂ))) +
      prob (V * Matrix.single (1 : ZMod 2) (1 : ZMod 2)
        (1 : ℂ) * Vᴴ) K ((depolarizingChannel p).map (Matrix.single 1 1 (1
        : ℂ))) ≤ 1 := by
    have h2 := hVV.re_trace_mul_nonneg hσ
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, htr, Complex.one_re, ← hsum,
      Matrix.add_mul, trace_add, Complex.add_re] at h2
    unfold prob
    linarith
  by_contra! hc
  have h0 := hc 0
  have h1 := hc 1
  linarith

/-- **An unencoded output has a minimum error as well** (Gottesman, Section 10.1.4, p. 163).
Whatever state `σ` a computation has prepared on the qubit that it returns, if the qubit passes
depolarizing noise of rate `p` at the last location, a measurement in the standard basis gives
each of the two values, in particular the wrong one, with probability at least `2p/3`. -/
theorem two_thirds_mul_le_output {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 3 / 4)
    {σ : Matrix (ZMod 2) (ZMod 2) ℂ} (hσ : σ.PosSemidef) (htr : σ.trace = 1) (b : ZMod 2) :
    2 * p / 3 ≤ ((depolarizingChannel p).map σ b b).re := by
  obtain ⟨h00, -, -, h11⟩ := map_depolarizingChannel_apply hp (by linarith : p ≤ 1) σ
  have h0 : 0 ≤ (σ 0 0).re := (Complex.le_def.mp hσ.diag_nonneg).1
  have h1 : 0 ≤ (σ 1 1).re := (Complex.le_def.mp hσ.diag_nonneg).1
  have ht : (σ 0 0).re + (σ 1 1).re = 1 := by
    have := congrArg Complex.re htr
    rwa [trace, sum_zmod_two, Complex.add_re, Complex.one_re] at this
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [h00, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith
  · rw [h11, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith

end UnencodedInput
