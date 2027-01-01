/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.NonUnitalQubit
import FTQCLean.FT.Noise.FreshAncillas.WaitingAncillas

/-!
# Waiting ancillas under an arbitrary non-unital qubit channel

Gottesman's Section 15.4.3 replaces fresh ancillas by used ones that are left to sit until the
noise has relaxed them. `FTQCLean.FT.Noise.FreshAncillas.WaitingAncillas` proves this in diamond
norm for generalized amplitude damping. The book states it for every non-unital channel: "It turns
out that a similar statement can be made for any non-unital error model" (p. 294), and "If the fixed
point is sufficiently close to pure, the entropy in a qubit at the fixed point just acts like a
small preparation error rate `p_P`. If this error rate is below the threshold, we can simply treat
it as a source of preparation errors and go through the usual threshold argument" (p. 295). This
file proves that statement.

Let `K` be a quantum channel on a qubit with `K (I / 2) ≠ I / 2`. It contracts the traceless
matrices, in the squared Hilbert-Schmidt norm, by a factor `μ = NonUnitalQubit.factor K.map < 1`,
and it has a unique fixed state `ρ` (`NonUnitalQubit.nonUnital_relax`). Expanding the input in
matrix units turns this into a diamond-norm bound,
`‖K ^ k - prep(ρ)‖_◇ ≤ 32 √μ ^ k` (`diamondNorm_pow_sub_prepMap_le`): letting a used qubit sit for
`k` steps is, whatever it is entangled with, a preparation of the fixed state `ρ` up to an error
that decays exponentially in `k`.

## Main statements

* `WaitingAncillas.diamondNorm_le_of_hsNormSq_single_le`: a map on a qubit whose values on the four
  matrix units have Hilbert-Schmidt norm at most `c` has diamond norm at most `16 c`.
* `WaitingAncillas.diamondNorm_pow_sub_prepMap_le`: waiting under a non-unital channel.
* `WaitingAncillas.diamondNorm_sem_wait_nonUnital_sub_le`: replacing all preparations of the fixed
  state in a circuit by `k` steps of waiting costs at most `N_P 32 √μ ^ k`.
* `WaitingAncillas.exists_fixedState_diamondNorm_sem_wait_sub_target_le` (**the threshold claim for
  any non-unital channel**): if a circuit whose preparations give the fixed state implements a
  target within `ε`, then the circuit with waiting ancillas implements it within `ε + δ`, once
  `(1 - μ) k ≥ 2 log (64 N_P / δ)`.

As in `FTQCLean.FT.Noise.FreshAncillas.WaitingAncillas`, the accuracy `ε` of the circuit whose
preparations give the fixed state is an input: it is what the threshold theorem provides when the
distance from `ρ` to `|0⟩` is below the threshold for preparation errors. When the fixed state is
too mixed the book cools the ancillas first; the cooling circuit is
`NonUnitalQubit.tendsto_margRoot_outState`, and its composition with the waiting is in
`FTQCLean.FT.Noise.FreshAncillas.NonUnitalPreparation`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, pp. 294-295.
-/

open Matrix Finset FreshAncilla IndependentNoise NonUnital NonUnitalQubit
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WaitingAncillas

/-- A qubit map is the sum over the matrix units `|a⟩⟨b|` of the input and `|c⟩⟨d|` of the output
of the sandwiches `X ↦ |c⟩⟨a| X |b⟩⟨d|`. -/
theorem eq_sum_smul_sandwich_single (Ψ : QubitMat →ₗ[ℂ] QubitMat) :
    Ψ = ∑ p : (ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2,
      Ψ (Matrix.single p.1.1 p.1.2 1) p.2.1 p.2.2 •
        sandwich (Matrix.single p.2.1 p.1.1 (1 : ℂ) : QubitMat) (Matrix.single p.2.2 p.1.2 1) := by
  refine LinearMap.ext fun X => ?_
  have hX : X = ∑ q : ZMod 2 × ZMod 2, X q.1 q.2 • Matrix.single q.1 q.2 (1 : ℂ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [matrix_eq_sum_single X]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [smul_single, smul_eq_mul, mul_one]
  have hM : ∀ M : QubitMat, M = ∑ q : ZMod 2 × ZMod 2, M q.1 q.2 • Matrix.single q.1 q.2 (1 : ℂ) :=
      by
    intro M
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [matrix_eq_sum_single M]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [smul_single, smul_eq_mul, mul_one]
  rw [LinearMap.sum_apply, Fintype.sum_prod_type]
  conv_lhs => rw [hX, map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [map_smul]
  conv_lhs => rw [hM (Ψ (Matrix.single q.1 q.2 1)), smul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [LinearMap.smul_apply, sandwich_apply, conjTranspose_single, star_one,
    single_mul_mul_single, one_mul, mul_one, smul_smul, mul_comm, mul_smul, smul_single,
    smul_eq_mul, mul_one]

/-- **From Hilbert-Schmidt to diamond norm on a qubit**: if the images of the four matrix units
have squared Hilbert-Schmidt norm at most `c ^ 2`, the diamond norm is at most `16 c`. -/
theorem diamondNorm_le_of_hsNormSq_single_le {Ψ : QubitMat →ₗ[ℂ] QubitMat} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b, hsNormSq (Ψ (Matrix.single a b 1)) ≤ c ^ 2) : diamondNorm Ψ ≤ 16 * c := by
  have hentry : ∀ a b x y, ‖Ψ (Matrix.single a b 1) x y‖ ≤ c := by
    intro a b x y
    refine le_of_sq_le_sq ?_ hc
    rw [← Complex.normSq_eq_norm_sq]
    exact (entry_normSq_le_hsNormSq _ x y).trans (h a b)
  have hsum : ∀ (s : Finset ((ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2))
      (F : (ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2 → QubitMat →ₗ[ℂ] QubitMat),
      diamondNorm (∑ p ∈ s, F p) ≤ ∑ p ∈ s, diamondNorm (F p) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [diamondNorm_zero]
    | insert p s hp ih =>
      rw [sum_insert hp, sum_insert hp]
      exact (diamondNorm_add_le _ _).trans (by linarith)
  rw [eq_sum_smul_sandwich_single Ψ]
  refine (hsum _ _).trans ((sum_le_card_nsmul _ _ c fun p _ => ?_).trans ?_)
  · rw [diamondNorm_smul]
    have h1 := diamondNorm_sandwich_single_le p.2.1 p.1.1 p.2.2 p.1.2
    have h2 := hentry p.1.1 p.1.2 p.2.1 p.2.2
    exact (mul_le_mul h2 h1 (diamondNorm_nonneg _) hc).trans (mul_one c).le
  · rw [card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    norm_num

section NonUnital

variable {K : KrausFamily (ZMod 2) (ZMod 2)} {ρ : QubitMat}

/-- **Waiting under any non-unital channel, in diamond norm** (Gottesman, Section 15.4.3,
p. 294). Let `ρ` be a state fixed by the channel `K`. Then `k` steps of `K` differ from the
channel that discards the qubit and prepares `ρ` by at most `32 √μ ^ k`, where
`μ = NonUnitalQubit.factor K.map` is below one exactly when `K` is not unital
(`NonUnitalQubit.factor_lt_one_iff`). The bound holds for inputs entangled with other qubits. -/
theorem diamondNorm_pow_sub_prepMap_le (hK : K.IsTP) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hρK : K.map ρ = ρ) (k : ℕ) :
    diamondNorm (K.map ^ k - prepMap ρ) ≤ 32 * √(factor K.map) ^ k := by
  have hP := isPosTP_map hK
  have hμ := hP.factor_nonneg
  have h32 : 32 * √(factor K.map) ^ k = 16 * (2 * √(factor K.map) ^ k) := by ring
  rw [h32]
  refine diamondNorm_le_of_hsNormSq_single_le (by positivity) fun a b => ?_
  have hfix : (K.map ^ k) ρ = ρ := by
    rw [pow_apply_eq_iterate]
    exact Function.iterate_fixed hρK k
  have hsq : (2 * √(factor K.map) ^ k) ^ 2 = factor K.map ^ k * 4 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hμ]
    ring
  have hE : hsNormSq (Matrix.single a b (1 : ℂ) : QubitMat) = 1 := by
    unfold hsNormSq
    rw [sum_eq_single a (fun x _ hx => sum_eq_zero fun y _ => by
        rw [single_apply_of_row_ne (Ne.symm hx), map_zero]) (by simp),
      sum_eq_single b (fun y _ hy => by
        rw [single_apply_of_col_ne _ _ (Ne.symm hy), map_zero]) (by simp),
      single_apply_same, map_one]
  have heq : (K.map ^ k - prepMap ρ) (Matrix.single a b 1) =
      K.map^[k] (Matrix.single a b 1 - (Matrix.single a b (1 : ℂ) : QubitMat).trace • ρ) := by
    rw [LinearMap.sub_apply, prepMap_apply, ← pow_apply_eq_iterate, map_sub, map_smul, hfix]
  rw [heq, hsq]
  refine (hP.isContraction.hsNormSq_iterate_le hμ k ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hμ k))
  · rw [trace_sub, trace_smul, hρ1, smul_eq_mul, mul_one, sub_self]
  · have hpar := hsNormSq_add_add_hsNormSq_sub (Matrix.single a b (1 : ℂ) : QubitMat)
      ((Matrix.single a b (1 : ℂ) : QubitMat).trace • ρ)
    have hnn := hsNormSq_nonneg
      ((Matrix.single a b (1 : ℂ) : QubitMat) + (Matrix.single a b (1 : ℂ) : QubitMat).trace • ρ)
    have hle : hsNormSq ((Matrix.single a b (1 : ℂ) : QubitMat).trace • ρ) ≤ 1 := by
      by_cases hab : a = b
      · subst hab
        rw [trace_single_eq_same, one_smul]
        exact UpperBounds.hsNormSq_le_one hρ hρ1
      · rw [trace_single_eq_of_ne a b (1 : ℂ) hab, zero_smul, hsNormSq_zero]
        exact zero_le_one
    linarith

/-- Discarding a qubit and preparing a state fixed by a non-unital channel has diamond norm at
most one: it is the limit of the powers of the channel. -/
theorem diamondNorm_prepMap_fixed_le (hK : K.IsTP) (hnon : factor K.map < 1) (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hρK : K.map ρ = ρ) : diamondNorm (prepMap ρ) ≤ 1 := by
  have hs1 : √(factor K.map) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (isPosTP_map hK).factor_nonneg hnon
  have hlim : Filter.Tendsto (fun k : ℕ => 1 + 32 * √(factor K.map) ^ k) Filter.atTop
      (nhds (1 + 32 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hs1).const_mul 32).const_add 1
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun k => ?_
  have h1 := diamondNorm_pow_sub_prepMap_le hK hρ hρ1 hρK k
  have h2 := diamondNorm_pow_le_one (diamondNorm_map_le_one hK) k
  have h3 := diamondNorm_sub_le (K.map ^ k) (K.map ^ k - prepMap ρ)
  rw [sub_sub_cancel] at h3
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Reusing ancillas under any non-unital noise** (Gottesman, Section 15.4.3, pp. 294-295). In a
circuit whose gates are arbitrary physical maps, replace every preparation by letting the qubit
sit for `k` steps of a non-unital channel `K` with fixed state `ρ`, whatever the qubit held
before. The map of the circuit changes, from that of the circuit in which every preparation
prepares `ρ`, by at most `N_P 32 √μ ^ k` in diamond norm, `N_P` being the number of
preparations. -/
theorem diamondNorm_sem_wait_nonUnital_sub_le (hK : K.IsTP) (hnon : factor K.map < 1)
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) (hρK : K.map ρ = ρ) {C : List (Step ι)}
    (hC : GatesBounded C) (k : ℕ) :
    diamondNorm (sem (K.map ^ k) C - sem (prepMap ρ) C) ≤
      numPreps C * (32 * √(factor K.map) ^ k) :=
  (diamondNorm_sem_sub_le (diamondNorm_pow_le_one (diamondNorm_map_le_one hK) k)
    (diamondNorm_prepMap_fixed_le hK hnon hρ hρ1 hρK) hC).trans
    (mul_le_mul_of_nonneg_left (diamondNorm_pow_sub_prepMap_le hK hρ hρ1 hρK k)
      (Nat.cast_nonneg _))

/-- **Thresholds without fresh ancillas for any non-unital channel** (Gottesman, Section 15.4.3,
p. 294: "It turns out that a similar statement can be made for any non-unital error model"; p. 295:
"If the fixed point is sufficiently close to pure, the entropy in a qubit at the fixed point just
acts like a small preparation error rate `p_P`. If this error rate is below the threshold, we can
simply treat it as a source of preparation errors and go through the usual threshold argument").
Let `K` be a quantum channel on a qubit that moves the maximally mixed state. It has a factor
`μ < 1` and a unique fixed state `ρ`, which is not maximally mixed, with the following property for
every circuit `C` whose gates are physical maps. If `C` with every preparation giving `ρ`
implements the target `T` within `ε` in diamond norm (what the threshold theorem provides when the
preparation error of `ρ` is below the threshold), then `C` with every preparation done by letting
a used qubit sit for `k` steps under `K`, where `(1 - μ) k ≥ 2 log (64 N_P / δ)`, implements `T`
within `ε + δ`. -/
theorem exists_fixedState_diamondNorm_sem_wait_sub_target_le (hK : K.IsTP)
    (hnon : K.map half ≠ half) :
    factor K.map < 1 ∧ ∃ ρ : QubitMat, ρ.PosSemidef ∧ ρ.trace = 1 ∧ K.map ρ = ρ ∧ ρ ≠ half ∧
      (∀ σ : QubitMat, σ.trace = 1 → K.map σ = σ → σ = ρ) ∧
      ∀ {C : List (Step ι)}, GatesBounded C → ∀ {T : QubitOp ι →ₗ[ℂ] QubitOp ι} {ε δ : ℝ},
        diamondNorm (sem (prepMap ρ) C - T) ≤ ε → 0 < δ → ∀ {k : ℕ},
        2 * Real.log (64 * numPreps C / δ) ≤ (1 - factor K.map) * k →
        diamondNorm (sem (K.map ^ k) C - T) ≤ ε + δ := by
  obtain ⟨hμ, ρ, hρ, hρ1, hρK, hne, huniq, -⟩ := nonUnital_relax hK hnon
  refine ⟨hμ, ρ, hρ, hρ1, hρK, hne, huniq, fun {C} hC {T} {ε} {δ} hε hδ {k} hk => ?_⟩
  have hμ0 := (isPosTP_map hK).factor_nonneg
  have hw := waitError_le (N := numPreps C) (k := k) (p := 1 - factor K.map) (δ := δ / 16)
    (by linarith) (by linarith) (by positivity) (by
      rwa [show 4 * (numPreps C : ℝ) / (δ / 16) = 64 * numPreps C / δ by
        rw [div_div_eq_mul_div]; ring])
  rw [sub_sub_cancel] at hw
  have h := diamondNorm_sem_wait_nonUnital_sub_le hK hμ hρ hρ1 hρK hC k
  have hN : (0 : ℝ) ≤ numPreps C * (2 * factor K.map ^ k) := by positivity
  have htri := diamondNorm_add_le (sem (K.map ^ k) C - sem (prepMap ρ) C)
    (sem (prepMap ρ) C - T)
  rw [sub_add_sub_cancel] at htri
  linarith

end NonUnital

end WaitingAncillas
