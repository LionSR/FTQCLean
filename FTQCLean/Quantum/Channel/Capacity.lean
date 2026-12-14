/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.DiamondNorm
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The quantum capacity of a channel

Gottesman's Chapter 19 ("Wholesale error correction: channel capacity") asks at which rate
quantum information can be sent reliably through many uses of a noisy channel `N`. A code
for `n` uses of `N` is an encoding channel `E` from an `M`-dimensional system into `n` inputs
of `N`, and a decoding channel `D` back; it is good when the composite channel
`D ∘ N^{⊗n} ∘ E` is close to the identity. Closeness is measured here by the *entanglement
fidelity*: the overlap of the maximally entangled state `Φ_M` with the output of
`id ⊗ (D ∘ N^{⊗n} ∘ E)` applied to it,

  `F_e(Λ) = ⟨Φ_M| (id ⊗ Λ)(Φ_M) |Φ_M⟩ = (1 / M²) ∑_{x, x'} ⟨x| Λ(|x⟩⟨x'|) |x'⟩`.

A rate `R` (qubits per channel use) is achievable if for every `ε > 0` and all large `n`
there is a code of dimension `M ≥ 2^{n (R - ε)}` with `F_e ≥ 1 - ε`, and the quantum capacity
`Q(N)` is the supremum of the achievable rates.

The basic properties proved here are finite and elementary:

* **Entanglement fidelity in Kraus form.** `F_e(K) = ∑_i |tr K_i|² / M²`; for a channel
  `0 ≤ F_e ≤ 1`, and `F_e = 1` for the identity.
* **Dimension bound.** A channel `k → k` that factors through a system `m` has
  `F_e ≤ |m| / |k|`. The proof is Cauchy–Schwarz for the trace pairing,
  `|tr (L_a E_c)|² ≤ ‖L_a‖₂² ‖E_c‖₂²`, together with `∑_a ‖L_a‖₂² = |m|` and
  `∑_c ‖E_c‖₂² = |k|` for channels.
* **Capacity bounds.** `0 ≤ Q(N) ≤ log₂ min(d_in, d_out)`; `Q(id_d) = log₂ d`.
* **Data processing.** `Q(L ∘ N) ≤ Q(N)` and `Q(N ∘ L) ≤ Q(N)` for every channel `L`, in
  particular a degraded channel has no larger capacity; and `Q` depends only on the map of
  `N`, not on its Kraus representation.
* **Worst-case error.** `1 - F_e(Λ) ≤ ‖id - Λ‖_◇` (with the diamond norm of
  `FTQCLean.Quantum.Channel.DiamondNorm`, tested on the maximally entangled state), so rates
  achievable with vanishing worst-case error are achievable, and the worst-case capacity is at
  most `Q(N)`.

The tensor powers `N^{⊗n}` are the independent products `ManyBody.prodFamily` of the library; the
needed facts about them (the product of compositions is the composition of products, and the
product depends only on the maps of the factors) are proved on matrix units.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Chapter 19; B. Schumacher, *Sending entanglement through noisy quantum channels*,
Phys. Rev. A 54 (1996) 2614 (entanglement fidelity, and its Kraus form `∑ |tr K_i|²/M²`);
H. Barnum, E. Knill, M. A. Nielsen, *On quantum fidelities and channel capacities*,
IEEE Trans. Inf. Theory 46 (2000) 1317 (capacity defined with entanglement fidelity);
M. M. Wilde, *Quantum Information Theory*, 2nd ed., Chapter 24 (quantum capacity, its data
processing and dimension bounds).

## Main definitions

* `entFidelity Λ`: the entanglement fidelity of a linear map on `k × k` matrices.
* `KrausFamily.tensorPow N n`: `N^{⊗n}`.
* `CapacityCode N n M`: an encoder and a decoder for `n` uses of `N` and dimension `M`;
  `CapacityCode.channel`, `CapacityCode.fidelity`.
* `IsAchievableQRate N R`, `quantumCapacity N`.
* `maxEntState k`: the maximally entangled state `|Φ⟩⟨Φ|`.
* `IsAchievableQRateDiamond N R`, `quantumCapacityDiamond N`: the worst-case versions.

## Main statements

* `entFidelity_map`: `F_e(K) = ∑ |tr K_i|² / M²`; `entFidelity_map_nonneg`,
  `entFidelity_map_le_one`, `entFidelity_id`.
* `entFidelity_comp_le`: a channel factoring through `m` has `F_e ≤ |m| / |k|`.
* `KrausFamily.map_pi_comp`, `KrausFamily.map_pi_congr`: tensor products and composition.
* `isAchievableQRate_zero`, `quantumCapacity_nonneg`: rate zero is achievable.
* `quantumCapacity_le_log_input`, `quantumCapacity_le_log_output`: `Q(N) ≤ log₂ d`.
* `quantumCapacity_id`: `Q(id_d) = log₂ d`.
* `quantumCapacity_comp_le_left`, `quantumCapacity_comp_le_right`: data processing (a
  degraded channel has no larger capacity); `quantumCapacity_congr`.
* `one_sub_entFidelity_le_diamondNorm`: `1 - F_e(Λ) ≤ ‖id - Λ‖_◇`;
  `IsAchievableQRateDiamond.isAchievableQRate`, `quantumCapacityDiamond_le`.
-/

open Matrix Finset

namespace Capacity

/-! ### Entanglement fidelity -/

section EntFidelity

variable {k : Type} [Fintype k] [DecidableEq k]

/-- The **entanglement fidelity** of a linear map `Λ` on the matrices of a system `k` of
dimension `M`: the overlap `⟨Φ| (id ⊗ Λ)(|Φ⟩⟨Φ|) |Φ⟩` of the maximally entangled state
`|Φ⟩ = M^{-1/2} ∑_x |x⟩|x⟩` with its image, written in the matrix units,
`(1 / M²) ∑_{x, x'} ⟨x| Λ(|x⟩⟨x'|) |x'⟩` (Schumacher 1996). -/
noncomputable def entFidelity (Λ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) : ℝ :=
  (∑ x, ∑ x', Λ (Matrix.single x x' 1) x x').re / (Fintype.card k : ℝ) ^ 2

/-- Reorganizing a double sum of products: `∑_x ∑_x' ∑_i f_i(x) f_i(x')^* = ∑_i |∑_x f_i(x)|²`. -/
theorem sum_sum_sum_mul_star {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℂ) :
    ∑ x, ∑ x', ∑ i, f i x * star (f i x') = ((∑ i, Complex.normSq (∑ x, f i x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  calc ∑ x, ∑ x', ∑ i, f i x * star (f i x') = ∑ x, ∑ i, ∑ x', f i x * star (f i x') :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ x, ∑ x', f i x * star (f i x') := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_mul_sum, ← star_sum, Complex.star_def, Complex.mul_conj]

/-- The entanglement fidelity of a Kraus family `K` is `∑_i |tr K_i|² / M²` (Schumacher 1996).
In particular it depends only on the map, through the matrix units. -/
theorem entFidelity_map (K : KrausFamily k k) :
    entFidelity K.map = (∑ i, Complex.normSq (K.op i).trace) / (Fintype.card k : ℝ) ^ 2 := by
  unfold entFidelity
  simp_rw [K.map_matrixUnit_apply]
  rw [sum_sum_sum_mul_star (fun i x ↦ K.op i x x), Complex.ofReal_re]
  rfl

theorem entFidelity_map_nonneg (K : KrausFamily k k) : 0 ≤ entFidelity K.map := by
  rw [entFidelity_map]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _) (sq_nonneg _)

/-- **The identity has entanglement fidelity one.** -/
theorem entFidelity_id [Nonempty k] :
    entFidelity (LinearMap.id : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) = 1 := by
  unfold entFidelity
  simp only [LinearMap.id_apply, Matrix.single_apply_same, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hk : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  rw [show ((Fintype.card k : ℂ) * (Fintype.card k : ℂ)) = ((Fintype.card k * Fintype.card k : ℝ) :
    ℂ) by push_cast; rfl, Complex.ofReal_re, sq]
  exact div_self (mul_pos hk hk).ne'

end EntFidelity

/-! ### Worst-case error: the diamond norm -/

section Diamond

open scoped Matrix.Norms.L2Operator
open IndependentNoise

variable {k : Type} [Fintype k] [DecidableEq k]

/-- The maximally entangled vector `M^{-1/2} ∑_x |x⟩|x⟩` of a system and a copy of it. -/
noncomputable def maxEntVec (k : Type) [Fintype k] [DecidableEq k] (p : k × k) : ℂ :=
  if p.1 = p.2 then ((√(Fintype.card k : ℝ))⁻¹ : ℝ) else 0

theorem maxEntVec_mul_star [Nonempty k] (p q : k × k) :
    maxEntVec k p * star (maxEntVec k q) =
      if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card k : ℂ))⁻¹ else 0 := by
  have hM : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
  unfold maxEntVec
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp only [hp, hq, ite_true,
    ite_false, and_true, and_false, zero_mul, mul_zero, star_zero]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hM]
  push_cast
  rfl

/-- The maximally entangled vector as a column, an isometry from a one-dimensional space. -/
noncomputable def maxEntCol (k : Type) [Fintype k] [DecidableEq k] : Matrix (k × k) Unit ℂ :=
  Matrix.of fun p _ ↦ maxEntVec k p

theorem maxEntCol_isometry [Nonempty k] : (maxEntCol k)ᴴ * maxEntCol k = 1 := by
  have hM : (Fintype.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext u u'
  simp only [maxEntCol, Matrix.mul_apply, conjTranspose_apply, of_apply, one_apply_eq,
    Fintype.sum_prod_type]
  have : ∀ x y : k, star (maxEntVec k (x, y)) * maxEntVec k (x, y) =
      if x = y then ((Fintype.card k : ℂ))⁻¹ else 0 := fun x y ↦ by
    rw [mul_comm, maxEntVec_mul_star]
    simp
  simp only [this, Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_const, card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ hM

/-- The maximally entangled state `|Φ⟩⟨Φ|`. -/
noncomputable def maxEntState (k : Type) [Fintype k] [DecidableEq k] :
    Matrix (k × k) (k × k) ℂ :=
  maxEntCol k * (maxEntCol k)ᴴ

theorem maxEntState_apply [Nonempty k] (p q : k × k) :
    maxEntState k p q = if p.1 = p.2 ∧ q.1 = q.2 then ((Fintype.card k : ℂ))⁻¹ else 0 := by
  simp only [maxEntState, maxEntCol, Matrix.mul_apply, conjTranspose_apply, of_apply,
    Finset.univ_unique, Finset.sum_singleton]
  exact maxEntVec_mul_star p q

theorem rectangularTraceNorm_maxEntState [Nonempty k] :
    rectangularTraceNorm (maxEntState k) ≤ 1 := by
  set u : EuclideanSpace ℂ (k × k) := WithLp.toLp 2 (maxEntVec k)
  have hu : ‖u‖ = 1 := by
    have hM : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h : ∀ p : k × k, ‖u p‖ ^ 2 = if p.1 = p.2 then ((Fintype.card k : ℝ))⁻¹ else 0 := by
      intro p
      by_cases hp : p.1 = p.2 <;> simp [u, maxEntVec, hp, inv_pow, Real.sq_sqrt hM.le]
    simp only [h, Fintype.sum_prod_type, Finset.sum_ite_eq, mem_univ, ite_true,
      Finset.sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hM.ne'
  have h := rectangularTraceNorm_euclideanOuterProduct_of_unit u u hu hu
  have heq : euclideanOuterProduct u u = maxEntState k := by
    ext p q
    simp only [euclideanOuterProduct, vecMulVec_apply, Pi.star_apply, maxEntState, maxEntCol,
      Matrix.mul_apply, conjTranspose_apply, of_apply, Finset.univ_unique, Finset.sum_singleton, u]
  rw [← heq, h]

/-- The blocks of the maximally entangled state are the matrix units divided by `M`. -/
theorem blk_maxEntState [Nonempty k] (x x' : k) :
    blk (maxEntState k) x x' = ((Fintype.card k : ℂ))⁻¹ • Matrix.single x x' 1 := by
  ext a b
  simp only [blk, of_apply, maxEntState_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- `tr ((Λ ⊗ id)(Φ) Φ) = (1/M²) ∑_{x,x'} ⟨x| Λ(|x⟩⟨x'|) |x'⟩`. -/
theorem trace_blockExt_maxEntState_mul [Nonempty k] (Λ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) :
    (blockExt Λ k (maxEntState k) * maxEntState k).trace =
      ((Fintype.card k : ℂ))⁻¹ ^ 2 * ∑ x, ∑ x', Λ (Matrix.single x x' 1) x x' := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, maxEntState_apply, mul_ite,
    mul_zero, Fintype.sum_prod_type]
  simp only [blockExt, of_apply, blk_maxEntState, map_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  ring

/-- **Worst-case error bounds the entanglement-fidelity error**:
`1 - F_e(Λ) ≤ ‖id - Λ‖_◇`. A code whose composite channel is `ε`-close to the identity in the
diamond norm has entanglement fidelity at least `1 - ε`. -/
theorem one_sub_entFidelity_le_diamondNorm [Nonempty k]
    (Λ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) :
    1 - entFidelity Λ ≤ diamondNorm (LinearMap.id - Λ) := by
  have hX := le_diamondNorm (LinearMap.id - Λ) rectangularTraceNorm_maxEntState
  have hK : ‖maxEntState k‖ ≤ 1 := by
    have h1 : ‖maxEntCol k‖ ≤ 1 :=
      l2_opNorm_le_one_of_conjTranspose_mul_self_le_one (by
        rw [maxEntCol_isometry]; exact (IsStarProjection.one _).norm_le)
    have h2 : ‖(maxEntCol k)ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    exact l2_opNorm_mul_le_one _ _ h1 h2
  have htr := norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm
    (blockExt (LinearMap.id - Λ) k (maxEntState k)) (maxEntState k)
  rw [trace_blockExt_maxEntState_mul] at htr
  have hM : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  set S := ∑ x, ∑ x', Λ (Matrix.single x x' 1) x x'
  have hsum : ∑ x, ∑ x', (LinearMap.id - Λ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ)
      (Matrix.single x x' 1) x x' = (Fintype.card k : ℂ) ^ 2 - S := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Matrix.sub_apply,
      Matrix.single_apply_same, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      nsmul_eq_mul, mul_one, S]
    ring
  have hre : ((Fintype.card k : ℂ)⁻¹ ^ 2 * ((Fintype.card k : ℂ) ^ 2 - S)).re =
      1 - entFidelity Λ := by
    have : (Fintype.card k : ℂ)⁻¹ ^ 2 * ((Fintype.card k : ℂ) ^ 2 - S) =
        1 - ((((Fintype.card k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * S := by
      have hM' : (Fintype.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      push_cast
      field_simp
    rw [this, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, entFidelity]
    ring
  rw [hsum] at htr
  calc 1 - entFidelity Λ
      = ((Fintype.card k : ℂ)⁻¹ ^ 2 * ((Fintype.card k : ℂ) ^ 2 - S)).re := hre.symm
    _ ≤ ‖(Fintype.card k : ℂ)⁻¹ ^ 2 * ((Fintype.card k : ℂ) ^ 2 - S)‖ := Complex.re_le_norm _
    _ ≤ ‖maxEntState k‖ * rectangularTraceNorm
          (blockExt (LinearMap.id - Λ) k (maxEntState k)) := htr
    _ ≤ 1 * diamondNorm (LinearMap.id - Λ) :=
        mul_le_mul hK hX (rectangularTraceNorm_nonneg _) zero_le_one
    _ = _ := one_mul _

end Diamond

/-! ### Hilbert–Schmidt sums of Kraus operators -/

section HilbertSchmidt

/-- **Cauchy–Schwarz** for complex sums: `|∑ u_i v_i|² ≤ (∑ |u_i|²) (∑ |v_i|²)`. -/
theorem normSq_sum_mul_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (∑ i, u i * v i) ≤
      (∑ i, Complex.normSq (u i)) * ∑ i, Complex.normSq (v i) := by
  have h1 : ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)
  simp only [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The squared Hilbert–Schmidt (Frobenius) norm `∑ |A_{y x}|²` of a matrix. -/
noncomputable def hsNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ y, ∑ x, Complex.normSq (A y x)

theorem hsNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Cauchy–Schwarz for the trace pairing: `|tr (A B)|² ≤ ‖A‖₂² ‖B‖₂²`. -/
theorem normSq_trace_mul_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (B : Matrix n m ℂ) : Complex.normSq (A * B).trace ≤ hsNormSq A * hsNormSq B := by
  have htr : (A * B).trace = ∑ p : m × n, A p.1 p.2 * B p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hA : hsNormSq A = ∑ p : m × n, Complex.normSq (A p.1 p.2) := by
    rw [hsNormSq, Fintype.sum_prod_type]
  have hB : hsNormSq B = ∑ p : m × n, Complex.normSq (B p.2 p.1) := by
    rw [hsNormSq, Fintype.sum_prod_type, Finset.sum_comm]
  rw [htr, hA, hB]
  exact normSq_sum_mul_le _ _

/-- `|tr A|² ≤ M ‖A‖₂²` for a square matrix of dimension `M`. -/
theorem normSq_trace_le {k : Type*} [Fintype k] (A : Matrix k k ℂ) :
    Complex.normSq A.trace ≤ Fintype.card k * hsNormSq A := by
  have h := normSq_sum_mul_le (fun x ↦ A x x) (fun _ ↦ (1 : ℂ))
  simp only [mul_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  refine (h.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun x _ ↦ Finset.single_le_sum
    (f := fun y ↦ Complex.normSq (A x y)) (fun _ _ ↦ Complex.normSq_nonneg _) (mem_univ x)

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]

omit [Fintype α] in
/-- The columns of the Kraus operators of a channel are jointly normalized:
`∑_i ∑_y |K_i(y, x)|² = 1`. -/
theorem sum_sum_normSq_op_eq_one {K : KrausFamily α β} (hK : K.IsTP) (x : α) :
    ∑ i, ∑ y, Complex.normSq (K.op i y x) = 1 := by
  have h := congrFun (congrFun (KrausFamily.isTP_iff_effect_eq_one.mp hK) x) x
  rw [KrausFamily.effect, Matrix.sum_apply, one_apply_eq] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← h]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.normSq_eq_conj_mul_self,
    Complex.star_def]

/-- **The Kraus operators of a channel have total squared Hilbert–Schmidt norm equal to the
input dimension**: `∑_i ‖K_i‖₂² = tr (∑ K_iᴴ K_i) = |α|`. -/
theorem sum_hsNormSq_op {K : KrausFamily α β} (hK : K.IsTP) :
    ∑ i, hsNormSq (K.op i) = Fintype.card α := by
  calc ∑ i, hsNormSq (K.op i) = ∑ i, ∑ x, ∑ y, Complex.normSq (K.op i y x) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ y, Complex.normSq (K.op i y x) := Finset.sum_comm
    _ = ∑ _x : α, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ sum_sum_normSq_op_eq_one hK x
    _ = Fintype.card α := by simp

end HilbertSchmidt

/-! ### The dimension bound -/

section DimensionBound

variable {k m : Type} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]

/-- **Dimension bound for the entanglement fidelity.** A channel on `k` that factors through a
system `m`, first a channel `E : k → m` and then a channel `L : m → k`, has entanglement
fidelity at most `|m| / |k|`. With Kraus operators `L_a E_c`,
`∑_{a,c} |tr (L_a E_c)|² ≤ (∑_a ‖L_a‖₂²) (∑_c ‖E_c‖₂²) = |m| |k|`. -/
theorem entFidelity_comp_le {E : KrausFamily k m} {L : KrausFamily m k} (hE : E.IsTP)
    (hL : L.IsTP) :
    entFidelity (L.map ∘ₗ E.map) ≤ (Fintype.card m : ℝ) / Fintype.card k := by
  have hmap : L.map ∘ₗ E.map = (L.comp E).map :=
    LinearMap.ext fun ρ ↦ (KrausFamily.map_comp L E ρ).symm
  rw [hmap, entFidelity_map]
  have hS : ∑ p, Complex.normSq ((L.comp E).op p).trace ≤
      (Fintype.card m : ℝ) * Fintype.card k := by
    calc ∑ p, Complex.normSq ((L.comp E).op p).trace
        ≤ ∑ p : L.Index × E.Index, hsNormSq (L.op p.1) * hsNormSq (E.op p.2) :=
          Finset.sum_le_sum fun p _ ↦ normSq_trace_mul_le _ _
      _ = (∑ a, hsNormSq (L.op a)) * ∑ c, hsNormSq (E.op c) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = (Fintype.card m : ℝ) * Fintype.card k := by
          rw [sum_hsNormSq_op hL, sum_hsNormSq_op hE]
  rcases Nat.eq_zero_or_pos (Fintype.card k) with hk | hk
  · simp [hk]
  · have hk' : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr hk
    calc (∑ p, Complex.normSq ((L.comp E).op p).trace) / (Fintype.card k : ℝ) ^ 2
        ≤ (Fintype.card m : ℝ) * Fintype.card k / (Fintype.card k : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hS (sq_nonneg _)
      _ = (Fintype.card m : ℝ) / Fintype.card k := by
          field_simp

/-- The identity channel, the family of the single operator `1`. -/
def idFamily (k : Type) [DecidableEq k] : KrausFamily k k :=
  KrausFamily.single 1

theorem map_idFamily (ρ : Matrix k k ℂ) : (idFamily k).map ρ = ρ := by
  rw [idFamily, KrausFamily.map_single, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

theorem isTP_idFamily : (idFamily k).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, idFamily, KrausFamily.effect_single,
    conjTranspose_one, Matrix.one_mul]

/-- **The entanglement fidelity of a channel is at most one.** -/
theorem entFidelity_map_le_one {K : KrausFamily k k} (hK : K.IsTP) : entFidelity K.map ≤ 1 := by
  have h := entFidelity_comp_le (E := idFamily k) isTP_idFamily hK
  have hmap : K.map ∘ₗ (idFamily k).map = K.map :=
    LinearMap.ext fun ρ ↦ by rw [LinearMap.comp_apply, map_idFamily]
  rw [hmap] at h
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos (Fintype.card k) with hk | hk
  · simp [hk]
  · rw [div_self (Nat.cast_pos.mpr hk).ne']

end DimensionBound

/-! ### Tensor powers -/

section TensorProducts

/-- Two linear maps on matrices that agree on the matrix units `|x⟩⟨x'|` are equal. -/
theorem linearMap_ext_single {a b : Type} [Finite a] [DecidableEq a]
    {f g : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ}
    (h : ∀ x x', f (Matrix.single x x' 1) = g (Matrix.single x x' 1)) : f = g := by
  have := Fintype.ofFinite a
  refine LinearMap.ext fun ρ ↦ ?_
  rw [matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  have hs : Matrix.single x x' (ρ x x') = ρ x x' • Matrix.single x x' (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, h]

/-- A matrix unit of a register is the product of the matrix units of the sites. -/
theorem single_eq_piKron {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, DecidableEq (X i)]
    (x x' : ∀ i, X i) :
    Matrix.single x x' (1 : ℂ) = piKronecker fun i ↦ Matrix.single (x i) (x' i) 1 := by
  ext y y'
  simp only [piKronecker_apply, Matrix.single_apply, Finset.prod_boole, Finset.mem_univ,
    true_implies, funext_iff, forall_and]

/-- **The product of compositions is the composition of products**:
`⨂ i, (L_i ∘ K_i) = (⨂ i, L_i) ∘ (⨂ i, K_i)`, as maps. -/
theorem _root_.KrausFamily.map_pi_comp {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y Z : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (L : ∀ i, KrausFamily (Y i) (Z i)) (K : ∀ i, KrausFamily (X i) (Y i)) :
    (ManyBody.prodFamily fun i ↦ (L i).comp (K i)).map =
      (ManyBody.prodFamily L).map ∘ₗ (ManyBody.prodFamily K).map := by
  classical
  refine linearMap_ext_single fun x x' ↦ ?_
  rw [single_eq_piKron, LinearMap.comp_apply, ManyBody.map_prodFamily_piKronecker,
    ManyBody.map_prodFamily_piKronecker, ManyBody.map_prodFamily_piKronecker]
  simp only [KrausFamily.map_comp]

/-- **The product of channels depends only on their maps.** -/
theorem _root_.KrausFamily.map_pi_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type} [∀ i, Fintype (X i)] {K L : ∀ i, KrausFamily (X i) (Y i)}
    (h : ∀ i, (K i).map = (L i).map) :
    (ManyBody.prodFamily K).map = (ManyBody.prodFamily L).map := by
  classical
  refine linearMap_ext_single fun x x' ↦ ?_
  rw [single_eq_piKron, ManyBody.map_prodFamily_piKronecker, ManyBody.map_prodFamily_piKronecker]
  simp only [h]

end TensorProducts

end Capacity

namespace KrausFamily

variable {α β γ : Type}

/-- The tensor power `N^{⊗n}`: `n` independent uses of the channel `N`. -/
def tensorPow (N : KrausFamily α β) (n : ℕ) : KrausFamily (Fin n → α) (Fin n → β) :=
  ManyBody.prodFamily fun _ ↦ N

theorem isTP_tensorPow [DecidableEq α] [Fintype β] {N : KrausFamily α β}
    (hN : N.IsTP) (n : ℕ) : (N.tensorPow n).IsTP :=
  KrausFamily.IsTP.prodFamily fun _ ↦ hN

theorem map_tensorPow_comp [Fintype α] [Fintype β] (L : KrausFamily β γ)
    (N : KrausFamily α β) (n : ℕ) :
    ((L.comp N).tensorPow n).map = (L.tensorPow n).map ∘ₗ (N.tensorPow n).map :=
  map_pi_comp (fun _ ↦ L) (fun _ ↦ N)

theorem map_tensorPow_congr [Fintype α] {N N' : KrausFamily α β} (h : N.map = N'.map)
    (n : ℕ) : (N.tensorPow n).map = (N'.tensorPow n).map :=
  map_pi_congr fun _ ↦ h

/-- The tensor powers of the identity channel are the identity. -/
theorem map_tensorPow_idFamily [Fintype α] [DecidableEq α] (n : ℕ) :
    ((Capacity.idFamily α).tensorPow n).map = LinearMap.id := by
  refine Capacity.linearMap_ext_single fun x x' ↦ ?_
  rw [Capacity.single_eq_piKron, tensorPow, ManyBody.map_prodFamily_piKronecker]
  simp only [Capacity.map_idFamily, LinearMap.id_apply]

end KrausFamily

namespace Capacity

/-! ### Codes and the quantum capacity -/

section Codes

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A **code for `n` uses of the channel `N`** with an `M`-dimensional logical system: an
encoding channel `E` from `M` dimensions into `n` inputs of `N` and a decoding channel `D`
from `n` outputs back to `M` dimensions (Gottesman, Chapter 19; Wilde, Definition 24.2.1). -/
structure CapacityCode (N : KrausFamily α β) (n M : ℕ) where
  /-- The encoding channel. -/
  enc : KrausFamily (Fin M) (Fin n → α)
  /-- The decoding channel. -/
  dec : KrausFamily (Fin n → β) (Fin M)
  isTP_enc : enc.IsTP
  isTP_dec : dec.IsTP

namespace CapacityCode

variable {N : KrausFamily α β} {n M : ℕ}

/-- The composite channel `D ∘ N^{⊗n} ∘ E` on the logical system. -/
noncomputable def channel (C : CapacityCode N n M) :
    Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ :=
  C.dec.map ∘ₗ (N.tensorPow n).map ∘ₗ C.enc.map

/-- The entanglement fidelity of the code: that of `D ∘ N^{⊗n} ∘ E`. -/
noncomputable def fidelity (C : CapacityCode N n M) : ℝ :=
  entFidelity C.channel

omit [DecidableEq α] in
theorem channel_eq (C : CapacityCode N n M) :
    C.channel = ((C.dec.comp (N.tensorPow n)).comp C.enc).map := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [KrausFamily.map_comp, KrausFamily.map_comp]
  rfl

/-- The entanglement fidelity of a code of a channel is at most one. -/
theorem fidelity_le_one (C : CapacityCode N n M) (hN : N.IsTP) : C.fidelity ≤ 1 := by
  rw [fidelity, channel_eq]
  exact entFidelity_map_le_one
    ((C.isTP_dec.comp (KrausFamily.isTP_tensorPow hN n)).comp C.isTP_enc)

/-- **Dimension bound at the input.** A code of dimension `M` for `n` uses of a channel with
input dimension `d` has `F_e ≤ d^n / M`: the encoded state passes through `d^n` dimensions. -/
theorem fidelity_le_input (C : CapacityCode N n M) (hN : N.IsTP) :
    C.fidelity ≤ (Fintype.card α : ℝ) ^ n / M := by
  have h := entFidelity_comp_le C.isTP_enc (C.isTP_dec.comp (KrausFamily.isTP_tensorPow hN n))
  have hmap : (C.dec.comp (N.tensorPow n)).map ∘ₗ C.enc.map = C.channel :=
    LinearMap.ext fun ρ ↦ by rw [LinearMap.comp_apply, KrausFamily.map_comp]; rfl
  rw [hmap] at h
  simpa [fidelity, Fintype.card_fun] using h

/-- **Dimension bound at the output.** A code of dimension `M` for `n` uses of a channel with
output dimension `d` has `F_e ≤ d^n / M`. -/
theorem fidelity_le_output (C : CapacityCode N n M) (hN : N.IsTP) :
    C.fidelity ≤ (Fintype.card β : ℝ) ^ n / M := by
  have h := entFidelity_comp_le ((KrausFamily.isTP_tensorPow hN n).comp C.isTP_enc) C.isTP_dec
  have hmap : C.dec.map ∘ₗ ((N.tensorPow n).comp C.enc).map = C.channel :=
    LinearMap.ext fun ρ ↦ by rw [LinearMap.comp_apply, KrausFamily.map_comp]; rfl
  rw [hmap] at h
  simpa [fidelity, Fintype.card_fun] using h

/-- Every code of dimension one is perfect: a channel on a one-dimensional system is the
identity. -/
theorem fidelity_eq_one_of_one (C : CapacityCode N n 1) (hN : N.IsTP) : C.fidelity = 1 := by
  rw [fidelity, channel_eq]
  set K := (C.dec.comp (N.tensorPow n)).comp C.enc
  have hK : K.IsTP := (C.isTP_dec.comp (KrausFamily.isTP_tensorPow hN n)).comp C.isTP_enc
  have htr := KrausFamily.trace_map hK (Matrix.single 0 0 1)
  rw [Matrix.trace_fin_one, Matrix.trace_fin_one, Matrix.single_apply_same] at htr
  simp [entFidelity, htr]

end CapacityCode

/-- A rate `R` (in qubits per channel use) is **achievable** for the channel `N` if for every
`ε > 0` and all large enough `n` there is a code for `n` uses of `N` of dimension `M` with
`log₂ M / n ≥ R - ε` and entanglement fidelity at least `1 - ε` (Gottesman, Chapter 19;
Barnum–Knill–Nielsen 2000). -/
def IsAchievableQRate (N : KrausFamily α β) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ M : ℕ, R - ε ≤ Real.logb 2 M / n ∧
    ∃ C : CapacityCode N n M, 1 - ε ≤ C.fidelity

/-- The **quantum capacity** `Q(N)`: the supremum of the achievable rates. -/
noncomputable def quantumCapacity (N : KrausFamily α β) : ℝ :=
  sSup {R | IsAchievableQRate N R}

/-- Preparation of a fixed basis state `y` from the one-dimensional system. -/
def prepareFin (y : β) : KrausFamily (Fin 1) β :=
  KrausFamily.single (Matrix.single y 0 1)

theorem isTP_prepareFin (y : β) : (prepareFin y).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, prepareFin, KrausFamily.effect_single,
    conjTranspose_single, star_one, single_mul_single_same, mul_one]
  ext i j
  fin_cases i; fin_cases j
  rfl

/-- The discard of a system onto the one-dimensional system. -/
def discardFin (Y : Type) [Fintype Y] [DecidableEq Y] : KrausFamily Y (Fin 1) :=
  ⟨Y, fun y ↦ Matrix.single 0 y 1⟩

theorem isTP_discardFin (Y : Type) [Fintype Y] [DecidableEq Y] : (discardFin Y).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ y : Y, (Matrix.single (0 : Fin 1) y (1 : ℂ))ᴴ * Matrix.single 0 y 1 = 1
  simp only [conjTranspose_single, star_one, single_mul_single_same, mul_one]
  exact Matrix.sum_single_one

/-- **Rate zero is achievable** on every channel with a nonempty input: send nothing. -/
theorem isAchievableQRate_zero [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    IsAchievableQRate N 0 := by
  intro ε hε
  refine ⟨0, fun n _ ↦ ⟨1, by
    simp only [zero_sub, Nat.cast_one, Real.logb_one, zero_div, Left.neg_nonpos_iff]
    positivity, ⟨prepareFin (fun _ ↦ Classical.arbitrary α),
    discardFin _, isTP_prepareFin _, isTP_discardFin _⟩, ?_⟩⟩
  rw [CapacityCode.fidelity_eq_one_of_one _ hN]
  linarith

omit [DecidableEq α] in
/-- **A dimension bound bounds every achievable rate.** If every code for `n` uses of `N` of
dimension `M` has `F_e ≤ d^n / M`, then every achievable rate is at most `log₂ d`. -/
theorem le_logb_of_fidelity_le {N : KrausFamily α β} {d : ℝ} (hd : 0 < d)
    (hF : ∀ n M (C : CapacityCode N n M), C.fidelity ≤ d ^ n / M) {R : ℝ}
    (hR : IsAchievableQRate N R) : R ≤ Real.logb 2 d := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := R - Real.logb 2 d with hδ
  have hδ0 : 0 < δ := sub_pos.mpr hlt
  obtain ⟨n₀, hn₀⟩ := hR (min (1 / 2) (δ / 4)) (lt_min (by norm_num) (by linarith))
  set n := max n₀ (⌈4 / δ⌉₊ + 1) with hn
  obtain ⟨M, hrate, C, hfid⟩ := hn₀ n (le_max_left _ _)
  have hn1 : (4 / δ : ℝ) + 1 ≤ n := by
    have h1 : (⌈4 / δ⌉₊ + 1 : ℝ) ≤ n := by exact_mod_cast le_max_right n₀ (⌈4 / δ⌉₊ + 1)
    have h2 := Nat.le_ceil (4 / δ)
    linarith
  have hnpos : (0 : ℝ) < n := by
    have : 0 < 4 / δ := div_pos (by norm_num) hδ0
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ d ^ n / M :=
    le_trans (by linarith [min_le_left (1 / 2 : ℝ) (δ / 4)]) (hfid.trans (hF n M C))
  have hM : (0 : ℝ) < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0] at hhalf; linarith
    · exact_mod_cast h0
  have hdn : (0 : ℝ) < d ^ n := pow_pos hd n
  have hM2 : (M : ℝ) ≤ 2 * d ^ n := by
    rw [le_div_iff₀ hM] at hhalf
    linarith
  have hlog : Real.logb 2 M ≤ 1 + n * Real.logb 2 d := by
    calc Real.logb 2 M ≤ Real.logb 2 (2 * d ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hM hM2
      _ = 1 + n * Real.logb 2 d := by
          rw [Real.logb_mul (by norm_num) hdn.ne', Real.logb_self_eq_one (by norm_num),
            Real.logb_pow]
  have hrate' : R - min (1 / 2) (δ / 4) ≤ 1 / n + Real.logb 2 d := by
    refine hrate.trans ?_
    rw [div_le_iff₀ hnpos]
    calc Real.logb 2 M ≤ 1 + n * Real.logb 2 d := hlog
      _ = (1 / n + Real.logb 2 d) * n := by field_simp
  have hinv : 1 / (n : ℝ) ≤ δ / 4 := by
    rw [div_le_iff₀ hnpos]
    have : 4 / δ * δ = 4 := div_mul_cancel₀ 4 hδ0.ne'
    nlinarith
  have := min_le_right (1 / 2 : ℝ) (δ / 4)
  linarith

theorem bddAbove_achievable {N : KrausFamily α β} (hN : N.IsTP) [Nonempty α] :
    BddAbove {R | IsAchievableQRate N R} :=
  ⟨Real.logb 2 (Fintype.card α), fun _ hR ↦ le_logb_of_fidelity_le
    (Nat.cast_pos.mpr Fintype.card_pos) (fun _ _ C ↦ C.fidelity_le_input hN) hR⟩

/-- **The quantum capacity is nonnegative.** -/
theorem quantumCapacity_nonneg [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    0 ≤ quantumCapacity N :=
  le_csSup (bddAbove_achievable hN) (isAchievableQRate_zero hN)

/-- **The quantum capacity is at most the logarithm of the input dimension**,
`Q(N) ≤ log₂ d_in`. -/
theorem quantumCapacity_le_log_input [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    quantumCapacity N ≤ Real.logb 2 (Fintype.card α) :=
  csSup_le ⟨0, isAchievableQRate_zero hN⟩ fun _ hR ↦ le_logb_of_fidelity_le
    (Nat.cast_pos.mpr Fintype.card_pos) (fun _ _ C ↦ C.fidelity_le_input hN) hR

/-- **The quantum capacity is at most the logarithm of the output dimension**,
`Q(N) ≤ log₂ d_out`. -/
theorem quantumCapacity_le_log_output [Nonempty α] [Nonempty β] {N : KrausFamily α β}
    (hN : N.IsTP) : quantumCapacity N ≤ Real.logb 2 (Fintype.card β) :=
  csSup_le ⟨0, isAchievableQRate_zero hN⟩ fun _ hR ↦ le_logb_of_fidelity_le
    (Nat.cast_pos.mpr Fintype.card_pos) (fun _ _ C ↦ C.fidelity_le_output hN) hR

/-! ### Worst-case achievability -/

/-- A rate is achievable with **vanishing worst-case error**: the composite channel is
`ε`-close to the identity in the diamond norm, `‖id - D ∘ N^{⊗n} ∘ E‖_◇ ≤ ε`. -/
def IsAchievableQRateDiamond (N : KrausFamily α β) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ M : ℕ, R - ε ≤ Real.logb 2 M / n ∧
    ∃ C : CapacityCode N n M, IndependentNoise.diamondNorm (LinearMap.id - C.channel) ≤ ε

/-- The quantum capacity for the worst-case error criterion. -/
noncomputable def quantumCapacityDiamond (N : KrausFamily α β) : ℝ :=
  sSup {R | IsAchievableQRateDiamond N R}

/-- A channel on a one-dimensional system is the identity. -/
theorem map_eq_id_of_fin_one {K : KrausFamily (Fin 1) (Fin 1)} (hK : K.IsTP) :
    K.map = LinearMap.id := by
  refine LinearMap.ext fun ρ ↦ ?_
  ext i j
  fin_cases i; fin_cases j
  have h := KrausFamily.trace_map hK ρ
  rw [Matrix.trace_fin_one, Matrix.trace_fin_one] at h
  exact h

/-- **Worst-case achievability implies achievability**: a vanishing diamond-norm error forces a
vanishing entanglement-fidelity error (`one_sub_entFidelity_le_diamondNorm`). -/
theorem IsAchievableQRateDiamond.isAchievableQRate [Nonempty α] {N : KrausFamily α β}
    (hN : N.IsTP) {R : ℝ} (hR : IsAchievableQRateDiamond N R) : IsAchievableQRate N R := by
  intro ε hε
  obtain ⟨n₀, h⟩ := hR ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨M, hrate, C, hC⟩ := h n hn
  rcases Nat.eq_zero_or_pos M with hM | hM
  · -- a code of dimension zero: replace it by a code of dimension one
    subst hM
    refine ⟨1, by simpa using hrate, ⟨prepareFin (fun _ ↦ Classical.arbitrary α),
      discardFin _, isTP_prepareFin _, isTP_discardFin _⟩, ?_⟩
    rw [CapacityCode.fidelity_eq_one_of_one _ hN]
    linarith
  · have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    exact ⟨M, hrate, C, by
      have := one_sub_entFidelity_le_diamondNorm C.channel
      unfold CapacityCode.fidelity
      linarith⟩

/-- Rate zero is achievable with vanishing worst-case error. -/
theorem isAchievableQRateDiamond_zero [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    IsAchievableQRateDiamond N 0 := by
  intro ε hε
  refine ⟨0, fun n _ ↦ ⟨1, by
    simp only [zero_sub, Nat.cast_one, Real.logb_one, zero_div, Left.neg_nonpos_iff]
    positivity, ⟨prepareFin (fun _ ↦ Classical.arbitrary α), discardFin _,
      isTP_prepareFin _, isTP_discardFin _⟩, ?_⟩⟩
  rw [CapacityCode.channel_eq, map_eq_id_of_fin_one
    (((isTP_discardFin _).comp (KrausFamily.isTP_tensorPow hN n)).comp (isTP_prepareFin _)),
    sub_self, IndependentNoise.diamondNorm_zero]
  exact hε.le

/-- **The worst-case capacity is at most the entanglement-fidelity capacity**, and both lie in
`[0, log₂ d]`. -/
theorem quantumCapacityDiamond_le [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    0 ≤ quantumCapacityDiamond N ∧ quantumCapacityDiamond N ≤ quantumCapacity N := by
  have hbdd : BddAbove {R | IsAchievableQRateDiamond N R} :=
    ⟨Real.logb 2 (Fintype.card α), fun _ hR ↦ le_logb_of_fidelity_le
      (Nat.cast_pos.mpr Fintype.card_pos) (fun _ _ C ↦ C.fidelity_le_input hN)
      (hR.isAchievableQRate hN)⟩
  exact ⟨le_csSup hbdd (isAchievableQRateDiamond_zero hN),
    csSup_le_csSup (bddAbove_achievable hN) ⟨0, isAchievableQRateDiamond_zero hN⟩
      fun _ hR ↦ hR.isAchievableQRate hN⟩

/-! ### The identity channel -/

/-- The permutation matrix of a bijection `Fin M ≃ Y`, an isometry from `M` dimensions onto
`Y`. -/
noncomputable def equivIsometry {Y : Type} [DecidableEq Y] {M : ℕ} (e : Fin M ≃ Y) :
    Matrix Y (Fin M) ℂ :=
  (1 : Matrix Y Y ℂ).submatrix id e

theorem equivIsometry_conjTranspose_mul {Y : Type} [Fintype Y] [DecidableEq Y] {M : ℕ}
    (e : Fin M ≃ Y) : (equivIsometry e)ᴴ * equivIsometry e = 1 := by
  rw [equivIsometry, conjTranspose_submatrix, conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    Matrix.submatrix_one_equiv]

theorem equivIsometry_mul_conjTranspose {Y : Type} [Finite Y] [DecidableEq Y] {M : ℕ}
    (e : Fin M ≃ Y) : equivIsometry e * (equivIsometry e)ᴴ = 1 := by
  have := Fintype.ofFinite Y
  rw [equivIsometry, conjTranspose_submatrix, conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, Matrix.one_mul]
  exact Matrix.submatrix_id_id 1

/-- The code for `n` uses of the identity channel that sends `|α|^n` dimensions through a
relabeling of the basis. -/
noncomputable def idCode (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    CapacityCode (idFamily α) n (Fintype.card α ^ n) :=
  let e : Fin (Fintype.card α ^ n) ≃ (Fin n → α) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  { enc := KrausFamily.single (equivIsometry e)
    dec := KrausFamily.single (equivIsometry e)ᴴ
    isTP_enc := by
      rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
      exact equivIsometry_conjTranspose_mul e
    isTP_dec := by
      rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
        conjTranspose_conjTranspose]
      exact equivIsometry_mul_conjTranspose e }

theorem idCode_channel (n : ℕ) : (idCode α n).channel = LinearMap.id := by
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [CapacityCode.channel, idCode, LinearMap.comp_apply,
    KrausFamily.map_tensorPow_idFamily, LinearMap.id_apply, KrausFamily.map_single,
    conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc, equivIsometry_conjTranspose_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, equivIsometry_conjTranspose_mul, Matrix.mul_one]

/-- **The identity channel achieves the rate `log₂ d`.** -/
theorem isAchievableQRate_id [Nonempty α] :
    IsAchievableQRate (idFamily α) (Real.logb 2 (Fintype.card α)) := by
  intro ε hε
  refine ⟨1, fun n hn ↦ ⟨Fintype.card α ^ n, ?_, idCode α n, ?_⟩⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_pow, Real.logb_pow, mul_div_cancel_left₀ _ hn'.ne']
    linarith
  · have : Nonempty (Fin (Fintype.card α ^ n)) :=
      ⟨⟨0, pow_pos Fintype.card_pos n⟩⟩
    rw [CapacityCode.fidelity, idCode_channel, entFidelity_id]
    linarith

/-- **The capacity of the identity channel** on a `d`-dimensional system is `log₂ d`. -/
theorem quantumCapacity_id [Nonempty α] :
    quantumCapacity (idFamily α) = Real.logb 2 (Fintype.card α) :=
  le_antisymm (quantumCapacity_le_log_input isTP_idFamily)
    (le_csSup (bddAbove_achievable isTP_idFamily) isAchievableQRate_id)

/-! ### Data processing -/

variable [Fintype γ] [DecidableEq γ]

omit [DecidableEq α] in
/-- A code for `L ∘ N` is a code for `N`, decoding with `L^{⊗n}` first. -/
theorem IsAchievableQRate.of_comp_left {N : KrausFamily α β} {L : KrausFamily β γ}
    (hL : L.IsTP) {R : ℝ} (hR : IsAchievableQRate (L.comp N) R) : IsAchievableQRate N R := by
  intro ε hε
  obtain ⟨n₀, h⟩ := hR ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨M, hM, C, hC⟩ := h n hn
  refine ⟨M, hM, ⟨C.enc, C.dec.comp (L.tensorPow n), C.isTP_enc,
    C.isTP_dec.comp (KrausFamily.isTP_tensorPow hL n)⟩, hC.trans_eq ?_⟩
  unfold CapacityCode.fidelity CapacityCode.channel
  congr 1
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [LinearMap.comp_apply, KrausFamily.map_comp, KrausFamily.map_tensorPow_comp]

omit [DecidableEq α] in
/-- A code for `N ∘ L` is a code for `N`, encoding with `L^{⊗n}` last. -/
theorem IsAchievableQRate.of_comp_right {N : KrausFamily α β} {L : KrausFamily γ α}
    (hL : L.IsTP) {R : ℝ} (hR : IsAchievableQRate (N.comp L) R) : IsAchievableQRate N R := by
  intro ε hε
  obtain ⟨n₀, h⟩ := hR ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨M, hM, C, hC⟩ := h n hn
  refine ⟨M, hM, ⟨(L.tensorPow n).comp C.enc, C.dec,
    (KrausFamily.isTP_tensorPow hL n).comp C.isTP_enc, C.isTP_dec⟩, hC.trans_eq ?_⟩
  unfold CapacityCode.fidelity CapacityCode.channel
  refine congrArg entFidelity (LinearMap.ext fun ρ ↦ ?_)
  simp only [LinearMap.comp_apply, KrausFamily.map_comp, KrausFamily.map_tensorPow_comp]

/-- **Data processing at the output**: post-processing the output of a channel, in particular
passing to a degraded channel `L ∘ N`, cannot increase the quantum capacity. -/
theorem quantumCapacity_comp_le_left [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    {L : KrausFamily β γ} (hL : L.IsTP) : quantumCapacity (L.comp N) ≤ quantumCapacity N :=
  csSup_le_csSup (bddAbove_achievable hN) ⟨0, isAchievableQRate_zero (hL.comp hN)⟩
    fun _ hR ↦ hR.of_comp_left hL

/-- **Data processing at the input**: pre-processing the input of a channel cannot increase
the quantum capacity. -/
theorem quantumCapacity_comp_le_right [Nonempty α] [Nonempty γ] {N : KrausFamily α β}
    (hN : N.IsTP) {L : KrausFamily γ α} (hL : L.IsTP) :
    quantumCapacity (N.comp L) ≤ quantumCapacity N :=
  csSup_le_csSup (bddAbove_achievable hN) ⟨0, isAchievableQRate_zero (hN.comp hL)⟩
    fun _ hR ↦ hR.of_comp_right hL

omit [DecidableEq α] [Fintype γ] [DecidableEq γ] in
/-- Codes, achievable rates and the capacity depend only on the map of the channel. -/
theorem IsAchievableQRate.of_map_eq {N N' : KrausFamily α β} (h : N.map = N'.map) {R : ℝ}
    (hR : IsAchievableQRate N R) : IsAchievableQRate N' R := by
  intro ε hε
  obtain ⟨n₀, hn⟩ := hR ε hε
  refine ⟨n₀, fun n hn' ↦ ?_⟩
  obtain ⟨M, hM, C, hC⟩ := hn n hn'
  refine ⟨M, hM, ⟨C.enc, C.dec, C.isTP_enc, C.isTP_dec⟩, hC.trans_eq ?_⟩
  unfold CapacityCode.fidelity CapacityCode.channel
  rw [KrausFamily.map_tensorPow_congr h]

omit [DecidableEq α] [Fintype γ] [DecidableEq γ] in
/-- **The capacity depends only on the map of the channel.** -/
theorem quantumCapacity_congr {N N' : KrausFamily α β} (h : N.map = N'.map) :
    quantumCapacity N = quantumCapacity N' := by
  unfold quantumCapacity
  congr 1
  ext R
  exact ⟨fun hR ↦ hR.of_map_eq h, fun hR ↦ hR.of_map_eq h.symm⟩

end Codes

end Capacity
