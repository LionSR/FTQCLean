/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy
import FTQCLean.Quantum.BoundMagic.Register
import FTQCLean.FT.Limits.NoiseThreshold.MitigationLowerBounds
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Without measurement, Clifford gates and magic states are not universal

An operation without measurement (`anc U σ`) adds ancillas in a state `σ`, applies a unitary `U` to
data and ancillas, and discards the ancillas. The state `σ` is arbitrary: it can be entangled, and
it can contain magic states. But it is in a product with the state of the data. Control of gates by
ancillas, without measurement, is a part of `U`, so it is covered as long as the whole `U` satisfies
the assumption of the theorem.

* `exists_pauli`: **if `U` is a Clifford unitary, the operation maps every Pauli observable to a
  multiple of one Pauli observable** (Heisenberg picture).
* `clifford_ne_tGate`: so there is a state for which the output has trace distance at least
  `1 / (2 √2)` from that of a `T` gate.
* `mixture_ne_tGate`: for a random choice of such operations, independent of the data, the distance
  is still at least `(1 - 1 / √2) / 2`.
* `monomial_ne_hadamard`: if `U` permutes the basis states up to factors, as CNOT, `CZ`, `CCZ` and
  `T` do, there is a state with distance at least `1 / 2` from the output of a Hadamard gate.

So injection and distillation of magic states give a `T` gate only with an operation that depends
on a measured value, or with a gate outside the Clifford group in its place.

## Sources

The mechanism is known, and we regard the statements as folklore: R. Jozsa and M. Van den Nest,
*Classical simulation complexity of extended Clifford circuits*, arXiv:1305.6190, simulate Clifford
circuits without adaptive measurements in the same way. The bounds are not taken from there.
-/

open Matrix BoundMagic
open scoped MatrixOrder ComplexOrder

namespace MeasurementFree

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **An operation without measurement**: ancillas in the state `σ`, the unitary `U` on data and
ancillas, and then the ancillas are discarded. -/
def anc (U : QubitOp (ι ⊕ κ)) (σ : QubitOp κ) : QubitOp ι →ₗ[ℂ] QubitOp ι where
  toFun ρ := partialTrace (U * tensorOp ρ σ * Uᴴ)
  map_add' ρ ρ' := by
    ext a b
    simp [partialTrace, tensorOp_add_left, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext a b
    simp [partialTrace, tensorOp_smul_left, Finset.mul_sum]

/-- The gate `G`. -/
def gate (G : QubitOp ι) : QubitOp ι →ₗ[ℂ] QubitOp ι where
  toFun ρ := G * ρ * Gᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem trace_mul_partialTrace (Q : QubitOp ι) (Y : QubitOp (ι ⊕ κ)) :
    (Q * partialTrace Y).trace = (tensorOp Q 1 * Y).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, sum_config, tensorOp_apply, partialTrace,
    of_apply, elim_comp_inl, elim_comp_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => ?_)
  refine Eq.symm ((Finset.sum_eq_single b (fun c _ h => ?_) fun h => ?_).trans (ite_eq_left rfl))
  exacts [ite_eq_right h.symm, absurd (Finset.mem_univ _) h]

/-- The Heisenberg picture. -/
theorem trace_mul_anc (U : QubitOp (ι ⊕ κ)) (σ : QubitOp κ) (Q ρ : QubitOp ι) :
    (Q * anc U σ ρ).trace = (Uᴴ * tensorOp Q 1 * U * tensorOp ρ σ).trace := by
  change (Q * partialTrace _).trace = _
  rw [trace_mul_partialTrace, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Trace and Hermitian operators are preserved. -/
def Preserves (Φ : QubitOp ι →ₗ[ℂ] QubitOp ι) : Prop :=
  ∀ ρ, (Φ ρ).trace = ρ.trace ∧ (ρ.IsHermitian → (Φ ρ).IsHermitian)

theorem preserves_anc {U : QubitOp (ι ⊕ κ)} (hU : U ∈ unitaryGroup (ι ⊕ κ → F2) ℂ) {σ : QubitOp κ}
    (hσ : σ.PosSemidef) (h1 : σ.trace = 1) : Preserves (anc U σ : QubitOp ι →ₗ[ℂ] QubitOp ι) := by
  refine fun ρ => ⟨?_, fun hρ => ?_⟩
  · have h := trace_mul_anc U σ 1 ρ
    rwa [Matrix.one_mul, tensorOp_one, Matrix.mul_one, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hU, Matrix.one_mul, trace_tensorOp, h1, mul_one] at h
  · have h2 : (U * tensorOp ρ σ * Uᴴ).IsHermitian :=
      isHermitian_mul_mul_conjTranspose U (by
        rw [Matrix.IsHermitian, conjTranspose_tensorOp, hρ.eq, hσ.isHermitian.eq])
    ext a b
    change star (∑ s, _) = ∑ s, _
    rw [star_sum]
    exact Finset.sum_congr rfl fun s _ => h2.apply _ _

theorem preserves_gate {G : QubitOp ι} (hG : G ∈ unitaryGroup (ι → F2) ℂ) : Preserves (gate G) :=
  fun ρ => ⟨by
    change (G * ρ * Gᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hG, Matrix.one_mul], isHermitian_mul_mul_conjTranspose G⟩

theorem trace_mul_gate (G Q ρ : QubitOp ι) : (Q * gate G ρ).trace = (Q * (G * ρ * Gᴴ)).trace := rfl

/-! ### From an observable to a state -/

theorem posSemidef_one_add {A : QubitOp ι} (h : Aᴴ = A) (h1 : A * A = 1) : (1 + A).PosSemidef := by
  have h2 : 1 + A = (2⁻¹ : ℝ) • ((1 + A)ᴴ * (1 + A)) := by
    rw [conjTranspose_add, conjTranspose_one, h, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      h1, Matrix.mul_one, add_comm A 1, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  rw [h2]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

/-- An observable `Q` with `Q² = 1` has expectations that differ by at most twice the distance. -/
theorem abs_sub_le {Q ρ ρ' : QubitOp ι} (hQ : Qᴴ = Q) (hQ1 : Q * Q = 1) (hρ : ρ.IsHermitian)
    (hρ' : ρ'.IsHermitian) (ht : ρ.trace = ρ'.trace) :
    |(Q * ρ).trace.re - (Q * ρ').trace.re| ≤ 2 * traceDistance ρ ρ' := by
  have h : ∀ A : QubitOp ι, Aᴴ = A → A * A = 1 →
      (A * ρ).trace.re - (A * ρ').trace.re ≤ 2 * traceDistance ρ ρ' := fun A hA hA1 => by
    have h0 : 0 ≤ (2⁻¹ : ℝ) • (1 + A) :=
      ((posSemidef_one_add hA hA1).smul (by norm_num)).nonneg
    have h1 : (2⁻¹ : ℝ) • (1 + A) ≤ 1 := by
      rw [Matrix.le_iff, show 1 - (2⁻¹ : ℝ) • (1 + A) = (2⁻¹ : ℝ) • (1 + -A) by module]
      exact (posSemidef_one_add (by rw [conjTranspose_neg, hA]) (by rw [neg_mul_neg, hA1])).smul
        (by norm_num)
    have h2 := re_trace_mul_sub_le_traceDistance hρ hρ' ht h0 h1
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul, trace_add,
      Complex.smul_re, Complex.add_re, smul_eq_mul, ht] at h2
    linarith
  have h3 := h (-Q) (by rw [conjTranspose_neg, hQ]) (by rw [neg_mul_neg, hQ1])
  simp only [Matrix.neg_mul, trace_neg, Complex.neg_re] at h3
  exact abs_le.2 ⟨by linarith, h Q hQ hQ1⟩

/-- If `Q` tells the images of the observable `M` apart, a state tells `Φ` and `Ψ` apart. -/
theorem exists_state {Φ Ψ : QubitOp ι →ₗ[ℂ] QubitOp ι} (hΦ : Preserves Φ) (hΨ : Preserves Ψ) {Q M :
    QubitOp ι}
    (hQ : Qᴴ = Q) (hQ1 : Q * Q = 1) (hM : Mᴴ = M) (hM1 : M * M = 1) (hM0 : M.trace = 0) {δ : ℝ}
    (h : δ * 2 ^ Fintype.card ι ≤ |(Q * Φ M).trace.re - (Q * Ψ M).trace.re|) :
    ∃ ρ : QubitOp ι, ρ.PosSemidef ∧ ρ.trace = 1 ∧ δ / 2 ≤ traceDistance (Φ ρ) (Ψ ρ) := by
  set N : ℝ := 2 ^ Fintype.card ι with hN
  have hN0 : 0 < N := by positivity
  by_contra! hno
  have h1 : ∀ A : QubitOp ι, Aᴴ = A → A * A = 1 → A.trace = 0 →
      |((Q * Φ 1).trace.re - (Q * Ψ 1).trace.re) + ((Q * Φ A).trace.re - (Q * Ψ A).trace.re)| <
        δ * N := fun A hA hA1 hA0 => by
    have hp := (posSemidef_one_add hA hA1).smul (inv_nonneg.2 hN0.le)
    have h2 := hno _ hp (by
      rw [trace_smul, trace_add, hA0, add_zero, trace_one, Fintype.card_fun, ZMod.card, hN,
        Complex.real_smul]
      push_cast
      exact inv_mul_cancel₀ (by positivity))
    have h3 := abs_sub_le hQ hQ1 ((hΦ _).2 hp.isHermitian) ((hΨ _).2 hp.isHermitian)
      ((hΦ _).1.trans (hΨ _).1.symm)
    simp only [← Complex.coe_smul, map_smul, map_add, Matrix.mul_smul, Matrix.mul_add, trace_smul,
      trace_add, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re] at h2 h3
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hN0), inv_mul_eq_div, div_le_iff₀ hN0] at h3
    refine lt_of_le_of_lt (le_of_eq_of_le (by congr 1; ring) h3) ?_
    nlinarith
  have h4 := h1 M hM hM1 hM0
  have h5 := h1 (-M) (by rw [conjTranspose_neg, hM]) (by rw [neg_mul_neg, hM1])
    (by rw [trace_neg, hM0, neg_zero])
  simp only [map_neg, Matrix.mul_neg, trace_neg, Complex.neg_re] at h5
  rw [abs_lt] at h4 h5
  rcases le_abs.1 h with h | h <;> linarith

/-! ### Clifford unitaries -/

/-- **Without measurement, a Clifford unitary with any ancillas maps every Pauli observable to a
multiple of one Pauli observable.** -/
theorem exists_pauli {U : unitaryGroup (ι ⊕ κ → F2) ℂ} (hU : U ∈ Clifford (ι ⊕ κ)) {σ : QubitOp κ}
    (hσ : σ.PosSemidef) (h1 : σ.trace = 1) (v : Symp ι F2) : ∃ (w : Symp ι F2) (μ : ℂ), ‖μ‖ ≤ 1 ∧
      ∀ ρ, (pauli v * anc (U : QubitOp (ι ⊕ κ)) σ ρ).trace = μ * (pauli w * ρ).trace := by
  obtain ⟨R, hR⟩ := Clifford.mem_iff.1 (inv_mem hU) (Pauli.herm (joinSymp v 0))
  have h2 : R = GenPauli.scalar (R.phase - Pauli.numY R.toSymp) * Pauli.herm R.toSymp := by
    ext1 <;> simp
  set u := R.toSymp
  set k := R.phase - Pauli.numY u
  have h3 : (U : QubitOp (ι ⊕ κ))ᴴ * tensorOp (pauli v) 1 * (U : QubitOp (ι ⊕ κ)) =
      Complex.I ^ k.val • tensorOp (pauli (leftSymp u)) (pauli (rightSymp u)) := by
    rw [h2, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul] at hR
    rw [← pauli_joinSymp, joinSymp_left_right]
    refine Eq.trans ?_ hR
    have h4 : pauli (0 : Symp κ F2) = 1 := by rw [pauli, Pauli.herm_zero, map_one]
    rw [← h4, ← pauli_joinSymp, show ((U⁻¹ : unitaryGroup (ι ⊕ κ → F2) ℂ) : QubitOp (ι ⊕ κ)) =
      (U : QubitOp (ι ⊕ κ))ᴴ from rfl, conjTranspose_conjTranspose, pauli]
  refine ⟨leftSymp u, Complex.I ^ k.val * (pauli (rightSymp u) * σ).trace, ?_, fun ρ => ?_⟩
  · have h5 := MitigationBounds.abs_re_trace_mul_le hσ (conjTranspose_pauli (rightSymp u))
      (pauli_mul_self _)
    rw [h1, Complex.one_re, Matrix.trace_mul_comm] at h5
    have h6 : star (pauli (rightSymp u) * σ).trace = (pauli (rightSymp u) * σ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_pauli, hσ.isHermitian.eq,
        Matrix.trace_mul_comm]
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, ← Complex.conj_eq_iff_re.1 h6,
      Complex.norm_real]
    exact h5
  · rw [trace_mul_anc, h3, Matrix.smul_mul, tensorOp_mul, trace_smul, trace_tensorOp, smul_eq_mul]
    ring

/-! ### The `T` gate -/

variable (j : ι)

local notation "𝐗" => (Pauli.toMatrix (Pauli.X j) : QubitOp ι)
local notation "𝐘" => (Pauli.toMatrix (Pauli.Y j) : QubitOp ι)
local notation "𝐙" => (Pauli.toMatrix (Pauli.Z j) : QubitOp ι)
local notation "r₂" => (((√2)⁻¹ : ℝ) : ℂ)

theorem phaseGate_eq : Clifford.phaseGate j = r₂ • (1 - Complex.I • 𝐙) := by
  have h1 : Complex.exp (Real.pi / 4 * Complex.I) = r₂ * (1 + Complex.I) := by
    rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Real.sqrt_div_self']
    push_cast
    ring
  have h2 : Complex.exp (-(Real.pi / 4) * Complex.I) = r₂ * (1 - Complex.I) := by
    rw [show (-(Real.pi / 4) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sqrt_div_self']
    push_cast
    ring
  ext t s
  rw [Clifford.phaseGate, Clifford.rot_eq_diagonal, diagonal_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Pauli.toMatrix_Z_apply]
  split_ifs with h
  · subst h
    rcases F2.eq_zero_or_eq_one (t j) with h | h <;> rw [h]
    · simpa using h2
    · simpa [show (1 : F2).val = 1 from rfl] using h1
  · simp

theorem Z_mul_X_eq : 𝐙 * 𝐗 = Complex.I • 𝐘 := by
  rw [← map_mul, Pauli.Z_mul_X, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
  simp [show (1 : ZMod 4).val = 1 from rfl]

theorem Z_mul_Y_eq : 𝐙 * 𝐘 = -Complex.I • 𝐗 := by
  have h : 𝐘 = -Complex.I • (𝐙 * 𝐗) := by
    rw [Z_mul_X_eq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [h, Matrix.mul_smul, ← Matrix.mul_assoc, ← map_mul, Pauli.Z_mul_Z, map_one, Matrix.one_mul]

theorem tGate_mul_star : Clifford.tGate j * (Clifford.tGate j)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 (Clifford.tGate_mem_unitaryGroup j)

theorem tGate_conj_X : Clifford.tGate j * 𝐗 * (Clifford.tGate j)ᴴ = r₂ • (𝐗 + 𝐘) := by
  rw [Clifford.tGate_mul_toMatrix_X, Matrix.mul_assoc, tGate_mul_star, Matrix.mul_one, phaseGate_eq,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Z_mul_X_eq, smul_smul,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]

theorem tGate_conj_Y : Clifford.tGate j * 𝐘 * (Clifford.tGate j)ᴴ = r₂ • (𝐘 - 𝐗) := by
  rw [Clifford.tGate_mul_toMatrix_Y, Matrix.mul_assoc, tGate_mul_star, Matrix.mul_one, phaseGate_eq,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Z_mul_Y_eq, smul_smul,
    mul_neg, Complex.I_mul_I, neg_neg, one_smul]

local notation "𝐱" => (GenPauli.toSymp (Pauli.X j : Pauli ι))
local notation "𝐲" => (GenPauli.toSymp (Pauli.Y j : Pauli ι))

theorem pauli_x : pauli 𝐱 = 𝐗 := by rw [pauli, Pauli.herm_toSymp_X]

theorem pauli_y : pauli 𝐲 = 𝐘 := by rw [pauli, Pauli.herm_toSymp_Y]

omit [Fintype ι] in
theorem x_ne_y : 𝐱 ≠ 𝐲 := fun h => by
  have h1 : (Pauli.X j : Pauli ι).z j = (Pauli.Y j : Pauli ι).z j := congrFun h (Sum.inr j)
  simp at h1

theorem trace_X : 𝐗.trace = 0 := by
  rw [Pauli.trace_toMatrix, ite_eq_right]
  intro h
  have h1 : (Pauli.X j : Pauli ι).x j = 0 := congrFun h (Sum.inl j)
  simp at h1

theorem trace_Y : 𝐘.trace = 0 := by
  rw [Pauli.trace_toMatrix, ite_eq_right]
  intro h
  have h1 : (Pauli.Y j : Pauli ι).x j = 0 := congrFun h (Sum.inl j)
  simp at h1

theorem trace_pauli_mul_pauli (v w : Symp ι F2) :
    (pauli v * pauli w).trace = if v = w then (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) else 0 := by
  rw [pauli, pauli, Pauli.trace_toMatrix_herm_mul]
  push_cast
  rfl

/-- **No `T` gate from Clifford unitaries and any ancillas, without measurement.** Whatever the
Clifford unitary `U` and the ancilla state `σ`, for some state of the data the output has trace
distance at least `1 / (2 √2)` from that of the `T` gate on the qubit `j`. -/
theorem clifford_ne_tGate {U : unitaryGroup (ι ⊕ κ → F2) ℂ} (hU : U ∈ Clifford (ι ⊕ κ)) {σ :
    QubitOp κ}
    (hσ : σ.PosSemidef) (h1 : σ.trace = 1) : ∃ ρ : QubitOp ι, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (√2)⁻¹ / 2 ≤ traceDistance (anc (U : QubitOp (ι ⊕ κ)) σ ρ)
        (Clifford.tGate j * ρ * (Clifford.tGate j)ᴴ) := by
  obtain ⟨w, μ, -, hw⟩ := exists_pauli hU hσ h1 𝐱
  have hP := preserves_anc U.property hσ h1
  have hT := preserves_gate (Clifford.tGate_mem_unitaryGroup j)
  have hr : (0 : ℝ) < (√2)⁻¹ * 2 ^ Fintype.card ι := by positivity
  by_cases h : w = 𝐱
  · refine exists_state hP hT (conjTranspose_pauli 𝐱) (pauli_mul_self _) (conjTranspose_pauli 𝐲)
      (pauli_mul_self _) (pauli_y j ▸ trace_Y j) ?_
    rw [hw, h, trace_mul_gate, trace_pauli_mul_pauli, ite_eq_right (x_ne_y j), pauli_y,
      tGate_conj_Y,
      ← pauli_x, ← pauli_y, Matrix.mul_smul, Matrix.mul_sub, trace_smul, trace_sub,
      trace_pauli_mul_pauli, trace_pauli_mul_pauli, ite_eq_right (x_ne_y j), ite_eq_left rfl,
      mul_zero, zero_sub, smul_eq_mul, mul_neg, ← Complex.ofReal_mul, Complex.neg_re,
      Complex.ofReal_re, Complex.zero_re, sub_neg_eq_add, zero_add, abs_of_pos hr]
  · refine exists_state hP hT (conjTranspose_pauli 𝐱) (pauli_mul_self _) (conjTranspose_pauli 𝐱)
      (pauli_mul_self _) (pauli_x j ▸ trace_X j) ?_
    rw [hw, trace_mul_gate, trace_pauli_mul_pauli, ite_eq_right h, pauli_x, tGate_conj_X,
      ← pauli_x, ← pauli_y, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add,
      trace_pauli_mul_pauli, trace_pauli_mul_pauli, ite_eq_right (x_ne_y j), ite_eq_left rfl,
      mul_zero, add_zero, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re,
      zero_sub, abs_neg, abs_of_pos hr]

/-- **A random choice does not help**: the same for a mixture of such operations with the
probabilities `p k`, chosen independently of the data, with the bound `(1 - 1 / √2) / 2`. -/
theorem mixture_ne_tGate {K : Type} [Fintype K] {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hp1 : ∑ k, p k = 1) {U : K → unitaryGroup (ι ⊕ κ → F2) ℂ} (hU : ∀ k, U k ∈ Clifford (ι ⊕ κ))
    {σ : K → QubitOp κ} (hσ : ∀ k, (σ k).PosSemidef) (h1 : ∀ k, (σ k).trace = 1) :
    ∃ ρ : QubitOp ι, ρ.PosSemidef ∧ ρ.trace = 1 ∧ (1 - (√2)⁻¹) / 2 ≤
      traceDistance (∑ k, (p k : ℂ) • anc (U k : QubitOp (ι ⊕ κ)) (σ k) ρ)
        (Clifford.tGate j * ρ * (Clifford.tGate j)ᴴ) := by
  choose w μ hμ hw using fun k => exists_pauli (hU k) (hσ k) (h1 k) 𝐱
  have hP : Preserves (∑ k, (p k : ℂ) • anc (U k : QubitOp (ι ⊕ κ)) (σ k)) := fun ρ => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine ⟨?_, fun hρ => ?_⟩
    · simp only [trace_sum, trace_smul, (preserves_anc (U _).property (hσ _) (h1 _) ρ).1,
        ← Finset.sum_smul,
        ← Complex.ofReal_sum, hp1, Complex.ofReal_one, one_smul]
    · rw [Matrix.IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_smul, ((preserves_anc (U k).property (hσ k) (h1 k) ρ).2 hρ).eq,
        Complex.star_def, Complex.conj_ofReal]
  have hr2 : (r₂ * r₂ : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  set S := Clifford.tGate j
  have hS : Sᴴ * S = 1 := mem_unitaryGroup_iff'.1 (Clifford.tGate_mem_unitaryGroup j)
  have hS' : S * Sᴴ = 1 := tGate_mul_star j
  have hXX : 𝐗 * 𝐗 = 1 := by rw [← pauli_x, pauli_mul_self]
  -- the observable that the gate maps to `X`
  set M := r₂ • (𝐗 - 𝐘) with hM
  have hTM : S * M * Sᴴ = 𝐗 := by
    rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, tGate_conj_X,
      tGate_conj_Y, ← smul_sub, smul_smul, hr2, show 𝐗 + 𝐘 - (𝐘 - 𝐗) = (2 : ℂ) • 𝐗 by module,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hMS : M = Sᴴ * 𝐗 * S := by
    rw [← hTM]
    simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hS, Matrix.one_mul]
  have hN : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  refine (exists_state hP (preserves_gate (Clifford.tGate_mem_unitaryGroup j))
    (conjTranspose_pauli 𝐱) (pauli_mul_self _) (M := M) ?_ ?_ ?_ ?_).imp
      fun ρ h => by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply] at h
        exact h
  · rw [hMS, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← pauli_x,
      conjTranspose_pauli, Matrix.mul_assoc]
  · rw [hMS, show Sᴴ * 𝐗 * S * (Sᴴ * 𝐗 * S) = Sᴴ * (𝐗 * (S * Sᴴ) * 𝐗) * S by
      simp only [Matrix.mul_assoc], hS', Matrix.mul_one, hXX, Matrix.mul_one, hS]
  · rw [hM, trace_smul, trace_sub, trace_X, trace_Y, sub_zero, smul_zero]
  · have h2 : ∀ k, ‖(pauli (w k) * M).trace‖ ≤ (√2)⁻¹ * 2 ^ Fintype.card ι := fun k => by
      rw [hM, ← pauli_x, ← pauli_y, Matrix.mul_smul, Matrix.mul_sub, trace_smul, trace_sub,
        trace_pauli_mul_pauli, trace_pauli_mul_pauli, norm_smul, Complex.norm_real, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs with h h' h'
      · exact absurd (h.symm.trans h') (x_ne_y j)
      all_goals simp [hN.le]
    have h3 : (pauli 𝐱 * (∑ k, (p k : ℂ) • anc (U k : QubitOp (ι ⊕ κ)) (σ k)) M).trace.re ≤
        (√2)⁻¹ * 2 ^ Fintype.card ι := by
      refine (Complex.re_le_norm _).trans ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_sum, Matrix.mul_smul,
        trace_sum, trace_smul, hw, smul_eq_mul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
        (by rw [← Finset.sum_mul, hp1, one_mul]) :
          _ ≤ (√2)⁻¹ * 2 ^ Fintype.card ι)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp k), norm_mul]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (hμ k)).trans (h2 k))
        (hp k)
    rw [trace_mul_gate, hTM, pauli_x, hXX, trace_one, Fintype.card_fun, ZMod.card, abs_sub_comm]
    rw [pauli_x] at h3
    refine le_trans ?_ (le_abs_self _)
    push_cast
    norm_cast at h3 ⊢
    push_cast at h3 ⊢
    linarith

/-! ### Permutations with phases, and the Hadamard gate -/

/-- **No Hadamard gate from unitaries that permute the basis states up to factors**, such as
circuits of CNOT, `CZ`, `CCZ` and `T` gates, with any ancillas and without measurement. -/
theorem monomial_ne_hadamard {U : QubitOp (ι ⊕ κ)} (hU : U ∈ unitaryGroup (ι ⊕ κ → F2) ℂ)
    (π : Equiv.Perm (ι ⊕ κ → F2)) (hπ : ∀ s t, s ≠ π t → U s t = 0) {σ : QubitOp κ}
    (hσ : σ.PosSemidef) (h1 : σ.trace = 1) : ∃ ρ : QubitOp ι, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      1 / 2 ≤ traceDistance (anc U σ ρ) (Clifford.hadamard j * ρ * (Clifford.hadamard j)ᴴ) := by
  have hH := Clifford.hadamard_mem_unitaryGroup j
  have hZ : 𝐙 * 𝐙 = 1 := by rw [← map_mul, Pauli.Z_mul_Z, map_one]
  refine exists_state (preserves_anc hU hσ h1) (preserves_gate hH) (Q := 𝐙) (M := 𝐗)
    (by rw [← Pauli.herm_toSymp_Z]; exact conjTranspose_pauli _) hZ
    (by rw [← pauli_x, conjTranspose_pauli]) (by rw [← pauli_x, pauli_mul_self]) (trace_X j) ?_
  have h2 : (𝐙 * anc U σ 𝐗).trace = 0 := by
    rw [trace_mul_anc]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hst : s = t
    · rw [← hst, tensorOp_apply, Pauli.toMatrix_X_apply, ite_eq_right, zero_mul, mul_zero]
      intro h
      simpa using congrFun h j
    · refine mul_eq_zero_of_left ?_ _
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a = π t
      · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
        intro b _
        by_cases hb : b = π s
        · rw [tensorOp_apply, Pauli.toMatrix_Z_apply, Matrix.one_apply, ite_mul, zero_mul]
          split_ifs with h3 h4
          · refine absurd (π.injective ?_) hst
            rw [← hb, ← ha, ← Sum.elim_comp_inl_inr b, h3, h4, Sum.elim_comp_inl_inr]
          all_goals simp
        · rw [conjTranspose_apply, hπ b s hb, star_zero, zero_mul]
      · rw [hπ a t ha, mul_zero]
  rw [h2, trace_mul_gate, Clifford.hadamard_mul_toMatrix, PauliAut.hadamard_X, Matrix.mul_assoc,
    show Clifford.hadamard j * (Clifford.hadamard j)ᴴ = 1 from mem_unitaryGroup_iff.1 hH,
    Matrix.mul_one, hZ, trace_one, Fintype.card_fun, ZMod.card,
    Complex.natCast_re, Complex.zero_re, zero_sub, abs_neg, one_mul]
  push_cast
  exact le_abs_self _

end MeasurementFree
