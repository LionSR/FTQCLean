/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy
import FTQCLean.Quantum.BoundMagic.Register
import FTQCLean.FT.MitigationLowerBounds
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Operations without measurement: Clifford unitaries and any ancillas

An operation without measurement (`anc U σ`) adds ancillas in a state `σ`, applies a unitary `U` to
data and ancillas, and discards the ancillas. The state `σ` is arbitrary: it can be entangled, and
it can contain magic states.

* `exists_pauli`: **if `U` is a Clifford unitary, the operation maps every Pauli observable to a
  multiple of one Pauli observable** (Heisenberg picture).
* `exists_state`: an observable that tells two operations apart gives a state for which the outputs
  have a trace distance bounded below.

A `T` gate maps `X` to `(X ± Y) / √2`, which is not a multiple of one Pauli operator. The lower
bound for the distance to a `T` gate that follows is not proved in this file.

## Sources

The mechanism is known, and we regard `exists_pauli` as folklore: R. Jozsa and M. Van den Nest,
*Classical simulation complexity of extended Clifford circuits*, arXiv:1305.6190, simulate Clifford
circuits without adaptive measurements in the same way.
-/

open Matrix BoundMagic
open scoped MatrixOrder ComplexOrder

namespace MeasurementFree

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **An operation without measurement**: ancillas in the state `σ`, the unitary `U` on data and
ancillas, and then the ancillas are discarded. -/
def anc (U : Op (ι ⊕ κ)) (σ : Op κ) : Op ι →ₗ[ℂ] Op ι where
  toFun ρ := partialTrace (U * tensorOp ρ σ * Uᴴ)
  map_add' ρ ρ' := by
    ext a b
    simp [partialTrace, tensorOp_add_left, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext a b
    simp [partialTrace, tensorOp_smul_left, Finset.mul_sum]

/-- The gate `G`. -/
def gate (G : Op ι) : Op ι →ₗ[ℂ] Op ι where
  toFun ρ := G * ρ * Gᴴ
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem trace_mul_partialTrace (Q : Op ι) (Y : Op (ι ⊕ κ)) :
    (Q * partialTrace Y).trace = (tensorOp Q 1 * Y).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, sum_config, tensorOp_apply, partialTrace,
    of_apply, elim_comp_inl, elim_comp_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => ?_)
  refine Eq.symm ((Finset.sum_eq_single b (fun c _ h => ?_) fun h => ?_).trans (ite_eq_left rfl))
  exacts [ite_eq_right h.symm, absurd (Finset.mem_univ _) h]

/-- The Heisenberg picture. -/
theorem trace_mul_anc (U : Op (ι ⊕ κ)) (σ : Op κ) (Q ρ : Op ι) :
    (Q * anc U σ ρ).trace = (Uᴴ * tensorOp Q 1 * U * tensorOp ρ σ).trace := by
  change (Q * partialTrace _).trace = _
  rw [trace_mul_partialTrace, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Trace and Hermitian operators are preserved. -/
def Preserves (Φ : Op ι →ₗ[ℂ] Op ι) : Prop :=
  ∀ ρ, (Φ ρ).trace = ρ.trace ∧ (ρ.IsHermitian → (Φ ρ).IsHermitian)

theorem preserves_anc {U : Op (ι ⊕ κ)} (hU : U ∈ unitaryGroup (ι ⊕ κ → F2) ℂ) {σ : Op κ}
    (hσ : σ.PosSemidef) (h1 : σ.trace = 1) : Preserves (anc U σ : Op ι →ₗ[ℂ] Op ι) := by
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

theorem preserves_gate {G : Op ι} (hG : G ∈ unitaryGroup (ι → F2) ℂ) : Preserves (gate G) :=
  fun ρ => ⟨by
    change (G * ρ * Gᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hG, Matrix.one_mul], isHermitian_mul_mul_conjTranspose G⟩

theorem trace_mul_gate (G Q ρ : Op ι) : (Q * gate G ρ).trace = (Q * (G * ρ * Gᴴ)).trace := rfl

/-! ### From an observable to a state -/

theorem posSemidef_one_add {A : Op ι} (h : Aᴴ = A) (h1 : A * A = 1) : (1 + A).PosSemidef := by
  have h2 : 1 + A = (2⁻¹ : ℝ) • ((1 + A)ᴴ * (1 + A)) := by
    rw [conjTranspose_add, conjTranspose_one, h, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      h1, Matrix.mul_one, add_comm A 1, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  rw [h2]
  exact (posSemidef_conjTranspose_mul_self _).smul (by norm_num)

/-- An observable `Q` with `Q² = 1` has expectations that differ by at most twice the distance. -/
theorem abs_sub_le {Q ρ ρ' : Op ι} (hQ : Qᴴ = Q) (hQ1 : Q * Q = 1) (hρ : ρ.IsHermitian)
    (hρ' : ρ'.IsHermitian) (ht : ρ.trace = ρ'.trace) :
    |(Q * ρ).trace.re - (Q * ρ').trace.re| ≤ 2 * traceDistance ρ ρ' := by
  have h : ∀ A : Op ι, Aᴴ = A → A * A = 1 →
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
theorem exists_state {Φ Ψ : Op ι →ₗ[ℂ] Op ι} (hΦ : Preserves Φ) (hΨ : Preserves Ψ) {Q M : Op ι}
    (hQ : Qᴴ = Q) (hQ1 : Q * Q = 1) (hM : Mᴴ = M) (hM1 : M * M = 1) (hM0 : M.trace = 0) {δ : ℝ}
    (h : δ * 2 ^ Fintype.card ι ≤ |(Q * Φ M).trace.re - (Q * Ψ M).trace.re|) :
    ∃ ρ : Op ι, ρ.PosSemidef ∧ ρ.trace = 1 ∧ δ / 2 ≤ traceDistance (Φ ρ) (Ψ ρ) := by
  set N : ℝ := 2 ^ Fintype.card ι with hN
  have hN0 : 0 < N := by positivity
  by_contra! hno
  have h1 : ∀ A : Op ι, Aᴴ = A → A * A = 1 → A.trace = 0 →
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
theorem exists_pauli {U : unitaryGroup (ι ⊕ κ → F2) ℂ} (hU : U ∈ Clifford (ι ⊕ κ)) {σ : Op κ}
    (hσ : σ.PosSemidef) (h1 : σ.trace = 1) (v : Symp ι F2) : ∃ (w : Symp ι F2) (μ : ℂ), ‖μ‖ ≤ 1 ∧
      ∀ ρ, (pauli v * anc (U : Op (ι ⊕ κ)) σ ρ).trace = μ * (pauli w * ρ).trace := by
  obtain ⟨R, hR⟩ := Clifford.mem_iff.1 (inv_mem hU) (Pauli.herm (joinSymp v 0))
  have h2 : R = GenPauli.scalar (R.phase - Pauli.numY R.toSymp) * Pauli.herm R.toSymp := by
    ext1 <;> simp
  set u := R.toSymp
  set k := R.phase - Pauli.numY u
  have h3 : (U : Op (ι ⊕ κ))ᴴ * tensorOp (pauli v) 1 * (U : Op (ι ⊕ κ)) =
      Complex.I ^ k.val • tensorOp (pauli (leftSymp u)) (pauli (rightSymp u)) := by
    rw [h2, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul] at hR
    rw [← pauli_joinSymp, joinSymp_left_right]
    refine Eq.trans ?_ hR
    have h4 : pauli (0 : Symp κ F2) = 1 := by rw [pauli, Pauli.herm_zero, map_one]
    rw [← h4, ← pauli_joinSymp, show ((U⁻¹ : unitaryGroup (ι ⊕ κ → F2) ℂ) : Op (ι ⊕ κ)) =
      (U : Op (ι ⊕ κ))ᴴ from rfl, conjTranspose_conjTranspose, pauli]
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

end MeasurementFree
