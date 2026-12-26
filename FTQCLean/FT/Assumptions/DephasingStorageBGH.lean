/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.EntropyFresh
import FTQCLean.Quantum.Channel.Noise
import FTQCLean.Quantum.DecoherenceFree
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Channel.Entanglement.MaxEntangledOverlap
import QICLean.Channel.Entanglement.Separable
import QICLean.Channel.KrausMap.KrausFamilyProd
import QICLean.Entropy.Relative.RootFidelityRelativeEntropy

/-!
# Dephasing without fresh qubits: a qubit survives only polynomially many steps

Gottesman (L14845–14852) shows that for dephasing noise with no supply of fresh qubits a
threshold still exists with polynomial overhead, and states without proof that polynomial
overhead is the best possible. The source of the claim is Ben-Or, Gottesman and Hassidim,
*Quantum refrigerator*, arXiv:1301.1995, Main Theorem, item 2, and the impossibility theorem of
its section on the dephasing channel: a computer of `n` qubits whose only control is a unitary
on all `n` qubits at each time step, each step followed by dephasing `ρ ↦ (1 - p) ρ + p Z ρ Z`
of every qubit, cannot store one unknown qubit for more than `O(n³)` time steps.

We prove this in the following form. The computer is the register `ι → ZMod 2` of
`n = card ι` qubits; a perfect reference qubit `Fin 2` is not touched. Time step `t` applies
an arbitrary unitary `U t` on the register and then the shared dephasing channel
`dephasingChannel p` to every qubit (`stepChannel`); `runChannel p U T` is the channel of the
first `T` steps. Whatever the initial state, the unitaries and the final decoding channel
`D` to one qubit, if `3 n² (n + 1) log 2 < p (1 - p) ε² T` then the decoded qubit has overlap at
most `1 / 2 + ε` with the maximally entangled state with the reference
(`maxEntangledOverlap_le_of_dephasing`): the qubit has not been stored. Equivalently,
storage with overlap above `1 / 2 + ε` for `T` steps needs
`p (1 - p) ε² T ≤ 3 n² (n + 1) log 2`, so the number of physical qubits grows at least like
`T ^ (1 / 3)` (`le_of_lt_maxEntangledOverlap`): polynomial overhead is necessary.

The notion of computation is the source's: storing one unknown qubit, measured by the overlap
of the decoded qubit with a maximally entangled pair. The source measures the distance to the
separable states in the Hilbert–Schmidt norm; we bound every effect, which is the trace-norm
distance, at the price of a larger constant.

## Proof

* The entropy of the state never decreases: unitaries keep it, and dephasing one qubit is the
  mixture `(1 - p) ρ + p Z ρ Z` of two unitary conjugates
  (`stateEntropy_mix_sub_eq`, the Holevo identity, and Klein's inequality). It is at most
  `(n + 1) log 2`, so some step `t < T` increases it by at most `(n + 1) log 2 / T`.
* At that step every qubit `i` changes the state `σ` little:
  `p (1 - p) (Re tr ((σ - Z_i σ Z_i) O))² ≤ 12 ΔS` for every effect `O`
  (`sq_re_trace_mul_le_entropy_gain`). The relative entropy controls the fidelity
  (`Matrix.exp_neg_quantumRelativeEntropy_div_two_le_rootFidelity`), and the fidelity controls
  every effect (`sq_re_trace_sub_mul_le_fidelity`).
* Dephasing the qubits one by one completely, `σ` is within `n η / 2` of its fully dephased
  version, in every effect (`abs_re_trace_sub_deph_half_mul_le`). The fully dephased state is
  `∑ₓ |x⟩⟨x| ⊗ τₓ`, and everything that follows acts on the register only, so it stays
  separable with the reference (`deph_half_univ`); separable states have overlap at most
  `1 / 2` with the maximally entangled pair, and effects pass back through channels.

## Main results

* `DephasingStorage.sq_re_trace_sub_mul_le_relEntropy`: `(Re tr ((ρ - σ) O))² ≤ 12 D(ρ‖σ)`.
* `DephasingStorage.sq_re_trace_mul_le_entropy_gain`: entropy production of a two-term mixture
  of unitary conjugates.
* `DephasingStorage.map_tensorRight_pi_dephasingChannel`: dephasing of every qubit as a Schur
  multiplier.
* `DephasingStorage.maxEntangledOverlap_le_of_dephasing`,
  `DephasingStorage.le_of_lt_maxEntangledOverlap`,
  `DephasingStorage.le_card_pow_three_of_lt_maxEntangledOverlap`: the storage bound, and the
  resulting lower bound `n³ ≳ T` on the number of qubits.
-/

open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder

namespace DephasingStorageBGH

section Pinsker

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private theorem re_trace_nonneg {M : Matrix m m ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.nonneg_iff.mp hM.trace_nonneg).1

omit [DecidableEq m] in
private theorem re_trace_conjTranspose_mul_mul_comm {O : Matrix m m ℂ} (hO : O.IsHermitian)
    (A B : Matrix m m ℂ) : (Bᴴ * O * A).trace.re = (Aᴴ * O * B).trace.re := by
  have h : Bᴴ * O * A = (Aᴴ * O * B)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hO.eq, Matrix.mul_assoc]
  rw [h, trace_conjTranspose]
  exact Complex.conj_re _

/-- The expectation of an effect `O` in `(Y + D)ᴴ (·) (Y + D)` differs from the one in
`Yᴴ (·) Y` by at most `√(12 ‖D‖₂²)`, when `‖Y‖₂ ≤ 1` and `‖D‖₂² ≤ 2`. -/
private theorem sq_sub_le_of_effect {Y D O : Matrix m m ℂ} (hO : O.PosSemidef)
    (hO1 : (1 - O).PosSemidef) (hY : (Yᴴ * Y).trace.re ≤ 1) (hD : (Dᴴ * D).trace.re ≤ 2) :
    (((Y + D)ᴴ * O * (Y + D)).trace.re - (Yᴴ * O * Y).trace.re) ^ 2 ≤
      12 * (Dᴴ * D).trace.re := by
  have hc := re_trace_conjTranspose_mul_mul_comm hO.isHermitian D Y
  have hexp : ((Y + D)ᴴ * O * (Y + D)).trace.re = (Yᴴ * O * Y).trace.re +
      2 * (Dᴴ * O * Y).trace.re + (Dᴴ * O * D).trace.re := by
    simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]
    linarith
  have hquad : ∀ t : ℝ, 0 ≤ (Dᴴ * O * D).trace.re * (t * t) +
      2 * (Dᴴ * O * Y).trace.re * t + (Yᴴ * O * Y).trace.re := by
    intro t
    have h : 0 ≤ ((t • D + Y)ᴴ * O * (t • D + Y)).trace.re :=
      re_trace_nonneg (hO.conjTranspose_mul_mul_same (t • D + Y))
    have he : ((t • D + Y)ᴴ * O * (t • D + Y)).trace.re = t * t * (Dᴴ * O * D).trace.re +
        t * (Dᴴ * O * Y).trace.re + t * (Yᴴ * O * D).trace.re + (Yᴴ * O * Y).trace.re := by
      simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
        Complex.add_re, Complex.smul_re, smul_eq_mul]
      ring
    rw [hc] at he
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hu0 := re_trace_nonneg (hO.conjTranspose_mul_mul_same D)
  have hw0 := re_trace_nonneg (hO.conjTranspose_mul_mul_same Y)
  have hu1 := re_trace_nonneg (hO1.conjTranspose_mul_mul_same D)
  have hw1 := re_trace_nonneg (hO1.conjTranspose_mul_mul_same Y)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub, Complex.sub_re]
    at hu1 hw1
  rw [hexp]
  set u := (Dᴴ * O * D).trace.re
  set v := (Dᴴ * O * Y).trace.re
  set w := (Yᴴ * O * Y).trace.re
  set δ := (Dᴴ * D).trace.re
  have hv : v ^ 2 ≤ u := by nlinarith
  have hu : u ^ 2 ≤ 2 * δ := by nlinarith
  nlinarith [sq_nonneg (u - 2 * v)]

/-- **Effects against the fidelity.** For states `ρ`, `σ` and an effect `0 ≤ O ≤ 1`,
`(Re tr ((ρ - σ) O))² ≤ 12 (2 - 2 F(ρ, σ))`, with `F` the root fidelity. Writing
`ρ = X Xᴴ` and `σ = Y Yᴴ` with `tr (Yᴴ X) = F`, this is the case `D = X - Y` of the bound of the
expectation of an effect by `‖X - Y‖₂² = 2 - 2 F`. -/
theorem sq_re_trace_sub_mul_le_fidelity {ρ σ O : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hO : O.PosSemidef)
    (hO1 : (1 - O).PosSemidef) :
    ((ρ - σ) * O).trace.re ^ 2 ≤ 12 * (2 - 2 * rootFidelity ρ σ) := by
  obtain ⟨U, hU, hUtr⟩ := exists_mem_unitaryGroup_trace_eq_rootFidelity ρ σ
  have haH : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hbH : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have haa : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hbb : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 hU
  have hF0 := rootFidelity_nonneg ρ σ
  set X := CFC.sqrt ρ * U with hX
  set Y := CFC.sqrt σ with hY
  have hρX : ρ = X * Xᴴ := by
    rw [hX, conjTranspose_mul, haH, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU,
      Matrix.one_mul, haa]
  have hσY : σ = Y * Yᴴ := by rw [hbH, hbb]
  have hYX : (Yᴴ * X).trace = (rootFidelity ρ σ : ℂ) := by
    rw [← hUtr, conjTranspose_mul, haH, hbH, hX, Matrix.mul_assoc]
  have hXY : (Xᴴ * Y).trace.re = rootFidelity ρ σ := by
    have h : Xᴴ * Y = (Yᴴ * X)ᴴ := by rw [conjTranspose_mul Yᴴ X, conjTranspose_conjTranspose]
    rw [h, trace_conjTranspose, hYX]
    simp
  have hXX : (Xᴴ * X).trace.re = 1 := by rw [trace_mul_comm, ← hρX, hρ1]; simp
  have hYY : (Yᴴ * Y).trace.re = 1 := by rw [trace_mul_comm, ← hσY, hσ1]; simp
  have hDD : ((X - Y)ᴴ * (X - Y)).trace.re = 2 - 2 * rootFidelity ρ σ := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re,
      hXX, hYY, hXY, hYX, Complex.ofReal_re]
    ring
  have hsplit : ((ρ - σ) * O).trace.re =
      ((Y + (X - Y))ᴴ * O * (Y + (X - Y))).trace.re - (Yᴴ * O * Y).trace.re := by
    rw [add_sub_cancel, Matrix.sub_mul, trace_sub, Complex.sub_re, hρX, hσY,
      trace_mul_cycle Xᴴ O X, trace_mul_cycle Yᴴ O Y]
  rw [hsplit, ← hDD]
  exact sq_sub_le_of_effect hO hO1 hYY.le (by rw [hDD]; linarith)

/-- **A Pinsker-type inequality for one effect.** For states `ρ`, `σ` with `ker σ ⊆ ker ρ` and
an effect `0 ≤ O ≤ 1`, `(Re tr ((ρ - σ) O))² ≤ 12 D(ρ‖σ)`. -/
theorem sq_re_trace_sub_mul_le_relEntropy {ρ σ O : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (hO : O.PosSemidef)
    (hO1 : (1 - O).PosSemidef) (hsupp : ∀ v : m → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    ((ρ - σ) * O).trace.re ^ 2 ≤ 12 * quantumRelativeEntropy ρ σ := by
  have hF := exp_neg_quantumRelativeEntropy_div_two_le_rootFidelity hρ hρ1 hσ hsupp
  have hexp := Real.add_one_le_exp (-(quantumRelativeEntropy ρ σ / 2))
  have h := sq_re_trace_sub_mul_le_fidelity hρ hρ1 hσ hσ1 hO hO1
  linarith

end Pinsker

section Mixture

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private theorem posSemidef_mix {ρ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (V : Matrix m m ℂ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ)).PosSemidef :=
  (hρ.smul (Complex.zero_le_real.mpr (by linarith))).add
    ((hρ.mul_mul_conjTranspose_same V).smul (Complex.zero_le_real.mpr hq0))

omit [DecidableEq m] in
private theorem mulVec_eq_zero_of_add {A B : Matrix m m ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) {v : m → ℂ}
    (h : ((c : ℂ) • A + (d : ℂ) • B) *ᵥ v = 0) : A *ᵥ v = 0 := by
  have h0 := congrArg (star v ⬝ᵥ ·) h
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_zero] at h0
  have hA0 := hA.dotProduct_mulVec_nonneg v
  have hB0 := hB.dotProduct_mulVec_nonneg v
  have hc' : (0 : ℂ) < c := Complex.zero_lt_real.mpr hc
  have h1 : (c : ℂ) * (star v ⬝ᵥ A *ᵥ v) = 0 :=
    (add_eq_zero_iff_of_nonneg (mul_nonneg hc'.le hA0)
      (mul_nonneg (Complex.zero_le_real.mpr hd) hB0)).mp h0 |>.1
  have h2 : star v ⬝ᵥ A *ᵥ v = 0 := (mul_eq_zero.mp h1).resolve_left hc'.ne'
  exact hA.dotProduct_mulVec_zero_iff.mp h2

open scoped Matrix.Norms.L2Operator in
/-- **Holevo identity for two unitary conjugates.** For the mixture
`μ = (1 - q) ρ + q V ρ Vᴴ` with `V` unitary, `S(μ) - S(ρ) = (1 - q) D(ρ‖μ) + q D(VρVᴴ‖μ)`. -/
theorem stateEntropy_mix_sub_eq {ρ V : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hV : Vᴴ * V = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    stateEntropy (((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ)) - stateEntropy ρ =
      (1 - q) * quantumRelativeEntropy ρ (((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ)) +
        q * quantumRelativeEntropy (V * ρ * Vᴴ)
          (((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ)) := by
  have hμH := (posSemidef_mix hρ V hq0 hq1).isHermitian
  set μ := ((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ) with hμ
  have hVρH : (V * ρ * Vᴴ).IsHermitian := (hρ.mul_mul_conjTranspose_same V).isHermitian
  have h4 := EntropyFresh.stateEntropy_unitary_conj hV hρ.isHermitian
  rw [stateEntropy_eq hVρH, stateEntropy_eq hρ.isHermitian] at h4
  have h5 : ∀ L : Matrix m m ℂ, (μ * L).trace.re =
      (1 - q) * (ρ * L).trace.re + q * (V * ρ * Vᴴ * L).trace.re := by
    intro L
    simp only [hμ, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
  rw [stateEntropy_eq hμH, stateEntropy_eq hρ.isHermitian,
    quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hρ.isHermitian,
    quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log hVρH,
    vonNeumannEntropy_eq_neg_trace_mul_log hμH]
  linear_combination (-1 : ℝ) * h5 (CFC.log μ) + q * h4

/-- **Entropy production of a two-term mixture of unitary conjugates.** For a state `ρ`, a
unitary `V`, `0 < q < 1` and an effect `O`, the mixture `μ = (1 - q) ρ + q V ρ Vᴴ` has
`q (1 - q) (Re tr ((ρ - V ρ Vᴴ) O))² ≤ 12 (S(μ) - S(ρ))`. -/
theorem sq_re_trace_mul_le_entropy_gain {ρ V O : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) (hV : Vᴴ * V = 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hO : O.PosSemidef) (hO1 : (1 - O).PosSemidef) :
    q * (1 - q) * ((ρ - V * ρ * Vᴴ) * O).trace.re ^ 2 ≤
      12 * (stateEntropy (((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ)) -
        stateEntropy ρ) := by
  have hμ := posSemidef_mix hρ V hq0.le hq1.le
  have hH := stateEntropy_mix_sub_eq hρ hV hq0.le hq1.le
  set μ := ((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ) with hμdef
  have hW : (V * ρ * Vᴴ).PosSemidef := hρ.mul_mul_conjTranspose_same V
  have hW1 : (V * ρ * Vᴴ).trace = 1 := by rw [trace_mul_cycle, hV, Matrix.one_mul, hρ1]
  have hμ1 : μ.trace = 1 := by
    simp only [hμdef, trace_add, trace_smul, hρ1, hW1, smul_eq_mul, mul_one]
    push_cast
    ring
  have hs1 : ∀ v : m → ℂ, μ *ᵥ v = 0 → ρ *ᵥ v = 0 := fun v h ↦
    mulVec_eq_zero_of_add hρ hW (by linarith) hq0.le h
  have hs2 : ∀ v : m → ℂ, μ *ᵥ v = 0 → (V * ρ * Vᴴ) *ᵥ v = 0 := fun v h ↦
    mulVec_eq_zero_of_add hW hρ hq0 (by linarith : (0 : ℝ) ≤ 1 - q)
      (by rw [add_comm]; exact h)
  have hP1 := sq_re_trace_sub_mul_le_relEntropy hρ hρ1 hμ hμ1 hO hO1 hs1
  have hP2 := sq_re_trace_sub_mul_le_relEntropy hW hW1 hμ hμ1 hO hO1 hs2
  have e1 : ρ - μ = (q : ℂ) • (ρ - V * ρ * Vᴴ) := by
    rw [hμdef]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  have e2 : V * ρ * Vᴴ - μ = (q - 1 : ℂ) • (ρ - V * ρ * Vᴴ) := by
    rw [hμdef]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  have hre : ∀ (c : ℝ) (A : Matrix m m ℂ), (((c : ℂ) • A) * O).trace.re = c * (A * O).trace.re :=
    fun c A ↦ by rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [e1, hre] at hP1
  rw [e2, show (q - 1 : ℂ) = ((q - 1 : ℝ) : ℂ) by push_cast; ring, hre] at hP2
  rw [hH]
  have h1q : 0 ≤ 1 - q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hP1 h1q, mul_le_mul_of_nonneg_left hP2 hq0.le]

/-- A two-term mixture of unitary conjugates does not decrease the entropy of a state. -/
theorem stateEntropy_le_mix {ρ V : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hV : Vᴴ * V = 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    stateEntropy ρ ≤ stateEntropy (((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (V * ρ * Vᴴ)) := by
  have h := sq_re_trace_mul_le_entropy_gain hρ hρ1 hV hq0 hq1 PosSemidef.zero
    (by rw [sub_zero]; exact PosSemidef.one)
  simp only [Matrix.mul_zero, trace_zero, Complex.zero_re] at h
  linarith

end Mixture

section Register

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- The sign `±1` by which the phase flip `Z` multiplies a basis state of one qubit. -/
def zsign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem zsign_mul_self (a : ZMod 2) : zsign a * zsign a = 1 := by
  unfold zsign
  split_ifs <;> norm_num

theorem star_zsign (a : ZMod 2) : star (zsign a) = zsign a := by
  unfold zsign
  split_ifs <;> simp

theorem zsign_mul_zsign_of_ne {a b : ZMod 2} (h : a ≠ b) : zsign a * zsign b = -1 := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp_all [zsign]

/-- The factor by which dephasing with flip probability `q` multiplies the matrix entry
between the basis values `a` and `b` of one qubit: `1` if `a = b`, `1 - 2 q` otherwise. -/
def dephFactor (q : ℝ) (a b : ZMod 2) : ℂ := ((1 - q : ℝ) : ℂ) + (q : ℂ) * (zsign a * zsign b)

theorem dephFactor_self (q : ℝ) (a : ZMod 2) : dephFactor q a a = 1 := by
  rw [dephFactor, zsign_mul_self]
  push_cast
  ring

theorem dephFactor_half_of_ne {a b : ZMod 2} (h : a ≠ b) : dephFactor (1 / 2) a b = 0 := by
  rw [dephFactor, zsign_mul_zsign_of_ne h]
  push_cast
  ring

theorem dephFactor_comm (q : ℝ) (a b : ZMod 2) : dephFactor q a b = dephFactor q b a := by
  rw [dephFactor, dephFactor, mul_comm (zsign a)]

/-- Dephasing of the qubits in `S` with flip probability `q`, on the register `ι → ZMod 2`
together with a reference system `R` that is not touched: the Schur multiplier by the product
of the factors `dephFactor q`. -/
def deph (S : Finset ι) (q : ℝ) (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ :=
  Matrix.of fun x y ↦ ρ x y * ∏ i ∈ S, dephFactor q (x.1 i) (y.1 i)

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
@[simp] theorem deph_apply (S : Finset ι) (q : ℝ)
    (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) (x y : (ι → ZMod 2) × R) :
    deph S q ρ x y = ρ x y * ∏ i ∈ S, dephFactor q (x.1 i) (y.1 i) :=
  rfl

/-- The phase flip of qubit `i`, on the register together with the reference system. -/
def zAt (i : ι) : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ :=
  diagonal fun x ↦ zsign (x.1 i)

theorem zAt_conjTranspose_mul_self (i : ι) : (zAt (R := R) i)ᴴ * zAt i = 1 := by
  rw [zAt, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  simp [star_zsign, zsign_mul_self]

theorem zAt_mul_mul_conjTranspose_apply (i : ι)
    (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) (x y : (ι → ZMod 2) × R) :
    (zAt i * ρ * (zAt i)ᴴ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) x y =
      zsign (x.1 i) * ρ x y * zsign (y.1 i) := by
  simp only [zAt, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, star_zsign]

/-- Dephasing one qubit is the mixture `(1 - q) ρ + q Z ρ Z` (Gottesman, Definition 1.2). -/
theorem deph_singleton (i : ι) (q : ℝ) (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    deph {i} q ρ = ((1 - q : ℝ) : ℂ) • ρ + (q : ℂ) • (zAt i * ρ * (zAt i)ᴴ) := by
  ext x y
  simp only [deph_apply, Finset.prod_singleton, Matrix.add_apply, Matrix.smul_apply,
    zAt_mul_mul_conjTranspose_apply, dephFactor, smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
theorem deph_empty (q : ℝ) (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    deph ∅ q ρ = ρ := by
  ext x y
  simp

omit [Fintype ι] [Fintype R] [DecidableEq R] in
theorem deph_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (q : ℝ)
    (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    deph (insert i S) q ρ = deph S q (deph {i} q ρ) := by
  ext x y
  simp only [deph_apply, Finset.prod_insert hi, Finset.prod_singleton]
  ring

omit [Fintype ι] [Fintype R] [DecidableEq R] in
theorem deph_insert' {i : ι} {S : Finset ι} (hi : i ∉ S) (q : ℝ)
    (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    deph (insert i S) q ρ = deph {i} q (deph S q ρ) := by
  ext x y
  simp only [deph_apply, Finset.prod_insert hi, Finset.prod_singleton]
  ring

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
theorem deph_sub (S : Finset ι) (q : ℝ) (A B : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    deph S q (A - B) = deph S q A - deph S q B := by
  ext x y
  simp [sub_mul]

omit [DecidableEq ι] [Fintype R] in
theorem deph_one (S : Finset ι) (q : ℝ) :
    deph S q (1 : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [dephFactor_self]
  · simp [one_apply_ne h]

omit [DecidableEq R] in
theorem trace_deph (S : Finset ι) (q : ℝ)
    (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) : (deph S q ρ).trace = ρ.trace := by
  simp only [trace, diag, deph_apply, dephFactor_self, Finset.prod_const_one, mul_one]

omit [DecidableEq R] in
/-- Dephasing is its own adjoint for the trace pairing. -/
theorem trace_deph_mul (S : Finset ι) (q : ℝ)
    (A B : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    (deph S q A * B).trace = (A * deph S q B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, deph_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.prod_congr rfl fun i _ ↦ dephFactor_comm q (y.1 i) (x.1 i)]
  ring

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
theorem posSemidef_deph {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset ι)
    {ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ} (hρ : ρ.PosSemidef) :
    (deph S q ρ).PosSemidef := by
  induction S using Finset.induction_on with
  | empty => rwa [deph_empty]
  | @insert i S hi ih =>
    rw [deph_insert' hi, deph_singleton]
    exact posSemidef_mix ih _ hq0 hq1

set_option linter.unusedFintypeInType false in
set_option linter.unusedDecidableInType false in
/-- Dephasing with `q ≤ 1` sends effects to effects. -/
theorem effect_deph {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset ι)
    {O : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ} (hO : O.PosSemidef)
    (hO1 : (1 - O).PosSemidef) : (deph S q O).PosSemidef ∧ (1 - deph S q O).PosSemidef := by
  refine ⟨posSemidef_deph hq0 hq1 S hO, ?_⟩
  rw [← deph_one S q, ← deph_sub]
  exact posSemidef_deph hq0 hq1 S hO1

/-- Dephasing with `0 < q < 1` does not decrease the entropy of a state. -/
theorem stateEntropy_le_deph {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (S : Finset ι)
    {ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : stateEntropy ρ ≤ stateEntropy (deph S q ρ) := by
  induction S using Finset.induction_on with
  | empty => rw [deph_empty]
  | @insert i S hi ih =>
    rw [deph_insert' hi, deph_singleton]
    refine ih.trans (stateEntropy_le_mix (posSemidef_deph hq0.le hq1.le S hρ) ?_
      (zAt_conjTranspose_mul_self i) hq0 hq1)
    rw [trace_deph, hρ1]

omit [Fintype R] [DecidableEq R] in
/-- Complete dephasing of every qubit leaves `∑ₓ |x⟩⟨x| ⊗ ρₓ`, with `ρₓ` the block of `ρ` at the
register value `x`. -/
theorem deph_half_univ (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    deph Finset.univ (1 / 2) ρ = ∑ a : ι → ZMod 2,
      diagonal (Pi.single a 1) ⊗ₖ ρ.submatrix (fun r ↦ (a, r)) (fun r ↦ (a, r)) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  simp only [deph_apply, Matrix.sum_apply, kroneckerMap_apply, submatrix_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [dephFactor_self, Pi.single_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (dephFactor_half_of_ne hi)]
    simp [hxy]

/-- **Telescoping to complete dephasing.** If every single-qubit phase flip moves the
expectation of every effect by at most `η`, then complete dephasing of the qubits in `S` moves it
by at most `|S| η / 2`. -/
theorem abs_re_trace_sub_deph_half_mul_le
    {σ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ} {η : ℝ}
    (h : ∀ i, ∀ O : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ, O.PosSemidef →
      (1 - O).PosSemidef → |((σ - zAt i * σ * (zAt i)ᴴ) * O).trace.re| ≤ η)
    (S : Finset ι) (O : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) (hO : O.PosSemidef)
    (hO1 : (1 - O).PosSemidef) :
    |((σ - deph S (1 / 2) σ) * O).trace.re| ≤ S.card * η / 2 := by
  induction S using Finset.induction_on generalizing O with
  | empty => simp [deph_empty]
  | @insert i S hi ih =>
    have hsplit : σ - deph (insert i S) (1 / 2) σ = (σ - deph S (1 / 2) σ) +
        deph S (1 / 2) (((1 / 2 : ℝ) : ℂ) • (σ - zAt i * σ * (zAt i)ᴴ)) := by
      rw [deph_insert hi, deph_singleton]
      have : ((1 / 2 : ℝ) : ℂ) • (σ - zAt i * σ * (zAt i)ᴴ) =
          σ - (((1 - 1 / 2 : ℝ) : ℂ) • σ + ((1 / 2 : ℝ) : ℂ) • (zAt i * σ * (zAt i)ᴴ)) := by
        rw [smul_sub]
        push_cast
        rw [sub_smul, one_smul]
        abel
      rw [this, deph_sub]
      abel
    obtain ⟨hO', hO1'⟩ := effect_deph (q := 1 / 2) (by norm_num) (by norm_num) S hO hO1
    rw [hsplit, Matrix.add_mul, trace_add, Complex.add_re, trace_deph_mul, Matrix.smul_mul,
      trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Finset.card_insert_of_notMem hi]
    have h1 := ih O hO hO1
    have h2 := h i _ hO' hO1'
    have h3 := abs_add_le ((σ - deph S (1 / 2) σ) * O).trace.re
      (1 / 2 * ((σ - zAt i * σ * (zAt i)ᴴ) * deph S (1 / 2) O).trace.re)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
    rw [Nat.cast_succ]
    linarith

end Register

section Channels

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

theorem map_tensorRight_kronecker {α β : Type} [Fintype α] (K : KrausFamily α β)
    (A : Matrix α α ℂ) (B : Matrix R R ℂ) :
    (K.tensorRight R).map (A ⊗ₖ B) = K.map A ⊗ₖ B := by
  rw [KrausFamily.tensorRight, KrausFamily.map_prod, KrausFamily.map_single, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one]

theorem map_tensorRight_comp {α β γ : Type} [Fintype α] [Fintype β] (K : KrausFamily β γ)
    (L : KrausFamily α β) (ρ : Matrix (α × R) (α × R) ℂ) :
    ((K.comp L).tensorRight R).map ρ = (K.tensorRight R).map ((L.tensorRight R).map ρ) := by
  have h : ((K.comp L).tensorRight R).map = (K.tensorRight R).map ∘ₗ (L.tensorRight R).map := by
    apply Matrix.linearMap_ext_kronecker
    intro x y
    rw [LinearMap.comp_apply, map_tensorRight_kronecker, map_tensorRight_kronecker,
      map_tensorRight_kronecker, KrausFamily.map_comp]
  rw [h, LinearMap.comp_apply]

theorem map_tensorRight_single {α : Type} [Fintype α] (V : Matrix α α ℂ)
    (ρ : Matrix (α × R) (α × R) ℂ) :
    ((KrausFamily.single V).tensorRight R).map ρ =
      (V ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (V ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  have h : ((KrausFamily.single V).tensorRight R).map =
      (KrausFamily.single (V ⊗ₖ (1 : Matrix R R ℂ))).map := by
    apply Matrix.linearMap_ext_kronecker
    intro x y
    rw [map_tensorRight_kronecker, KrausFamily.map_single, KrausFamily.map_single,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [h, KrausFamily.map_single]

private theorem dephasingChannel_op_eq_diagonal (p : ℝ) (c : Fin 2) :
    (dephasingChannel p).op c =
      diagonal fun a ↦ ((√(![1 - p, p] c) : ℝ) : ℂ) * (if c = 0 then 1 else zsign a) := by
  fin_cases c <;> ext a b <;>
    simp [dephasingChannel, KrausFamily.mixture_op, pauliZ, zsign, diagonal_apply, Matrix.one_apply]

/-- **Dephasing of every qubit is a Schur multiplier.** The shared single-qubit dephasing
channel applied to every qubit of the register, next to an untouched reference system,
multiplies the entry between `x` and `y` by `∏ᵢ (1 - 2 p [xᵢ ≠ yᵢ])`. -/
theorem map_tensorRight_pi_dephasingChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    ((KrausFamily.pi fun _ : ι ↦ dephasingChannel p).tensorRight R).map ρ =
      deph Finset.univ p ρ := by
  obtain ⟨g, hg⟩ : ∃ g : Fin 2 → ZMod 2 → ℂ,
      g = fun c a ↦ ((√(![1 - p, p] c) : ℝ) : ℂ) * (if c = 0 then 1 else zsign a) := ⟨_, rfl⟩
  have hop : ∀ j : ι → Fin 2,
      piKron (fun i ↦ (dephasingChannel p).op (j i)) ⊗ₖ (1 : Matrix R R ℂ) =
        diagonal fun x ↦ ∏ i, g (j i) (x.1 i) := by
    intro j
    have hj : ∀ i, (dephasingChannel p).op (j i) = diagonal (g (j i)) := fun i ↦ by
      rw [hg]
      exact dephasingChannel_op_eq_diagonal p (j i)
    rw [show (fun i ↦ (dephasingChannel p).op (j i)) = fun i ↦ diagonal (g (j i)) from
      funext hj, DecoherenceFree.piKron_diagonal, ← diagonal_one, diagonal_kronecker_diagonal]
    simp
  have hsum : ∀ a b : ZMod 2, ∑ c : Fin 2, g c a * star (g c b) = dephFactor p a b := by
    intro a b
    have h1 : ((√(1 - p) : ℝ) : ℂ) * ((√(1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have h2 : ((√p : ℝ) : ℂ) * ((√p : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have e0 : ∀ a, g 0 a = ((√(1 - p) : ℝ) : ℂ) := fun a ↦ by simp [hg]
    have e1 : ∀ a, g 1 a = ((√p : ℝ) : ℂ) * zsign a := fun a ↦ by simp [hg]
    have hs : ∀ r : ℝ, star (r : ℂ) = r := Complex.conj_ofReal
    rw [Fin.sum_univ_two, e0, e0, e1, e1, star_mul', star_zsign, hs, hs, dephFactor]
    linear_combination h1 + zsign a * zsign b * h2
  ext x y
  rw [KrausFamily.map_apply]
  change (∑ c : (ι → Fin 2) × Unit,
      (piKron (fun i ↦ (dephasingChannel p).op (c.1 i)) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (piKron (fun i ↦ (dephasingChannel p).op (c.1 i)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ) x y = _
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, hop,
    Matrix.sum_apply, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply,
    star_prod, deph_apply, ← hsum, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- One time step of the computation: an arbitrary unitary `U` on the register, then the
dephasing channel `dephasingChannel p` on every qubit (arXiv:1301.1995, The Model: perfect
gates, arbitrary many-qubit unitaries between the layers of noise). -/
noncomputable def stepChannel (p : ℝ) (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    KrausFamily (ι → ZMod 2) (ι → ZMod 2) :=
  (KrausFamily.pi fun _ : ι ↦ dephasingChannel p).comp (KrausFamily.single U)

/-- The channel of the first `t` time steps, with the unitary `U s` at step `s`. -/
noncomputable def runChannel (p : ℝ) (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    ℕ → KrausFamily (ι → ZMod 2) (ι → ZMod 2)
  | 0 => KrausFamily.single 1
  | t + 1 => (stepChannel p (U t)).comp (runChannel p U t)

theorem runChannel_succ (p : ℝ) (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (t : ℕ) :
    runChannel p U (t + 1) = (stepChannel p (U t)).comp (runChannel p U t) :=
  rfl

theorem isTP_stepChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ} (hU : U ∈ unitaryGroup (ι → ZMod 2) ℂ) :
    (stepChannel p U).IsTP :=
  (KrausFamily.isTP_pi fun _ ↦ isTP_dephasingChannel hp0 hp1).comp
    (KrausFamily.isUnitary_single hU).isTP

theorem isTP_runChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : ∀ t, U t ∈ unitaryGroup (ι → ZMod 2) ℂ) : ∀ t, (runChannel p U t).IsTP
  | 0 => (KrausFamily.isUnitary_single (one_mem _)).isTP
  | t + 1 => (isTP_stepChannel hp0 hp1 (hU t)).comp (isTP_runChannel hp0 hp1 hU t)

theorem map_tensorRight_stepChannel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ) :
    ((stepChannel p U).tensorRight R).map ρ =
      deph Finset.univ p ((U ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (U ⊗ₖ (1 : Matrix R R ℂ))ᴴ) := by
  rw [stepChannel, map_tensorRight_comp, map_tensorRight_single,
    map_tensorRight_pi_dephasingChannel hp0 hp1]

/-- The steps from `s` to `s + k` are one trace-preserving channel on the register. -/
theorem exists_map_tensorRight_runChannel_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hU : ∀ t, U t ∈ unitaryGroup (ι → ZMod 2) ℂ) (s k : ℕ) :
    ∃ Ψ : KrausFamily (ι → ZMod 2) (ι → ZMod 2), Ψ.IsTP ∧
      ∀ ρ : Matrix ((ι → ZMod 2) × R) ((ι → ZMod 2) × R) ℂ,
        ((runChannel p U (s + k)).tensorRight R).map ρ =
          (Ψ.tensorRight R).map (((runChannel p U s).tensorRight R).map ρ) := by
  induction k with
  | zero =>
    refine ⟨KrausFamily.single 1, (KrausFamily.isUnitary_single (one_mem _)).isTP,
      fun ρ ↦ ?_⟩
    rw [map_tensorRight_single, one_kronecker_one, Matrix.one_mul, conjTranspose_one,
      Matrix.mul_one, Nat.add_zero]
  | succ k ih =>
    obtain ⟨Ψ, hΨ, hmap⟩ := ih
    refine ⟨(stepChannel p (U (s + k))).comp Ψ, (isTP_stepChannel hp0 hp1 (hU _)).comp hΨ,
      fun ρ ↦ ?_⟩
    rw [← Nat.add_assoc, runChannel_succ, map_tensorRight_comp, hmap, map_tensorRight_comp]

/-- The adjoint of a trace-preserving family sends effects to effects. -/
theorem effect_adjoint_map {α β : Type} [Finite α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {K : KrausFamily α β} (hK : K.IsTP) {O : Matrix β β ℂ}
    (hO : O.PosSemidef) (hO1 : (1 - O).PosSemidef) :
    (K.adjoint.map O).PosSemidef ∧ (1 - K.adjoint.map O).PosSemidef := by
  have h1 : K.adjoint.map 1 = 1 := by
    rw [KrausFamily.map_apply]
    change ∑ i : K.Index, (K.op i)ᴴ * 1 * ((K.op i)ᴴ)ᴴ = 1
    simp only [Matrix.mul_one, conjTranspose_conjTranspose]
    exact KrausFamily.isTP_iff_effect_eq_one.mp hK
  refine ⟨K.adjoint.map_posSemidef hO, ?_⟩
  rw [← h1, ← map_sub]
  exact K.adjoint.map_posSemidef hO1

end Channels

section Storage

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A dephasing computer without fresh qubits cannot store a qubit for long**
(Gottesman L14851–14852, stated there without proof; arXiv:1301.1995, Main Theorem, item 2,
and the impossibility theorem of its section on the dephasing channel).

The computer is the register `ι → ZMod 2` of `n = card ι` qubits, next to a perfect reference
qubit. At each time step `t` an arbitrary unitary `U t` acts on the register and every qubit
then undergoes the dephasing channel with flip probability `0 < p < 1`; no fresh qubits are
supplied and there is no other control (`runChannel`). For every initial state `ρ₀` of the
register and the reference, every final decoding channel `D` from the register to one qubit and
every `ε > 0`, once `3 n² (n + 1) log 2 < p (1 - p) ε² T` the decoded qubit has overlap at most
`1 / 2 + ε` with the maximally entangled state with the reference: its overlap with a
separable state is at most `1 / 2`.

The source's notion of computation, storing one unknown qubit, is used; the source states the
bound as closeness to a separable state in the Hilbert–Schmidt norm, while here every effect is
bounded, and the constant is larger. -/
theorem maxEntangledOverlap_le_of_dephasing {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup (ι → ZMod 2) ℂ)
    {ρ₀ : Matrix ((ι → ZMod 2) × Fin 2) ((ι → ZMod 2) × Fin 2) ℂ} (hρ₀ : ρ₀.PosSemidef)
    (hρ₀1 : ρ₀.trace = 1) {D : KrausFamily (ι → ZMod 2) (Fin 2)} (hD : D.IsTP) {T : ℕ}
    (hT : 3 * (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι + 1) * Real.log 2) <
      p * (1 - p) * ε ^ 2 * T) :
    maxEntangledOverlap 2 (((D.comp (runChannel p U T)).tensorRight (Fin 2)).map ρ₀) ≤
      1 / 2 + ε := by
  have hp0' := hp0.le
  have hp1' := hp1.le
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hn0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : 0 ≤ ((Fintype.card ι : ℝ) + 1) * Real.log 2 :=
    mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  have hT0 : (0 : ℝ) < T := by
    rcases (Nat.cast_nonneg T : (0 : ℝ) ≤ T).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hT
      exact absurd hT (not_lt.mpr (mul_nonneg (by positivity) hL0))
  -- the states along the run
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → Matrix ((ι → ZMod 2) × Fin 2) ((ι → ZMod 2) × Fin 2) ℂ,
      ∀ t, ρ t = ((runChannel p U t).tensorRight (Fin 2)).map ρ₀ := ⟨_, fun _ ↦ rfl⟩
  have hρ : ∀ t, (ρ t).PosSemidef ∧ (ρ t).trace = 1 := fun t ↦ by
    rw [hρdef]
    exact ⟨KrausFamily.map_posSemidef _ hρ₀, by
      rw [KrausFamily.trace_map ((isTP_runChannel hp0' hp1' hU t).tensorRight _), hρ₀1]⟩
  have hW : ∀ t, (U t ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (U t ⊗ₖ 1) = 1 := fun t ↦ by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp (hU t), one_kronecker_one]
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → Matrix ((ι → ZMod 2) × Fin 2) ((ι → ZMod 2) × Fin 2) ℂ,
      ∀ t, σ t = (U t ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ t * (U t ⊗ₖ 1)ᴴ :=
    ⟨_, fun _ ↦ rfl⟩
  have hσ : ∀ t, (σ t).PosSemidef ∧ (σ t).trace = 1 := fun t ↦ by
    rw [hσdef]
    exact ⟨(hρ t).1.mul_mul_conjTranspose_same _, by
      rw [trace_mul_cycle, hW, Matrix.one_mul, (hρ t).2]⟩
  have hstep : ∀ t, ρ (t + 1) = deph Finset.univ p (σ t) := fun t ↦ by
    rw [hρdef, hσdef, hρdef, runChannel_succ, map_tensorRight_comp,
      map_tensorRight_stepChannel hp0' hp1']
  have hSσ : ∀ t, stateEntropy (σ t) = stateEntropy (ρ t) := fun t ↦ by
    rw [hσdef]
    exact EntropyFresh.stateEntropy_unitary_conj (hW t) (hρ t).1.isHermitian
  -- some step gains little entropy
  have hsum : ∑ t ∈ Finset.range T, (stateEntropy (ρ (t + 1)) - stateEntropy (ρ t)) ≤
      ∑ _t ∈ Finset.range T, ((Fintype.card ι : ℝ) + 1) * Real.log 2 / T := by
    rw [Finset.sum_range_sub (fun t ↦ stateEntropy (ρ t)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hT0.ne']
    have h1 := EntropyFresh.stateEntropy_nonneg (hρ 0).1 (hρ 0).2
    have h2 : stateEntropy (ρ T) ≤ ((Fintype.card ι : ℝ) + 1) * Real.log 2 := by
      rw [stateEntropy_eq (hρ T).1.isHermitian]
      refine (Entropy.vonNeumannEntropy_le_log_card (hρ T).1 (hρ T).2).trans_eq ?_
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      ring
    linarith
  obtain ⟨t, ht, hgt⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr (by exact_mod_cast hT0.ne')) hsum
  -- at step `t`, every phase flip moves every effect little
  have hflip : ∀ i, ∀ O : Matrix ((ι → ZMod 2) × Fin 2) ((ι → ZMod 2) × Fin 2) ℂ,
      O.PosSemidef → (1 - O).PosSemidef → |((σ t - zAt i * σ t * (zAt i)ᴴ) * O).trace.re| ≤
        √(12 * (((Fintype.card ι : ℝ) + 1) * Real.log 2) / (T * (p * (1 - p)))) := by
    intro i O hO hO1
    apply Real.abs_le_sqrt
    have hgain := sq_re_trace_mul_le_entropy_gain (hσ t).1 (hσ t).2
      (zAt_conjTranspose_mul_self i) hp0 hp1 hO hO1
    rw [← deph_singleton] at hgain
    have hmono : stateEntropy (deph {i} p (σ t)) ≤ stateEntropy (ρ (t + 1)) := by
      rw [hstep, ← Finset.insert_erase (Finset.mem_univ i),
        deph_insert (Finset.notMem_erase i _)]
      exact stateEntropy_le_deph hp0 hp1 _ (posSemidef_deph hp0' hp1' _ (hσ t).1)
        (by rw [trace_deph, (hσ t).2])
    rw [← hSσ t, le_div_iff₀ hT0] at hgt
    rw [le_div_iff₀ (mul_pos hT0 hpq)]
    linarith [mul_le_mul_of_nonneg_right hgain hT0.le,
      mul_le_mul_of_nonneg_right hmono hT0.le]
  have hclose := abs_re_trace_sub_deph_half_mul_le hflip Finset.univ
  rw [Finset.card_univ] at hclose
  have hηε : (Fintype.card ι : ℝ) *
      √(12 * (((Fintype.card ι : ℝ) + 1) * Real.log 2) / (T * (p * (1 - p)))) / 2 ≤ ε := by
    have hy0 : 0 ≤ 12 * (((Fintype.card ι : ℝ) + 1) * Real.log 2) / (T * (p * (1 - p))) := by
      positivity
    have hsq : ((Fintype.card ι : ℝ) *
        √(12 * (((Fintype.card ι : ℝ) + 1) * Real.log 2) / (T * (p * (1 - p))))) ^ 2 ≤
          (2 * ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hy0, mul_div_assoc', div_le_iff₀ (mul_pos hT0 hpq)]
      linarith
    linarith [le_of_sq_le_sq hsq (by linarith)]
  -- the rest of the run and the decoding form one trace-preserving channel `Φ`
  obtain ⟨Ψ, hΨ, hΨmap⟩ := exists_map_tensorRight_runChannel_add (R := Fin 2) hp0' hp1' hU
    (t + 1) (T - (t + 1))
  set Φ := (D.comp Ψ).comp (KrausFamily.pi fun _ : ι ↦ dephasingChannel p) with hΦdef
  have hΦ : Φ.IsTP := (hD.comp hΨ).comp (KrausFamily.isTP_pi fun _ ↦
    isTP_dephasingChannel hp0' hp1')
  have hfinal : ((D.comp (runChannel p U T)).tensorRight (Fin 2)).map ρ₀ =
      (Φ.tensorRight (Fin 2)).map (σ t) := by
    have hTt : T = t + 1 + (T - (t + 1)) := by
      have := Finset.mem_range.mp ht
      omega
    rw [map_tensorRight_comp, hTt, hΨmap, ← hρdef, hstep, hΦdef, map_tensorRight_comp,
      map_tensorRight_comp, map_tensorRight_pi_dephasingChannel hp0' hp1']
  -- the comparison state is separable with the reference
  have hωsep : ((Φ.tensorRight (Fin 2)).map (deph Finset.univ (1 / 2) (σ t))).IsSeparable := by
    refine ⟨ι → ZMod 2, inferInstance, fun a ↦ Φ.map (diagonal (Pi.single a 1)),
      fun a ↦ (σ t).submatrix (fun r ↦ (a, r)) (fun r ↦ (a, r)), fun a ↦ ⟨?_, ?_⟩, ?_⟩
    · exact Φ.map_posSemidef (PosSemidef.diagonal (Pi.single_nonneg.mpr zero_le_one))
    · exact (hσ t).1.submatrix _
    · rw [deph_half_univ, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ map_tensorRight_kronecker _ _ _
  have hω1 : ((Φ.tensorRight (Fin 2)).map (deph Finset.univ (1 / 2) (σ t))).trace = 1 := by
    rw [KrausFamily.trace_map (hΦ.tensorRight _), trace_deph, (hσ t).2]
  have hωle : maxEntangledOverlap 2
      ((Φ.tensorRight (Fin 2)).map (deph Finset.univ (1 / 2) (σ t))) ≤ 1 / 2 := by
    simpa using maxEntangledOverlap_le_one_div_of_isPPT (by norm_num) hωsep.isPPT hω1
  -- effects pass back through `Φ`
  obtain ⟨hE, hE1⟩ := effect_adjoint_map (hΦ.tensorRight (Fin 2)) (omegaProj_posSemidef 2)
    (one_sub_omegaProj_posSemidef 2)
  have hdiff := hclose _ hE hE1
  rw [hfinal]
  have hkey : maxEntangledOverlap 2 ((Φ.tensorRight (Fin 2)).map (σ t)) -
      maxEntangledOverlap 2 ((Φ.tensorRight (Fin 2)).map (deph Finset.univ (1 / 2) (σ t))) =
        ((σ t - deph Finset.univ (1 / 2) (σ t)) *
          (Φ.tensorRight (Fin 2)).adjoint.map (omegaProj 2)).trace.re := by
    rw [maxEntangledOverlap_def, maxEntangledOverlap_def, ← Complex.sub_re, ← trace_sub,
      ← Matrix.mul_sub, ← map_sub, trace_mul_comm (omegaProj 2), KrausFamily.trace_map_mul]
  have := (abs_le.mp hdiff).2
  linarith

/-- **Polynomial overhead is necessary** (Gottesman L14851–14852; arXiv:1301.1995, Main
Theorem, item 2). If a dephasing computer of `n` qubits without fresh qubits, as in
`maxEntangledOverlap_le_of_dephasing`, stores a qubit for `T` steps with overlap above
`1 / 2 + ε` with the maximally entangled state with a reference, then
`p (1 - p) ε² T ≤ 3 n² (n + 1) log 2`: the number of physical qubits grows at least like the cube
root of the storage time. -/
theorem le_of_lt_maxEntangledOverlap {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε)
    (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (hU : ∀ t, U t ∈ unitaryGroup (ι → ZMod 2) ℂ)
    {ρ₀ : Matrix ((ι → ZMod 2) × Fin 2) ((ι → ZMod 2) × Fin 2) ℂ} (hρ₀ : ρ₀.PosSemidef)
    (hρ₀1 : ρ₀.trace = 1) {D : KrausFamily (ι → ZMod 2) (Fin 2)} (hD : D.IsTP) {T : ℕ}
    (hstore : 1 / 2 + ε <
      maxEntangledOverlap 2 (((D.comp (runChannel p U T)).tensorRight (Fin 2)).map ρ₀)) :
    p * (1 - p) * ε ^ 2 * T ≤
      3 * (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι + 1) * Real.log 2) := by
  by_contra h
  exact (maxEntangledOverlap_le_of_dephasing hp0 hp1 hε U hU hρ₀ hρ₀1 hD
    (lt_of_not_ge h)).not_gt hstore

/-- **The number of qubits is at least the cube root of the storage time** (Gottesman
L14851–14852; arXiv:1301.1995, Main Theorem, item 2: no storage for more than `O(n³)` steps).
Under the hypotheses of `le_of_lt_maxEntangledOverlap`, `p (1 - p) ε² T ≤ 6 log 2 · n³`, so the
overhead `n` of storing one qubit for `T` steps is at least polynomial in `T`, and not
polylogarithmic. -/
theorem le_card_pow_three_of_lt_maxEntangledOverlap {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (U : ℕ → Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    (hU : ∀ t, U t ∈ unitaryGroup (ι → ZMod 2) ℂ)
    {ρ₀ : Matrix ((ι → ZMod 2) × Fin 2) ((ι → ZMod 2) × Fin 2) ℂ} (hρ₀ : ρ₀.PosSemidef)
    (hρ₀1 : ρ₀.trace = 1) {D : KrausFamily (ι → ZMod 2) (Fin 2)} (hD : D.IsTP) {T : ℕ}
    (hstore : 1 / 2 + ε <
      maxEntangledOverlap 2 (((D.comp (runChannel p U T)).tensorRight (Fin 2)).map ρ₀)) :
    p * (1 - p) * ε ^ 2 * T ≤ 6 * Real.log 2 * (Fintype.card ι : ℝ) ^ 3 := by
  have h := le_of_lt_maxEntangledOverlap hp0 hp1 hε U hU hρ₀ hρ₀1 hD hstore
  have hn : (Fintype.card ι : ℝ) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
    · simp [h0]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr h0) (by norm_num)
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  linarith [mul_le_mul_of_nonneg_left hn hl]

end Storage

end DephasingStorageBGH
