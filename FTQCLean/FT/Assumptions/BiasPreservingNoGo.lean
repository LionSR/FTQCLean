/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# No bias-preserving continuous evolution of qubits reaches a non-diagonal gate

Noise dominated by dephasing stays dephasing through a gate `U` when `U Z_j U†` is again a
`Z`-type operator for every qubit `j`. Aliferis and Preskill (arXiv:0710.1301, p. 1) observed that
this must hold not only for the gate but during its execution, and that it fails for a
`CNOT`; Guillaud and Mirrahimi (arXiv:1904.09474, Appendix A, Definition 1, Lemma 1 and Theorem 1)
proved for two qubits that the identity component of the group of unitaries `U` with
`U Z_j U† ∈ span{Z₁, Z₂, Z₁Z₂}` consists of diagonal unitaries, so that "CNOT cannot be continuously
obtained from identity in a bias preserving process". They assert the same for the Toffoli gate
and for qudits without proof.

This file proves the statement for `n` qubits and every non-diagonal gate, with an elementary
proof (no Lie theory). We found it neither stated nor proved in the literature (a search of the
follow-ups of Guillaud–Mirrahimi to 2026; several restate the `CNOT` result for qudits or the
Toffoli gate without proof, e.g. Cong et al., arXiv:2105.13501). Its first step, that a unitary
preserving `Z` bias is a permutation matrix times a diagonal unitary, is Theorem 2.1 of Roy,
Kolhe, Lalitha and Kashyap (arXiv:2510.07532). The statement: if `U : [0, 1] → U(2ⁿ)` is
continuous, `U 0 = 1`, and `U t Z_j U t†` is diagonal for all `t` and `j`, then every `U t` is
diagonal (`isDiag_of_path`). The hypothesis is weaker than that of Guillaud and Mirrahimi: the
`Z`-type operators (the span of the `Z`-strings, identity included) are exactly the diagonal
matrices.

The library also proves the two-qubit case in the form of Gottesman's p. 301
(`PhaseCodeGates.no_biasPreserving_cnot`: along any continuous path from `I` to `CNOT` some
phase fault on the target has a non-diagonal effective error) and the bias preservation of the
diagonal `CZ` path (`PhaseCodeGates.cz_biasPreserving`). This file gives the `n`-qubit statement
for every non-diagonal gate, with the hypothesis on all the `Z_j` at once.

## Proof

* A unitary `V` with `V Z_j V†` diagonal for every `j` has at most one nonzero entry in each row:
  from `V Z_j = (V Z_j V†) V`, a nonzero entry `V a x` forces `z_j(x) = (V Z_j V†) a a` for every
  `j`, and the signs `z_j(x)` determine `x`. As the rows of `V` are unit vectors, every entry has
  modulus `0` or `1` (`norm_entry_eq_zero_or_one`).
* Along a continuous path the modulus of each entry is continuous with values in `{0, 1}`, hence
  constant by the intermediate value theorem; at `t = 0` it is that of the identity.

## Main statements

* `BiasNoGo.isDiag_of_path`: the theorem above.
* `BiasNoGo.not_path_cnot`, `BiasNoGo.not_path_toffoli`: no such path ends at `CNOT` (two
  qubits) or at the Toffoli gate (three qubits).

## Scope

The model is that of Guillaud and Mirrahimi: the time-ordered evolution `U t` of the gate, and a
`Z` error inserted at time `t` propagated to the end by `U 1 U(t)⁻¹`; since the bias-preserving
unitaries form a group (Lemma 1 there), the condition on `U t` is equivalent to that on
`U 1 U(t)⁻¹`. Only two-level systems are covered: for cat qubits and other multi-level encodings
the space of the "qubit" is not invariant, and bias-preserving `CNOT`s exist (Puri et al.,
arXiv:1905.00450).
-/

open Matrix

namespace BiasNoGo

variable {n : ℕ}

/-- The computational basis of `n` qubits. -/
abbrev Q (n : ℕ) : Type := Fin n → Bool

/-- The sign of `Z_j` on a basis state. -/
def zs (j : Fin n) (x : Q n) : ℂ := if x j then -1 else 1

/-- The operator `Z_j` on `n` qubits. -/
def Zop (j : Fin n) : Matrix (Q n) (Q n) ℂ := diagonal (zs j)

theorem zs_inj {x y : Q n} (h : ∀ j, zs j x = zs j y) : x = y := by
  funext j
  have := h j
  unfold zs at this
  cases hx : x j <;> cases hy : y j <;> simp_all <;> norm_num at this

/-- **Each row has at most one nonzero entry.** -/
theorem eq_of_entry_ne_zero {V : Matrix (Q n) (Q n) ℂ} (hV : V ∈ unitaryGroup (Q n) ℂ)
    (hZ : ∀ j, (V * Zop j * star V).IsDiag) {a x y : Q n} (hx : V a x ≠ 0) (hy : V a y ≠ 0) :
    x = y := by
  have hVV : star V * V = 1 := (mem_unitaryGroup_iff').mp hV
  refine zs_inj fun j => ?_
  set D := V * Zop j * star V
  have hDV : D * V = V * Zop j := by
    simp only [D, Matrix.mul_assoc, hVV, Matrix.mul_one]
  have key : ∀ w, V a w * zs j w = D a a * V a w := by
    intro w
    have := congrFun (congrFun hDV a) w
    rw [Matrix.mul_apply, Matrix.mul_apply] at this
    rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [show D a b = 0 from hZ j (Ne.symm hb), zero_mul])
      (by simp)] at this
    rw [Finset.sum_eq_single w (fun b _ hb => by simp [Zop, diagonal_apply_ne _ hb])
      (by simp)] at this
    simpa [Zop] using this.symm
  have h1 := key x
  have h2 := key y
  rw [mul_comm (D a a)] at h1 h2
  rw [mul_left_cancel₀ hx h1, mul_left_cancel₀ hy h2]

/-- **The entries of a bias-preserving unitary have modulus `0` or `1`.** -/
theorem norm_entry_eq_zero_or_one {V : Matrix (Q n) (Q n) ℂ} (hV : V ∈ unitaryGroup (Q n) ℂ)
    (hZ : ∀ j, (V * Zop j * star V).IsDiag) (a x : Q n) : ‖V a x‖ = 0 ∨ ‖V a x‖ = 1 := by
  by_cases hx : V a x = 0
  · left; simp [hx]
  right
  have hrow : ∑ y, V a y * star (V a y) = 1 := by
    have := congrFun (congrFun ((mem_unitaryGroup_iff).mp hV) a) a
    simpa [Matrix.mul_apply] using this
  rw [Finset.sum_eq_single x (fun y _ hy => by
    by_contra hne
    have hy0 : V a y ≠ 0 := fun h0 => hne (by simp [h0])
    exact hy (eq_of_entry_ne_zero hV hZ hy0 hx)) (by simp)] at hrow
  rw [Complex.star_def, Complex.mul_conj'] at hrow
  have h2 : ‖V a x‖ ^ 2 = 1 := by exact_mod_cast hrow
  have h0 : 0 ≤ ‖V a x‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖V a x‖ - 1), sq_nonneg (‖V a x‖ + 1)]

/-- **No bias-preserving continuous evolution of `n` qubits leaves the diagonal unitaries.** If
`U : [0, 1] → U(2ⁿ)` is continuous with `U 0 = 1`, and `U t Z_j U t†` is diagonal for every `t`
and every qubit `j`, then every `U t` is diagonal. This is Theorem 1 of Guillaud–Mirrahimi
(arXiv:1904.09474, Appendix A) for `n` qubits, with the weaker hypothesis "diagonal" in place of
"in `span{Z₁, Z₂, Z₁Z₂}`". -/
theorem isDiag_of_path (U : unitInterval → Matrix (Q n) (Q n) ℂ) (hU : Continuous U)
    (hunit : ∀ t, U t ∈ unitaryGroup (Q n) ℂ) (h0 : U 0 = 1)
    (hZ : ∀ t j, (U t * Zop j * star (U t)).IsDiag) (t : unitInterval) : (U t).IsDiag := by
  intro a x hax
  have hf : Continuous fun s => ‖U s a x‖ :=
    continuous_norm.comp ((continuous_apply x).comp ((continuous_apply a).comp hU))
  by_contra hne
  have h1 : ‖U t a x‖ = 1 :=
    (norm_entry_eq_zero_or_one (hunit t) (hZ t) a x).resolve_left (by simpa using hne)
  have hzero : ‖U 0 a x‖ = 0 := by rw [h0]; simp [one_apply_ne hax]
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hf
    (show (1 / 2 : ℝ) ∈ Set.Icc ‖U 0 a x‖ ‖U t a x‖ by rw [hzero, h1]; constructor <;> norm_num)
  rcases norm_entry_eq_zero_or_one (hunit s) (hZ s) a x with h | h <;>
    · simp only at hs; rw [h] at hs; norm_num at hs

/-- The `CNOT` gate on two qubits, control `0`, target `1`. -/
def cnot : Matrix (Q 2) (Q 2) ℂ :=
  fun a x => if a = ![x 0, xor (x 0) (x 1)] then 1 else 0

/-- The Toffoli gate on three qubits, controls `0`, `1`, target `2`. -/
def toffoli : Matrix (Q 3) (Q 3) ℂ :=
  fun a x => if a = ![x 0, x 1, xor (x 0 && x 1) (x 2)] then 1 else 0

theorem not_isDiag_cnot : ¬ cnot.IsDiag := by
  intro h
  have := h (show (![true, true] : Q 2) ≠ ![true, false] by decide)
  revert this
  simp [cnot]

theorem not_isDiag_toffoli : ¬ toffoli.IsDiag := by
  intro h
  have := h (show (![true, true, true] : Q 3) ≠ ![true, true, false] by decide)
  revert this
  simp [toffoli]

/-- **No bias-preserving continuous evolution of two qubits implements `CNOT`**
(Guillaud–Mirrahimi, arXiv:1904.09474, Appendix A, Theorem 1). -/
theorem not_path_cnot (U : unitInterval → Matrix (Q 2) (Q 2) ℂ) (hU : Continuous U)
    (hunit : ∀ t, U t ∈ unitaryGroup (Q 2) ℂ) (h0 : U 0 = 1)
    (hZ : ∀ t j, (U t * Zop j * star (U t)).IsDiag) : U 1 ≠ cnot := fun h1 =>
  not_isDiag_cnot (h1 ▸ isDiag_of_path U hU hunit h0 hZ 1)

/-- **No bias-preserving continuous evolution of three qubits implements the Toffoli gate**
(asserted without proof by Guillaud–Mirrahimi, arXiv:1904.09474, Section I and Appendix A). -/
theorem not_path_toffoli (U : unitInterval → Matrix (Q 3) (Q 3) ℂ) (hU : Continuous U)
    (hunit : ∀ t, U t ∈ unitaryGroup (Q 3) ℂ) (h0 : U 0 = 1)
    (hZ : ∀ t j, (U t * Zop j * star (U t)).IsDiag) : U 1 ≠ toffoli := fun h1 =>
  not_isDiag_toffoli (h1 ▸ isDiag_of_path U hU hunit h0 hZ 1)

end BiasNoGo
