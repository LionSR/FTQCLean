/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.FinTwo
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import FTQCLean.Binary.F2

/-!
# Measurement-based quantum computation on a one-dimensional cluster state

Gottesman's Chapter 20 ("Graph states", only titled in the 2026 draft). A one-dimensional
cluster state is the graph state of a path (`StabCode.ofGraph` in
`FTQCLean.Stabilizer.Measurement.GraphState`); measuring its qubits one after the other in bases of
the `X`-`Y` plane performs a single-qubit computation on the input carried by its first qubit
(Raussendorf and Briegel's one-way quantum computer). The elementary step is *one-bit
teleportation*: entangle the input `ψ` with a fresh `|+⟩` by a controlled-`Z` gate and measure the
first qubit in the basis `(|0⟩ ± e^{iθ} |1⟩) / √2`; with outcome `s` the second qubit is left in
`X^s H R_z(θ) ψ`, every outcome having probability `1 / 2` (`MBQC.teleStep_eq`,
`MBQC.normSq2_teleStep`). Measuring a chain implements `X^{s_n} H R_z(θ_n) ⋯ X^{s_1} H R_z(θ_1)`
(`MBQC.teleChain_eq`, `MBQC.normSq2_teleChain`). The Pauli byproducts `X^s` are propagated
forward: `R_z(θ) X = e^{-iθ} X R_z(-θ)`, `H X = Z H`, `H Z = X H` (`MBQC.rz_mul_pauliX`,
`MBQC.hadamard_mul_pauliX`, `MBQC.hadamard_mul_pauliZ`), so measuring at the adapted angle
`(-1)^a θ`, where `X^a Z^b` is the byproduct accumulated so far, implements the desired step
with the new byproduct `X^{s ⊕ b} Z^a` (`MBQC.step_byproduct`). The adaptive protocol
(`MBQC.adaptiveAngles`, `MBQC.byproduct`) thus implements `H R_z(θ_n) ⋯ H R_z(θ_1)` exactly, up to
a Pauli operator known from the outcomes and a global phase, for every sequence of outcomes
(`MBQC.teleChain_adaptive`). With `H R_z(β) H = R_x(β)` this gives all Euler rotations
`R_z(γ) R_x(β) R_z(α)`.

Sources: R. Raussendorf and H. J. Briegel, *A one-way quantum computer*, Phys. Rev. Lett. 86,
5188 (2001); R. Raussendorf, D. E. Browne and H. J. Briegel, *Measurement-based quantum
computation on cluster states*, Phys. Rev. A 68, 022312 (2003); M. A. Nielsen, *Cluster-state
quantum computation*, Rep. Math. Phys. 57, 147 (2006); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (2026 draft), Chapter 20 (titled only).

## Main definitions

* `MBQC.hadamard`, `FinTwo.pauliX`, `FinTwo.pauliZ`, `MBQC.rz`, `MBQC.cz`, `MBQC.plus`,
  `MBQC.measVec`: gates, states and measurement bases.
* `MBQC.teleStep`, `MBQC.teleChain`: measuring a chain.
* `MBQC.adaptiveAngles`, `MBQC.byproduct`, `MBQC.idealOp`: the adaptive protocol.

## Main statements

* `MBQC.teleStep_eq`, `MBQC.normSq2_teleStep`: one-bit teleportation.
* `MBQC.teleChain_eq`, `MBQC.normSq2_teleChain`: a chain of measurements.
* `MBQC.step_byproduct`, `MBQC.chainOp_adaptiveAngles`, `MBQC.teleChain_adaptive`: propagation of
  the byproducts and the adaptive protocol.

## Not formalized

The identification of the chain of one-bit teleportations with measurements of the full
`n`-qubit cluster state (the controlled-`Z` gates on later qubits commute with the measurements of
earlier ones), two-qubit gates on two-dimensional cluster states, the Euler decomposition of an
arbitrary single-qubit unitary, and the fault-tolerance of measurement-based computation
(Raussendorf, Harrington and Goyal).
-/

open Matrix Complex

namespace MBQC

/-- `1 / √2`. -/
noncomputable def s2 : ℂ := ((√2 : ℝ) : ℂ)⁻¹

theorem star_s2 : star s2 = s2 := by
  simp [s2, Complex.conj_ofReal]

theorem s2_mul_s2 : s2 * s2 = 1 / 2 := by
  have h : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [s2, ← mul_inv, h, one_div]

theorem normSq_s2 : Complex.normSq s2 = 1 / 2 := by
  have h := congrArg Complex.re s2_mul_s2
  rw [show s2 * s2 = s2 * star s2 by rw [star_s2], RCLike.star_def, Complex.mul_conj] at h
  simpa using h

/-! ## Single-qubit gates -/

/-- The Hadamard gate. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ := !![s2, s2; s2, -s2]

/-- The rotation about the `Z` axis, `diag (1, e^{-iθ})` (up to a global phase,
`exp (-i θ Z / 2)`). -/
noncomputable def rz (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.exp (-(θ * I))]

/-- `X ^ s`. -/
def xPow (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if s then FinTwo.pauliX else 1

/-- `Z ^ s`. -/
def zPow (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if s then FinTwo.pauliZ else 1

theorem hadamard_mul_pauliX : hadamard * FinTwo.pauliX = FinTwo.pauliZ * hadamard := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard, FinTwo.pauliX_eq,
    FinTwo.pauliZ_eq]

theorem hadamard_mul_pauliZ : hadamard * FinTwo.pauliZ = FinTwo.pauliX * hadamard := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard, FinTwo.pauliX_eq,
    FinTwo.pauliZ_eq]

/-- Commuting `X` through a `Z` rotation flips the angle, at the price of a global phase. -/
theorem rz_mul_pauliX (θ : ℝ) :
    rz θ * FinTwo.pauliX = Complex.exp (-(θ * I)) • (FinTwo.pauliX * rz (-θ)) := by
  have h : Complex.exp (-(θ * I)) * Complex.exp (θ * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rz, FinTwo.pauliX_eq, h]

theorem rz_mul_pauliZ (θ : ℝ) : rz θ * FinTwo.pauliZ = FinTwo.pauliZ * rz θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rz, FinTwo.pauliZ_eq]

theorem pauliZ_mul_pauliX : FinTwo.pauliZ * FinTwo.pauliX =
    (-1 : ℂ) • (FinTwo.pauliX * FinTwo.pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [FinTwo.pauliX_eq, FinTwo.pauliZ_eq]

theorem hadamard_mul_xPow (a : Bool) : hadamard * xPow a = zPow a * hadamard := by
  cases a
  · simp [xPow, zPow]
  · simpa [xPow, zPow] using hadamard_mul_pauliX

theorem hadamard_mul_zPow (a : Bool) : hadamard * zPow a = xPow a * hadamard := by
  cases a
  · simp [xPow, zPow]
  · simpa [xPow, zPow] using hadamard_mul_pauliZ

theorem rz_mul_zPow (θ : ℝ) (b : Bool) : rz θ * zPow b = zPow b * rz θ := by
  cases b
  · simp [zPow]
  · simpa [zPow] using rz_mul_pauliZ θ

theorem rz_mul_xPow (θ : ℝ) (a : Bool) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ rz θ * xPow a = c • (xPow a * rz (F2.boolSign ℝ a * θ)) := by
  cases a
  · exact ⟨1, by simp, by simp [xPow, F2.boolSign]⟩
  · refine ⟨Complex.exp (-(θ * I)), ?_, ?_⟩
    · rw [Complex.norm_exp]; simp
    · simpa [xPow, F2.boolSign] using rz_mul_pauliX θ

theorem zPow_mul_xPow (a b : Bool) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ zPow a * xPow b = c • (xPow b * zPow a) := by
  cases a <;> cases b
  · exact ⟨1, by simp, by simp [xPow, zPow]⟩
  · exact ⟨1, by simp, by simp [xPow, zPow]⟩
  · exact ⟨1, by simp, by simp [xPow, zPow]⟩
  · exact ⟨-1, by simp, by simpa [xPow, zPow] using pauliZ_mul_pauliX⟩

theorem xPow_mul_xPow (a b : Bool) : xPow a * xPow b = xPow (xor a b) := by
  have hXX : FinTwo.pauliX * FinTwo.pauliX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [FinTwo.pauliX_eq]
  cases a <;> cases b <;> simp [xPow, hXX]

theorem rz_sgn_sgn (a : Bool) (θ : ℝ) : rz (F2.boolSign ℝ a * (F2.boolSign ℝ a * θ)) = rz θ := by
  cases a <;> simp [F2.boolSign]

/-! ## One-bit teleportation -/

/-- The state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def plus : Fin 2 → ℂ := ![s2, s2]

/-- The product state `ψ ⊗ φ` of two qubits. -/
def prodState (ψ φ : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun p => ψ p.1 * φ p.2

/-- The controlled-`Z` gate on two qubits. -/
def cz (Ψ : Fin 2 × Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ :=
  fun p => (if p.1 = 1 ∧ p.2 = 1 then -1 else 1) * Ψ p

/-- The measurement basis `(|0⟩ ± e^{iθ} |1⟩) / √2` in the `X`-`Y` plane of the Bloch sphere;
the outcome `s` selects the sign `(-1) ^ s`. -/
noncomputable def measVec (θ : ℝ) (s : Bool) : Fin 2 → ℂ :=
  ![s2, (F2.boolSign ℝ s : ℂ) * s2 * Complex.exp (θ * I)]

/-- The (unnormalized) state of the second qubit after the first qubit of `Ψ` is measured with
outcome `m`: `(⟨m| ⊗ I) Ψ`. -/
def measureFirst (m : Fin 2 → ℂ) (Ψ : Fin 2 × Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun b => ∑ a, star (m a) * Ψ (a, b)

/-- The bra `⟨measVec θ s|`, in coordinates. -/
noncomputable def measCovec (θ : ℝ) (s : Bool) : Fin 2 → ℂ :=
  ![s2, (F2.boolSign ℝ s : ℂ) * s2 * Complex.exp (-(θ * I))]

theorem star_measVec (θ : ℝ) (s : Bool) (a : Fin 2) : star (measVec θ s a) = measCovec θ s a := by
  have hc : star (Complex.exp (θ * I)) = Complex.exp (-(θ * I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  fin_cases a
  · simp [measVec, measCovec, star_s2]
  · simp only [measVec, measCovec, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      star_mul', star_s2, hc]
    congr 2

/-- One step of measurement-based computation: entangle the qubit in state `ψ` with a fresh
`|+⟩` by a controlled-`Z` gate, then measure it in the basis `measVec θ`, with outcome `s`. -/
noncomputable def teleStep (θ : ℝ) (s : Bool) (ψ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  measureFirst (measVec θ s) (cz (prodState ψ plus))

theorem teleStep_apply (θ : ℝ) (s : Bool) (ψ : Fin 2 → ℂ) (b : Fin 2) :
    teleStep θ s ψ b = ∑ a, measCovec θ s a * cz (prodState ψ plus) (a, b) := by
  simp only [teleStep, measureFirst, star_measVec]

/-- **One-bit teleportation** (Raussendorf and Briegel 2001; Nielsen 2006): measuring the first
qubit of `CZ (ψ ⊗ |+⟩)` in the basis `(|0⟩ ± e^{iθ} |1⟩) / √2` with outcome `s` leaves the second
qubit in the state `X^s H R_z(θ) ψ`, with amplitude `1 / √2` for each outcome. -/
theorem teleStep_eq (θ : ℝ) (s : Bool) (ψ : Fin 2 → ℂ) :
    teleStep θ s ψ = s2 • ((xPow s * hadamard * rz θ) *ᵥ ψ) := by
  funext b
  rw [teleStep_apply]
  fin_cases b <;> cases s <;>
    simp [measCovec, cz, prodState, plus, Fin.sum_univ_two, xPow, hadamard, rz,
      FinTwo.pauliX_eq, F2.boolSign,
      dotProduct] <;> ring

/-- The norm of a state, squared. -/
noncomputable def normSq2 (ψ : Fin 2 → ℂ) : ℝ := ∑ a, Complex.normSq (ψ a)

/-- **Each outcome occurs with probability `1 / 2`, whatever the input**: the measurement reveals
nothing about the state being processed. -/
theorem normSq2_teleStep (θ : ℝ) (s : Bool) (ψ : Fin 2 → ℂ) :
    normSq2 (teleStep θ s ψ) = normSq2 ψ / 2 := by
  have he : Complex.normSq (Complex.exp (-(θ * I))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
  have key : Complex.normSq (s2 * ψ 0 + s2 * Complex.exp (-(θ * I)) * ψ 1) +
      Complex.normSq (s2 * ψ 0 + -(s2 * Complex.exp (-(θ * I)) * ψ 1)) =
      Complex.normSq (ψ 0) + Complex.normSq (ψ 1) := by
    rw [show s2 * ψ 0 + s2 * Complex.exp (-(θ * I)) * ψ 1 =
        s2 * (ψ 0 + Complex.exp (-(θ * I)) * ψ 1) by ring,
      show s2 * ψ 0 + -(s2 * Complex.exp (-(θ * I)) * ψ 1) =
        s2 * (ψ 0 - Complex.exp (-(θ * I)) * ψ 1) by ring,
      Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_add, Complex.normSq_sub,
      Complex.normSq_mul, he, normSq_s2]
    ring
  rw [teleStep_eq]
  cases s <;>
    simp [normSq2, Fin.sum_univ_two, xPow, hadamard, rz, FinTwo.pauliX_eq, dotProduct,
      normSq_s2] <;>
    linarith [key]

/-! ## A chain of measurements: the one-dimensional cluster state -/

/-- Successive one-bit teleportations with measurement angles and outcomes `(θ, s)`: the
computation performed by measuring, one after the other, the qubits of a one-dimensional cluster
state whose first qubit carries the input `ψ`. -/
noncomputable def teleChain : List (ℝ × Bool) → (Fin 2 → ℂ) → (Fin 2 → ℂ)
  | [], ψ => ψ
  | (θ, s) :: l, ψ => teleChain l (teleStep θ s ψ)

/-- The operator `X^{s_n} H R_z(θ_n) ⋯ X^{s_1} H R_z(θ_1)` implemented by a chain. -/
noncomputable def chainOp : List (ℝ × Bool) → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | (θ, s) :: l => chainOp l * (xPow s * hadamard * rz θ)

theorem teleChain_eq : ∀ (l : List (ℝ × Bool)) (ψ : Fin 2 → ℂ),
    teleChain l ψ = s2 ^ l.length • (chainOp l *ᵥ ψ)
  | [], ψ => by simp [teleChain, chainOp]
  | (θ, s) :: l, ψ => by
    rw [teleChain, teleChain_eq l, teleStep_eq, chainOp, mulVec_smul, smul_smul,
      mulVec_mulVec, List.length_cons, pow_succ]

/-- Every sequence of outcomes of a chain of `n` measurements has probability `2 ^ (-n)`. -/
theorem normSq2_teleChain : ∀ (l : List (ℝ × Bool)) (ψ : Fin 2 → ℂ),
    normSq2 (teleChain l ψ) = normSq2 ψ / 2 ^ l.length
  | [], ψ => by simp [teleChain]
  | (θ, s) :: l, ψ => by
    rw [teleChain, normSq2_teleChain l, normSq2_teleStep, List.length_cons, pow_succ]
    ring

/-! ## Adapting the measurement angles: propagation of the Pauli byproducts -/

/-- One step with a Pauli byproduct `X^a Z^b` in front of the computation `W`: measuring at the
adapted angle `(-1)^a θ` gives the step `H R_z(θ)` with the new byproduct `X^{s ⊕ b} Z^a`. -/
theorem step_byproduct (θ : ℝ) (s a b : Bool) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ xPow s * hadamard * rz (F2.boolSign ℝ a * θ) * (xPow a * zPow b * W) =
      c • (xPow (xor s b) * zPow a * (hadamard * rz θ * W)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := rz_mul_xPow (F2.boolSign ℝ a * θ) a
  obtain ⟨c₂, hc₂, h₂⟩ := zPow_mul_xPow a b
  refine ⟨c₁ * c₂, by rw [norm_mul, hc₁, hc₂, one_mul], ?_⟩
  rw [rz_sgn_sgn] at h₁
  calc xPow s * hadamard * rz (F2.boolSign ℝ a * θ) * (xPow a * zPow b * W)
      = xPow s * hadamard * (rz (F2.boolSign ℝ a * θ) * xPow a) * zPow b * W := by
        simp only [Matrix.mul_assoc]
    _ = c₁ • (xPow s * (hadamard * xPow a) * (rz θ * zPow b) * W) := by
        rw [h₁]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = c₁ • (xPow s * (zPow a * xPow b) * hadamard * rz θ * W) := by
        rw [hadamard_mul_xPow, rz_mul_zPow]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc hadamard (zPow b), hadamard_mul_zPow]
        simp only [Matrix.mul_assoc]
    _ = (c₁ * c₂) • (xPow (xor s b) * zPow a * (hadamard * rz θ * W)) := by
        rw [h₂, ← xPow_mul_xPow]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

/-- The actual measurement angles of the adaptive protocol: the desired angle `θ` is measured at
`(-1)^a θ`, where `X^a Z^b` is the byproduct accumulated so far. -/
noncomputable def adaptiveAngles : List ℝ → List Bool → Bool × Bool → List (ℝ × Bool)
  | θ :: θs, s :: ss, (a, b) => (F2.boolSign ℝ a * θ, s) :: adaptiveAngles θs ss (xor s b, a)
  | _, _, _ => []

/-- The Pauli byproduct `X^a Z^b` at the end of the adaptive protocol, a function of the
outcomes. -/
def byproduct : List Bool → Bool × Bool → Bool × Bool
  | s :: ss, (a, b) => byproduct ss (xor s b, a)
  | [], ab => ab

/-- The ideal computation `H R_z(θ_n) ⋯ H R_z(θ_1)`. -/
noncomputable def idealOp : List ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | θ :: θs => idealOp θs * (hadamard * rz θ)

theorem chainOp_adaptiveAngles : ∀ (θs : List ℝ) (ss : List Bool), θs.length = ss.length →
    ∀ (a b : Bool) (W : Matrix (Fin 2) (Fin 2) ℂ),
      ∃ c : ℂ, ‖c‖ = 1 ∧ chainOp (adaptiveAngles θs ss (a, b)) * (xPow a * zPow b * W) =
        c • (xPow (byproduct ss (a, b)).1 * zPow (byproduct ss (a, b)).2 * (idealOp θs * W))
  | [], [], _, a, b, W => ⟨1, by simp, by simp [adaptiveAngles, chainOp, byproduct, idealOp]⟩
  | θ :: θs, s :: ss, h, a, b, W => by
    obtain ⟨c₁, hc₁, h₁⟩ := step_byproduct θ s a b W
    obtain ⟨c₂, hc₂, h₂⟩ := chainOp_adaptiveAngles θs ss (by simpa using h) (xor s b) a
      (hadamard * rz θ * W)
    refine ⟨c₁ * c₂, by rw [norm_mul, hc₁, hc₂, one_mul], ?_⟩
    simp only [adaptiveAngles, chainOp, byproduct, idealOp]
    rw [Matrix.mul_assoc, h₁, Matrix.mul_smul, h₂, smul_smul]
    simp only [Matrix.mul_assoc]

/-- **Measurement-based quantum computation on a one-dimensional cluster state** (Raussendorf and
Briegel 2001; Raussendorf, Browne and Briegel 2003). Measuring the qubits of a chain one after the
other, at the adaptively chosen angles `adaptiveAngles θs ss`, with any outcomes `ss`, implements
the computation `H R_z(θ_n) ⋯ H R_z(θ_1)` on the input `ψ`, up to the Pauli byproduct
`X^a Z^b`, `(a, b) = byproduct ss`, known from the outcomes, a global phase and the
normalization `2 ^ (-n / 2)`. -/
theorem teleChain_adaptive (θs : List ℝ) (ss : List Bool) (h : θs.length = ss.length)
    (ψ : Fin 2 → ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ teleChain (adaptiveAngles θs ss (false, false)) ψ =
      (s2 ^ θs.length * c) • ((xPow (byproduct ss (false, false)).1 *
        zPow (byproduct ss (false, false)).2) *ᵥ (idealOp θs *ᵥ ψ)) := by
  obtain ⟨c, hc, hop⟩ := chainOp_adaptiveAngles θs ss h false false 1
  refine ⟨c, hc, ?_⟩
  have hlen : ∀ (θs : List ℝ) (ss : List Bool), θs.length = ss.length → ∀ ab,
      (adaptiveAngles θs ss ab).length = θs.length := by
    intro θs
    induction θs with
    | nil => intro ss _ ab; cases ss <;> rfl
    | cons θ θs ih =>
      intro ss hss ab
      cases ss with
      | nil => simp at hss
      | cons s ss =>
        obtain ⟨a, b⟩ := ab
        simp only [adaptiveAngles, List.length_cons]
        rw [ih ss (by simpa using hss)]
  simp only [xPow, zPow, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one] at hop
  rw [teleChain_eq, hlen θs ss h, hop, smul_mulVec, smul_smul, mulVec_mulVec]
  simp only [xPow, zPow]

/-- The rotation about the `X` axis, `H R_z(β) H`. -/
noncomputable def rx (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := hadamard * rz β * hadamard

theorem hadamard_mul_hadamard : hadamard * hadamard = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hadamard, ← mul_two, s2_mul_s2]

theorem rz_zero : rz 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rz]

/-- **Euler rotations**: measuring four qubits of the chain at the angles `α, β, γ, 0` implements
`R_z(γ) R_x(β) R_z(α)`, up to the Pauli byproduct. -/
theorem idealOp_euler (α β γ : ℝ) : idealOp [α, β, γ, 0] = rz γ * rx β * rz α := by
  simp only [idealOp, rz_zero, Matrix.mul_one, Matrix.one_mul, rx, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc hadamard hadamard, hadamard_mul_hadamard, Matrix.one_mul]

end MBQC
