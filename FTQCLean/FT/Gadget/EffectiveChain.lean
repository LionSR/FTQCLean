/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.NoisyCircuit
import FTQCLean.Quantum.Channel.Operations
import FTQCLean.FT.PauliMeasurement

/-!
# A chain of locations and its effective noisy circuit

The circuits simulated by the encoded circuits of `FTQCLean.FT.Gadget.EncodedChain` are chains
of locations on one register with basis `Λ`: the preparation of a state `ψ`, the gates
`U 0, …, U (n - 1)` in this order, and the measurement of the whole register in the
computational basis (`FT.Chain`). Its locations are `Fin (n + 2)`: `0` is the preparation,
`i + 1` the gate `U i` and `n + 1` the measurement.

When the unitary decoder is moved through an encoded circuit, the syndrome of the code becomes a
persistent environment with basis `Env`, and the encoded circuit becomes this chain acting on
`Λ × Env`, ideal at the locations whose truncated extended rectangle is good and arbitrary at the
others. This is the *effective circuit* (`FT.Chain.effCircuit`): a realization confined to the
fault path `Φ` consists of a quantum channel at every location (a trace-preserving Kraus family,
a preparation of a normalized state, a measurement with effects summing to `1`) which, at the
locations outside `Φ`, is the ideal operation on `Λ` tensored with an operation on `Env`: the
state `ψ ⊗ a c`, the operators `U i ⊗ A c`, the effects `|m⟩⟨m| ⊗ 1`. Its outcome distribution
is that of the measurement of the final state; without faults it is the ideal distribution
`m ↦ |(U (n - 1) ⋯ U 0 ψ) m|²`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.3 (the decoded circuit: good
locations faultless, bad ones effective faults, the syndrome kept by the unitary decoder); the
adversarial noise of Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Section 14.3.2.

## Main definitions

* `FT.Chain`: a chain of locations with its ideal outcome distribution `FT.Chain.ideal`.
* `FT.Chain.EffReal`: the realizations of the effective circuit confined to a fault path.
* `FT.Chain.effCircuit`: the effective circuit as a `NoisyCircuit`.

## Main statements

* `KrausFamily.trace_map_eq_trace_effect_mul`: the trace after a Kraus family.
* `FT.Chain.EffReal.isProbDist_out`: realizations have probability distributions as outcomes.
* `FT.Chain.EffReal.out_eq_ideal`: a realization without faults has the ideal distribution.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace KrausFamily

variable {α β : Type} [Fintype α] [Fintype β]

/-- The trace of the output of a Kraus family is the trace of its effect times the input. -/
theorem trace_map_eq_trace_effect_mul (K : KrausFamily α β) (ρ : Matrix α α ℂ) :
    (K.map ρ).trace = (K.effect * ρ).trace := by
  rw [map_apply, trace_sum, effect, Finset.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (Matrix.trace_mul_cycle (K.op i) ρ (K.op i)ᴴ).trans (by rw [Matrix.mul_assoc])

end KrausFamily

namespace FT

/-- The column matrix of a vector, as an operator from the one-dimensional space. -/
def colOf {m : Type*} (v : m → ℂ) : Matrix m Unit ℂ := Matrix.of fun x _ => v x

theorem colOf_mul_one_mul_conjTranspose {m : Type*} (v : m → ℂ) :
    colOf v * (1 : Matrix Unit Unit ℂ) * (colOf v)ᴴ = vecMulVec v (star v) := by
  ext x y
  simp [colOf, mul_apply, vecMulVec_apply]

theorem vecMulVec_tensorState {m n : Type*} (ψ φ : m → ℂ) (a b : n → ℂ) :
    vecMulVec (tensorState ψ a) (star (tensorState φ b)) =
      vecMulVec ψ (star φ) ⊗ₖ vecMulVec a (star b) := by
  ext ⟨x, k⟩ ⟨y, k'⟩
  simp only [vecMulVec_apply, tensorState, Pi.star_apply, star_mul', kronecker_apply]
  ring

theorem kronecker_sum_right {m n p q ι : Type*} [Fintype ι] (A : Matrix m n ℂ)
    (B : ι → Matrix p q ℂ) : A ⊗ₖ ∑ c, B c = ∑ c, A ⊗ₖ B c := by
  ext ⟨x, k⟩ ⟨y, k'⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem kronecker_mul_vecMulVec_mul {m n : Type*} [Fintype m] [Fintype n] (U : Matrix m m ℂ)
    (A : Matrix n n ℂ) (φ : m → ℂ) (ε : Matrix n n ℂ) :
    (U ⊗ₖ A) * (vecMulVec φ (star φ) ⊗ₖ ε) * (U ⊗ₖ A)ᴴ =
      vecMulVec (U *ᵥ φ) (star (U *ᵥ φ)) ⊗ₖ (A * ε * Aᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec]

/-- A chain of locations on a register with basis `Λ`: the preparation of `ψ`, the gates
`U 0, …, U (n - 1)`, and the measurement of the register in the computational basis. The state is
normalized and the gates are unitary. Its locations are `Fin (n + 2)`: `0` the preparation,
`i + 1` the gate `U i`, and `n + 1` the measurement (Trivedi, NAT3045 (2026), Part 3, §1.3: the
circuit `C` whose locations are replaced by rectangles). -/
structure Chain (Λ : Type) [Fintype Λ] [DecidableEq Λ] where
  /-- The number of gates. -/
  n : ℕ
  /-- The prepared state. -/
  ψ : Λ → ℂ
  /-- The gates, in order; only `U 0, …, U (n - 1)` are used. -/
  U : ℕ → Matrix Λ Λ ℂ
  /-- The prepared state is normalized. -/
  norm_ψ : star ψ ⬝ᵥ ψ = 1
  /-- The gates are unitary. -/
  unitary : ∀ i, (U i)ᴴ * U i = 1

namespace Chain

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (C : Chain Λ)

/-- The ideal state after the first `k` gates. -/
def idealVec : ℕ → Λ → ℂ
  | 0 => C.ψ
  | k + 1 => C.U k *ᵥ idealVec k

theorem norm_idealVec (k : ℕ) : star (C.idealVec k) ⬝ᵥ C.idealVec k = 1 := by
  induction k with
  | zero => exact C.norm_ψ
  | succ k ih =>
    rw [idealVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, C.unitary, one_mulVec, ih]

/-- The ideal outcome distribution of the chain: the probabilities `|(U (n - 1) ⋯ U 0 ψ) m|²`
of the measurement of the final state in the computational basis. -/
def ideal (m : Λ) : ℝ := Complex.normSq (C.idealVec C.n m)

theorem isProbDist_ideal : IsProbDist C.ideal where
  nonneg m := Complex.normSq_nonneg _
  sum_eq_one := by
    have h := C.norm_idealVec C.n
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj] at h
    exact_mod_cast h

/-- The location of the gate `U i`. -/
def gateLoc {i : ℕ} (hi : i < C.n) : Fin (C.n + 2) := ⟨i + 1, by omega⟩

/-- A realization of the effective circuit of the chain, with environment `Env`, confined to
the fault path `Φ`: a preparation, gates and a measurement which are quantum channels on
`Λ × Env`, and which at the locations outside `Φ` are the ideal operations on `Λ` tensored
with an operation on the environment (Trivedi, NAT3045 (2026), Part 3, §1.3: the decoded
circuit, with good locations faultless and bad ones effective faults; Gottesman, Section
14.3.2: adversarial noise with a persistent environment). -/
structure EffReal (Env : Type) [Fintype Env] [DecidableEq Env] (Φ : Finset (Fin (C.n + 2))) :
    Type 1 where
  /-- The preparation, a family of operators from the one-dimensional space. -/
  init : KrausFamily Unit (Λ × Env)
  /-- The gates. -/
  gate : ℕ → KrausFamily (Λ × Env) (Λ × Env)
  /-- The measurement: Kraus operators for every outcome. -/
  meas : Λ → KrausFamily (Λ × Env) Unit
  /-- The prepared state is normalized. -/
  isTP_init : init.IsTP
  /-- The gates are quantum channels. -/
  isTP_gate : ∀ i < C.n, (gate i).IsTP
  /-- The effects of the measurement sum to `1`. -/
  sum_effect_meas : ∑ m, (meas m).effect = 1
  /-- An ideal preparation prepares `ψ ⊗ a c`. -/
  init_good : 0 ∉ Φ → ∃ a : init.Index → Env → ℂ, ∀ c, init.op c = colOf (tensorState C.ψ (a c))
  /-- An ideal gate has operators `U i ⊗ A c`. -/
  gate_good : ∀ i (hi : i < C.n), C.gateLoc hi ∉ Φ →
    ∃ A : (gate i).Index → Matrix Env Env ℂ, ∀ c, (gate i).op c = C.U i ⊗ₖ A c
  /-- An ideal measurement measures `Λ` in the computational basis. -/
  meas_good : Fin.last (C.n + 1) ∉ Φ → ∀ m, (meas m).effect = Matrix.single m m 1 ⊗ₖ 1

namespace EffReal

variable {C} {Env : Type} [Fintype Env] [DecidableEq Env] {Φ : Finset (Fin (C.n + 2))}

/-- The state after the preparation and the first `k` gates. -/
noncomputable def state (r : C.EffReal Env Φ) : ℕ → Matrix (Λ × Env) (Λ × Env) ℂ
  | 0 => r.init.map 1
  | k + 1 => (r.gate k).map (r.state k)

/-- The outcome distribution of a realization: the probabilities of the outcomes of the
measurement of the final state. -/
noncomputable def out (r : C.EffReal Env Φ) (m : Λ) : ℝ :=
  ((r.meas m).map (r.state C.n)).trace.re

theorem posSemidef_state (r : C.EffReal Env Φ) (k : ℕ) : (r.state k).PosSemidef := by
  induction k with
  | zero => exact r.init.map_posSemidef PosSemidef.one
  | succ k ih => exact (r.gate k).map_posSemidef ih

theorem trace_state (r : C.EffReal Env Φ) {k : ℕ} (hk : k ≤ C.n) : (r.state k).trace = 1 := by
  induction k with
  | zero => rw [state, KrausFamily.trace_map r.isTP_init]; simp
  | succ k ih => rw [state, KrausFamily.trace_map (r.isTP_gate k (by omega)), ih (by omega)]

/-- The outcome distribution of a realization is a probability distribution. -/
theorem isProbDist_out (r : C.EffReal Env Φ) : IsProbDist r.out where
  nonneg m := by
    have h := ((r.meas m).map_posSemidef (r.posSemidef_state C.n)).trace_nonneg
    exact (Complex.le_def.mp h).1
  sum_eq_one := by
    unfold out
    rw [← Complex.re_sum]
    simp_rw [KrausFamily.trace_map_eq_trace_effect_mul]
    rw [← trace_sum, ← Finset.sum_mul, r.sum_effect_meas, Matrix.one_mul,
      r.trace_state le_rfl, Complex.one_re]

/-- Without faults, the state after `k` gates is the ideal state tensored with a state of the
environment. -/
theorem exists_state_eq_kronecker (r : C.EffReal Env ∅) {k : ℕ} (hk : k ≤ C.n) :
    ∃ ε : Matrix Env Env ℂ,
      r.state k = vecMulVec (C.idealVec k) (star (C.idealVec k)) ⊗ₖ ε := by
  induction k with
  | zero =>
    obtain ⟨a, ha⟩ := r.init_good (Finset.notMem_empty _)
    refine ⟨∑ c, vecMulVec (a c) (star (a c)), ?_⟩
    rw [state, KrausFamily.map_apply, kronecker_sum_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ha, colOf_mul_one_mul_conjTranspose, vecMulVec_tensorState]
    rfl
  | succ k ih =>
    obtain ⟨ε, hε⟩ := ih (by omega)
    obtain ⟨A, hA⟩ := r.gate_good k (by omega) (Finset.notMem_empty _)
    refine ⟨∑ c, A c * ε * (A c)ᴴ, ?_⟩
    rw [state, KrausFamily.map_apply, kronecker_sum_right, hε]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hA, kronecker_mul_vecMulVec_mul]
    rfl

/-- **A realization without faults has the ideal outcome distribution.** -/
theorem out_eq_ideal (r : C.EffReal Env ∅) : r.out = C.ideal := by
  obtain ⟨ε, hε⟩ := r.exists_state_eq_kronecker (le_refl C.n)
  have htr := r.trace_state (le_refl C.n)
  have hφ : (vecMulVec (C.idealVec C.n) (star (C.idealVec C.n))).trace = 1 := by
    rw [← C.norm_idealVec C.n, trace_vecMulVec, dotProduct_comm]
  rw [hε, trace_kronecker, hφ, one_mul] at htr
  funext m
  rw [out, KrausFamily.trace_map_eq_trace_effect_mul, r.meas_good (Finset.notMem_empty _), hε,
    ← mul_kronecker_mul, trace_kronecker, Matrix.one_mul, htr, mul_one, trace_single_mul, ideal]
  simp [vecMulVec_apply, Complex.mul_conj]

end EffReal

/-- **The effective circuit** of the chain with environment `Env`: the realizations of
`FT.Chain.EffReal`, their outcome distributions, and the ideal outcome distribution of the chain
(Trivedi, NAT3045 (2026), Part 3, §1.3). -/
noncomputable def effCircuit (Env : Type) [Fintype Env] [DecidableEq Env] :
    NoisyCircuit (Fin (C.n + 2)) Λ where
  Real := C.EffReal Env
  out r := r.out
  ideal := C.ideal
  isProbDist_out r := r.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.out_eq_ideal

end Chain

end FT
