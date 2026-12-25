/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonUnitalCooling
import FTQCLean.Quantum.Channel.DiamondNorm

/-!
# Thresholds without fresh ancillas: amplitude damping and dephasing

Gottesman's Section 15.4.3 asks for which noise a threshold survives when no fresh qubits can be
prepared during the computation. For amplitude damping, "we can subvert the noise process to
provide fresh ancillas ... The used ancillas will contain a lot of entropy, so we let them sit
for a while. They eventually relax back to the ground state ... For a weak enough amplitude
damping channel, a threshold theorem is once again possible" (p. 294); for a bath at finite
temperature, "the entropy in a qubit at the fixed point just acts like a small preparation error
rate `p_P`. If this error rate is below the threshold, we can simply treat it as a source of
preparation errors and go through the usual threshold argument" (p. 295). For dephasing, stored
`|0⟩` ancillas stay fresh but used ones cannot be reset, which gives "a weakened threshold
theorem" with `O(n T)` ancillas (p. 295). `FTQCLean.FT.Assumptions.NonUnitalCooling` shows the
relaxation of a single state in the Hilbert-Schmidt norm. This file assembles the claims in
diamond norm, where they compose over a whole circuit.

**Waiting, as a channel.** A map `Φ` on a qubit is a damping map with decay probability `p` and
bath population `η` (`IsDamping`; generalized amplitude damping, `isDamping_gadChannel`, and
amplitude damping with `η = 1`, `isDamping_amplitudeDamping`) when the populations relax by
`p (η X₁₁ - (1 - η) X₀₀)` and the coherences shrink by `√(1 - p)`. Then exactly
`Φ ^ k = prep(thermal η) + (1 - p) ^ k pop + √(1 - p) ^ k coh` (`IsDamping.pow_eq`), with
`prep(σ) X = tr X • σ` the channel that discards the qubit and prepares `σ`, and `pop`, `coh`
combinations of sandwiches by matrix units of diamond norm at most `2`. Hence
`‖Φ ^ k - prep(thermal η)‖_◇ ≤ 2 (1 - p) ^ k + 2 √(1 - p) ^ k`
(`IsDamping.diamondNorm_pow_sub_le`): letting a used qubit sit for `k` steps is, whatever it is
entangled with, a preparation of the thermal state up to an error decaying exponentially in `k`.
The coherences of the input survive with weight `√(1 - p) ^ k`, which is why the bound is a
diamond-norm bound rather than a stochastic preparation error of small weight. The thermal
state is `|0⟩` with a bit flip of probability `p_P = 1 - η` (`prepMap_thermal_eq`), a
stochastic preparation error; for amplitude damping `p_P = 0` (`thermal_one`).

**Circuits.** A circuit on a register of qubits (`Step`, `sem`) is a list of physical maps
(noisy gates, of diamond norm at most one: `GatesBounded`) and preparations of single qubits,
implemented by a single-qubit map `P` placed on its qubit (`onSite`). The hybrid argument
(`diamondNorm_sem_sub_le`) bounds the effect of implementing the preparations by `P` instead of
`Q` by `N_P ‖P - Q‖_◇`, `N_P` the number of preparations.

**Results.**

* Amplitude damping (`diamondNorm_sem_amplitudeDamping_sub_le`) and generalized amplitude damping
  (`diamondNorm_sem_wait_sub_le`): replacing every fresh preparation by `k` steps of waiting
  changes the circuit by at most `N_P (2 (1 - p) ^ k + 2 √(1 - p) ^ k)`, which is at most `δ` once
  `p k ≥ 2 log (4 N_P / δ)` (`waitError_le`): the waiting time is logarithmic in the number of
  preparations.
* The threshold claim, assembled (`diamondNorm_sem_wait_sub_target_le`): if the circuit with
  fresh preparations with error rate `p_P = 1 - η` implements a target within `ε` (what the
  threshold theorem gives below threshold), the circuit with waiting ancillas implements it within
  `ε + δ`, and so is its output on every input state (`traceNorm_sem_wait_sub_target_le`).
* Dephasing: a stored `|0⟩` is exactly a fresh one (`dephasing_pow_comp_prepMap_ground`), so the
  circuit with ancillas prepared at the start and stored has exactly the map of the fresh-ancilla
  circuit (`sem_stored_eq`) and inherits its accuracy; but waiting resets nothing
  (`dephasing_pow_excited`; `NonUnital.dephasing_no_reset` for unitaries and dephasing in
  general), so every preparation uses up its own stored qubit: `N_P` qubits, the size of the
  circuit rather than its width (`numPreps_le_length`).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.4.3, pp. 294-295; Section 1.3.4 for the diamond norm.

## Main definitions

* `WaitingAncillas.prepMap`, `WaitingAncillas.popMap`, `WaitingAncillas.cohMap`,
  `WaitingAncillas.IsDamping`.
* `WaitingAncillas.onSite`, `WaitingAncillas.Step`, `WaitingAncillas.sem`,
  `WaitingAncillas.numPreps`, `WaitingAncillas.GatesBounded`.

## Main statements

* `WaitingAncillas.IsDamping.pow_eq`, `WaitingAncillas.IsDamping.diamondNorm_pow_sub_le`.
* `WaitingAncillas.prepMap_thermal_eq`: the fixed point as a preparation error.
* `WaitingAncillas.diamondNorm_sem_sub_le`: the hybrid argument.
* `WaitingAncillas.diamondNorm_sem_wait_sub_le`,
  `WaitingAncillas.diamondNorm_sem_amplitudeDamping_sub_le`, `WaitingAncillas.waitError_le`,
  `WaitingAncillas.diamondNorm_sem_wait_sub_target_le`,
  `WaitingAncillas.traceNorm_sem_wait_sub_target_le`: thresholds for non-unital damping.
* `WaitingAncillas.dephasing_pow_comp_prepMap_ground`, `WaitingAncillas.sem_stored_eq`,
  `WaitingAncillas.dephasing_pow_excited`: dephasing.

## Not formalized

The threshold theorem for the gate noise itself is not re-proved here: amplitude damping on the
gates is not stochastic noise, and its threshold needs the non-stochastic analysis of
Section 15.8, whose circuit form is not in the library; the assembled statement therefore takes
the accuracy `ε` of the fresh-ancilla circuit as its input. Waiting ancillas are modelled at the
time of their use (`k` damping steps on the reused qubit just before the preparation): their
waiting runs in parallel with the rest of the computation, on qubits that the other steps do not
touch, and the commutation of these steps is not formalized. Algorithmic cooling for general
non-unital channels (the book omits the analysis; the three-bit step is in `NonUnitalCooling`)
is not formalized. The optimality of polynomial overhead for dephasing, stated in the book
without proof, is `FTQCLean.FT.Assumptions.DephasingStorage` (storage of one qubit, after
arXiv:1301.1995).
-/

open Matrix Finset IndependentNoise NonUnital
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace WaitingAncillas

/-- Operators on one qubit. -/
abbrev M2 := Matrix (ZMod 2) (ZMod 2) ℂ

/-! ### Matrix units -/

theorem norm_single_one_le {k : Type} [Fintype k] [DecidableEq k] (a b : k) :
    ‖(Matrix.single a b (1 : ℂ) : Matrix k k ℂ)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (Matrix.single a b (1 : ℂ) : Matrix k k ℂ)
  have h2 : (Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b (1 : ℂ) =
      diagonal (Pi.single b (1 : ℂ)) := by
    rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [single_apply, diagonal_apply_eq]
      by_cases hb : b = i
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    · rw [diagonal_apply_ne _ hij, single_apply, ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (h1.symm.trans h2) hij
  rw [h2, l2_opNorm_diagonal] at h
  have hv : ‖(Pi.single b (1 : ℂ) : k → ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    by_cases hi : i = b
    · subst hi; simp
    · simp [hi]
  nlinarith [norm_nonneg (Matrix.single a b (1 : ℂ) : Matrix k k ℂ)]

theorem diamondNorm_sandwich_single_le (a b c d : ZMod 2) :
    diamondNorm (sandwich (Matrix.single a b (1 : ℂ) : M2) (Matrix.single c d 1)) ≤ 1 :=
  (diamondNorm_sandwich_le _ _).trans (by
    nlinarith [norm_single_one_le a b, norm_single_one_le c d,
      norm_nonneg (Matrix.single a b (1 : ℂ) : M2), norm_nonneg (Matrix.single c d (1 : ℂ) : M2)])

/-! ### The maps of the decomposition -/

/-- The preparation (replacement) channel `X ↦ tr X • σ`: discard the qubit and prepare `σ`. -/
noncomputable def prepMap (σ : M2) : M2 →ₗ[ℂ] M2 :=
  (Matrix.traceLinearMap (ZMod 2) ℂ ℂ).smulRight σ

theorem prepMap_apply (σ X : M2) : prepMap σ X = X.trace • σ := rfl

/-- `|1⟩⟨1| - |0⟩⟨0|`. -/
noncomputable def zdiff : M2 := Matrix.single 1 1 1 - Matrix.single 0 0 1

/-- The population part `X ↦ (η X₁₁ - (1 - η) X₀₀) (|1⟩⟨1| - |0⟩⟨0|)`, as a combination of
sandwiches by matrix units. -/
noncomputable def popMap (η : ℝ) : M2 →ₗ[ℂ] M2 :=
  (η : ℂ) • (sandwich (Matrix.single 1 1 1) (Matrix.single 1 1 1) -
      sandwich (Matrix.single 0 1 1) (Matrix.single 0 1 1)) -
    ((1 - η : ℝ) : ℂ) • (sandwich (Matrix.single 1 0 1) (Matrix.single 1 0 1) -
      sandwich (Matrix.single 0 0 1) (Matrix.single 0 0 1))

/-- The coherence part `X ↦ X₀₁ |0⟩⟨1| + X₁₀ |1⟩⟨0|`. -/
noncomputable def cohMap : M2 →ₗ[ℂ] M2 :=
  sandwich (Matrix.single 0 0 1) (Matrix.single 1 1 1) +
    sandwich (Matrix.single 1 1 1) (Matrix.single 0 0 1)

theorem m2_ext {A B : M2} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) : A = B := by
  ext a b
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> assumption

theorem popMap_apply (η : ℝ) (X : M2) :
    popMap η X = ((η : ℂ) * X 1 1 - ((1 - η : ℝ) : ℂ) * X 0 0) • zdiff := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply m2_ext <;> simp [popMap, zdiff, sandwich_apply, h10, h10.symm]
  ring

theorem cohMap_apply (X : M2) :
    cohMap X = X 0 1 • Matrix.single 0 1 1 + X 1 0 • Matrix.single 1 0 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply m2_ext <;> simp [cohMap, sandwich_apply, h10, h10.symm]

theorem diamondNorm_popMap_le {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) : diamondNorm (popMap η) ≤ 2 := by
  have hs : ∀ a b c d e f g h : ZMod 2,
      diamondNorm (sandwich (Matrix.single a b (1 : ℂ) : M2) (Matrix.single c d 1) -
        sandwich (Matrix.single e f (1 : ℂ) : M2) (Matrix.single g h 1)) ≤ 2 :=
    fun a b c d e f g h => (diamondNorm_sub_le _ _).trans (by
      linarith [diamondNorm_sandwich_single_le a b c d, diamondNorm_sandwich_single_le e f g h])
  refine (diamondNorm_sub_le _ _).trans ?_
  rw [diamondNorm_smul, diamondNorm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hη, abs_of_nonneg (by linarith)]
  nlinarith [hs 1 1 1 1 0 1 0 1, hs 1 0 1 0 0 0 0 0]

theorem diamondNorm_cohMap_le : diamondNorm cohMap ≤ 2 :=
  (diamondNorm_add_le _ _).trans (by
    linarith [diamondNorm_sandwich_single_le 0 0 1 1, diamondNorm_sandwich_single_le 1 1 0 0])

/-! ### Damping channels relax to their fixed point in diamond norm -/

/-- A linear map on a qubit acts as (generalized) amplitude damping with decay probability `p`
towards a bath whose thermal state has ground population `η`: the populations relax by
`p (η X₁₁ - (1 - η) X₀₀)` and the coherences shrink by `√(1 - p)`. -/
structure IsDamping (Φ : M2 →ₗ[ℂ] M2) (p η : ℝ) : Prop where
  apply00 : ∀ X : M2, Φ X 0 0 = X 0 0 + p * (η * X 1 1 - (1 - η) * X 0 0)
  apply11 : ∀ X : M2, Φ X 1 1 = X 1 1 + p * ((1 - η) * X 0 0 - η * X 1 1)
  apply01 : ∀ X : M2, Φ X 0 1 = (√(1 - p) : ℝ) * X 0 1
  apply10 : ∀ X : M2, Φ X 1 0 = (√(1 - p) : ℝ) * X 1 0

/-- Generalized amplitude damping is a damping map. -/
theorem isDamping_gadChannel {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    IsDamping (gadChannel p η).map p η where
  apply00 X := (map_gadChannel_apply hp hp1 hη hη1 X).1
  apply11 X := (map_gadChannel_apply hp hp1 hη hη1 X).2.1
  apply01 X := (map_gadChannel_apply hp hp1 hη hη1 X).2.2.1
  apply10 X := (map_gadChannel_apply hp hp1 hη hη1 X).2.2.2

/-- Amplitude damping is a damping map towards `|0⟩` (`η = 1`). -/
theorem isDamping_amplitudeDamping {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDamping (amplitudeDampingChannel p).map p 1 where
  apply00 X := by
    rw [(map_amplitudeDampingChannel_apply hp hp1 X).1]
    push_cast; ring
  apply11 X := by
    rw [(map_amplitudeDampingChannel_apply hp hp1 X).2.2.2]
    push_cast; ring
  apply01 X := (map_amplitudeDampingChannel_apply hp hp1 X).2.1
  apply10 X := (map_amplitudeDampingChannel_apply hp hp1 X).2.2.1

namespace IsDamping

variable {Φ : M2 →ₗ[ℂ] M2} {p η : ℝ}

theorem map_thermal (h : IsDamping Φ p η) : Φ (thermal η) = thermal η := by
  obtain ⟨t0, t1, t01, t10⟩ := thermal_apply η
  apply m2_ext
  · rw [h.apply00, t0, t1]; push_cast; ring
  · rw [h.apply01, t01, mul_zero]
  · rw [h.apply10, t10, mul_zero]
  · rw [h.apply11, t0, t1]; push_cast; ring

theorem map_zdiff (h : IsDamping Φ p η) : Φ zdiff = ((1 - p : ℝ) : ℂ) • zdiff := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply m2_ext
  · rw [h.apply00]; simp [zdiff, h10]; ring
  · rw [h.apply01]; simp [zdiff, h10]
  · rw [h.apply10]; simp [zdiff, h10]
  · rw [h.apply11]; simp [zdiff, h10]; ring

theorem map_single01 (h : IsDamping Φ p η) :
    Φ (Matrix.single 0 1 1) = ((√(1 - p) : ℝ) : ℂ) • Matrix.single 0 1 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply m2_ext
  · rw [h.apply00]; simp [h10]
  · rw [h.apply01]; simp
  · rw [h.apply10]; simp [h10]
  · rw [h.apply11]; simp [h10]

theorem map_single10 (h : IsDamping Φ p η) :
    Φ (Matrix.single 1 0 1) = ((√(1 - p) : ℝ) : ℂ) • Matrix.single 1 0 1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply m2_ext
  · rw [h.apply00]; simp [h10]
  · rw [h.apply01]; simp [h10]
  · rw [h.apply10]; simp
  · rw [h.apply11]; simp [h10]

/-- **Damping relaxes every input towards the thermal state** (Gottesman, Section 15.4.3): after
`k` steps, `Φ^k = prep(thermal) + (1 - p)^k · pop + √(1 - p)^k · coh`, where `prep(thermal)`
discards the qubit and prepares the fixed point, and the populations and the coherences of the
input survive with weights `(1 - p) ^ k` and `√(1 - p) ^ k`. -/
theorem pow_eq (h : IsDamping Φ p η) (k : ℕ) :
    Φ ^ k = prepMap (thermal η) + ((1 - p : ℝ) : ℂ) ^ k • popMap η +
      ((√(1 - p) : ℝ) : ℂ) ^ k • cohMap := by
  induction k with
  | zero =>
    refine LinearMap.ext fun X => ?_
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    obtain ⟨t0, t1, t01, t10⟩ := thermal_apply η
    simp only [pow_zero, one_smul, LinearMap.add_apply, one_apply_eq_self, prepMap_apply,
      popMap_apply, cohMap_apply, trace_qubit]
    apply m2_ext
    · simp [t0, zdiff, h10]; ring
    · simp [t01, zdiff, h10]
    · simp [t10, zdiff, h10]
    · simp [t1, zdiff]; ring
  | succ k ih =>
    rw [pow_succ', ih]
    refine LinearMap.ext fun X => ?_
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul, prepMap_apply, popMap_apply, cohMap_apply, h.map_thermal, h.map_zdiff,
      h.map_single01, h.map_single10, smul_smul, pow_succ]
    module

/-- **Waiting in diamond norm**: `‖Φ^k - prep(thermal)‖_◇ ≤ 2 (1 - p) ^ k + 2 √(1 - p) ^ k`,
for every input, including inputs entangled with a reference system. -/
theorem diamondNorm_pow_sub_le (h : IsDamping Φ p η) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (k : ℕ) :
    diamondNorm (Φ ^ k - prepMap (thermal η)) ≤ 2 * (1 - p) ^ k + 2 * √(1 - p) ^ k := by
  rw [h.pow_eq k, add_assoc, add_sub_cancel_left]
  refine (diamondNorm_add_le _ _).trans ?_
  rw [diamondNorm_smul, diamondNorm_smul, norm_pow, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := diamondNorm_popMap_le hη hη1
  have h2 := diamondNorm_cohMap_le
  have hp' : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
  have hs' : 0 ≤ √(1 - p) ^ k := pow_nonneg (Real.sqrt_nonneg _) k
  nlinarith

/-- **The fixed point after complete damping**: for `p = 1` one step is the preparation of the
thermal state. -/
theorem eq_prepMap (h : IsDamping Φ 1 η) : Φ = prepMap (thermal η) := by
  simpa using h.pow_eq 1

end IsDamping

/-! ### Channels -/

/-- Diamond norm at most one is kept by powers. -/
theorem diamondNorm_pow_le_one {k : Type} [Fintype k] [DecidableEq k]
    {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ} (h : diamondNorm Φ ≤ 1) :
    ∀ m : ℕ, diamondNorm (Φ ^ m) ≤ 1
  | 0 => by rw [pow_zero]; exact diamondNorm_id_le
  | m + 1 => by
    rw [pow_succ]
    exact (diamondNorm_comp_le _ _).trans (by
      nlinarith [diamondNorm_pow_le_one h m, diamondNorm_nonneg (Φ ^ m), diamondNorm_nonneg Φ])

theorem isTP_gadChannel {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (gadChannel p η).IsTP :=
  KrausFamily.isTP_iff_forall_trace_map.mpr (isContraction_gadChannel hp hp1 hη hη1).trace_map

theorem diamondNorm_gadChannel_le {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) : diamondNorm (gadChannel p η).map ≤ 1 :=
  diamondNorm_map_le_one (isTP_gadChannel hp hp1 hη hη1)

/-- Preparing the thermal state is a channel: it is complete generalized amplitude damping. -/
theorem diamondNorm_prepMap_thermal_le {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    diamondNorm (prepMap (thermal η)) ≤ 1 := by
  rw [← (isDamping_gadChannel zero_le_one le_rfl hη hη1).eq_prepMap]
  exact diamondNorm_gadChannel_le zero_le_one le_rfl hη hη1

/-- **The thermal state is `|0⟩` with a preparation error** (Gottesman, Section 15.4.3, p. 295:
"the entropy in a qubit at the fixed point just acts like a small preparation error rate
`p_P`"): preparing the thermal state is preparing `|0⟩` and then, with probability
`p_P = 1 - η`, applying a bit flip. -/
theorem prepMap_thermal_eq (η : ℝ) :
    prepMap (thermal η) = (η : ℂ) • prepMap ground +
      ((1 - η : ℝ) : ℂ) • (sandwich pauliX pauliX ∘ₗ prepMap ground) := by
  refine LinearMap.ext fun X => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, prepMap_apply,
    sandwich_apply, thermal_eq, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, mul_comm]

/-! ### Preparations on a register -/

section Register

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Operators on the register of the qubits `ι`. -/
abbrev Op (ι : Type) := Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ

/-- The map `φ` on qubit `a` of the register, the identity on the other qubits. -/
noncomputable def onSite (a : ι) (φ : M2 →ₗ[ℂ] M2) : Op ι →ₗ[ℂ] Op ι :=
  piMap (X := fun _ => ZMod 2) (Function.update (fun _ => LinearMap.id) a φ)

theorem diamondNorm_onSite_le (a : ι) (φ : M2 →ₗ[ℂ] M2) :
    diamondNorm (onSite a φ) ≤ diamondNorm φ :=
  diamondNorm_piMap_update_id_le (X := fun _ => ZMod 2) a φ

theorem onSite_sub (a : ι) (φ ψ : M2 →ₗ[ℂ] M2) :
    onSite a φ - onSite a ψ = onSite a (φ - ψ) := by
  simp only [onSite, ← piMapMultilinear_apply]
  exact (MultilinearMap.map_update_sub _ _ _ _ _).symm

theorem onSite_comp (a : ι) (φ ψ : M2 →ₗ[ℂ] M2) :
    onSite a φ ∘ₗ onSite a ψ = onSite a (φ ∘ₗ ψ) := by
  simp only [onSite]
  rw [piMap_comp]
  congr 1
  funext i
  by_cases hi : i = a
  · subst hi; simp
  · simp [hi]

/-! ### Circuits with preparations -/

/-- A step of a circuit on the register: a map (a gate, possibly noisy, or a wait) or the
preparation of an ancilla qubit. -/
abbrev Step (ι : Type) := (Op ι →ₗ[ℂ] Op ι) ⊕ ι

/-- The map of a step, when preparations are implemented by the single-qubit map `P`. -/
noncomputable def stepMap (P : M2 →ₗ[ℂ] M2) : Step ι → (Op ι →ₗ[ℂ] Op ι)
  | .inl Φ => Φ
  | .inr a => onSite a P

/-- The map of a circuit (its first step is applied first), when preparations are implemented by
the single-qubit map `P`. -/
noncomputable def sem (P : M2 →ₗ[ℂ] M2) : List (Step ι) → (Op ι →ₗ[ℂ] Op ι)
  | [] => LinearMap.id
  | s :: C => sem P C ∘ₗ stepMap P s

/-- The number of preparations of a circuit. -/
def numPreps (C : List (Step ι)) : ℕ := C.countP fun s => s.isRight

/-- The gates of a circuit are physical maps (diamond norm at most one), e.g. quantum channels
with any noise. -/
def GatesBounded (C : List (Step ι)) : Prop := ∀ Φ, Sum.inl Φ ∈ C → diamondNorm Φ ≤ 1

theorem diamondNorm_sem_le {P : M2 →ₗ[ℂ] M2} (hP : diamondNorm P ≤ 1) :
    ∀ {C : List (Step ι)}, GatesBounded C → diamondNorm (sem P C) ≤ 1
  | [], _ => diamondNorm_id_le
  | s :: C, hC => by
    have hs : diamondNorm (stepMap P s) ≤ 1 := by
      rcases s with Φ | a
      · exact hC Φ List.mem_cons_self
      · exact (diamondNorm_onSite_le a P).trans hP
    have ih := diamondNorm_sem_le hP (C := C) fun Φ hΦ => hC Φ (List.mem_cons_of_mem _ hΦ)
    exact (diamondNorm_comp_le _ _).trans (by
      nlinarith [diamondNorm_nonneg (sem P C), diamondNorm_nonneg (stepMap P s)])

/-- **The hybrid argument**: implementing the preparations of a circuit by `P` instead of `Q`
changes the map of the circuit by at most the number of preparations times `‖P - Q‖_◇`. -/
theorem diamondNorm_sem_sub_le {P Q : M2 →ₗ[ℂ] M2} (hP : diamondNorm P ≤ 1)
    (hQ : diamondNorm Q ≤ 1) :
    ∀ {C : List (Step ι)}, GatesBounded C →
      diamondNorm (sem P C - sem Q C) ≤ numPreps C * diamondNorm (P - Q)
  | [], _ => by simp [sem, numPreps, diamondNorm_zero]
  | s :: C, hC => by
    have hC' : GatesBounded C := fun Φ hΦ => hC Φ (List.mem_cons_of_mem _ hΦ)
    have ih := diamondNorm_sem_sub_le hP hQ hC'
    have hsem := diamondNorm_sem_le hP hC'
    have hQs : diamondNorm (stepMap Q s) ≤ 1 := by
      rcases s with Φ | a
      · exact hC Φ List.mem_cons_self
      · exact (diamondNorm_onSite_le a Q).trans hQ
    have hsplit : sem P (s :: C) - sem Q (s :: C) =
        sem P C ∘ₗ (stepMap P s - stepMap Q s) + (sem P C - sem Q C) ∘ₗ stepMap Q s := by
      simp only [sem, LinearMap.comp_sub, LinearMap.sub_comp]
      abel
    have hdiff : diamondNorm (stepMap P s - stepMap Q s) ≤
        (if s.isRight then 1 else 0) * diamondNorm (P - Q) := by
      rcases s with Φ | a
      · simp [stepMap, diamondNorm_zero]
      · simp only [stepMap, onSite_sub, Sum.isRight_inr, ite_true, one_mul]
        exact diamondNorm_onSite_le a _
    have hcount : numPreps (s :: C) = numPreps C + if s.isRight then 1 else 0 := by
      simp [numPreps, List.countP_cons]
    rw [hsplit, hcount]
    refine (diamondNorm_add_le _ _).trans ?_
    have h1 := diamondNorm_comp_le (sem P C) (stepMap P s - stepMap Q s)
    have h2 := diamondNorm_comp_le (sem P C - sem Q C) (stepMap Q s)
    have hPQ := diamondNorm_nonneg (P - Q)
    have hd := diamondNorm_nonneg (stepMap P s - stepMap Q s)
    have hd' := diamondNorm_nonneg (sem P C - sem Q C)
    push_cast
    split_ifs at hdiff ⊢ <;> nlinarith

/-! ### Amplitude damping: waiting resets used ancillas -/

theorem thermal_one : thermal 1 = ground := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  apply m2_ext <;> simp [thermal, ground, h10]

/-- **Reusing ancillas under non-unital noise** (Gottesman, Section 15.4.3, pp. 294-295). In a
circuit whose gates are arbitrary physical maps (noisy gates with any noise), replace every
preparation by letting the qubit sit for `k` steps under generalized amplitude damping of
strength `p` towards a bath of ground population `η`, whatever the qubit held before. The
resulting map differs from the circuit in which every preparation prepares the thermal state by
at most `N_P (2 (1 - p) ^ k + 2 √(1 - p) ^ k)` in diamond norm, `N_P` being the number of
preparations. -/
theorem diamondNorm_sem_wait_sub_le {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) {C : List (Step ι)} (hC : GatesBounded C) (k : ℕ) :
    diamondNorm (sem ((gadChannel p η).map ^ k) C - sem (prepMap (thermal η)) C) ≤
      numPreps C * (2 * (1 - p) ^ k + 2 * √(1 - p) ^ k) :=
  (diamondNorm_sem_sub_le (diamondNorm_pow_le_one (diamondNorm_gadChannel_le hp hp1 hη hη1) k)
    (diamondNorm_prepMap_thermal_le hη hη1) hC).trans
    (mul_le_mul_of_nonneg_left
      ((isDamping_gadChannel hp hp1 hη hη1).diamondNorm_pow_sub_le hp1 hη hη1 k)
      (Nat.cast_nonneg _))

/-- **Amplitude damping resets used ancillas** (Gottesman, Section 15.4.3, p. 294: "The used
ancillas will contain a lot of entropy, so we let them sit for a while. They eventually relax
back to the ground state, making them once more suitable for use"). Replacing every fresh
preparation of `|0⟩` (the reset channel) by `k` steps of amplitude damping changes the circuit
by at most `N_P (2 (1 - p) ^ k + 2 √(1 - p) ^ k)` in diamond norm. -/
theorem diamondNorm_sem_amplitudeDamping_sub_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {C : List (Step ι)} (hC : GatesBounded C) (k : ℕ) :
    diamondNorm (sem ((amplitudeDampingChannel p).map ^ k) C - sem (prepMap ground) C) ≤
      numPreps C * (2 * (1 - p) ^ k + 2 * √(1 - p) ^ k) := by
  have hd := isDamping_amplitudeDamping hp hp1
  rw [← thermal_one]
  refine (diamondNorm_sem_sub_le
    (diamondNorm_pow_le_one (diamondNorm_map_le_one (isTP_amplitudeDampingChannel hp hp1)) k)
    (diamondNorm_prepMap_thermal_le zero_le_one le_rfl) hC).trans ?_
  exact mul_le_mul_of_nonneg_left (hd.diamondNorm_pow_sub_le hp1 zero_le_one le_rfl k)
    (Nat.cast_nonneg _)

/-- The waiting error `N (2 (1 - p) ^ k + 2 √(1 - p) ^ k)` is at most `δ` once
`p k ≥ 2 log (4 N / δ)`: the waiting time grows only logarithmically with the number of
preparations. -/
theorem waitError_le {p δ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) {N k : ℕ}
    (hk : 2 * Real.log (4 * N / δ) ≤ p * k) :
    N * (2 * (1 - p) ^ k + 2 * √(1 - p) ^ k) ≤ δ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hδ.le
  have hs0 : 0 ≤ √(1 - p) := Real.sqrt_nonneg _
  have hs1 : √(1 - p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsq : (1 - p) = √(1 - p) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hle : (1 - p) ^ k ≤ √(1 - p) ^ k := by
    conv_lhs => rw [hsq, ← pow_mul]
    exact pow_le_pow_of_le_one hs0 hs1 (by omega : k ≤ 2 * k)
  -- `√(1 - p) ≤ exp (-p / 2)`
  have hexp : √(1 - p) ≤ Real.exp (-p / 2) := by
    rw [show Real.exp (-p / 2) = √(Real.exp (-p)) by
      rw [← Real.exp_half]]
    exact Real.sqrt_le_sqrt (by linarith [Real.one_sub_le_exp_neg p])
  have hpow : √(1 - p) ^ k ≤ Real.exp (-(p * k) / 2) := by
    calc √(1 - p) ^ k ≤ Real.exp (-p / 2) ^ k := pow_le_pow_left₀ hs0 hexp k
      _ = Real.exp (-(p * k) / 2) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h4 : 0 < 4 * N / δ := by positivity
  have hfin : Real.exp (-(p * k) / 2) ≤ δ / (4 * N) := by
    rw [← Real.exp_log (by positivity : 0 < δ / (4 * N)), Real.exp_le_exp, Real.log_div hδ.ne'
      (by positivity), ← neg_sub, ← Real.log_div (by positivity) hδ.ne']
    linarith
  calc (N : ℝ) * (2 * (1 - p) ^ k + 2 * √(1 - p) ^ k) ≤ N * (4 * √(1 - p) ^ k) := by
        gcongr; linarith
    _ ≤ N * (4 * (δ / (4 * N))) := by gcongr; exact hpow.trans hfin
    _ = δ := by field_simp

/-- **The threshold for amplitude damping without fresh ancillas, assembled** (Gottesman,
Section 15.4.3, p. 294: "For a weak enough amplitude damping channel, a threshold theorem is
once again possible"; p. 295: "If this error rate is below the threshold, we can simply treat it
as a source of preparation errors and go through the usual threshold argument"). Suppose the
circuit `C` with fresh preparations of the thermal state — preparations of `|0⟩` with a bit flip
of probability `p_P = 1 - η` (`prepMap_thermal_eq`) — implements the target map `T` within `ε`
in diamond norm, as the threshold theorem provides for gate noise and preparation error `p_P`
below the threshold. If every preparation is instead done by letting a used qubit sit for `k`
steps with `p k ≥ 2 log (4 N_P / δ)`, the circuit implements `T` within `ε + δ`. -/
theorem diamondNorm_sem_wait_sub_target_le {p η : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) {C : List (Step ι)} (hC : GatesBounded C) {T : Op ι →ₗ[ℂ] Op ι} {ε δ : ℝ}
    (hε : diamondNorm (sem (prepMap (thermal η)) C - T) ≤ ε) (hδ : 0 < δ) {k : ℕ}
    (hk : 2 * Real.log (4 * numPreps C / δ) ≤ p * k) :
    diamondNorm (sem ((gadChannel p η).map ^ k) C - T) ≤ ε + δ := by
  have h := (diamondNorm_sem_wait_sub_le hp.le hp1 hη hη1 hC k).trans
    (waitError_le hp hp1 hδ hk)
  calc diamondNorm (sem ((gadChannel p η).map ^ k) C - T)
      = diamondNorm ((sem ((gadChannel p η).map ^ k) C - sem (prepMap (thermal η)) C) +
          (sem (prepMap (thermal η)) C - T)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := diamondNorm_add_le _ _
    _ ≤ ε + δ := by linarith

/-- **The output state, assembled**: under the hypotheses of
`diamondNorm_sem_wait_sub_target_le`, for every input state `ρ` of the register the output of
the circuit with waiting ancillas is within trace norm `ε + δ` of the target output. -/
theorem traceNorm_sem_wait_sub_target_le {p η : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) {C : List (Step ι)} (hC : GatesBounded C) {T : Op ι →ₗ[ℂ] Op ι} {ε δ : ℝ}
    (hε : diamondNorm (sem (prepMap (thermal η)) C - T) ≤ ε) (hδ : 0 < δ) {k : ℕ}
    (hk : 2 * Real.log (4 * numPreps C / δ) ≤ p * k) {ρ : Op ι} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    rectangularTraceNorm (sem ((gadChannel p η).map ^ k) C ρ - T ρ) ≤ ε + δ := by
  have h := rectangularTraceNorm_map_le (sem ((gadChannel p η).map ^ k) C - T) ρ
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hρ, hρ1, Complex.one_re, mul_one,
    LinearMap.sub_apply] at h
  exact h.trans (diamondNorm_sem_wait_sub_target_le hp hp1 hη hη1 hC hε hδ hk)

/-! ### Dephasing: stored ancillas stay fresh, used ones cannot be reset -/

/-- **Stored ancillas stay fresh under dephasing** (Gottesman, Section 15.4.3, p. 295): a qubit
prepared in `|0⟩` and left for `k` steps under dephasing is exactly a fresh `|0⟩`. -/
theorem dephasing_pow_comp_prepMap_ground {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ((dephasingChannel p).map ^ k) ∘ₗ prepMap ground = prepMap ground := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, prepMap_apply, map_smul, pow_apply_eq_iterate,
    dephasing_iterate_ground hp hp1 k]

/-- **The weakened threshold for dephasing** (Gottesman, Section 15.4.3, p. 295): if the ancillas
are all prepared in `|0⟩` at the start and each waits `k` steps under dephasing before it is
used, the circuit is exactly the circuit with fresh ancillas; so it implements every target that
the fresh-ancilla circuit implements, with the same accuracy. One stored qubit is used up per
preparation, since used ancillas cannot be reset (`NonUnital.dephasing_no_reset`,
`dephasing_pow_excited`): the number of qubits is the number `N_P` of preparations, of the order
of the size of the circuit rather than its width. -/
theorem sem_stored_eq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (C : List (Step ι)) :
    sem (((dephasingChannel p).map ^ k) ∘ₗ prepMap ground) C = sem (prepMap ground) C := by
  rw [dephasing_pow_comp_prepMap_ground hp hp1 k]

/-- **Dephasing does not reset** (Gottesman, Section 15.4.3, p. 295: "with dephasing noise,
there is no way to reset used ancillas"): a used ancilla left in `|1⟩` stays in `|1⟩` for any
number of steps, so waiting is no substitute for a fresh preparation. -/
theorem dephasing_pow_excited {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ((dephasingChannel p).map ^ k) (Matrix.single 1 1 1) = Matrix.single 1 1 1 ∧
      Matrix.single 1 1 1 ≠ ground := by
  refine ⟨?_, fun h => ?_⟩
  · rw [pow_apply_eq_iterate]
    refine dephasing_iterate_of_diagonal hp hp1 (fun a b hab => ?_) k
    rw [single_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl hab
  · have := congrFun (congrFun h 1) 1
    simp [ground] at this

omit [Fintype ι] [DecidableEq ι] in
theorem numPreps_le_length (C : List (Step ι)) : numPreps C ≤ C.length :=
  List.countP_le_length

end Register

end WaitingAncillas
