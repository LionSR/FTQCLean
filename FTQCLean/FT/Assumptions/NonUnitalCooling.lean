/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.FreshAncilla
import FTQCLean.FT.Assumptions.NoiseModels

/-!
# Fresh ancillas from non-unital noise, and leakage detection

Gottesman's Section 15.4.3 asks what happens without fresh ancillas when the noise is not the
depolarizing channel, and Section 15.6.1 how leakage is detected.

**Non-unital noise.** A trace-preserving map that contracts the traceless matrices (for a qubit,
the Bloch ball) by a factor `μ < 1` has a unique fixed point of trace one, attracting every state
at the rate `μ ^ k`; if the map moves the maximally mixed state the fixed point is not maximally
mixed (`NonUnital.IsContraction.exists_unique_attracting_fixedPoint`). Amplitude damping is such a
contraction with fixed point `|0⟩` (`NonUnital.isContraction_amplitudeDamping`), so letting used
ancillas sit resets them to `|0⟩` to any accuracy (`NonUnital.exists_wait_hsNormSq_le`); the
generalized amplitude damping of a bath at finite temperature relaxes to a thermal state that is
not maximally mixed (`NonUnital.gadChannel_fixedPoint`), which as a preparation of `|0⟩` is `|0⟩`
with a bit flip of probability `1 - η` (`NonUnital.thermal_eq`).

**Algorithmic cooling.** The three-bit compression (the unitary writing the majority of three
bits into the first) turns three qubits of bias `δ` into one of bias `(3 δ - δ ^ 3) / 2`
(`NonUnital.marg0_compress`) without changing the purity (`NonUnital.hsNormSq_compress`);
iterated on independent groups, the bias tends to `1` for every `δ > 0`
(`NonUnital.tendsto_iterate_coolBias`) and stays `0` at `δ = 0`.

**Dephasing.** Ancillas stored in `|0⟩` stay fresh for any number of steps
(`NonUnital.dephasing_iterate_of_diagonal`), but no used ancilla can be reset: with unitaries and
dephasing a mixed state never becomes pure (`NonUnital.dephasing_no_reset`), so the `O(n T)`
ancillas of a computation must all be prepared at the start.

**Leakage detection.** For a qubit that can be lost (a unique lost state on which gates do
nothing), CNOT to an ancilla, `X`, CNOT, `X` flips the ancilla exactly when the qubit is present
(`LeakageDetection.detect_eq`) and does not disturb the computational state
(`LeakageDetection.detectU_apply`); replacing a lost qubit after detection turns loss into a
heralded erasure (`LeakageDetection.detectReplace_comp_loss`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 15.4.3, pp. 294–295, and Section 15.6.1, pp. 298–299.

## Main definitions

* `NonUnital.IsContraction`, `NonUnital.permU`, `NonUnital.ground`, `NonUnital.gadChannel`,
  `NonUnital.thermal`.
* `NonUnital.biasState`, `NonUnital.biasState3`, `NonUnital.compU`, `NonUnital.marg0`,
  `NonUnital.coolBias`.
* `LeakageDetection.Leaky`, `LeakageDetection.detectU`, `LeakageDetection.lossChannel`,
  `LeakageDetection.detectReplace`, `LeakageDetection.heralded`.

## Main statements

* `NonUnital.IsContraction.exists_unique_attracting_fixedPoint`: non-unital channels relax to a
  non-maximally-mixed fixed point.
* `NonUnital.hsNormSq_amplitudeDamping_iterate_sub_ground`, `NonUnital.exists_wait_hsNormSq_le`:
  resetting ancillas by waiting under amplitude damping.
* `NonUnital.gadChannel_fixedPoint`: a hot bath.
* `NonUnital.marg0_compress`, `NonUnital.tendsto_iterate_coolBias`: algorithmic cooling.
* `NonUnital.dephasing_iterate_of_diagonal`, `NonUnital.dephasing_no_reset`.
* `LeakageDetection.detect_eq`, `LeakageDetection.detectU_apply`,
  `LeakageDetection.detectReplace_comp_loss`.

## Not formalized

The threshold theorems themselves: for amplitude damping and for general non-unital noise they
need a threshold theorem for noise that is not stochastic (Section 15.8), and the book omits the
analysis for general non-unital noise; the weakened threshold for dephasing with polynomial
overhead and its optimality (the book states the optimality without proof). An upper bound
on the storage time under dephasing, `O(n / p)`, is `DephasingStorage.storage_time_bound` in
`FTQCLean.FT.Assumptions.DephasingStorage`. The cooling of
`3 ^ L` qubits is formalized as the recursion of the bias, not as one circuit on `3 ^ L` qubits.
-/

open Matrix Finset FreshAncilla

namespace NonUnital

/-! ### Permutation unitaries -/

section Perm

variable {β : Type} [Fintype β] [DecidableEq β]

/-- The unitary of a permutation `σ` of the basis: `U |y⟩ = |σ⁻¹ y⟩`, with entries
`U x y = [σ x = y]`. -/
def permU (σ : β → β) : Matrix β β ℂ := fun x y => if σ x = y then 1 else 0

theorem star_ite_one_zero (c : Prop) [Decidable c] :
    star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
  split_ifs <;> simp

/-- Conjugating by a permutation unitary permutes the entries. -/
theorem permU_mul_mul_conjTranspose_apply (σ : β → β) (M : Matrix β β ℂ) (x y : β) :
    (permU σ * M * (permU σ)ᴴ) x y = M (σ x) (σ y) := by
  simp only [permU, Matrix.mul_apply, conjTranspose_apply, star_ite_one_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero]
  simp [sum_ite_eq]

/-- The permutation unitary of an involution is unitary. -/
theorem permU_conjTranspose_mul {σ : β → β} (hσ : ∀ x, σ (σ x) = x) :
    (permU σ)ᴴ * permU σ = 1 := by
  ext x y
  simp only [permU, Matrix.mul_apply, conjTranspose_apply, star_ite_one_zero, ite_mul, one_mul,
    zero_mul, Matrix.one_apply]
  have : ∀ z, σ z = x ↔ z = σ x := fun z => ⟨fun h => by rw [← h, hσ], fun h => by rw [h, hσ]⟩
  simp only [this, sum_ite_eq', mem_univ, ite_true]
  rw [hσ]

end Perm

/-! ### Contracting channels have a unique attracting fixed point -/

section Contraction

variable {α : Type} [Fintype α]

theorem eq_zero_of_hsNormSq_eq_zero {X : Matrix α α ℂ} (h : hsNormSq X = 0) : X = 0 := by
  ext x y
  have := entry_normSq_le_hsNormSq X x y
  rw [h] at this
  exact Complex.normSq_eq_zero.mp (le_antisymm this (Complex.normSq_nonneg _))

/-- A trace-preserving linear map on matrices that contracts every traceless matrix by the factor
`μ` in the squared Hilbert-Schmidt norm. For a qubit channel this is a contraction of the Bloch
ball: the Bloch vector of a state is its traceless part. -/
structure IsContraction (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) (μ : ℝ) : Prop where
  trace_map : ∀ X, (Φ X).trace = X.trace
  contract : ∀ X : Matrix α α ℂ, X.trace = 0 → hsNormSq (Φ X) ≤ μ * hsNormSq X

namespace IsContraction

variable {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} {μ : ℝ}

/-- The traceless matrices. -/
def traceless : Submodule ℂ (Matrix α α ℂ) := LinearMap.ker (Matrix.traceLinearMap α ℂ ℂ)

theorem mem_traceless {X : Matrix α α ℂ} : X ∈ (traceless : Submodule ℂ (Matrix α α ℂ)) ↔
    X.trace = 0 := Iff.rfl

theorem trace_iterate (h : IsContraction Φ μ) (k : ℕ) (X : Matrix α α ℂ) :
    (Φ^[k] X).trace = X.trace := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, h.trace_map]

/-- Iterating the map contracts traceless matrices by `μ ^ k`. -/
theorem hsNormSq_iterate_le (h : IsContraction Φ μ) (hμ : 0 ≤ μ) (k : ℕ) {X : Matrix α α ℂ}
    (hX : X.trace = 0) : hsNormSq (Φ^[k] X) ≤ μ ^ k * hsNormSq X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (by rw [h.trace_map, hX])).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.contract X hX) (pow_nonneg hμ k)

/-- A contraction with `μ < 1` fixes no nonzero traceless matrix. -/
theorem eq_zero_of_map_eq (h : IsContraction Φ μ) (hμ : μ < 1) {X : Matrix α α ℂ}
    (hX : X.trace = 0) (hfix : Φ X = X) : X = 0 := by
  have h1 := h.contract X hX
  rw [hfix] at h1
  have h0 := hsNormSq_nonneg X
  exact eq_zero_of_hsNormSq_eq_zero (by nlinarith)

/-- **A contracting channel has a fixed point of trace one** (Gottesman, Section 15.4.3, p. 294).
`Φ - 1` is injective on the traceless matrices, hence onto them (finite dimension), and the
fixed point is `ρ₀ + X` for the traceless `X` with `Φ X - X = ρ₀ - Φ ρ₀`. -/
theorem exists_fixedPoint (h : IsContraction Φ μ) (hμ : μ < 1) {ρ₀ : Matrix α α ℂ}
    (hρ₀ : ρ₀.trace = 1) : ∃ ρ : Matrix α α ℂ, ρ.trace = 1 ∧ Φ ρ = ρ := by
  let T : (traceless : Submodule ℂ (Matrix α α ℂ)) →ₗ[ℂ] (traceless : Submodule ℂ _) :=
    (Φ - LinearMap.id).restrict fun X hX => by
      rw [mem_traceless] at hX ⊢
      simp [h.trace_map, hX]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have hX' : Φ X.val - X.val = 0 := congrArg Subtype.val hX
    exact Subtype.ext (h.eq_zero_of_map_eq hμ X.property (sub_eq_zero.mp hX'))
  have hb : ρ₀ - Φ ρ₀ ∈ (traceless : Submodule ℂ (Matrix α α ℂ)) := by
    rw [mem_traceless, trace_sub, h.trace_map, sub_self]
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨_, hb⟩
  have hX' : Φ X.val - X.val = ρ₀ - Φ ρ₀ := congrArg Subtype.val hX
  refine ⟨ρ₀ + X.val, ?_, ?_⟩
  · rw [trace_add, hρ₀, mem_traceless.mp X.property, add_zero]
  · rw [map_add]
    rw [sub_eq_sub_iff_add_eq_add] at hX'
    rw [add_comm (Φ ρ₀)]
    exact hX'

/-- The fixed point of trace one is unique. -/
theorem fixedPoint_unique (h : IsContraction Φ μ) (hμ : μ < 1) {ρ σ : Matrix α α ℂ}
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1) (hρf : Φ ρ = ρ) (hσf : Φ σ = σ) : ρ = σ :=
  sub_eq_zero.mp (h.eq_zero_of_map_eq hμ (by rw [trace_sub, hρ, hσ, sub_self])
    (by rw [map_sub, hρf, hσf]))

/-- **Exponential convergence to the fixed point** (Gottesman, Section 15.4.3, p. 294: "the state
of the qubit will approach exponentially close to some fixed point"). Every matrix of trace one
approaches the fixed point `ρ` at the rate `μ ^ k`. -/
theorem hsNormSq_iterate_sub_le (h : IsContraction Φ μ) (hμ : 0 ≤ μ) {ρ σ : Matrix α α ℂ}
    (hρ : ρ.trace = 1) (hρf : Φ ρ = ρ) (hσ : σ.trace = 1) (k : ℕ) :
    hsNormSq (Φ^[k] σ - ρ) ≤ μ ^ k * hsNormSq (σ - ρ) := by
  have hfix : Φ^[k] ρ = ρ := Function.iterate_fixed hρf k
  have hsub : ∀ j, Φ^[j] (σ - ρ) = Φ^[j] σ - Φ^[j] ρ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, ← Function.iterate_succ_apply' (f := Φ),
        ← Function.iterate_succ_apply' (f := Φ)]
  have : Φ^[k] σ - ρ = Φ^[k] (σ - ρ) := by rw [hsub, hfix]
  rw [this]
  exact h.hsNormSq_iterate_le hμ k (by rw [trace_sub, hρ, hσ, sub_self])

/-- The iterates converge to the fixed point. -/
theorem tendsto_hsNormSq_iterate_sub (h : IsContraction Φ μ) (hμ : 0 ≤ μ) (hμ1 : μ < 1)
    {ρ σ : Matrix α α ℂ} (hρ : ρ.trace = 1) (hρf : Φ ρ = ρ) (hσ : σ.trace = 1) :
    Filter.Tendsto (fun k => hsNormSq (Φ^[k] σ - ρ)) Filter.atTop (nhds 0) := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hμ hμ1).mul_const (hsNormSq (σ - ρ))
  rw [zero_mul] at hlim
  exact squeeze_zero (fun k => hsNormSq_nonneg _)
    (fun k => h.hsNormSq_iterate_sub_le hμ hρ hρf hσ k) hlim

/-- **Non-unital channels relax to a non-maximally-mixed fixed point** (Gottesman,
Section 15.4.3, p. 294: "if the channel is repeatedly applied to the qubit ... the state of the
qubit will approach exponentially close to some fixed point ... for other non-unital channels, it
can be any non-maximally mixed state"). A trace-preserving map that contracts the traceless
matrices by `μ < 1`, and moves the matrix `ρ₀` of trace one (for a non-unital channel, the
maximally mixed state), has a unique fixed point of trace one; it is not `ρ₀`, and every matrix of
trace one approaches it at the rate `μ ^ k`. -/
theorem exists_unique_attracting_fixedPoint (h : IsContraction Φ μ) (hμ0 : 0 ≤ μ) (hμ : μ < 1)
    {ρ₀ : Matrix α α ℂ} (hρ₀ : ρ₀.trace = 1) (hnon : Φ ρ₀ ≠ ρ₀) :
    ∃ ρ : Matrix α α ℂ, ρ.trace = 1 ∧ Φ ρ = ρ ∧ ρ ≠ ρ₀ ∧
      (∀ σ : Matrix α α ℂ, σ.trace = 1 → Φ σ = σ → σ = ρ) ∧
      ∀ σ : Matrix α α ℂ, σ.trace = 1 → ∀ k,
        hsNormSq (Φ^[k] σ - ρ) ≤ μ ^ k * hsNormSq (σ - ρ) := by
  obtain ⟨ρ, hρ, hρf⟩ := h.exists_fixedPoint hμ hρ₀
  exact ⟨ρ, hρ, hρf, fun he => hnon (he ▸ hρf),
    fun σ hσ hσf => h.fixedPoint_unique hμ hσ hρ hσf hρf,
    fun σ hσ k => h.hsNormSq_iterate_sub_le hμ0 hρ hρf hσ k⟩

end IsContraction

end Contraction

/-! ### Amplitude damping and generalized amplitude damping -/

section Qubit

theorem hsNormSq_qubit (X : Matrix (ZMod 2) (ZMod 2) ℂ) :
    hsNormSq X = Complex.normSq (X 0 0) + Complex.normSq (X 0 1) + Complex.normSq (X 1 0) +
      Complex.normSq (X 1 1) := by
  simp only [hsNormSq, sum_zmod2]
  ring

theorem trace_qubit (X : Matrix (ZMod 2) (ZMod 2) ℂ) : X.trace = X 0 0 + X 1 1 := by
  simp [trace, sum_zmod2]

/-- The contraction estimate shared by the damping channels: on a traceless matrix the diagonal
shrinks by `1 - p` and the coherences by `√(1 - p)`. -/
theorem hsNormSq_le_of_damping {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {X Y : Matrix (ZMod 2) (ZMod 2) ℂ}
    (h0 : Y 0 0 = ((1 - p : ℝ) : ℂ) * X 0 0) (h1 : Y 1 1 = ((1 - p : ℝ) : ℂ) * X 1 1)
    (h01 : Y 0 1 = ((√(1 - p) : ℝ) : ℂ) * X 0 1) (h10 : Y 1 0 = ((√(1 - p) : ℝ) : ℂ) * X 1 0) :
    hsNormSq Y ≤ (1 - p) * hsNormSq X := by
  rw [hsNormSq_qubit, hsNormSq_qubit, h0, h1, h01, h10]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (by linarith)]
  have hq : (1 - p) * (1 - p) ≤ 1 - p := by nlinarith
  have := mul_le_mul_of_nonneg_right hq
    (add_nonneg (Complex.normSq_nonneg (X 0 0)) (Complex.normSq_nonneg (X 1 1)))
  nlinarith [Complex.normSq_nonneg (X 0 1), Complex.normSq_nonneg (X 1 0)]

/-- **Amplitude damping is a contraction** with factor `1 - p` in the squared Hilbert-Schmidt
norm of traceless matrices. -/
theorem isContraction_amplitudeDamping {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsContraction (amplitudeDampingChannel p).map (1 - p) where
  trace_map := KrausFamily.isTP_iff_forall_trace_map.mp (isTP_amplitudeDampingChannel hp hp1)
  contract X hX := by
    obtain ⟨h0, h01, h10, h1⟩ := map_amplitudeDampingChannel_apply hp hp1 X
    rw [trace_qubit] at hX
    refine hsNormSq_le_of_damping hp hp1 ?_ h1 h01 h10
    rw [h0, show X 1 1 = -X 0 0 by linear_combination hX]
    push_cast
    ring

/-- The ground state `|0⟩⟨0|`. -/
def ground : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.single 0 0 1

/-- `|0⟩` is the fixed point of amplitude damping. -/
theorem map_amplitudeDamping_ground {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (amplitudeDampingChannel p).map ground = ground := by
  obtain ⟨h0, h01, h10, h1⟩ := map_amplitudeDampingChannel_apply hp hp1 ground
  ext a b
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rw [h0]; simp [ground]
  · rw [h01]; simp [ground]
  · rw [h10]; simp [ground]
  · rw [h1]; simp [ground]

/-- **Waiting resets used ancillas** (Gottesman, Section 15.4.3, p. 294: "The used ancillas will
contain a lot of entropy, so we let them sit for a while. They eventually relax back to the
ground state, making them once more suitable for use"). After `k` steps of amplitude damping,
every state of trace one is within `(1 - p) ^ k` of `|0⟩` in the squared Hilbert-Schmidt norm,
relative to its initial distance: the reset ancilla behaves as a preparation of `|0⟩` with an
error that decays exponentially with the waiting time. -/
theorem hsNormSq_amplitudeDamping_iterate_sub_ground {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (ZMod 2) (ZMod 2) ℂ} (hρ : ρ.trace = 1) (k : ℕ) :
    hsNormSq ((amplitudeDampingChannel p).map^[k] ρ - ground) ≤
      (1 - p) ^ k * hsNormSq (ρ - ground) :=
  (isContraction_amplitudeDamping hp hp1).hsNormSq_iterate_sub_le (by linarith)
    (by simp [ground]) (map_amplitudeDamping_ground hp hp1) hρ k

/-- **Any preparation accuracy by waiting long enough**: for damping `p > 0` and every target
`ε > 0` there is a waiting time after which every used ancilla is within `ε` of `|0⟩`. Below the
threshold for preparation errors, this supplies the fresh ancillas of the threshold theorem
(Gottesman, Section 15.4.3, p. 294: "For a weak enough amplitude damping channel, a threshold
theorem is once again possible"). -/
theorem exists_wait_hsNormSq_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {ρ : Matrix (ZMod 2) (ZMod 2) ℂ} (hρ : ρ.trace = 1) :
    ∃ k, hsNormSq ((amplitudeDampingChannel p).map^[k] ρ - ground) ≤ ε := by
  have h := (isContraction_amplitudeDamping hp.le hp1).tendsto_hsNormSq_iterate_sub
    (by linarith) (by linarith) (by simp [ground])
    (map_amplitudeDamping_ground hp.le hp1) hρ
  obtain ⟨k, hk⟩ := (h.eventually (ge_mem_nhds hε)).exists
  exact ⟨k, hk⟩

/-- The generalized amplitude damping channel (amplitude damping towards a bath at finite
temperature): with probability `η` the qubit decays towards `|0⟩`, with probability `1 - η`
towards `|1⟩`, each with decay probability `p`. -/
noncomputable def gadChannel (p η : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture ![η, η, 1 - η, 1 - η]
    ![Matrix.diagonal fun a ↦ if a = 0 then 1 else ((√(1 - p) : ℝ) : ℂ),
      ((√p : ℝ) : ℂ) • Matrix.single 0 1 1,
      Matrix.diagonal fun a ↦ if a = 0 then ((√(1 - p) : ℝ) : ℂ) else 1,
      ((√p : ℝ) : ℂ) • Matrix.single 1 0 1]

/-- The entries of the generalized amplitude damping channel. -/
theorem map_gadChannel_apply {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (gadChannel p η).map ρ 0 0 = ρ 0 0 + p * (η * ρ 1 1 - (1 - η) * ρ 0 0) ∧
      (gadChannel p η).map ρ 1 1 = ρ 1 1 + p * ((1 - η) * ρ 0 0 - η * ρ 1 1) ∧
      (gadChannel p η).map ρ 0 1 = (√(1 - p) : ℝ) * ρ 0 1 ∧
      (gadChannel p η).map ρ 1 0 = (√(1 - p) : ℝ) * ρ 1 0 := by
  have hw : ∀ i, 0 ≤ (![η, η, 1 - η, 1 - η] : Fin 4 → ℝ) i := fun i => by
    fin_cases i <;> simp <;> linarith
  have hs : ((√(1 - p) : ℝ) : ℂ) * ((√(1 - p) : ℝ) : ℂ) = 1 - (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have hs' : ((√p : ℝ) : ℂ) * ((√p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  rw [gadChannel, KrausFamily.map_mixture hw, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Complex.conj_ofReal]
  · linear_combination (η : ℂ) * ρ 1 1 * hs' + (1 - (η : ℂ)) * ρ 0 0 * hs
  · linear_combination (η : ℂ) * ρ 1 1 * hs + (1 - (η : ℂ)) * ρ 0 0 * hs'
  · ring
  · ring

/-- Generalized amplitude damping is a contraction with factor `1 - p`. -/
theorem isContraction_gadChannel {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) : IsContraction (gadChannel p η).map (1 - p) where
  trace_map X := by
    obtain ⟨h0, h1, -, -⟩ := map_gadChannel_apply hp hp1 hη hη1 X
    rw [trace_qubit, trace_qubit, h0, h1]
    ring
  contract X hX := by
    obtain ⟨h0, h1, h01, h10⟩ := map_gadChannel_apply hp hp1 hη hη1 X
    rw [trace_qubit] at hX
    have h11 : X 1 1 = -X 0 0 := by linear_combination hX
    refine hsNormSq_le_of_damping hp hp1 ?_ ?_ h01 h10
    · rw [h0, h11]; push_cast; ring
    · rw [h1, h11]; push_cast; ring

/-- The thermal state `η |0⟩⟨0| + (1 - η) |1⟩⟨1|`, the fixed point of generalized amplitude
damping. As a preparation of `|0⟩`, it is `|0⟩` followed by a bit flip with probability `1 - η`
(Gottesman, Section 15.4.3, p. 295: "the entropy in a qubit at the fixed point just acts like a
small preparation error rate"). -/
noncomputable def thermal (η : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦ if a = 0 then (η : ℂ) else ((1 - η : ℝ) : ℂ)

theorem thermal_eq (η : ℝ) :
    thermal η = (η : ℂ) • ground + ((1 - η : ℝ) : ℂ) • (pauliX * ground * pauliXᴴ) := by
  ext a b
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [thermal, ground, pauliX, Matrix.mul_apply, sum_zmod2, Matrix.single_apply]

theorem thermal_apply (η : ℝ) :
    thermal η 0 0 = η ∧ thermal η 1 1 = ((1 - η : ℝ) : ℂ) ∧ thermal η 0 1 = 0 ∧
      thermal η 1 0 = 0 := by
  simp [thermal]

theorem map_gadChannel_thermal {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (gadChannel p η).map (thermal η) = thermal η := by
  obtain ⟨h0, h1, h01, h10⟩ := map_gadChannel_apply hp hp1 hη hη1 (thermal η)
  obtain ⟨t0, t1, t01, t10⟩ := thermal_apply η
  ext a b
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rw [h0, t0, t1]; push_cast; ring
  · rw [h01, t01, mul_zero]
  · rw [h10, t10, mul_zero]
  · rw [h1, t0, t1]; push_cast; ring

/-- Generalized amplitude damping moves the maximally mixed state unless `p = 0` or `η = 1 / 2`:
it is non-unital for every bath that is not at infinite temperature. -/
theorem map_gadChannel_half_ne {p η : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hηh : η ≠ 1 / 2) :
    (gadChannel p η).map ((1 / 2 : ℂ) • 1) ≠ (1 / 2 : ℂ) • 1 := by
  intro h
  have h0 := (map_gadChannel_apply hp.le hp1 hη hη1 ((1 / 2 : ℂ) • 1)).1
  have e00 : ((1 / 2 : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) 0 0 = 1 / 2 := by simp
  have e11 : ((1 / 2 : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) 1 1 = 1 / 2 := by simp
  rw [h, e00, e11] at h0
  have h2 : ((p * (2 * η - 1) / 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination (-1 : ℂ) * h0
  have h3 : p * (2 * η - 1) / 2 = 0 := by exact_mod_cast h2
  rcases mul_eq_zero.mp (by linarith : p * (2 * η - 1) = 0) with h | h
  · linarith
  · exact hηh (by linarith)

/-- **A hot bath still cools to a non-maximally-mixed state** (Gottesman, Section 15.4.3, p. 295:
"even if qubits equilibrate to a bath which is very hot (but finite temperature)"). For
generalized amplitude damping with `p > 0` and `η ≠ 1 / 2`, the thermal state is the unique
fixed point of trace one, it is not maximally mixed, and every state approaches it at the rate
`(1 - p) ^ k`. -/
theorem gadChannel_fixedPoint {p η : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hηh : η ≠ 1 / 2) :
    thermal η ≠ (1 / 2 : ℂ) • 1 ∧
      (∀ σ : Matrix (ZMod 2) (ZMod 2) ℂ, σ.trace = 1 → (gadChannel p η).map σ = σ →
        σ = thermal η) ∧
      ∀ σ : Matrix (ZMod 2) (ZMod 2) ℂ, σ.trace = 1 → ∀ k,
        hsNormSq ((gadChannel p η).map^[k] σ - thermal η) ≤
          (1 - p) ^ k * hsNormSq (σ - thermal η) := by
  have hc := isContraction_gadChannel hp.le hp1 hη hη1
  have htr : (thermal η).trace = 1 := by
    rw [trace_qubit]; simp [thermal]
  have hfix := map_gadChannel_thermal hp.le hp1 hη hη1
  refine ⟨fun he => map_gadChannel_half_ne hp hp1 hη hη1 hηh (he ▸ hfix), fun σ hσ hσf =>
    hc.fixedPoint_unique (by linarith) hσ htr hσf hfix, fun σ hσ k =>
    hc.hsNormSq_iterate_sub_le (by linarith) htr hfix hσ k⟩

end Qubit

/-! ### Algorithmic cooling: the three-bit compression -/

section Cooling

/-- Three qubits. -/
abbrev Q3 := ZMod 2 × ZMod 2 × ZMod 2

/-- The probability of the basis state `a` of a qubit with bias `δ`. -/
noncomputable def pr (δ : ℝ) (a : ZMod 2) : ℂ :=
  if a = 0 then ((1 + δ) / 2 : ℝ) else ((1 - δ) / 2 : ℝ)

/-- A qubit in the diagonal state with bias `δ`: populations `(1 ± δ) / 2`. -/
noncomputable def biasState (δ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.diagonal (pr δ)

/-- Three independent qubits with bias `δ`. -/
noncomputable def biasState3 (δ : ℝ) : Matrix Q3 Q3 ℂ :=
  Matrix.diagonal fun x => pr δ x.1 * pr δ x.2.1 * pr δ x.2.2

/-- The permutation of the three-bit compression: it exchanges `|011⟩` and `|100⟩`, so that the
first bit becomes the majority of the three. -/
def compPerm : Equiv.Perm Q3 := Equiv.swap (0, 1, 1) (1, 0, 0)

theorem compPerm_compPerm (x : Q3) : compPerm (compPerm x) = x := Equiv.swap_apply_self _ _ _

/-- The unitary of the compression. -/
def compU : Matrix Q3 Q3 ℂ := permU compPerm

theorem compU_conjTranspose_mul : compUᴴ * compU = 1 :=
  permU_conjTranspose_mul compPerm_compPerm

theorem compU_mul_diagonal_mul (d : Q3 → ℂ) :
    compU * Matrix.diagonal d * compUᴴ = Matrix.diagonal (d ∘ compPerm) := by
  ext x y
  rw [compU, permU_mul_mul_conjTranspose_apply, diagonal_apply, diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right ((Function.LeftInverse.injective compPerm_compPerm).ne h), ite_eq_right h]

/-- The reduced state of the first of three qubits (the partial trace over the other two). -/
def marg0 (M : Matrix Q3 Q3 ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a a' => ∑ b, ∑ c, M (a, b, c) (a', b, c)

/-- The bias after one compression step: `(3 δ - δ ^ 3) / 2`. -/
noncomputable def coolBias (δ : ℝ) : ℝ := (3 * δ - δ ^ 3) / 2

/-- **The three-bit compression of algorithmic cooling** (Gottesman, Section 15.4.3, p. 295:
"algorithmic cooling ... uses unitary operators to rearrange the entropy in a system, shuffling
most of it into a smaller number of qubits and producing a few nearly pure qubits"). Three
qubits of bias `δ`, after the unitary that writes the majority of the three bits into the first,
leave the first qubit with bias `(3 δ - δ ^ 3) / 2`. -/
theorem marg0_compress (δ : ℝ) :
    marg0 (compU * biasState3 δ * compUᴴ) = biasState (coolBias δ) := by
  rw [biasState3, compU_mul_diagonal_mul]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  ext a a'
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases a' with rfl | rfl <;>
    simp [marg0, biasState, sum_zmod2, compPerm, Equiv.swap_apply_def, pr,
      coolBias, h01, h01.symm] <;> ring

/-- Unitaries conserve the purity: the compression moves entropy, it does not remove it. -/
theorem hsNormSq_compress (ρ : Matrix Q3 Q3 ℂ) : hsNormSq (compU * ρ * compUᴴ) = hsNormSq ρ :=
  hsNormSq_unitary_conj compU_conjTranspose_mul ρ

/-- Nothing to cool at infinite temperature: compression leaves bias `0` at `0`. -/
theorem coolBias_zero : coolBias 0 = 0 := by simp [coolBias]

theorem one_sub_coolBias (δ : ℝ) : 1 - coolBias δ = (1 - δ) ^ 2 * (2 + δ) / 2 := by
  unfold coolBias; ring

/-- Compression strictly increases a bias in `(0, 1)`. -/
theorem lt_coolBias {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : δ < coolBias δ := by
  unfold coolBias
  nlinarith [mul_pos h0 (mul_pos (sub_pos.mpr h1) (by linarith : (0:ℝ) < 1 + δ))]

theorem le_coolBias {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : δ ≤ coolBias δ := by
  unfold coolBias
  nlinarith [mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0:ℝ) ≤ 1 + δ))]

theorem coolBias_le_one {δ : ℝ} (h0 : 0 ≤ δ) : coolBias δ ≤ 1 := by
  have := one_sub_coolBias δ
  nlinarith [sq_nonneg (1 - δ)]

/-- **Recursive algorithmic cooling purifies** (Gottesman, Section 15.4.3, p. 295). Iterating the
compression on qubits cooled at the previous level (three disjoint groups give three
independent qubits), the error `(1 - δ_L) / 2` of the cooled qubit tends to zero for every
initial bias `δ > 0`, that is, for every fixed point that is not maximally mixed. -/
theorem tendsto_iterate_coolBias {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Filter.Tendsto (fun L => coolBias^[L] δ) Filter.atTop (nhds 1) := by
  set r := (2 - δ - δ ^ 2) / 2
  have hr0 : 0 ≤ r := by simp only [r]; nlinarith
  have hr1 : r < 1 := by simp only [r]; nlinarith
  have hbd : ∀ L, δ ≤ coolBias^[L] δ ∧ coolBias^[L] δ ≤ 1 ∧
      1 - coolBias^[L] δ ≤ r ^ L * (1 - δ) := by
    intro L
    induction L with
    | zero => simp [h1]
    | succ L ih =>
      obtain ⟨ha, hb, hc⟩ := ih
      set x := coolBias^[L] δ
      rw [Function.iterate_succ_apply']
      refine ⟨ha.trans (le_coolBias (by linarith) hb), coolBias_le_one (by linarith), ?_⟩
      rw [one_sub_coolBias, pow_succ]
      have hx : (1 - x) * (2 + x) / 2 ≤ r := by simp only [r]; nlinarith
      calc (1 - x) ^ 2 * (2 + x) / 2 = (1 - x) * ((1 - x) * (2 + x) / 2) := by ring
        _ ≤ (r ^ L * (1 - δ)) * r := mul_le_mul hc hx (by nlinarith) (by nlinarith)
        _ = r ^ L * r * (1 - δ) := by ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (1 - δ)
  rw [zero_mul] at hlim
  have hsq : Filter.Tendsto (fun L => 1 - coolBias^[L] δ) Filter.atTop (nhds 0) :=
    squeeze_zero (fun L => by linarith [(hbd L).2.1]) (fun L => (hbd L).2.2) hlim
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
  simpa using this

end Cooling

/-! ### Dephasing: stored ancillas stay fresh, used ones cannot be reset -/

section Dephasing

/-- **Ancillas stored under dephasing stay fresh** (Gottesman, Section 15.4.3, p. 295: "If we
prepare ancillas at the beginning of the computation in the state `|0⟩`, they will stay there
unchanged until we need them"). Any number of steps of dephasing leaves a classical (diagonal)
state, in particular `|0⟩`, unchanged, so the `O(n T)` ancillas of a computation can all be
prepared at the start. -/
theorem dephasing_iterate_of_diagonal {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix (ZMod 2) (ZMod 2) ℂ} (hρ : ∀ a b, a ≠ b → ρ a b = 0) (k : ℕ) :
    (dephasingChannel p).map^[k] ρ = ρ :=
  Function.iterate_fixed (map_dephasingChannel_of_diagonal hp hp1 hρ) k

theorem dephasing_iterate_ground {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (dephasingChannel p).map^[k] ground = ground :=
  dephasing_iterate_of_diagonal hp hp1 (fun a b h => by
    rw [ground, Matrix.single_apply, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl h) k

theorem hsNormSq_single {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    hsNormSq (Matrix.single a a (1 : ℂ)) = 1 := by
  simp only [hsNormSq, Matrix.single_apply]
  rw [sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Dephasing cannot reset a used ancilla** (Gottesman, Section 15.4.3, p. 295: "with dephasing
noise, there is no way to reset used ancillas"). Under any sequence of unitaries interleaved with
dephasing, a state that starts mixed (purity below one) never becomes a pure basis state. So
every ancilla used for error correction is lost for good, and a computation of `T` steps on `n`
qubits needs all its `O(n T)` ancillas from the start. -/
theorem dephasing_no_reset {α : Type} [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ]
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) {V : κ → Matrix α α ℂ}
    (hV : ∀ k, (V k)ᴴ * V k = 1) (U : ℕ → Matrix α α ℂ) (hU : ∀ t, (U t)ᴴ * U t = 1)
    (ρ : ℕ → Matrix α α ℂ)
    (hρ : ∀ t, ρ (t + 1) = (KrausFamily.mixture w V).map (U t * ρ t * (U t)ᴴ))
    (hmix : hsNormSq (ρ 0) < 1) (t : ℕ) (a : α) : ρ t ≠ Matrix.single a a 1 := by
  intro h
  have := hsNormSq_unital_evolve_le hw hw1 hV U hU ρ hρ t
  rw [h, hsNormSq_single] at this
  linarith

end Dephasing

end NonUnital

/-! ### Leakage detection (Section 15.6.1) -/

namespace LeakageDetection

/-- A qubit that can be lost: the computational states `inl c` and the unique state `inr ()` of
a lost qubit (Gottesman, Section 15.6.1, p. 299: "there is usually a unique state resulting from
the leakage"). -/
abbrev Leaky := ZMod 2 ⊕ Unit

/-- The value a gate sees as control: a lost qubit does nothing (p. 299: "attempting a gate after
a leakage error of this type often produces no result at all"). -/
def ctrlBit : Leaky → ZMod 2
  | .inl c => c
  | .inr _ => 0

/-- The CNOT from a possibly lost qubit to an ancilla. -/
def cnotL (x : Leaky × ZMod 2) : Leaky × ZMod 2 := (x.1, x.2 + ctrlBit x.1)

/-- The `X` gate on a possibly lost qubit. -/
def xL (x : Leaky × ZMod 2) : Leaky × ZMod 2 :=
  (match x.1 with
    | .inl c => .inl (c + 1)
    | .inr u => .inr u, x.2)

/-- The flag: `1` for a qubit that is present, `0` for a lost one. -/
def present : Leaky → ZMod 2
  | .inl _ => 1
  | .inr _ => 0

/-- **The leakage-detection circuit** (Gottesman, Section 15.6.1, p. 299: "fault-free gates
always produce the same effect, which will be different from the effect of the gate when the
qubit has not leaked. Therefore, a small circuit can usually detect the leakage"). CNOT to an
ancilla, `X`, CNOT, `X`: a qubit that is present flips the ancilla exactly once, whichever its
value, and is restored; a lost qubit leaves the ancilla alone. -/
theorem detect_eq (x : Leaky × ZMod 2) : xL (cnotL (xL (cnotL x))) = (x.1, x.2 + present x.1) := by
  obtain ⟨c | u, a⟩ := x
  · have : ∀ c : ZMod 2, c + 1 + 1 = c := by decide
    have h2 : ∀ a c : ZMod 2, a + c + (c + 1) = a + 1 := by decide
    simp [xL, cnotL, ctrlBit, present, this, h2]
  · simp [xL, cnotL, ctrlBit, present]

/-- The permutation of the detection circuit: the ancilla gains the flag of the data qubit. -/
def detectPerm (x : Leaky × ZMod 2) : Leaky × ZMod 2 := (x.1, x.2 + present x.1)

theorem detectPerm_detectPerm (x : Leaky × ZMod 2) : detectPerm (detectPerm x) = x := by
  have : ∀ a b : ZMod 2, a + b + b = a := by decide
  simp [detectPerm, this]

/-- The detection circuit as a unitary on the data qubit and the ancilla. -/
def detectU : Matrix (Leaky × ZMod 2) (Leaky × ZMod 2) ℂ := NonUnital.permU detectPerm

theorem detectU_conjTranspose_mul : detectUᴴ * detectU = 1 :=
  NonUnital.permU_conjTranspose_mul detectPerm_detectPerm

/-- **Leakage detection does not disturb the data**: run on the data state `ρ` and an ancilla in
`|0⟩`, the circuit leaves the joint state whose entry at `(x, a), (y, b)` is `ρ x y` when the
ancilla values are the flags of `x` and `y`, and `0` otherwise. Measuring the ancilla therefore
tells whether the qubit is present (with probability the weight of the computational block), and
leaves the computational block of `ρ` unchanged when it is. -/
theorem detectU_apply (ρ : Matrix Leaky Leaky ℂ) (x y : Leaky × ZMod 2) :
    (detectU * Matrix.kronecker ρ (Matrix.single (0 : ZMod 2) (0 : ZMod 2) (1 : ℂ)) *
        detectUᴴ) x y =
      if x.2 = present x.1 ∧ y.2 = present y.1 then ρ x.1 y.1 else 0 := by
  rw [detectU, NonUnital.permU_mul_mul_conjTranspose_apply]
  have h : ∀ a b : ZMod 2, 0 = a + b ↔ a = b := by decide
  change ρ (detectPerm x).1 (detectPerm y).1 *
    Matrix.single (0 : ZMod 2) 0 (1 : ℂ) (detectPerm x).2 (detectPerm y).2 = _
  simp only [detectPerm, Matrix.single_apply, h]
  split_ifs <;> simp

/-- The loss channel: the qubit is lost with probability `p` (the erasure channel of Gottesman,
eq. (1.27), with the flag state the lost state `inr ()`). -/
noncomputable def lossChannel (p : ℝ) : KrausFamily (ZMod 2) Leaky :=
  ⟨Option (ZMod 2), fun j => j.elim (((√(1 - p) : ℝ) : ℂ) • Leakage.compIncl)
    fun c => ((√p : ℝ) : ℂ) • Matrix.single (.inr ()) c 1⟩

theorem lossChannel_map_apply {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : Matrix (ZMod 2) (ZMod 2) ℂ) (u v : Leaky) :
    (lossChannel p).map σ u v =
      (match u, v with
        | .inl a, .inl b => ((1 - p : ℝ) : ℂ) * σ a b
        | .inr _, .inr _ => (p : ℂ) * σ.trace
        | _, _ => 0) := by
  have hs : ((√(1 - p) : ℝ) : ℂ) * ((√(1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hs' : ((√p : ℝ) : ℂ) * ((√p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  erw [Fintype.sum_option]
  rcases u with a | ⟨⟩ <;> rcases v with b | ⟨⟩ <;>
    simp [lossChannel, Matrix.mul_apply, Matrix.single_apply, sum_zmod2,
      Complex.conj_ofReal, trace]
  · push_cast at hs
    linear_combination σ a b * hs
  · linear_combination (σ 0 0 + σ 1 1) * hs'

/-- Detect the leakage, record the flag, and replace a lost qubit by a fresh `|0⟩` (Gottesman,
Section 15.6.1, p. 299: "Once we know the qubit has leaked, we must replace it with a new
qubit"). The output is the data qubit and the flag. -/
def detectReplace : KrausFamily Leaky (ZMod 2 × ZMod 2) :=
  ⟨Bool, fun j => if j then Matrix.of fun (x : ZMod 2 × ZMod 2) (y : Leaky) =>
      if y = .inl x.1 ∧ x.2 = 1 then 1 else 0
    else Matrix.single (0, 0) (.inr ()) 1⟩

theorem detectReplace_map_apply (ρ : Matrix Leaky Leaky ℂ) (x y : ZMod 2 × ZMod 2) :
    detectReplace.map ρ x y =
      (if x.2 = 1 ∧ y.2 = 1 then ρ (.inl x.1) (.inl y.1) else 0) +
        (if x = (0, 0) ∧ y = (0, 0) then ρ (.inr ()) (.inr ()) else 0) := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  erw [Fintype.sum_bool]
  simp [detectReplace, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single_apply]
  have e1 : ((0, 0) = y) ↔ y = (0, 0) := eq_comm
  have e2 : ((0, 0) = x) ↔ x = (0, 0) := eq_comm
  by_cases hx : x.2 = 1 <;> by_cases hy : y.2 = 1 <;>
    simp [hx, hy, e1, e2, ite_and] <;>
    by_cases hx0 : x = (0, 0) <;> by_cases hy0 : y = (0, 0) <;> simp [hx0, hy0]

/-- The heralded erasure: with probability `1 - p` the data state `σ` with flag `1`, with
probability `p` a fresh `|0⟩` with flag `0`. -/
noncomputable def heralded (p : ℝ) (σ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  fun x y => if x.2 = 1 ∧ y.2 = 1 then ((1 - p : ℝ) : ℂ) * σ x.1 y.1
    else if x = (0, 0) ∧ y = (0, 0) then (p : ℂ) * σ.trace else 0

/-- **Replacing a detected lost qubit gives an erasure** (Gottesman, Section 15.6.1, p. 299:
"This qubit will not necessarily be in the same state as the old qubit, but at this point we can
treat it as a conventional erasure error: The data has undergone an error, but we know which
qubit was affected"). Loss with probability `p`, followed by detection and replacement, is the
heralded erasure: the data is either untouched (flag `1`) or replaced by a state that does not
depend on it (flag `0`), and the flag says which. -/
theorem detectReplace_comp_loss {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (detectReplace.comp (lossChannel p)).map σ = heralded p σ := by
  ext x y
  rw [KrausFamily.map_comp, detectReplace_map_apply, lossChannel_map_apply hp hp1,
    lossChannel_map_apply hp hp1]
  simp only [heralded]
  by_cases h1 : x.2 = 1 ∧ y.2 = 1
  · have h2 : ¬ (x = (0, 0) ∧ y = (0, 0)) := by
      rintro ⟨rfl, -⟩
      exact absurd h1.1 (by decide)
    simp [h1, h2]
  · simp only [h1, ite_false, zero_add]

end LeakageDetection
