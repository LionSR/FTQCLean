/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QuantumThreshold
import FTQCLean.FT.Assumptions.PhaseCodeThreshold

/-!
# Fault tolerance relative to an error class

Gottesman's Section 15.7.2 calls a gadget fault-tolerant for phase errors "if it uses only
phase-error-friendly locations and satisfies the usual fault-tolerant properties, but for numbers
of phase errors instead of numbers of general Pauli errors", and defers "a more general
discussion of what it means to be fault-tolerant beyond the usual definitions" to Section 16.3,
whose text is a heading only in the 2026 draft. This file gives that general definition in the
library's threshold framework (`NoisyCircuit`, `AdvNoise`, `LevelReduction`), proves the threshold
theorem parametrized by the class, and instantiates it.

## The definition

* An **error class** `𝓔 : ErrorClass N` on a noisy circuit `N` is a set of realizations (fault
  patterns) of `N`, for every fault path. The circuit restricted to the class,
  `NoisyCircuit.restrict N 𝓔`, has only these realizations; an adversarial local stochastic noise
  of class `𝓔` is an `AdvNoise` on the restricted circuit (`AdvNoise.lift` forgets the class).
* A simulation `N₁` of `N₀` is **fault-tolerant relative to `(𝓔₁, 𝓔₀)` with `t` and `A`**
  (`FaultTolerantIn`) when there is a `LevelReduction` from `N₁` restricted to `𝓔₁` to `N₀`
  restricted to `𝓔₀` whose malignant sets are sets of `t + 1` locations of extended rectangles of
  at most `A` locations: Lemma 14.5 and Definition 14.7 *for the faults of the class only*. The
  usual notion is the case of the full classes (`ErrorClass.univ`). A smaller class `𝓔₁` allows
  smaller malignant families, which is the point of the definition: for the phase code, `t + 1`
  phase faults are needed, while a single non-phase fault is malignant.
* The tower **tolerates the rate `p` for the classes `𝓔`** (`ToleratesRateIn`) when it tolerates
  it for the noises of these classes.

## Results

* `toleratesRateIn_of_faultTolerantIn`: **the threshold theorem parametrized by the class**
  (Theorem 10.4 with Theorem 14.7): if every level is fault-tolerant relative to the classes of
  the tower, every rate below `A.choose (t + 1) ^ (-1 / t)` is tolerated for these classes.
* `ToleratesRate.toleratesRateIn`, `ToleratesRateIn.anti`: tolerance for a class implies tolerance
  for every smaller class.
* `toleratesRate_of_bottom`: **a bottom level of a restricted class feeding a general tower.** If
  the physical circuits `M l` reduce, with rates `w`, to the levels `N l` of a tower tolerating the
  rate `q`, with reduced rates at most `q`, then the physical circuits reach every accuracy under
  the noises with rates at most `w`. The rates `w` need not be uniform, which is what biased noise
  needs.

## Instances (CSS circuits, `FTQCLean.FT.Tower.PauliCircuit`)

* **Pauli (stochastic) faults**: the full class of `CSSTower.noisy`; the threshold
  `1 / 327645` of the unconditional Steane tower (`CSSTower.tower_toleratesRate`).
* **Biased faults** (`CSSTower.phaseOnly`, `CSSTower.bitOnly`): a phase fault has no `X` part (no
  `X` or `Y` error, no flip of a `Z` measurement). `CSSTower.phaseOnly_tower_statDist_le`: the
  unconditional threshold for phase-only noise. The two-rate model `CSSTower.biased C` has a phase
  fault (rate `p_Z`) and an arbitrary fault (rate `p_X`) per location;
  `CSSTower.biasedReduction` reduces it to Pauli faults with the rate `p_Z + p_X`, and
  `CSSTower.biased_tower_toleratesRate` is the threshold `p_Z + p_X < 1 / 327645` of the Steane
  tower for biased noise "with an unspecified bias" (Gottesman, p. 304).
* **Erasure (and leakage followed by a leakage-reduction unit)**: an erased location outputs its
  qubits completely depolarized, a uniformly random Pauli operator and a uniformly random record
  flip. `CSSTower.erasureNoise` constructs independent erasure noise of rate `p` as an adversarial
  local stochastic noise (`CSSTower.erasureNoise_rate`), and `CSSTower.erasure_tower_statDist_le`
  is the unconditional threshold for it. A leaked qubit returned by a leakage-reduction unit in
  the maximally mixed state is an erasure of this kind.

## The phase code feeding the Steane tower

`PhaseCodeTower.toleratesRate_phaseCode_steane`: if the physical circuits `M l` (with two fault
kinds per location, as in `PhaseCodeThreshold.biasedRate`) simulate the levels of the Steane tower
of a CSS circuit `C` with malignant families of the phase-code shape (`t + 1` phase faults or one
non-phase fault in an extended rectangle of at most `A` locations, `PhaseCodeTower.exMal`), and
`C(A, t + 1) p_Z^{t+1} + A p_X < 1 / 327645`, then they reach every accuracy under biased noise
`(p_Z, p_X)`. The outer threshold `p_T` of `PhaseCodeThreshold` is no longer a parameter: it is the
proved threshold of the Steane tower. With `A = exRecSize bp t`, the hypothesis on the rates is
the derived region `PhaseCodeThreshold.InDerivedRegion bp (1 / 327645) p_Z p_X`; it contains
phase rates above `1 / 327645` (`PhaseCodeTower.exists_inDerivedRegion_steane`). The case `t = 0`
(no phase code) is constructed: `CSSTower.biasedReduction` has malignant family `exMal {L} 0`,
so the hypothesis is satisfied by the biased Steane tower itself
(`PhaseCodeTower.exMal_biasedReduction`, `PhaseCodeTower.toleratesRate_phaseCode_steane_zero`).

## Restrictions (explicit)

* The **whole-circuit level reduction of the phase-code protocol** (Lemma 14.5 for whole circuits
  of the protocol of Section 15.7.2) is a hypothesis of `toleratesRate_phaseCode_steane`: the
  library proves the gadget properties of every extended rectangle of the protocol
  (`PhaseCodeThreshold.ExRec.isFT_of_mem_gateSet`) and the matching bound on the rate of its
  malignant family (`PhaseCodeThreshold.sum_isBad_le`), not a circuit construction with a
  `LevelReduction`. Wait locations are not counted in `exRecSize` (they enlarge `A`, and the
  theorem holds for any bound `A`).
* Heralded erasures are not exploited: the decoders of the tower do not read the herald, so the
  erasure threshold is the Pauli threshold.
* The instances are for the CSS circuit class of the unconditional Steane tower, with its
  phase-space semantics (`FTQCLean.FT.Tower.PauliCircuit`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.7.2 (pp. 301-304), Section 16.3 (heading), Definitions 14.1, 14.7, 14.10,
Lemma 14.5, Theorems 10.4, 14.6, 14.7.
-/

open Finset

/-! ### Error classes and restricted circuits -/

/-- **An error class** on the noisy circuit `N`: the realizations (fault patterns) of `N` it
allows, for every fault path. -/
structure ErrorClass {Loc Out : Type*} [Fintype Out] (N : NoisyCircuit Loc Out) where
  /-- The realization `r` is of the class. -/
  mem : ∀ {Φ : Finset Loc}, N.Real Φ → Prop

namespace ErrorClass

variable {Loc Out : Type*} [Fintype Out] {N : NoisyCircuit Loc Out}

/-- The class of all realizations: the usual notion of fault tolerance. -/
def univ (N : NoisyCircuit Loc Out) : ErrorClass N := ⟨fun _ => True⟩

/-- The order of classes: `𝓔 ≤ 𝓔'` when every realization of `𝓔` is in `𝓔'`. -/
instance : LE (ErrorClass N) := ⟨fun 𝓔 𝓔' => ∀ {Φ : Finset Loc} (r : N.Real Φ), 𝓔.mem r → 𝓔'.mem r⟩

theorem le_univ (𝓔 : ErrorClass N) : 𝓔 ≤ univ N := fun _ _ => trivial

/-- The intersection of two classes. -/
def inf (𝓔 𝓔' : ErrorClass N) : ErrorClass N := ⟨fun r => 𝓔.mem r ∧ 𝓔'.mem r⟩

theorem inf_le_left (𝓔 𝓔' : ErrorClass N) : inf 𝓔 𝓔' ≤ 𝓔 := fun _ h => h.1

theorem inf_le_right (𝓔 𝓔' : ErrorClass N) : inf 𝓔 𝓔' ≤ 𝓔' := fun _ h => h.2

end ErrorClass

namespace NoisyCircuit

variable {Loc Out : Type*} [Fintype Out]

/-- **The circuit restricted to an error class**: its realizations are those of the class. -/
def restrict (N : NoisyCircuit Loc Out) (𝓔 : ErrorClass N) : NoisyCircuit Loc Out where
  Real Φ := {r : N.Real Φ // 𝓔.mem r}
  out r := N.out r.val
  ideal := N.ideal
  isProbDist_out r := N.isProbDist_out r.val
  isProbDist_ideal := N.isProbDist_ideal
  out_empty r := N.out_empty r.val

@[simp]
theorem restrict_ideal (N : NoisyCircuit Loc Out) (𝓔 : ErrorClass N) :
    (N.restrict 𝓔).ideal = N.ideal := rfl

theorem restrict_out (N : NoisyCircuit Loc Out) (𝓔 : ErrorClass N) {Φ : Finset Loc}
    (r : (N.restrict 𝓔).Real Φ) : (N.restrict 𝓔).out r = N.out r.val := rfl

end NoisyCircuit

namespace AdvNoise

variable {Loc Out : Type*} [Fintype Out] [DecidableEq Loc] {N : NoisyCircuit Loc Out}
  {I : Type*} [Fintype I]

/-- A noise of class `𝓔` is a noise of the circuit: forget the class. -/
def lift {𝓔 : ErrorClass N} (ν : AdvNoise (N.restrict 𝓔) I) : AdvNoise N I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path := ν.path
  real i := (ν.real i).val
  rate := ν.rate
  sum_superset_le := ν.sum_superset_le

@[simp]
theorem lift_out {𝓔 : ErrorClass N} (ν : AdvNoise (N.restrict 𝓔) I) : ν.lift.out = ν.out := rfl

@[simp]
theorem lift_rate {𝓔 : ErrorClass N} (ν : AdvNoise (N.restrict 𝓔) I) : ν.lift.rate = ν.rate :=
  rfl

/-- A noise all of whose realizations are of the class `𝓔` is a noise of class `𝓔`. -/
def toRestrict (ν : AdvNoise N I) (𝓔 : ErrorClass N) (h : ∀ i, 𝓔.mem (ν.real i)) :
    AdvNoise (N.restrict 𝓔) I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path := ν.path
  real i := ⟨ν.real i, h i⟩
  rate := ν.rate
  sum_superset_le := ν.sum_superset_le

@[simp]
theorem toRestrict_out (ν : AdvNoise N I) (𝓔 : ErrorClass N) (h : ∀ i, 𝓔.mem (ν.real i)) :
    (ν.toRestrict 𝓔 h).out = ν.out := rfl

@[simp]
theorem toRestrict_rate (ν : AdvNoise N I) (𝓔 : ErrorClass N) (h : ∀ i, 𝓔.mem (ν.real i)) :
    (ν.toRestrict 𝓔 h).rate = ν.rate := rfl

/-- A noise of a class is a noise of every larger class. -/
def widen {𝓔 𝓔' : ErrorClass N} (h : 𝓔 ≤ 𝓔') (ν : AdvNoise (N.restrict 𝓔) I) :
    AdvNoise (N.restrict 𝓔') I :=
  ν.lift.toRestrict 𝓔' fun i => h _ (ν.real i).property

@[simp]
theorem widen_out {𝓔 𝓔' : ErrorClass N} (h : 𝓔 ≤ 𝓔') (ν : AdvNoise (N.restrict 𝓔) I) :
    (widen h ν).out = ν.out := rfl

@[simp]
theorem widen_rate {𝓔 𝓔' : ErrorClass N} (h : 𝓔 ≤ 𝓔') (ν : AdvNoise (N.restrict 𝓔) I) :
    (widen h ν).rate = ν.rate := rfl

end AdvNoise

/-! ### Level reductions relative to error classes -/

namespace LevelReduction

variable {Loc₁ Loc₀ Out : Type*} [Fintype Out] {N₁ : NoisyCircuit Loc₁ Out}
  {N₀ : NoisyCircuit Loc₀ Out}

/-- A level reduction for all faults is one for the faults of any class. -/
def restrict (R : LevelReduction N₁ N₀) (𝓔 : ErrorClass N₁) :
    LevelReduction (N₁.restrict 𝓔) N₀ where
  bad := R.bad
  malignant := R.malignant
  sim r := R.sim r.val
  exists_disjoint_witness := R.exists_disjoint_witness

/-- A level reduction from a class to a class is one from the class to all faults. -/
def unrestrict {𝓔₁ : ErrorClass N₁} {𝓔₀ : ErrorClass N₀}
    (R : LevelReduction (N₁.restrict 𝓔₁) (N₀.restrict 𝓔₀)) :
    LevelReduction (N₁.restrict 𝓔₁) N₀ where
  bad := R.bad
  malignant := R.malignant
  sim r := let h := R.sim r; ⟨h.choose.val, h.choose_spec⟩
  exists_disjoint_witness := R.exists_disjoint_witness

/-- A level reduction for a class is one for every smaller class. -/
def anti {𝓔 𝓔' : ErrorClass N₁} (h : 𝓔 ≤ 𝓔') (R : LevelReduction (N₁.restrict 𝓔') N₀) :
    LevelReduction (N₁.restrict 𝓔) N₀ where
  bad := R.bad
  malignant := R.malignant
  sim r := R.sim ⟨r.val, h _ r.property⟩
  exists_disjoint_witness := R.exists_disjoint_witness

end LevelReduction

section FaultTolerantIn

variable {Loc₁ Loc₀ Out : Type*} [Fintype Out]

/-- **Fault tolerance relative to error classes** (the general notion of Gottesman's Section 16.3,
of which the phase-error version of Section 15.7.2 is an instance): the simulation `N₁` of `N₀`
is fault-tolerant for the faults of the class `𝓔₁`, the effective faults one level down being of
the class `𝓔₀`, with `t` and `A`, when there is a level reduction from `N₁` restricted to `𝓔₁` to
`N₀` restricted to `𝓔₀` whose malignant sets are sets of `t + 1` locations of extended
rectangles of at most `A` locations. -/
def FaultTolerantIn (N₁ : NoisyCircuit Loc₁ Out) (N₀ : NoisyCircuit Loc₀ Out)
    (𝓔₁ : ErrorClass N₁) (𝓔₀ : ErrorClass N₀) (t A : ℕ) : Prop :=
  ∃ (R : LevelReduction (N₁.restrict 𝓔₁) (N₀.restrict 𝓔₀)) (E : Loc₀ → Finset Loc₁),
    (∀ L, R.malignant L ⊆ (E L).powersetCard (t + 1)) ∧ ∀ L, #(E L) ≤ A

/-- The usual fault tolerance (full classes) from a level reduction with exRec malignant sets. -/
theorem faultTolerantIn_univ (N₁ : NoisyCircuit Loc₁ Out) (N₀ : NoisyCircuit Loc₀ Out)
    (R : LevelReduction N₁ N₀) {t A : ℕ} (E : Loc₀ → Finset Loc₁)
    (hE : ∀ L, R.malignant L ⊆ (E L).powersetCard (t + 1)) (hA : ∀ L, #(E L) ≤ A) :
    FaultTolerantIn N₁ N₀ (ErrorClass.univ N₁) (ErrorClass.univ N₀) t A :=
  ⟨{ bad := R.bad
     malignant := R.malignant
     sim := fun r => let h := R.sim r.val; ⟨⟨h.choose, trivial⟩, h.choose_spec⟩
     exists_disjoint_witness := R.exists_disjoint_witness }, E, hE, hA⟩

/-- Fault tolerance relative to a class is inherited by smaller classes at the top. -/
theorem FaultTolerantIn.anti {N₁ : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    {𝓔₁ 𝓔₁' : ErrorClass N₁} {𝓔₀ : ErrorClass N₀} {t A : ℕ} (h : 𝓔₁ ≤ 𝓔₁')
    (hFT : FaultTolerantIn N₁ N₀ 𝓔₁' 𝓔₀ t A) : FaultTolerantIn N₁ N₀ 𝓔₁ 𝓔₀ t A := by
  obtain ⟨R, E, hE, hA⟩ := hFT
  exact ⟨{ bad := R.bad
           malignant := R.malignant
           sim := fun r => R.sim ⟨r.val, h _ r.property⟩
           exists_disjoint_witness := R.exists_disjoint_witness }, E, hE, hA⟩

end FaultTolerantIn

/-! ### The threshold theorem parametrized by the error class -/

section Tower

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **The tower tolerates the rate `p` for the error classes `𝓔`**: for every accuracy `ε > 0`,
all high enough levels, under any adversarial local stochastic noise of rate at most `p` whose
faults are of the class of the level, are within `ε` of the ideal outcome distribution. -/
def ToleratesRateIn (I : Type*) [Fintype I] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (𝓔 : ∀ k, ErrorClass (N k)) (p : ℝ) : Prop :=
  ToleratesRate I (fun k => (N k).restrict (𝓔 k)) p

/-- Tolerance for all faults implies tolerance for the faults of any classes. -/
theorem ToleratesRate.toleratesRateIn {N : ∀ k, NoisyCircuit (Loc k) Out} {p : ℝ}
    (h : ToleratesRate I N p) (𝓔 : ∀ k, ErrorClass (N k)) : ToleratesRateIn I N 𝓔 p := by
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  exact ⟨l₀, fun l hl ν hν => hl₀ l hl ν.lift hν⟩

/-- Tolerance for classes implies tolerance for smaller classes. -/
theorem ToleratesRateIn.anti {N : ∀ k, NoisyCircuit (Loc k) Out} {𝓔 𝓔' : ∀ k, ErrorClass (N k)}
    {p : ℝ} (h : ToleratesRateIn I N 𝓔' p) (hle : ∀ k, 𝓔 k ≤ 𝓔' k) :
    ToleratesRateIn I N 𝓔 p := by
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  exact ⟨l₀, fun l hl ν hν => hl₀ l hl (AdvNoise.widen (hle l) ν) hν⟩

/-- Tolerance for the full classes is the usual tolerance. -/
theorem toleratesRateIn_univ_iff {N : ∀ k, NoisyCircuit (Loc k) Out} {p : ℝ} :
    ToleratesRateIn I N (fun k => ErrorClass.univ (N k)) p ↔ ToleratesRate I N p := by
  refine ⟨fun h ε hε => ?_, fun h => h.toleratesRateIn _⟩
  obtain ⟨l₀, hl₀⟩ := h ε hε
  exact ⟨l₀, fun l hl ν hν => hl₀ l hl (ν.toRestrict _ fun _ => trivial) hν⟩

/-- **The threshold theorem parametrized by the error class** (Gottesman, Theorem 10.4 with
Theorem 14.7, for the notion of Section 16.3). If every level `k + 1` of a tower is
fault-tolerant relative to the classes `(𝓔 (k + 1), 𝓔 k)`, with `t ≥ 1` and extended rectangles
of at most `A ≥ t + 1` locations, the tower tolerates, for these classes, every rate below
`p_th = A.choose (t + 1) ^ (-1 / t)`. -/
theorem toleratesRateIn_of_faultTolerantIn [∀ k, Finite (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (𝓔 : ∀ k, ErrorClass (N k)) {t A : ℕ} (ht : t ≠ 0)
    (hAt : t + 1 ≤ A) (hFT : ∀ k, FaultTolerantIn (N (k + 1)) (N k) (𝓔 (k + 1)) (𝓔 k) t A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRateIn I N 𝓔 p :=
  toleratesRate_of_lt_thresholdRate (fun k => (N k).restrict (𝓔 k))
    (fun k => (hFT k).choose) ht hAt (fun k => (hFT k).choose_spec.choose)
    (fun k => (hFT k).choose_spec.choose_spec.1) (fun k => (hFT k).choose_spec.choose_spec.2)
    hp0 hp

/-- **A bottom level feeding a general tower.** Let `N` be a tower tolerating the rate `q`, and
let every physical circuit `M l` reduce to the level `N l` (a `LevelReduction`) so that the
physical rates `w l` give reduced rates at most `q`. Then the physical circuits reach every
accuracy under every adversarial local stochastic noise with rates at most `w`. The rates need
not be uniform: for biased noise `w` gives one rate to phase faults and another to the others. -/
theorem toleratesRate_of_bottom {LocM : ℕ → Type*} [∀ k, DecidableEq (LocM k)]
    [∀ k, Finite (LocM k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (M : ∀ k, NoisyCircuit (LocM k) Out)
    (R : ∀ k, LevelReduction (M k) (N k)) (w : ∀ k, LocM k → ℝ) {q : ℝ}
    (hq : ∀ k L, (R k).rate (w k) L ≤ q) (htol : ToleratesRate I N q) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (M l) I,
      (∀ x, ν.rate x ≤ w l x) → totalVariationDistance ν.out (N 0).ideal ≤ ε := by
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := htol ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  rw [← (R l).reduce_out ν]
  refine hl₀ l hl _ fun L => ?_
  rw [LevelReduction.reduce_rate]
  refine le_trans (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x)
    fun x _ => hν x) (hq l L)

end Tower

/-! ### Instances: Pauli, biased and erasure faults on CSS circuits -/

namespace CSSTower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

section Classes

/-- **Phase-only faults**: the fault of every location has no `X` part (no `X` or `Y` error and no
flip of a `Z` measurement), only `Z` errors and flips of `X` measurements. -/
def phaseOnly (C : Circuit Out) : ErrorClass (noisy C) := ⟨fun F => ∀ l, (F.val l).1 = 0⟩

/-- **Bit-flip-only faults**: the fault of every location has no `Z` part. -/
def bitOnly (C : Circuit Out) : ErrorClass (noisy C) := ⟨fun F => ∀ l, (F.val l).2 = 0⟩

/-- Only the fault-free realizations are both phase-only and bit-flip-only. -/
theorem eq_zero_of_mem_phaseOnly_of_mem_bitOnly (C : Circuit Out) {Φ : Finset C.L}
    (F : (noisy C).Real Φ) (h₁ : (phaseOnly C).mem F) (h₂ : (bitOnly C).mem F) : F.val = 0 :=
  funext fun l => Prod.ext (h₁ l) (h₂ l)

/-- **The unconditional threshold for phase-only noise on CSS circuits** (the Steane tower, for
the class of phase faults): for `0 ≤ p ≤ 1 / 327645`, every adversarial local stochastic noise of
rate at most `p` with phase faults only, on the level `l` simulation of `C`, has an outcome
distribution within `T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal one. -/
theorem phaseOnly_tower_statDist_le (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise ((noisy (tower C l)).restrict (phaseOnly (tower C l))) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tower_statDist_le C hp0 hp l ν.lift hν

/-- The Steane tower tolerates every rate below `1 / 327645` for every classes of Pauli faults,
in particular for phase-only and for bit-flip-only noise. -/
theorem tower_toleratesRateIn (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold)
    (𝓔 : ∀ k, ErrorClass (noisy (tower C k))) :
    ToleratesRateIn (Loc := fun k => (tower C k).L) I (fun k => noisy (tower C k)) 𝓔 p :=
  (tower_toleratesRate C hp0 hp).toleratesRateIn 𝓔

end Classes

/-! #### Biased noise: two kinds of faults per location -/

section Biased

/-- **The two-kind (biased) noise model** of a CSS circuit: its locations are `inl l`, a phase
fault at `l` (a fault without `X` part), and `inr l`, a fault of any kind at `l`. A realization
confined to `Φ` has a fault at `l` only if `inl l` or `inr l` is in `Φ`, and a fault with an `X`
part only if `inr l` is in `Φ`. -/
noncomputable def biased (C : Circuit Out) : NoisyCircuit (C.L ⊕ C.L) Out where
  Real Φ := {F : C.L → Fault //
    ∀ l, (Sum.inr l ∉ Φ → (F l).1 = 0) ∧ (Sum.inl l ∉ Φ → Sum.inr l ∉ Φ → F l = 0)}
  out F := lawOf (C.outcome F.val)
  ideal := lawOf (C.outcome 0)
  isProbDist_out _ := isProbDist_lawOf _
  isProbDist_ideal := isProbDist_lawOf _
  out_empty F := by
    have : F.val = 0 := funext fun l => (F.property l).2 (notMem_empty _) (notMem_empty _)
    change lawOf (C.outcome F.val) = _
    rw [this]

theorem biased_out (C : Circuit Out) {Φ : Finset (C.L ⊕ C.L)} (F : (biased C).Real Φ) :
    (biased C).out F = lawOf (C.outcome F.val) := rfl

/-- **Biased noise reduces to Pauli noise**: a location of `C` is faulty when it has a fault of
either kind, and its malignant sets are its phase fault and its other fault. -/
noncomputable def biasedReduction (C : Circuit Out) : LevelReduction (biased C) (noisy C) where
  bad Φ := Φ.image (Sum.elim id id)
  malignant L := {{Sum.inl L}, {Sum.inr L}}
  sim {Φ} F := by
    refine ⟨⟨F.val, fun l hl => (F.property l).2 (fun h => hl (mem_image.2 ⟨_, h, rfl⟩))
      fun h => hl (mem_image.2 ⟨_, h, rfl⟩)⟩, rfl⟩
  exists_disjoint_witness Φ := by
    refine ⟨fun L => if Sum.inl L ∈ Φ then {Sum.inl L} else {Sum.inr L}, fun L hL => ?_,
      fun L _ L' _ hne => ?_⟩
    · obtain ⟨x, hx, hxL⟩ := mem_image.1 hL
      by_cases h : Sum.inl L ∈ Φ
      · simp [h]
      · have hx' : x = Sum.inr L := by
          rcases x with x | x
          · simp only [Sum.elim_inl, id_eq] at hxL
            exact absurd (hxL ▸ hx) h
          · simp only [Sum.elim_inr, id_eq] at hxL
            rw [hxL]
        simp [h, ← hx', hx]
    · have hsub : ∀ K : C.L, (if Sum.inl K ∈ Φ then ({Sum.inl K} : Finset (C.L ⊕ C.L))
          else {Sum.inr K}) ⊆ {Sum.inl K, Sum.inr K} := fun K => by
        split_ifs <;> simp
      refine disjoint_of_subset_left (hsub L) (disjoint_of_subset_right (hsub L') ?_)
      simp [Ne.symm hne]

/-- The rate of a location after the reduction of biased noise is `p_Z + p_X`. -/
theorem rate_biasedReduction (C : Circuit Out) (pZ pX : ℝ) (L : C.L) :
    (biasedReduction C).rate (PhaseCodeThreshold.biasedRate pZ pX) L = pZ + pX := by
  simp [LevelReduction.rate, biasedReduction, PhaseCodeThreshold.biasedRate]

/-- **The Steane tower under biased noise** (Gottesman, p. 304: "a proven threshold ... for
stochastic noise with an unspecified bias"): if `p_Z + p_X < 1 / 327645`, the levels of the
tower with two kinds of faults reach every accuracy under every adversarial local stochastic
noise with rates `p_Z` for phase faults and `p_X` for other faults. The bias is not used: the
threshold condition is on the total rate. -/
theorem biased_tower_toleratesRate (C : Circuit Out) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (h : pZ + pX < towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (biased (tower C l)) I,
      (∀ x, ν.rate x ≤ PhaseCodeThreshold.biasedRate pZ pX x) →
        totalVariationDistance ν.out (noisy C).ideal ≤ ε :=
  toleratesRate_of_bottom (Loc := fun k => (tower C k).L) (fun k => noisy (tower C k))
    (fun k => biased (tower C k)) (fun k => biasedReduction (tower C k))
    (fun _ => PhaseCodeThreshold.biasedRate pZ pX)
    (fun k L => (rate_biasedReduction (tower C k) pZ pX L).le)
    (tower_toleratesRate C (add_nonneg hZ hX) h)

end Biased

/-! #### Erasure noise -/

section Erasure

/-- **Independent erasure noise of rate `p`**: every location is erased independently with
probability `p`, and an erased location outputs its qubits completely depolarized and its record
randomized, that is, it applies a uniformly random Pauli operator and a uniformly random flip of
its record. The hidden variable is the set of erased locations and the random faults. This is
also the model of leakage followed by a leakage-reduction unit returning the qubit in the
maximally mixed state. -/
noncomputable def erasureNoise (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    AdvNoise (noisy C) (Finset C.L × (C.L → Fault)) where
  w x := faultWeight (fun _ => p) x.1 / Fintype.card (C.L → Fault)
  w_nonneg x := div_nonneg (faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) _) (Nat.cast_nonneg _)
  w_sum := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have hK : (Fintype.card (C.L → Fault) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp_rw [mul_div_cancel₀ _ hK]
    exact sum_faultWeight _
  path x := x.1
  real x := ⟨fun l => if l ∈ x.1 then x.2 l else 0, fun l hl => by simp [hl]⟩
  rate _ := p
  sum_superset_le S := by
    have hK : (Fintype.card (C.L → Fault) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [sum_filter, Fintype.sum_prod_type]
    have : ∀ Φ : Finset C.L, (∑ F : C.L → Fault, if S ⊆ (Φ, F).1 then
        faultWeight (fun _ => p) (Φ, F).1 / (Fintype.card (C.L → Fault) : ℝ) else 0) =
        if S ⊆ Φ then faultWeight (fun _ => p) Φ else 0 := fun Φ => by
      split_ifs with h
      · simp only [sum_const, card_univ, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hK
      · simp
    simp_rw [this]
    rw [← sum_filter, sum_faultWeight_superset]

@[simp]
theorem erasureNoise_rate (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : C.L) :
    (erasureNoise C hp0 hp1).rate L = p := rfl

/-- **The unconditional threshold for erasure noise on CSS circuits**: under independent erasure
noise of rate `p ≤ 1 / 327645` on the level `l` simulation of `C`, the outcome distribution is
within `T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal one. -/
theorem erasure_tower_statDist_le (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold) (l : ℕ) :
    totalVariationDistance (erasureNoise (tower C l) hp0 (hp.trans (by
      rw [towerThreshold_eq]; norm_num))).out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tower_statDist_le C hp0 hp l _ fun _ => le_rfl

end Erasure

end CSSTower

/-! ### The phase code feeding the Steane tower -/

namespace PhaseCodeTower

open PhaseCodeThreshold

section Family

variable {L : Type*} [DecidableEq L]

/-- **The malignant family of an extended rectangle `E` of the phase-code protocol**: `t + 1`
phase-faulty locations of `E`, or one location of `E` with a non-phase fault (Gottesman,
Section 15.7.2; `PhaseCodeThreshold.malFamily` for the extended rectangle alone). -/
def exMal (E : Finset L) (t : ℕ) : Finset (Finset (L ⊕ L)) :=
  (E.powersetCard (t + 1)).image (fun S => S.map Function.Embedding.inl) ∪
    E.image fun l => {Sum.inr l}

/-- **The rate of the malignant family** of an extended rectangle of at most `A` locations is at
most `C(A, t + 1) p_Z^{t+1} + A p_X`. -/
theorem sum_exMal_le (E : Finset L) (t : ℕ) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) {A : ℕ}
    (hA : #E ≤ A) : ∑ S ∈ exMal E t, ∏ x ∈ S, biasedRate pZ pX x ≤ failBound A t pZ pX := by
  have hnn : ∀ S : Finset (L ⊕ L), 0 ≤ ∏ x ∈ S, biasedRate pZ pX x := fun S =>
    prod_nonneg fun x _ => by cases x <;> simp [biasedRate, hZ, hX]
  refine ((le_add_of_nonneg_right (sum_nonneg fun S _ => hnn S)).trans_eq
    sum_union_inter).trans ?_
  refine add_le_add ?_ ?_
  · refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans ?_
    have h1 : ∀ S ∈ E.powersetCard (t + 1),
        ∏ x ∈ S.map Function.Embedding.inl, biasedRate pZ pX x = pZ ^ (t + 1) := fun S hS => by
      rw [prod_map, ← (mem_powersetCard.1 hS).2]
      simp [biasedRate]
    rw [sum_congr rfl h1, sum_const, card_powersetCard, nsmul_eq_mul]
    gcongr
  · refine (sum_image_le_sum_of_nonneg _ _ _ hnn).trans ?_
    simp only [prod_singleton, biasedRate, Sum.elim_inr, sum_const, nsmul_eq_mul]
    gcongr

end Family

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The phase code feeding the Steane tower** (Gottesman, Section 15.7.2: "we can concatenate a
phase-error-correcting code with another more general QECC"). Let `C` be a CSS circuit and let
the physical circuits `M l`, with a phase fault `inl x` and a non-phase fault `inr x` per physical
location `x`, simulate the levels `l` of the Steane tower of `C` by level reductions whose
malignant sets are those of the phase code of length `2 t + 1` in extended rectangles of at most
`A` locations (`exMal`). If `C(A, t + 1) p_Z^{t+1} + A p_X < 1 / 327645`, the physical circuits
reach every accuracy under every adversarial local stochastic noise with rates `p_Z` for phase
faults and `p_X` for other faults. The outer threshold is the proved threshold of the Steane
tower, not a parameter. -/
theorem toleratesRate_phaseCode_steane (C : CSSTower.Circuit Out) {Lp : ℕ → Type}
    [∀ l, Finite (Lp l)] [∀ l, DecidableEq (Lp l)] (M : ∀ l, NoisyCircuit (Lp l ⊕ Lp l) Out)
    (R : ∀ l, LevelReduction (M l) (CSSTower.noisy (CSSTower.tower C l))) {t A : ℕ}
    (ex : ∀ l, (CSSTower.tower C l).L → Finset (Lp l))
    (hmal : ∀ l L, (R l).malignant L ⊆ exMal (ex l L) t) (hA : ∀ l L, #(ex l L) ≤ A)
    {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound A t pZ pX < CSSTower.towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (M l) I,
      (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (CSSTower.noisy C).ideal
          ≤ ε := by
  have hnn : ∀ l (S : Finset (Lp l ⊕ Lp l)), 0 ≤ ∏ x ∈ S, biasedRate pZ pX x := fun l S =>
    prod_nonneg fun x _ => by cases x <;> simp [biasedRate, hZ, hX]
  have hf : 0 ≤ failBound A t pZ pX := by unfold failBound; positivity
  exact toleratesRate_of_bottom (Loc := fun k => (CSSTower.tower C k).L)
    (fun k => CSSTower.noisy (CSSTower.tower C k)) M R (fun _ => biasedRate pZ pX)
    (fun l L => (sum_le_sum_of_subset_of_nonneg (hmal l L) fun S _ _ => hnn l S).trans
      (sum_exMal_le _ t hZ hX (hA l L)))
    (CSSTower.tower_toleratesRate C hf hreg)

/-- **The hypothesis is met without a phase code** (`t = 0`): the biased Steane tower reduces to
the Steane tower with the malignant family `exMal {L} 0` of a single location. -/
theorem exMal_biasedReduction (C : CSSTower.Circuit Out) (L : C.L) :
    (CSSTower.biasedReduction C).malignant L = exMal {L} 0 := by
  ext S
  simp only [CSSTower.biasedReduction, exMal, zero_add, powersetCard_one, mem_insert,
    mem_singleton, mem_union, mem_image, map_singleton, existsAndEq,
    true_and]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- **The hypotheses of `toleratesRate_phaseCode_steane` are satisfiable**: with `t = 0` and
`A = 1`, the biased Steane tower and `CSSTower.biasedReduction` satisfy them, and the conclusion
is the threshold `p_Z + p_X < 1 / 327645` for biased noise. -/
theorem toleratesRate_phaseCode_steane_zero (C : CSSTower.Circuit Out) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (h : failBound 1 0 pZ pX < CSSTower.towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (CSSTower.biased (CSSTower.tower C l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (CSSTower.noisy
            C).ideal ≤ ε :=
  toleratesRate_phaseCode_steane C (fun l => CSSTower.biased (CSSTower.tower C l))
    (fun l => CSSTower.biasedReduction (CSSTower.tower C l)) (fun _ L => {L})
    (fun l L => (exMal_biasedReduction (CSSTower.tower C l) L).le) (fun _ _ => by simp) hZ hX h

/-- **The derived threshold region, with the Steane tower as the outer code, contains phase rates
above the Steane threshold** (Gottesman, Section 15.7.2: the protocol helps when phase errors
dominate): for both choices of the logical `CNOT` there is `p_Z > 1 / 327645` with `(p_Z, 0)` in
`InDerivedRegion bp (1 / 327645)`. -/
theorem exists_inDerivedRegion_steane (bp : Bool) :
    ∃ pZ, CSSTower.towerThreshold < pZ ∧ InDerivedRegion bp CSSTower.towerThreshold pZ 0 := by
  refine exists_inDerivedRegion_pT_lt (by rw [CSSTower.towerThreshold_eq]; norm_num) ?_
  rw [CSSTower.towerThreshold_eq]
  cases bp <;> norm_num [exRecSize, Nat.choose_two_right]

end PhaseCodeTower
