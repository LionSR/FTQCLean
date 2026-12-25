/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib

/-!
# Circuit-level depolarizing noise

Circuit-level depolarizing noise at rate `p` (arXiv:2308.08648, Supplementary Information,
Definition `defn:circuit-noise`): after every one-qubit gate (identity included) the identity is
applied with probability `1 - p` and otherwise one of `X`, `Y`, `Z` uniformly at random; after
every two-qubit gate the identity is applied with probability `1 - p` and otherwise one of the
`15` non-trivial two-qubit Pauli operators uniformly at random; every measurement outcome is
flipped with probability `p`; all independently.

A Pauli operator on `m` qubits is labelled by `Fin m → Fin 4`, the label `0` standing for `I` on
a qubit, so the identity is the constant function `0`. A measurement flip is a `Bool`.

## Main definitions

* `depolarizing m p`: the distribution of the Pauli error after an `m`-qubit gate.
* `measFlip p`: the distribution of a measurement flip.
* `productWeight q c`: the probability of a configuration `c` of errors at all locations when the
  locations are independent with distributions `q l`.

## Main statements

* `sum_depolarizing`, `depolarizing_zero`: `depolarizing m p` is a distribution which applies
  the identity with probability `1 - p`.
* `sum_productWeight_support_eq`: under independent errors whose identity probability at `l` is
  `1 - p l`, the probability that the set of faulty locations is `Φ` is `faultWeight p Φ`.
* `isLocalStochastic_circuitDepolarizing`: the set of faulty locations of circuit-level
  depolarizing noise at rate `p ∈ [0, 1]` is local stochastic at rate `p` per location.

**Scope restriction (location-level local stochasticity):** the statement proved here is local
stochasticity of the set of faulty gate and measurement locations. Theorem
`thm:circuit-is-local-stochastic` of arXiv:2308.08648 (Theorem 5.4 of Pattison et al.), which
converts this into local stochastic syndrome-data noise at rate `Δ 2^{Δ+1} p^{1/(2Δ+2)}` after
propagation through the depth-`Δ` syndrome extraction circuit, is a cited result; the propagation
is proved, with the rate of a general depth-`Δ` circuit, in
`FT/SyndromeExtractionNoisePropagation.lean`; see
`docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Finset

namespace CircuitNoise

/-- The distribution of the Pauli error after an `m`-qubit gate under depolarizing noise at rate
`p`: the identity `0` with probability `1 - p`, each of the `4 ^ m - 1` non-identity Pauli
operators with probability `p / (4 ^ m - 1)` (arXiv:2308.08648, SI, Definition
`defn:circuit-noise`, items 1 and 2 for `m = 1, 2`). -/
noncomputable def depolarizing (m : ℕ) (p : ℝ) (P : Fin m → Fin 4) : ℝ :=
  if P = 0 then 1 - p else p / (4 ^ m - 1)

/-- The distribution of a measurement flip at rate `p` (arXiv:2308.08648, SI, Definition
`defn:circuit-noise`, item 3). -/
def measFlip (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

theorem depolarizing_zero (m : ℕ) (p : ℝ) : depolarizing m p 0 = 1 - p := by
  simp [depolarizing]

/-- The probability of a non-identity error after an `m`-qubit gate, `m ≥ 1`, is `p`. -/
theorem sum_depolarizing_ne_zero {m : ℕ} (hm : 0 < m) (p : ℝ) :
    ∑ P ∈ univ.filter (· ≠ 0), depolarizing m p P = p := by
  have hcard : #(univ.filter fun P : Fin m → Fin 4 => P ≠ 0) = 4 ^ m - 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ]
    simp
  have h4 : (1 : ℝ) < 4 ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  rw [sum_congr rfl (g := fun _ => p / (4 ^ m - 1)) fun P hP => by
    simp [depolarizing, (mem_filter.mp hP).2], sum_const, hcard, nsmul_eq_mul]
  have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  push_cast [h1]
  exact mul_div_cancel₀ p (sub_pos.mpr h4).ne'

/-- `depolarizing m p` is a probability distribution for `m ≥ 1`. -/
theorem sum_depolarizing {m : ℕ} (hm : 0 < m) (p : ℝ) :
    ∑ P, depolarizing m p P = 1 := by
  rw [← sum_filter_add_sum_filter_not univ (· ≠ 0), sum_depolarizing_ne_zero hm]
  have : univ.filter (fun P : Fin m → Fin 4 => ¬P ≠ 0) = {0} := by
    ext P; simp
  rw [this, sum_singleton, depolarizing_zero]
  ring

theorem depolarizing_nonneg {m : ℕ} (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Fin m → Fin 4) : 0 ≤ depolarizing m p P := by
  have h4 : (1 : ℝ) < 4 ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  unfold depolarizing
  split_ifs
  · linarith
  · exact div_nonneg hp0 (by linarith)

theorem sum_measFlip_ne_false (p : ℝ) :
    ∑ b ∈ univ.filter (· ≠ false), measFlip p b = p := by
  have : univ.filter (fun b : Bool => b ≠ false) = {true} := by
    ext b; cases b <;> simp
  rw [this, sum_singleton]
  rfl

theorem measFlip_false (p : ℝ) : measFlip p false = 1 - p := rfl

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
  {X : Loc → Type*} [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]

/-- The probability of the configuration `c` of errors when the error at each location `l` is
drawn independently from `q l`. -/
def productWeight (q : ∀ l, X l → ℝ) (c : ∀ l, X l) : ℝ :=
  ∏ l, q l (c l)

/-- The set of faulty locations of a configuration: those where the error is not the trivial
one `o l`. -/
def faultSet (o : ∀ l, X l) (c : ∀ l, X l) : Finset Loc :=
  univ.filter fun l => c l ≠ o l

/-- Independent errors whose distribution at each location `l` puts mass `1 - p l` on the
trivial error `o l` and mass `p l` on the others produce the fault path `Φ` with probability
`faultWeight p Φ`. -/
theorem sum_productWeight_faultSet_eq (q : ∀ l, X l → ℝ) (o : ∀ l, X l) (p : Loc → ℝ)
    (ho : ∀ l, q l (o l) = 1 - p l)
    (hne : ∀ l, ∑ x ∈ univ.filter (· ≠ o l), q l x = p l) (Φ : Finset Loc) :
    ∑ c with faultSet o c = Φ, productWeight q c = faultWeight p Φ := by
  classical
  let t : ∀ l, Finset (X l) := fun l => if l ∈ Φ then univ.filter (· ≠ o l) else {o l}
  have hset : (univ.filter fun c : (∀ l, X l) => faultSet o c = Φ) = Fintype.piFinset t := by
    ext c
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and, faultSet, t]
    constructor
    · intro h l
      rw [← h]
      by_cases hc : c l = o l <;> simp [hc]
    · intro h
      ext l
      have := h l
      by_cases hl : l ∈ Φ <;> simp_all
  rw [hset]
  simp only [productWeight]
  rw [← Finset.prod_univ_sum, faultWeight,
    ← prod_mul_prod_compl Φ]
  congr 1
  · exact prod_congr rfl fun l hl => by simp [t, hl, hne]
  · exact prod_congr rfl fun l hl => by
      simp [t, (mem_compl.mp hl), ho]

/-- The set of faulty locations of independent noise of this form is local stochastic with
rates `p`, for `0 ≤ p l ≤ 1`. -/
theorem isLocalStochastic_faultSet (q : ∀ l, X l → ℝ) (o : ∀ l, X l) {p : Loc → ℝ}
    (ho : ∀ l, q l (o l) = 1 - p l)
    (hne : ∀ l, ∑ x ∈ univ.filter (· ≠ o l), q l x = p l)
    (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∀ l, p l ≤ 1) :
    IsLocalStochastic (fun Φ => ∑ c with faultSet o c = Φ, productWeight q c) p := by
  simp_rw [sum_productWeight_faultSet_eq q o p ho hne]
  exact isLocalStochastic_faultWeight hp0 hp1

/-- A location of a circuit under circuit-level depolarizing noise: after a gate on `m ≥ 1`
qubits, or at a measurement. -/
inductive LocType
  | gate (m : ℕ) (hm : 0 < m)
  | meas

/-- The error alphabet of a location: Pauli operators on `m` qubits, or a flip bit. -/
def LocType.Err : LocType → Type
  | .gate m _ => Fin m → Fin 4
  | .meas => Bool

instance (τ : LocType) : Fintype τ.Err := by cases τ <;> unfold LocType.Err <;> infer_instance

instance (τ : LocType) : DecidableEq τ.Err := by
  cases τ <;> unfold LocType.Err <;> infer_instance

/-- The trivial error of a location. -/
def LocType.triv : (τ : LocType) → τ.Err
  | .gate _ _ => (0 : Fin _ → Fin 4)
  | .meas => false

/-- The error distribution of a location at rate `p`. -/
noncomputable def LocType.dist (p : ℝ) : (τ : LocType) → τ.Err → ℝ
  | .gate m _ => depolarizing m p
  | .meas => measFlip p

theorem LocType.dist_triv (p : ℝ) (τ : LocType) : τ.dist p τ.triv = 1 - p := by
  cases τ
  · exact depolarizing_zero _ p
  · rfl

theorem LocType.sum_dist_ne_triv (p : ℝ) (τ : LocType) :
    ∑ x ∈ univ.filter (· ≠ τ.triv), τ.dist p x = p := by
  cases τ with
  | gate m hm => exact sum_depolarizing_ne_zero hm p
  | meas => exact sum_measFlip_ne_false p

/-- Circuit-level depolarizing noise at rate `p ∈ [0, 1]` (arXiv:2308.08648, SI, Definition
`defn:circuit-noise`) on a circuit whose locations have types `τ`: the set of faulty locations
is local stochastic with rate `p` at every location. -/
theorem isLocalStochastic_circuitDepolarizing (τ : Loc → LocType) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    IsLocalStochastic (fun Φ => ∑ c with faultSet (X := fun l => (τ l).Err)
      (fun l => (τ l).triv) c = Φ, productWeight (fun l => (τ l).dist p) c) fun _ => p :=
  isLocalStochastic_faultSet (X := fun l => (τ l).Err) _ _ (fun l => (τ l).dist_triv p)
    (fun l => (τ l).sum_dist_ne_triv p) (fun _ => hp0) fun _ => hp1

end CircuitNoise
