/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.StatDist
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Noisy circuits and adversarial local stochastic noise

This file states what the threshold theorem needs to know about a circuit and about noise.

A `NoisyCircuit Loc Out` is a circuit with locations `Loc` and classical outcomes `Out`, seen
through its *realizations*: for every fault path `Φ` there is a type `Real Φ` of the ways the
circuit can run when its faults are confined to `Φ`, each with an outcome distribution. Nothing
is assumed about what a realization is. In the instances it is a choice of operators on the
system and a persistent environment, arbitrary at the locations of `Φ` and fault-free elsewhere;
the environment, and any correlation it carries between faulty locations, is hidden in the type.
The one requirement is that a realization without faults has the ideal outcome distribution.

An `AdvNoise N I` is an adversarial local stochastic noise on `N`: a finite hidden variable
`i : I` with probabilities `w i`, for every `i` a fault path `path i` and a realization `real i`
confined to it, and rates such that the distribution of the fault path is local stochastic. The
hidden variable lets the adversary choose the faulty operations together with the fault path,
and makes the class closed under level reduction, where the faulty operation of a simulated
location depends on the faults inside its gadgets. Independent stochastic noise is the case
`I = Finset Loc`, `path = id`, `w = faultWeight p`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.2,
Definition 14.1 and Section 14.3.2 (eq. (14.59)).

## Main definitions

* `NoisyCircuit Loc Out`: realizations indexed by fault paths, with outcome distributions.
* `AdvNoise N I`: adversarial local stochastic noise with hidden variable `I`.
* `AdvNoise.out`: the outcome distribution of the noisy circuit.
* `AdvNoise.pathWeight`: the distribution of the fault path.
* `AdvNoise.ofLocalStochastic`, `AdvNoise.ofIndependent`: noise without hidden variable.

## Main statements

* `AdvNoise.isLocalStochastic_pathWeight`: the fault path is local stochastic.
* `AdvNoise.statDist_out_ideal_le_sum_rate`: the outcome distribution is within the sum of the
  rates of the ideal one.
-/

open Finset

universe u v w

/-- A circuit with locations `Loc` and classical outcomes in `Out`, as the threshold theorem
sees it: a type of realizations for every fault path, the outcome distribution of every
realization, and the ideal outcome distribution, which is the one of every realization without
faults. -/
structure NoisyCircuit (Loc : Type u) (Out : Type v) [Fintype Out] where
  /-- The realizations of the circuit whose faults are confined to the fault path `Φ`. -/
  Real : Finset Loc → Type w
  /-- The outcome distribution of a realization. -/
  out : {Φ : Finset Loc} → Real Φ → Out → ℝ
  /-- The outcome distribution of the ideal circuit. -/
  ideal : Out → ℝ
  /-- Outcome distributions are probability distributions. -/
  isProbDist_out : ∀ {Φ : Finset Loc} (r : Real Φ), IsProbDist (out r)
  /-- The ideal outcome distribution is a probability distribution. -/
  isProbDist_ideal : IsProbDist ideal
  /-- A realization without faults has the ideal outcome distribution. -/
  out_empty : ∀ r : Real ∅, out r = ideal

variable {Loc : Type u} {Out : Type v} [Fintype Out]

/-- A realization whose fault path is empty has the ideal outcome distribution. -/
theorem NoisyCircuit.out_eq_ideal (N : NoisyCircuit Loc Out) {Φ : Finset Loc} (r : N.Real Φ)
    (h : Φ = ∅) : N.out r = N.ideal := by
  subst h
  exact N.out_empty r

/-- **The noisy circuit whose faults are fixed in advance**: a realization confined to the fault
path `Φ` assigns a fault to every location of `Φ` and the trivial fault `0` to the others, and
`law F` is the outcome distribution with the faults `F`. -/
def NoisyCircuit.ofFaults {Fault : Type*} [Zero Fault] (law : (Loc → Fault) → Out → ℝ)
    (h : ∀ F, IsProbDist (law F)) : NoisyCircuit Loc Out where
  Real Φ := {F : Loc → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := law F.val
  ideal := law 0
  isProbDist_out F := h F.val
  isProbDist_ideal := h 0
  out_empty F := congrArg law (funext fun l => F.property l (Finset.notMem_empty l))

/-- Adversarial local stochastic noise on the circuit `N`, with hidden variable `I`: a
probability distribution `w` on `I`, a fault path and a realization confined to it for every
value of the hidden variable, and rates bounding the probability that all locations of a set are
faulty by the product of their rates (Gottesman, Definition 14.1, p. 246). -/
structure AdvNoise [DecidableEq Loc] (N : NoisyCircuit Loc Out) (I : Type*) [Fintype I] where
  /-- The probability of a value of the hidden variable. -/
  w : I → ℝ
  /-- Probabilities are nonnegative. -/
  w_nonneg : ∀ i, 0 ≤ w i
  /-- Probabilities sum to one. -/
  w_sum : ∑ i, w i = 1
  /-- The fault path chosen for a value of the hidden variable. -/
  path : I → Finset Loc
  /-- The realization chosen for a value of the hidden variable. -/
  real : ∀ i, N.Real (path i)
  /-- The error rate of a location. -/
  rate : Loc → ℝ
  /-- The probability that all locations of `S` are faulty is at most `∏ l ∈ S, rate l`. -/
  sum_superset_le : ∀ S : Finset Loc, ∑ i with S ⊆ path i, w i ≤ ∏ l ∈ S, rate l

namespace AdvNoise

variable [DecidableEq Loc] {N : NoisyCircuit Loc Out} {I : Type*} [Fintype I]

/-- The outcome distribution of the circuit under the noise `ν`: the mixture of the outcome
distributions of the realizations. -/
def out (ν : AdvNoise N I) (x : Out) : ℝ :=
  ∑ i, ν.w i * N.out (ν.real i) x

/-- The distribution of the fault path under the noise `ν`. -/
def pathWeight (ν : AdvNoise N I) (Φ : Finset Loc) : ℝ :=
  ∑ i with ν.path i = Φ, ν.w i

theorem isProbDist_out (ν : AdvNoise N I) : IsProbDist ν.out where
  nonneg x := sum_nonneg fun i _ =>
    mul_nonneg (ν.w_nonneg i) ((N.isProbDist_out (ν.real i)).nonneg x)
  sum_eq_one := by
    unfold out
    rw [sum_comm]
    simp_rw [← mul_sum, (N.isProbDist_out (ν.real _)).sum_eq_one, mul_one, ν.w_sum]

/-- The probability of an event of the fault path, computed on the hidden variable. -/
theorem sum_pathWeight [Fintype Loc] (ν : AdvNoise N I) (E : Finset Loc → Prop)
    [DecidablePred E] : ∑ Φ with E Φ, ν.pathWeight Φ = ∑ i with E (ν.path i), ν.w i := by
  unfold pathWeight
  rw [sum_filter, sum_filter (fun i => E (ν.path i))]
  rw [← sum_fiberwise_of_maps_to (g := ν.path) (s := univ) (t := univ)
    (fun i _ => mem_univ _) fun i => if E (ν.path i) then ν.w i else 0]
  refine sum_congr rfl fun Φ _ => ?_
  by_cases h : E Φ
  · simp only [h, ite_true]
    refine sum_congr rfl fun i hi => ?_
    simp [(mem_filter.mp hi).2, h]
  · simp only [h, ite_false]
    symm
    refine sum_eq_zero fun i hi => ?_
    simp [(mem_filter.mp hi).2, h]

/-- The fault path of an adversarial local stochastic noise is local stochastic. -/
theorem isLocalStochastic_pathWeight [Fintype Loc] (ν : AdvNoise N I) :
    IsLocalStochastic ν.pathWeight ν.rate where
  nonneg Φ := sum_nonneg fun i _ => ν.w_nonneg i
  sum_eq_one := by
    rw [← ν.w_sum]
    exact sum_fiberwise_of_maps_to (g := ν.path) (fun i _ => mem_univ _) ν.w
  sum_superset_le S := by
    rw [ν.sum_pathWeight fun Φ => S ⊆ Φ]
    exact ν.sum_superset_le S

theorem rate_nonneg (ν : AdvNoise N I) (l : Loc) : 0 ≤ ν.rate l := by
  have h := ν.sum_superset_le {l}
  rw [prod_singleton] at h
  exact (sum_nonneg fun i _ => ν.w_nonneg i).trans h

/-- The outcome distribution of a noisy circuit is within the sum of the error rates of its
locations of the ideal outcome distribution, in statistical distance: the two differ only when
some location is faulty (Gottesman, eq. (14.59), p. 272). -/
theorem statDist_out_ideal_le_sum_rate [Fintype Loc] (ν : AdvNoise N I) :
    statDist ν.out N.ideal ≤ ∑ l, ν.rate l :=
  calc statDist ν.out N.ideal
      ≤ ∑ i with (ν.path i).Nonempty, ν.w i :=
        statDist_mixture_le ν.w_nonneg ν.w_sum (fun i => N.isProbDist_out (ν.real i))
          N.isProbDist_ideal (fun i => (ν.path i).Nonempty)
          fun i hi => N.out_eq_ideal (ν.real i) (not_nonempty_iff_eq_empty.mp hi)
    _ = ∑ Φ with Φ.Nonempty, ν.pathWeight Φ := (ν.sum_pathWeight fun Φ => Φ.Nonempty).symm
    _ ≤ ∑ l, ν.rate l := ν.isLocalStochastic_pathWeight.sum_nonempty_le

/-- If every rate is at most `q`, the statistical distance to the ideal outcome distribution is
at most the number of locations times `q`. -/
theorem statDist_out_ideal_le_card_mul [Fintype Loc] (ν : AdvNoise N I) {q : ℝ}
    (hq : ∀ l, ν.rate l ≤ q) : statDist ν.out N.ideal ≤ Fintype.card Loc * q :=
  calc statDist ν.out N.ideal ≤ ∑ l, ν.rate l := ν.statDist_out_ideal_le_sum_rate
    _ ≤ ∑ _l : Loc, q := sum_le_sum fun l _ => hq l
    _ = Fintype.card Loc * q := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- A local stochastic weight on fault paths together with one realization for every fault path
is an adversarial local stochastic noise whose hidden variable is the fault path itself. -/
def ofLocalStochastic [Fintype Loc] (N : NoisyCircuit Loc Out) {w : Finset Loc → ℝ}
    {p : Loc → ℝ} (h : IsLocalStochastic w p) (real : ∀ Φ, N.Real Φ) :
    AdvNoise N (Finset Loc) where
  w := w
  w_nonneg := h.nonneg
  w_sum := h.sum_eq_one
  path := id
  real := real
  rate := p
  sum_superset_le := h.sum_superset_le

/-- Independent stochastic noise with rates `p` in `[0, 1]` and one realization for every fault
path, as an adversarial local stochastic noise (Gottesman, Definition 10.2, p. 161). -/
def ofIndependent [Fintype Loc] (N : NoisyCircuit Loc Out) {p : Loc → ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hp1 : ∀ l, p l ≤ 1) (real : ∀ Φ, N.Real Φ) : AdvNoise N (Finset Loc) :=
  ofLocalStochastic N (isLocalStochastic_faultWeight hp0 hp1) real

end AdvNoise
