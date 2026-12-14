/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import FTQCLean.ForMathlib.Probability.UnionBound
import FTQCLean.ForMathlib.Combinatorics.BinomialTail
import FTQCLean.Quantum.Channel.Noise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Leakage, biased noise and correlated fault events

Three departures from the basic model of noise (Gottesman, Sections 15.6-15.8.1).

*Correlated fault events.* A fault event (an error source acting on a pair of qubits, or a
leaked qubit spoiling the gates that touch it) makes all locations of its support faulty. If the
events are local stochastic, each touches at most `m` locations, and the events touching any one
location have total rate `P ≤ r ^ m`, then the fault paths are local stochastic with rate `r`:
covering `k` locations takes at least `⌈k / m⌉` events. For pairs this gives the rate `√P`, and
implies the bound `(1 + P) (2 P) ^ (s / 2)` of the exercise of Section 15.8.1. If instead every
pair of qubits may fail, the failure probability of a qubit tends to `1` as the computer grows.

*Leakage* (Section 15.6). A leaky qubit lives in `ℂ^(α ⊕ L)`, with leaked levels `L`. A
leakage-reduction unit (LRU) is a channel back to `ℂ^α` that is the identity on the
computational subspace. Every LRU destroys the coherences between computational and leaked
subspaces and maps the leaked component separately, with weight the leakage probability
(`Leakage.IsLRU.map_eq`); after an LRU a leaky location is a location of the basic model
(`Leakage.IsLRU.map_mixture`). Reset, swap and teleportation LRUs are constructed; a leaked level
decaying to the ground state turns leakage into amplitude damping. Since LRUs contain the
spoiled locations of a leaked qubit to a window, leakage and faults together are local
stochastic (`Leakage.isLocalStochastic_leakageWindows`).

*Biased noise* (Section 15.7). The Hadamard exchanges `X` and `Z` errors; the CNOT propagates a
target `Z` into `Z ⊗ Z` and a control `X` into `X ⊗ X`, and conjugates phase errors to phase
errors. Implemented by its Hamiltonian, a `Z` error halfway through the CNOT becomes
`½ (I ⊗ Z - (I - Z) ⊗ Y + Z ⊗ Z)`, eq. (15.13), which is not a phase error. More generally no
continuous path of unitaries from `1` to the CNOT keeps every mid-gate phase error a phase error
(`BiasedNoise.exists_not_isDiag_midGateError_cnot`), whereas diagonal Hamiltonians do. For pure
dephasing the phase repetition code with majority decoding corrects up to `t` errors, and its
concatenation has threshold `1/2`; with non-phase errors amplified by the protocol there is a
threshold surface rather than a threshold value.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2024),
Section 15.6 (pp. 298-300), Section 15.7 (pp. 300-304, eqs. (15.12)-(15.13)) and Section 15.8.1
(pp. 305-306).

## Main definitions

* `eventFaultPath`, `eventPathWeight`: the fault path caused by a set of events and its law.
* `Leakage.compIncl`, `Leakage.leakProj`, `Leakage.leakProb`: the computational isometry, the
  leaked projection and the leakage probability.
* `Leakage.IsLRU`: leakage-reduction units.
* `Leakage.resetLRU`, `Leakage.swapLRU`, `Leakage.teleportLRU`, `Leakage.qubitLeakChannel`.
* `BiasedNoise.cnot`, `BiasedNoise.hadamard`, `BiasedNoise.cnotEvolution`,
  `BiasedNoise.midGateError`.
* `PhaseRepetition.majority`, `PhaseRepetition.repFail`, `PhaseRepetition.InThresholdRegion`.

## Main statements

* `IsLocalStochastic.pathWeight`: events with bounded supports give local stochastic faults.
* `IsLocalStochastic.pathWeight_pairs`, `IsLocalStochastic.sum_superset_pairs_le_book`:
  correlated pairs (Section 15.8.1, p. 305).
* `sum_mem_eventFaultPath_faultWeight`, `tendsto_one_sub_one_sub_pow`: all pairs failing.
* `Leakage.IsLRU.map_eq`, `Leakage.IsLRU.trace_map_leakProj`, `Leakage.IsLRU.map_mixture`.
* `Leakage.isLRU_swapLRU`, `Leakage.isLRU_teleportLRU`, `Leakage.teleportLRU_map`.
* `Leakage.swapLRU_comp_qubitLeakChannel_map`: decaying leakage is amplitude damping.
* `Leakage.isLocalStochastic_leakageWindows`: leakage is contained by LRUs.
* `BiasedNoise.hadamard_mul_pauliZ_mul_hadamard`,
  `BiasedNoise.cnot_mul_one_kronecker_pauliZ_mul_cnot`,
  `BiasedNoise.cnot_mul_pauliX_kronecker_one_mul_cnot`: propagation of errors.
* `BiasedNoise.cnotEvolution_eq_exp`, `BiasedNoise.cnotEvolution_mul_pauliZ_mul_cnotEvolution`,
  `BiasedNoise.not_isDiag_midCnotError`: eqs. (15.12)-(15.13).
* `BiasedNoise.exists_not_isDiag_midGateError_cnot`: no bias-preserving CNOT for qubits.
* `BiasedNoise.isDiag_midGateError_of_isDiag`, `BiasedNoise.exp_mul_mul_exp_of_commute`:
  diagonal (commuting) Hamiltonians preserve the bias.
* `BiasedNoise.pauliX_mulVec_plusState`, `BiasedNoise.trace_xProj_mul_pauliX_conj`: only phase
  errors matter for `|+⟩` and for `X` measurements.
* `PhaseRepetition.majority_add_eq_iff`, `PhaseRepetition.sum_faultWeight_three`,
  `PhaseRepetition.tendsto_iterate_repFail`, `PhaseRepetition.exists_pos_inThresholdRegion`.

The XZZX surface code under biased noise is in `FTQCLean.Codes.Quantum.SurfaceCodes`, and atom
loss (a form of leakage with heralding) in `FTQCLean.Semantics.LossSemantics`; the teleportation
LRU here is the general form of `LossSemantics.reloadToQubitKraus`.
-/

open Finset

/-! ## Part 1: fault events with bounded supports -/

section CorrelatedEvents

variable {Ev Loc : Type*} [DecidableEq Loc]

/-- The fault path caused by a set `ω` of fault events: every event `e` makes all locations of
its support `supp e` faulty (Gottesman, Section 15.8.1, p. 305: an error source that causes a
pair of qubits to fail at the same time; Section 15.6.2, p. 299: a leaked qubit spoils every
gate until it is replaced). -/
def eventFaultPath (supp : Ev → Finset Loc) (ω : Finset Ev) : Finset Loc :=
  ω.biUnion supp

theorem mem_eventFaultPath {supp : Ev → Finset Loc} {ω : Finset Ev} {l : Loc} :
    l ∈ eventFaultPath supp ω ↔ ∃ e ∈ ω, l ∈ supp e :=
  mem_biUnion

/-- The probability of a fault path when the fault events are distributed according to `w`. -/
def eventPathWeight [Fintype Ev] (supp : Ev → Finset Loc) (w : Finset Ev → ℝ)
    (Φ : Finset Loc) : ℝ :=
  ∑ ω with eventFaultPath supp ω = Φ, w ω

/-- The probability that all of `S` is faulty, computed on the events. -/
theorem sum_superset_eventPathWeight [Fintype Ev] [Fintype Loc] (supp : Ev → Finset Loc)
    (w : Finset Ev → ℝ) (S : Finset Loc) :
    ∑ Φ with S ⊆ Φ, eventPathWeight supp w Φ = ∑ ω with S ⊆ eventFaultPath supp ω, w ω := by
  unfold eventPathWeight
  symm
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => S ⊆ eventFaultPath supp ω)
    (t := univ.filter fun Φ : Finset Loc => S ⊆ Φ) (g := eventFaultPath supp)
    (fun ω hω => by simpa using hω)]
  refine sum_congr rfl fun Φ hΦ => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [h]
  simpa using hΦ

/-- The event weights of a probability distribution push forward to a probability
distribution on fault paths. -/
theorem sum_eventPathWeight [Fintype Ev] [Fintype Loc] (supp : Ev → Finset Loc)
    (w : Finset Ev → ℝ) :
    ∑ Φ, eventPathWeight supp w Φ = ∑ ω, w ω := by
  unfold eventPathWeight
  exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) w

/-- Removing a set `A` from `S \ B` loses at most `#A` elements. -/
private theorem card_sdiff_union_ge (S A B : Finset Loc) :
    #(S \ B) ≤ #(S \ (A ∪ B)) + #A := by
  calc #(S \ B) ≤ #((S \ (A ∪ B)) ∪ A) := by
        refine card_le_card fun x hx => ?_
        rw [mem_sdiff] at hx
        by_cases hA : x ∈ A
        · exact mem_union_right _ hA
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx.1, by simp [hA, hx.2]⟩)
    _ ≤ _ := card_union_le _ _

/-- The covering bound behind correlated faults. Let the fault events be local stochastic with
rates `π`, let every event touch at most `m` locations, and let the total rate of the events
touching any one location be at most `P`. Then, for every set `T` of events and every `j` with
`m * j < #(S \ eventFaultPath supp T) + m`, the probability that all events of `T` occur and
all of `S` is faulty is at most `(∏ e ∈ T, π e) * P ^ j`. Covering `k` locations requires at
least `⌈k / m⌉` events. -/
theorem IsLocalStochastic.sum_cover_le [Fintype Ev] [DecidableEq Ev] {w : Finset Ev → ℝ}
    {π : Ev → ℝ}
    (hw : IsLocalStochastic w π) (supp : Ev → Finset Loc) {m : ℕ}
    (hm : ∀ e, #(supp e) ≤ m) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ l, ∑ e with l ∈ supp e, π e ≤ P) (S : Finset Loc) :
    ∀ (j : ℕ) (T : Finset Ev), m * j < #(S \ eventFaultPath supp T) + m →
      ∑ ω with T ⊆ ω ∧ S ⊆ eventFaultPath supp ω, w ω ≤ (∏ e ∈ T, π e) * P ^ j := by
  intro j
  induction j with
  | zero =>
    intro T _
    rw [pow_zero, mul_one]
    refine le_trans ?_ (hw.sum_superset_le T)
    refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hw.nonneg ω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact hω.1
  | succ j ih =>
    intro T hT
    have hpos : 0 < #(S \ eventFaultPath supp T) := by
      rw [mul_add, mul_one] at hT
      omega
    obtain ⟨l, hl⟩ := card_pos.mp hpos
    rw [mem_sdiff] at hl
    -- the events that can make `l` faulty
    let Cov : Finset Ev := univ.filter fun e => l ∈ supp e
    have hsub : (univ.filter fun ω => T ⊆ ω ∧ S ⊆ eventFaultPath supp ω) ⊆
        Cov.biUnion fun e => univ.filter fun ω =>
          insert e T ⊆ ω ∧ S ⊆ eventFaultPath supp ω := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      obtain ⟨e, heω, hle⟩ := mem_eventFaultPath.mp (hω.2 hl.1)
      refine mem_biUnion.mpr ⟨e, by simp [Cov, hle], ?_⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨insert_subset heω hω.1, hω.2⟩
    have hnotin : ∀ e ∈ Cov, e ∉ T := fun e he heT =>
      hl.2 (mem_eventFaultPath.mpr ⟨e, heT, (mem_filter.mp he).2⟩)
    have hprod0 : 0 ≤ ∏ e ∈ T, π e := prod_nonneg fun e _ => hw.rate_nonneg e
    calc ∑ ω with T ⊆ ω ∧ S ⊆ eventFaultPath supp ω, w ω
        ≤ ∑ ω ∈ Cov.biUnion (fun e => univ.filter fun ω =>
            insert e T ⊆ ω ∧ S ⊆ eventFaultPath supp ω), w ω :=
          sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hw.nonneg ω
      _ ≤ ∑ e ∈ Cov, ∑ ω with insert e T ⊆ ω ∧ S ⊆ eventFaultPath supp ω, w ω :=
          sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
      _ ≤ ∑ e ∈ Cov, π e * ((∏ e ∈ T, π e) * P ^ j) := by
          refine sum_le_sum fun e he => ?_
          have hcard : m * j < #(S \ eventFaultPath supp (insert e T)) + m := by
            have h1 := card_sdiff_union_ge S (supp e) (eventFaultPath supp T)
            have h2 : eventFaultPath supp (insert e T) = supp e ∪ eventFaultPath supp T := by
              simp [eventFaultPath, biUnion_insert]
            rw [h2]
            have h3 := hm e
            rw [mul_add, mul_one] at hT
            omega
          refine (ih (insert e T) hcard).trans (le_of_eq ?_)
          rw [prod_insert (hnotin e he), mul_assoc]
      _ = (∑ e ∈ Cov, π e) * ((∏ e ∈ T, π e) * P ^ j) := by rw [sum_mul]
      _ ≤ P * ((∏ e ∈ T, π e) * P ^ j) :=
          mul_le_mul_of_nonneg_right (hP l) (mul_nonneg hprod0 (pow_nonneg hP0 j))
      _ = (∏ e ∈ T, π e) * P ^ (j + 1) := by ring

/-- The probability that all of `S` is faulty is at most `P ^ j` for every `j` with
`m * j < #S + m`, in particular for `j = ⌈#S / m⌉`. -/
theorem IsLocalStochastic.sum_superset_eventFaultPath_le [Fintype Ev] [DecidableEq Ev]
    {w : Finset Ev → ℝ} {π : Ev → ℝ}
    (hw : IsLocalStochastic w π) (supp : Ev → Finset Loc) {m : ℕ}
    (hm : ∀ e, #(supp e) ≤ m) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ l, ∑ e with l ∈ supp e, π e ≤ P) (S : Finset Loc) {j : ℕ}
    (hj : m * j < #S + m) :
    ∑ ω with S ⊆ eventFaultPath supp ω, w ω ≤ P ^ j := by
  have h := hw.sum_cover_le supp hm hP0 hP S j ∅ (by simpa [eventFaultPath] using hj)
  simpa using h

/-- **Correlated faults with bounded supports are local stochastic.** If the fault events are
local stochastic with rates `π`, each touches at most `m ≥ 1` locations, and the events touching
any one location have total rate at most `P ≤ r ^ m` with `0 ≤ r ≤ 1`, then the induced
distribution of fault paths is local stochastic with rate `r` at every location
(Gottesman, Section 15.8.1, p. 305: "we can then consider the error model to be an adversarial
stochastic error model"). With `m = 2` this is the case of correlated pairs, with rate `√P`. -/
theorem IsLocalStochastic.pathWeight [Fintype Ev] [DecidableEq Ev] [Fintype Loc]
    {w : Finset Ev → ℝ} {π : Ev → ℝ}
    (hw : IsLocalStochastic w π) (supp : Ev → Finset Loc) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ e, #(supp e) ≤ m) {P r : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ l, ∑ e with l ∈ supp e, π e ≤ P) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hPr : P ≤ r ^ m) :
    IsLocalStochastic (eventPathWeight supp w) fun _ => r where
  nonneg Φ := sum_nonneg fun ω _ => hw.nonneg ω
  sum_eq_one := by rw [sum_eventPathWeight, hw.sum_eq_one]
  sum_superset_le S := by
    rw [sum_superset_eventPathWeight, prod_const]
    set n := #S + m - 1
    have hdm := Nat.div_add_mod n m
    have hmod := Nat.mod_lt n hm0
    generalize n / m = j at hdm
    generalize n % m = k at hdm hmod
    have hj : m * j < #S + m := by omega
    have hj' : #S ≤ m * j := by omega
    calc ∑ ω with S ⊆ eventFaultPath supp ω, w ω ≤ P ^ j :=
          hw.sum_superset_eventFaultPath_le supp hm hP0 hP S hj
      _ ≤ (r ^ m) ^ j := pow_le_pow_left₀ hP0 hPr j
      _ = r ^ (m * j) := by rw [pow_mul]
      _ ≤ r ^ #S := pow_le_pow_of_le_one hr0 hr1 hj'

end CorrelatedEvents

section Pairs

variable {Ev Loc : Type*} [Fintype Ev] [DecidableEq Ev] [DecidableEq Loc]

/-- **Correlated pairs** (Gottesman, Section 15.8.1, p. 305). If every fault event touches at
most two locations and the events touching any one location have total rate at most `P`, then
all of `S` is faulty with probability at most `P ^ ⌈#S / 2⌉`. -/
theorem IsLocalStochastic.sum_superset_pairs_le {w : Finset Ev → ℝ} {π : Ev → ℝ}
    (hw : IsLocalStochastic w π) (supp : Ev → Finset Loc) (hm : ∀ e, #(supp e) ≤ 2)
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ l, ∑ e with l ∈ supp e, π e ≤ P) (S : Finset Loc) :
    ∑ ω with S ⊆ eventFaultPath supp ω, w ω ≤ P ^ ((#S + 1) / 2) :=
  hw.sum_superset_eventFaultPath_le supp hm hP0 hP S (by omega)

/-- The bound of the exercise of Gottesman, Section 15.8.1, p. 305: the probability of faults
on all of a set of `s` locations is at most `(1 + P) (2 P) ^ (s / 2)` for even `s` and
`P (2 P) ^ ((s - 1) / 2)` for odd `s`. It follows from the sharper
`IsLocalStochastic.sum_superset_pairs_le`. -/
theorem IsLocalStochastic.sum_superset_pairs_le_book {w : Finset Ev → ℝ} {π : Ev → ℝ}
    (hw : IsLocalStochastic w π) (supp : Ev → Finset Loc) (hm : ∀ e, #(supp e) ≤ 2)
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ l, ∑ e with l ∈ supp e, π e ≤ P) (S : Finset Loc) :
    ∑ ω with S ⊆ eventFaultPath supp ω, w ω ≤
      if Even #S then (1 + P) * (2 * P) ^ (#S / 2) else P * (2 * P) ^ ((#S - 1) / 2) := by
  refine (hw.sum_superset_pairs_le supp hm hP0 hP S).trans ?_
  have h2 : P ^ (#S / 2) ≤ (2 * P) ^ (#S / 2) := pow_le_pow_left₀ hP0 (by linarith) _
  split_ifs with he
  · obtain ⟨k, hk⟩ := he
    have e1 : (#S + 1) / 2 = #S / 2 := by omega
    rw [e1]
    nlinarith [pow_nonneg (mul_nonneg zero_le_two hP0) (#S / 2)]
  · have e1 : (#S + 1) / 2 = (#S - 1) / 2 + 1 := by
      rcases Nat.even_or_odd #S with h | ⟨k, hk⟩
      · exact absurd h he
      · omega
    have e2 : (#S - 1) / 2 = #S / 2 := by
      rcases Nat.even_or_odd #S with h | ⟨k, hk⟩
      · exact absurd h he
      · omega
    rw [e1, pow_succ, e2, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 hP0

/-- Correlated pairs with per-location rate `P ≤ 1` form a local stochastic model with rate
`√P` (Gottesman, Section 15.8.1, p. 305, where the rate `√(2 P (1 + P))`, which is larger, is
derived). -/
theorem IsLocalStochastic.pathWeight_pairs [Fintype Loc] {w : Finset Ev → ℝ}
    {π : Ev → ℝ} (hw : IsLocalStochastic w π) (supp : Ev → Finset Loc)
    (hm : ∀ e, #(supp e) ≤ 2) {P : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hP : ∀ l, ∑ e with l ∈ supp e, π e ≤ P) :
    IsLocalStochastic (eventPathWeight supp w) fun _ => √P :=
  hw.pathWeight supp two_pos hm hP0 hP (Real.sqrt_nonneg P) (Real.sqrt_le_one.mpr hP1)
    (Real.sq_sqrt hP0).ge

/-- The rate `√P` obtained for correlated pairs is at most the rate `√(2 P (1 + P))` of
Gottesman, Section 15.8.1, p. 305. -/
theorem sqrt_le_sqrt_two_mul_one_add {P : ℝ} (hP0 : 0 ≤ P) : √P ≤ √(2 * P * (1 + P)) :=
  Real.sqrt_le_sqrt (by nlinarith)

end Pairs

section AllPairs

variable {Ev Loc : Type*} [Fintype Ev] [DecidableEq Ev] [DecidableEq Loc]

/-- Under independent events the probability that no event of `A` occurs is
`∏ e ∈ A, (1 - π e)`. -/
theorem sum_faultWeight_disjoint (π : Ev → ℝ) (A : Finset Ev) :
    ∑ ω with Disjoint ω A, faultWeight π ω = ∏ e ∈ A, (1 - π e) := by
  have h := prod_add (fun e => if e ∈ A then 0 else π e) (fun e => 1 - π e) univ
  have hl : ∏ e, ((if e ∈ A then (0 : ℝ) else π e) + (1 - π e))
      = ∏ e ∈ A, (1 - π e) := by
    have he : ∀ e, ((if e ∈ A then (0 : ℝ) else π e) + (1 - π e)) =
        if e ∈ A then 1 - π e else 1 := fun e => by split_ifs <;> ring
    rw [prod_congr rfl fun e _ => he e, prod_ite_mem, univ_inter]
  rw [hl] at h
  rw [h, sum_filter, powerset_univ]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with hd
  · rw [faultWeight, compl_eq_univ_sdiff]
    congr 1
    refine prod_congr rfl fun e he => ?_
    simp [disjoint_left.mp hd he]
  · obtain ⟨e, heω, heA⟩ := not_disjoint_iff.mp hd
    rw [prod_eq_zero heω (by simp [heA]), zero_mul]

/-- Under independent fault events the probability that a location `l` is faulty is
`1 - ∏ (1 - π e)` over the events touching `l` (Gottesman, Section 15.8.1, p. 305). -/
theorem sum_mem_eventFaultPath_faultWeight (supp : Ev → Finset Loc) (π : Ev → ℝ) (l : Loc) :
    ∑ ω with l ∈ eventFaultPath supp ω, faultWeight π ω =
      1 - ∏ e with l ∈ supp e, (1 - π e) := by
  have h := sum_filter_add_sum_filter_not univ (fun ω => l ∈ eventFaultPath supp ω)
    (faultWeight π)
  rw [sum_faultWeight] at h
  have hc : (univ.filter fun ω => l ∉ eventFaultPath supp ω) =
      univ.filter fun ω => Disjoint ω (univ.filter fun e => l ∈ supp e) := by
    ext ω
    simp [mem_eventFaultPath, disjoint_left]
  rw [hc, sum_faultWeight_disjoint] at h
  linarith

/-- If a location lies in the supports of `N` independent events, each of probability at least
`p₂`, it is faulty with probability at least `1 - (1 - p₂) ^ N`. -/
theorem one_sub_pow_le_sum_mem_eventFaultPath (supp : Ev → Finset Loc) {π : Ev → ℝ}
    (hπ1 : ∀ e, π e ≤ 1) (l : Loc) {p₂ : ℝ} (hp : ∀ e, l ∈ supp e → p₂ ≤ π e) :
    1 - (1 - p₂) ^ #(univ.filter fun e => l ∈ supp e) ≤
      ∑ ω with l ∈ eventFaultPath supp ω, faultWeight π ω := by
  rw [sum_mem_eventFaultPath_faultWeight, ← prod_const]
  refine sub_le_sub_left (prod_le_prod₀ (fun e _ => sub_nonneg.mpr (hπ1 e)) fun e he => ?_) 1
  exact sub_le_sub_left (hp e (mem_filter.mp he).2) 1

/-- **All pairs may fail** (Gottesman, Section 15.8.1, p. 305): if a location is touched by `N`
independent events of probability `p₂ > 0`, its failure probability `1 - (1 - p₂) ^ N` tends to
`1` as `N → ∞`. If every pair of `n` qubits can fail, `N = n - 1` grows with the computer and
no local stochastic bound with a small rate holds. -/
theorem tendsto_one_sub_one_sub_pow {p₂ : ℝ} (h0 : 0 < p₂) (h1 : p₂ ≤ 1) :
    Filter.Tendsto (fun N : ℕ => 1 - (1 - p₂) ^ N) Filter.atTop (nhds 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - p₂) (by linarith) (by linarith)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

end AllPairs

/-! ## Part 2: leakage (Section 15.6) -/

section Leakage

open Matrix

namespace Leakage

variable {α L : Type} [DecidableEq α] [DecidableEq L]

/-- The isometry from the computational space `ℂ^α` onto the computational subspace of the
leaky system `ℂ^(α ⊕ L)`, whose extra levels `L` are the leaked states
(Gottesman, Section 15.6, p. 298). -/
def compIncl : Matrix (α ⊕ L) α ℂ :=
  of fun x a => if x = Sum.inl a then 1 else 0

/-- The isometry from `ℂ^L` onto the leaked subspace of `ℂ^(α ⊕ L)`. -/
def leakIncl : Matrix (α ⊕ L) L ℂ :=
  of fun x j => if x = Sum.inr j then 1 else 0

/-- The projection onto the leaked subspace. -/
def leakProj [Fintype L] : Matrix (α ⊕ L) (α ⊕ L) ℂ :=
  leakIncl * leakInclᴴ

/-- The probability that a state `ρ` of the leaky system has leaked: the weight of its leaked
block. -/
def leakProb [Fintype L] (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) : ℂ :=
  ∑ j, ρ (Sum.inr j) (Sum.inr j)

@[simp] theorem compIncl_inl (a b : α) :
    (compIncl : Matrix (α ⊕ L) α ℂ) (Sum.inl a) b = if a = b then 1 else 0 := by
  simp [compIncl]

@[simp] theorem compIncl_inr (j : L) (b : α) :
    (compIncl : Matrix (α ⊕ L) α ℂ) (Sum.inr j) b = 0 := by
  simp [compIncl]

@[simp] theorem leakIncl_inl (a : α) (j : L) :
    (leakIncl : Matrix (α ⊕ L) L ℂ) (Sum.inl a) j = 0 := by
  simp [leakIncl]

@[simp] theorem leakIncl_inr (i j : L) :
    (leakIncl : Matrix (α ⊕ L) L ℂ) (Sum.inr i) j = if i = j then 1 else 0 := by
  simp [leakIncl]

variable [Fintype α] [Fintype L]

set_option hygiene false in
/-- The computational isometry, with its types fixed by the section variables. -/
local notation "ιc" => (compIncl : Matrix (α ⊕ L) α ℂ)

set_option hygiene false in
/-- The leaked isometry, with its types fixed by the section variables. -/
local notation "ιl" => (leakIncl : Matrix (α ⊕ L) L ℂ)

theorem conjTranspose_compIncl_mul_compIncl :
    ιcᴴ * ιc = 1 := by
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]

theorem conjTranspose_leakIncl_mul_leakIncl :
    ιlᴴ * ιl = 1 := by
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]

theorem conjTranspose_compIncl_mul_leakIncl :
    ιcᴴ * ιl = 0 := by
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem conjTranspose_leakIncl_mul_compIncl :
    ιlᴴ * ιc = 0 := by
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- The computational and the leaked subspaces together span the leaky system. -/
theorem compIncl_mul_add_leakIncl_mul :
    ιc * ιcᴴ + ιl * ιlᴴ = 1 := by
  ext x y
  rcases x with a | i <;> rcases y with b | j <;>
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- The decomposition of a state of the leaky system into its four blocks. -/
theorem eq_blocks (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    ρ = ιc * (ιcᴴ * ρ * ιc) * ιcᴴ
      + ιc * (ιcᴴ * ρ * ιl) * ιlᴴ
      + ιl * (ιlᴴ * ρ * ιc) * ιcᴴ
      + ιl * (ιlᴴ * ρ * ιl) * ιlᴴ := by
  have h := compIncl_mul_add_leakIncl_mul (α := α) (L := L)
  calc ρ = (ιc * ιcᴴ + ιl * ιlᴴ) * ρ
        * (ιc * ιcᴴ + ιl * ιlᴴ) := by rw [h, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

/-- The leaked block `leakProj ρ leakProj` written through the leaked isometry. -/
theorem leakProj_mul_mul_leakProj (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    leakProj * ρ * leakProj = ιl * (ιlᴴ * ρ * ιl) * ιlᴴ := by
  simp only [leakProj, Matrix.mul_assoc]

/-- The entries of the computational block. -/
@[simp] theorem conjTranspose_compIncl_mul_mul_compIncl_apply
    (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) (a b : α) :
    (ιcᴴ * ρ * ιc) a b = ρ (Sum.inl a) (Sum.inl b) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- The probability of leakage is the trace of the leaked block. -/
theorem trace_leakProj_mul_mul_leakProj (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    (leakProj * ρ * leakProj).trace = leakProb ρ := by
  rw [leakProj_mul_mul_leakProj, trace_mul_cycle, ← Matrix.mul_assoc,
    conjTranspose_leakIncl_mul_leakIncl, Matrix.one_mul, leakProb, trace]
  refine sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-! ### Leakage reduction units -/

/-- If `∑ i, A i * ρ * (A i)ᴴ = ρ` for every `ρ`, then every `A i` is a multiple of the
identity: a channel that fixes every operator has scalar Kraus operators. -/
theorem exists_eq_smul_one_of_sum_conj_eq {ι : Type} [Fintype ι] (A : ι → Matrix α α ℂ)
    (h : ∀ ρ, ∑ i, A i * ρ * (A i)ᴴ = ρ) : ∃ c : ι → ℂ, ∀ i, A i = c i • 1 := by
  have key : ∀ a a' b b', (∑ i, A i * (Matrix.single a a' 1 : Matrix α α ℂ) * (A i)ᴴ) b b' =
      ∑ i, A i b a * star (A i b' a') := by
    intro a a' b b'
    rw [Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, single_apply, ite_and, ite_mul]
  have hre : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hsumre : ∀ f : ι → ℂ, ∑ i, Complex.normSq (f i) = (∑ i, f i * star (f i)).re := by
    intro f
    rw [Complex.re_sum]
    exact sum_congr rfl fun i _ => (hre (f i)).symm
  have hzero : ∀ f : ι → ℂ, ∑ i, Complex.normSq (f i) = 0 → ∀ i, f i = 0 := by
    intro f hf i
    rw [sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _] at hf
    exact Complex.normSq_eq_zero.mp (hf i (mem_univ i))
  have hoff : ∀ i a b, b ≠ a → A i b a = 0 := by
    intro i a b hba
    have h1 := key a a b b
    rw [h (Matrix.single a a 1)] at h1
    refine hzero (fun i => A i b a) ?_ i
    rw [hsumre, ← h1]
    simp [hba.symm]
  have hdiag : ∀ i a b, A i a a = A i b b := by
    intro i a b
    have hab := key a b a b
    rw [h (Matrix.single a b 1)] at hab
    have haa := key a a a a
    rw [h (Matrix.single a a 1)] at haa
    have hbb := key b b b b
    rw [h (Matrix.single b b 1)] at hbb
    simp only [single_apply_same] at hab haa hbb
    have hsq : ∑ i, Complex.normSq (A i a a - A i b b) = 0 := by
      have e : ∀ i, Complex.normSq (A i a a - A i b b) = Complex.normSq (A i a a)
          + Complex.normSq (A i b b) - 2 * (A i a a * star (A i b b)).re := fun i => by
        rw [Complex.normSq_sub, Complex.star_def]
      rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        ← Complex.re_sum, hsumre, hsumre, ← hab, ← haa, ← hbb]
      norm_num
    exact sub_eq_zero.mp (hzero (fun i => A i a a - A i b b) hsq i)
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact ⟨0, fun i => by ext a; exact isEmptyElim a⟩
  · refine ⟨fun i => A i a₀ a₀, fun i => ?_⟩
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [hdiag i a a₀]
    · simp [hoff i b a hab, hab]

/-- A **leakage-reduction unit** (LRU): a quantum channel from the leaky system `ℂ^(α ⊕ L)` to
the computational system `ℂ^α` that acts as the identity on the computational subspace
(Gottesman, Section 15.6.2, pp. 299-300). Replacing a qubit by a fresh one, swapping it with a
fresh ancilla and teleporting it (as Knill error correction and gate teleportation do) are
LRUs: the system that comes out is physically new, hence in the computational subspace. -/
structure IsLRU (R : KrausFamily (α ⊕ L) α) : Prop where
  /-- The LRU is trace preserving. -/
  isTP : R.IsTP
  /-- The LRU does not disturb states of the computational subspace. -/
  map_comp : ∀ ρ : Matrix α α ℂ, R.map (ιc * ρ * ιcᴴ) = ρ

namespace IsLRU

variable {R : KrausFamily (α ⊕ L) α}

/-- The Kraus operators of an LRU are scalars on the computational subspace. -/
theorem exists_op_mul_compIncl (hR : IsLRU R) :
    ∃ c : R.Index → ℂ, ∀ i, R.op i * ιc = c i • 1 :=
  exists_eq_smul_one_of_sum_conj_eq _ fun ρ => by
    refine Eq.trans ?_ (hR.map_comp ρ)
    rw [KrausFamily.map_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Trace preservation forces the Kraus operators of an LRU, restricted to the leaked subspace,
to be orthogonal to their scalars on the computational subspace. -/
theorem sum_star_smul_op_mul_leakIncl (hR : IsLRU R) {c : R.Index → ℂ}
    (hc : ∀ i, R.op i * ιc = c i • 1) : ∑ i, star (c i) • (R.op i * ιl) = 0 := by
  have hTP : ∑ i, (R.op i)ᴴ * R.op i = 1 := hR.isTP
  have h1 : ιcᴴ * (∑ i, (R.op i)ᴴ * R.op i) * ιl = 0 := by
    rw [hTP, Matrix.mul_one, conjTranspose_compIncl_mul_leakIncl]
  rw [Matrix.mul_sum, Matrix.sum_mul] at h1
  rw [← h1]
  refine sum_congr rfl fun i _ => ?_
  rw [show ιcᴴ * ((R.op i)ᴴ * R.op i) * ιl = (R.op i * ιc)ᴴ * (R.op i * ιl) by
      simp only [conjTranspose_mul, Matrix.mul_assoc], hc i, conjTranspose_smul,
    conjTranspose_one, Matrix.smul_mul, Matrix.one_mul]

/-- An LRU kills the coherences from the computational to the leaked subspace. -/
theorem map_compIncl_mul_mul_leakIncl (hR : IsLRU R) (M : Matrix α L ℂ) :
    R.map (ιc * M * ιlᴴ) = 0 := by
  obtain ⟨c, hc⟩ := hR.exists_op_mul_compIncl
  have hs := hR.sum_star_smul_op_mul_leakIncl hc
  rw [KrausFamily.map_apply]
  calc ∑ i, R.op i * (ιc * M * ιlᴴ) * (R.op i)ᴴ = ∑ i, c i • (M * (R.op i * ιl)ᴴ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [show R.op i * (ιc * M * ιlᴴ) * (R.op i)ᴴ = R.op i * ιc * M * (R.op i * ιl)ᴴ by
            simp only [conjTranspose_mul, Matrix.mul_assoc], hc i, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mul]
    _ = M * (∑ i, star (c i) • (R.op i * ιl))ᴴ := by
        rw [conjTranspose_sum, Matrix.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [conjTranspose_smul, star_star, Matrix.mul_smul]
    _ = 0 := by rw [hs, conjTranspose_zero, Matrix.mul_zero]

/-- An LRU kills the coherences from the leaked to the computational subspace. -/
theorem map_leakIncl_mul_mul_compIncl (hR : IsLRU R) (M : Matrix L α ℂ) :
    R.map (ιl * M * ιcᴴ) = 0 := by
  obtain ⟨c, hc⟩ := hR.exists_op_mul_compIncl
  have hs := hR.sum_star_smul_op_mul_leakIncl hc
  rw [KrausFamily.map_apply]
  calc ∑ i, R.op i * (ιl * M * ιcᴴ) * (R.op i)ᴴ = ∑ i, star (c i) • (R.op i * ιl * M) := by
        refine sum_congr rfl fun i _ => ?_
        rw [show R.op i * (ιl * M * ιcᴴ) * (R.op i)ᴴ = R.op i * ιl * M * (R.op i * ιc)ᴴ by
            simp only [conjTranspose_mul, Matrix.mul_assoc], hc i, conjTranspose_smul,
          conjTranspose_one, Matrix.mul_smul, Matrix.mul_one]
    _ = (∑ i, star (c i) • (R.op i * ιl)) * M := by
        rw [Matrix.sum_mul]
        exact sum_congr rfl fun i _ => by rw [Matrix.smul_mul]
    _ = 0 := by rw [hs, Matrix.zero_mul]

/-- **Structure of leakage-reduction units.** Every LRU returns the computational block of the
state unchanged and acts on the leaked block separately; the coherences between the two blocks
are destroyed. Thus an LRU turns leakage into an ordinary error of the computational system,
supported on the leaked component (Gottesman, Section 15.6.2, pp. 299-300). -/
theorem map_eq (hR : IsLRU R) (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    R.map ρ = ιcᴴ * ρ * ιc + R.map (leakProj * ρ * leakProj) := by
  conv_lhs => rw [eq_blocks ρ]
  rw [map_add, map_add, map_add, hR.map_comp, hR.map_compIncl_mul_mul_leakIncl,
    hR.map_leakIncl_mul_mul_compIncl, leakProj_mul_mul_leakProj, add_zero, add_zero]

/-- The part of the output of an LRU that comes from leakage has trace equal to the leakage
probability: the leakage rate bounds the rate of the error the LRU produces. -/
theorem trace_map_leakProj (hR : IsLRU R) (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    (R.map (leakProj * ρ * leakProj)).trace = leakProb ρ := by
  rw [KrausFamily.trace_map hR.isTP, trace_leakProj_mul_mul_leakProj]

/-- **Leakage after an LRU is an ordinary fault** (Gottesman, Section 15.6, p. 298, with the
basic model of Definition 10.2). A location that applies `U` with probability `1 - p` and with
probability `p` applies a channel `E` which may leave the computational space, followed by an
LRU, applies `U` with probability `1 - p` and with probability `p` the channel `R ∘ E`, whose
input and output are the computational space. -/
theorem map_mixture (hR : IsLRU R) (U : Matrix α α ℂ) (E : KrausFamily α (α ⊕ L)) (p : ℝ)
    (ρ : Matrix α α ℂ) :
    R.map (((1 - p : ℝ) : ℂ) • (ιc * (U * ρ * Uᴴ) * ιcᴴ) + (p : ℂ) • E.map ρ) =
      ((1 - p : ℝ) : ℂ) • (U * ρ * Uᴴ) + (p : ℂ) • (R.comp E).map ρ := by
  rw [map_add, map_smul, map_smul, hR.map_comp, KrausFamily.map_comp]

/-- The fault channel `R ∘ E` of `IsLRU.map_mixture` is a channel on the computational space. -/
theorem isTP_comp (hR : IsLRU R) {E : KrausFamily α (α ⊕ L)} (hE : E.IsTP) :
    (R.comp E).IsTP :=
  hR.isTP.comp hE

end IsLRU

/-! ### Reset, swap and teleportation LRUs -/

/-- The LRU that replaces a leaked system by a fresh one prepared in the state
`∑ k, |v k⟩⟨v k|`, and leaves the computational subspace alone. Its Kraus operators are the
projection onto the computational subspace and the operators `|v k⟩⟨j|` for leaked levels `j`
(Gottesman, Section 15.6.1, p. 299: "once we know the qubit has leaked, we must replace it with a
new qubit"). -/
def resetLRU {κ : Type} [Fintype κ] (v : κ → α → ℂ) : KrausFamily (α ⊕ L) α where
  Index := Option (L × κ)
  op o := o.elim ιcᴴ fun jk => of fun a x => if x = Sum.inr jk.1 then v jk.2 a else 0

/-- The action of the reset LRU: the computational block, plus the leakage probability times
the fresh state. -/
theorem resetLRU_map {κ : Type} [Fintype κ] (v : κ → α → ℂ) (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    (resetLRU v).map ρ = ιcᴴ * ρ * ιc + leakProb ρ • ∑ k, vecMulVec (v k) (star (v k)) := by
  rw [KrausFamily.map_apply]
  change ∑ o : Option (L × κ), _ = _
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  congr 1
  · simp [resetLRU]
  · ext a b
    simp only [resetLRU, Option.elim_some, Matrix.sum_apply, Matrix.mul_apply, of_apply, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, conjTranspose_apply, RCLike.star_def,
      Fintype.sum_sum_type, reduceCtorEq, map_zero, mul_zero, sum_const_zero, Sum.inr.injEq,
      zero_add, leakProb, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      mul_sum, sum_mul]
    simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      mem_univ, ite_true]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The reset LRU is a channel when the fresh state has trace one. -/
theorem isTP_resetLRU {κ : Type} [Fintype κ] {v : κ → α → ℂ}
    (hv : ∑ k, ∑ a, star (v k a) * v k a = 1) : (resetLRU (L := L) v).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ o : Option (L × κ), _ = _
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  ext x y
  rcases x with a | i <;> rcases y with b | j <;>
    simp [resetLRU, Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply, conjTranspose_apply]
  by_cases hij : i = j
  · subst hij
    simpa using hv
  · simp [hij]

/-- The reset LRU is an LRU. -/
theorem isLRU_resetLRU {κ : Type} [Fintype κ] {v : κ → α → ℂ}
    (hv : ∑ k, ∑ a, star (v k a) * v k a = 1) : IsLRU (resetLRU (L := L) v) where
  isTP := isTP_resetLRU hv
  map_comp ρ := by
    rw [resetLRU_map]
    have h0 : leakProb (ιc * ρ * ιcᴴ) = 0 := by
      simp [leakProb, Matrix.mul_apply]
    rw [h0, zero_smul, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      conjTranspose_compIncl_mul_compIncl, Matrix.one_mul, Matrix.mul_assoc,
      conjTranspose_compIncl_mul_compIncl, Matrix.mul_one]

/-- The **swap LRU**: the system is swapped with a fresh ancilla prepared in `|a₀⟩`. If the
system had leaked, the swap does nothing and the fresh ancilla `|a₀⟩` comes out (Gottesman,
Section 15.6.1, p. 299, where the fault-free gates act as the identity on a leaked qubit, and
Section 15.6.2). The same channel describes the spontaneous decay of a leaked level to the
ground state `|a₀⟩` (Section 15.6.1, p. 299). -/
def swapLRU (a₀ : α) : KrausFamily (α ⊕ L) α :=
  resetLRU (κ := Unit) fun _ => Pi.single a₀ 1

theorem swapLRU_map (a₀ : α) (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    (swapLRU a₀).map ρ = ιcᴴ * ρ * ιc + leakProb ρ • Matrix.single a₀ a₀ 1 := by
  rw [swapLRU, resetLRU_map]
  congr 2
  ext a b
  by_cases ha : a = a₀ <;> by_cases hb : b = a₀ <;>
    simp [vecMulVec_apply, ha, hb, @eq_comm _ a₀]

theorem isLRU_swapLRU (a₀ : α) : IsLRU (swapLRU (L := L) a₀) :=
  isLRU_resetLRU (by simp [Pi.single_apply, apply_ite (starRingEnd ℂ)])

/-- The **teleportation LRU**: the system is teleported to a fresh qubit; if it had leaked, the
Bell measurement fails and the fresh qubit is left maximally mixed (Gottesman, Section 15.6.2,
pp. 299-300: Knill error correction and gate teleportation restore qubits to the computational
space). -/
noncomputable def teleportLRU : KrausFamily (α ⊕ L) α :=
  resetLRU (κ := α) fun k => Pi.single k (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ)

theorem teleportLRU_map [Nonempty α] (ρ : Matrix (α ⊕ L) (α ⊕ L) ℂ) :
    (teleportLRU (L := L)).map ρ =
      ιcᴴ * ρ * ιc + leakProb ρ • ((((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • 1) := by
  have hn : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  rw [teleportLRU, resetLRU_map]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [vecMulVec_apply, Matrix.sum_apply, Pi.star_apply, Pi.single_apply,
      Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    rw [sum_eq_single a (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp only [ite_true, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt hn]
  · simp [vecMulVec_apply, Matrix.sum_apply, Pi.single_apply, hab]

theorem isLRU_teleportLRU [Nonempty α] : IsLRU (teleportLRU (α := α) (L := L)) := by
  refine isLRU_resetLRU ?_
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ∀ k : α, ∑ a, star (Pi.single k ((((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ)) a) *
      Pi.single k ((((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ)) a =
        (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro k
    rw [sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
    simp only [Pi.single_eq_same, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt hn.le]
  rw [sum_congr rfl fun k _ => h1 k, sum_const, card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one]

end Leakage

/-! ### Leakage that decays acts as amplitude damping -/

namespace Leakage

/-- A qubit whose excited state `|1⟩` leaks with probability `p` into a third level
(Gottesman, Section 15.6.1, p. 299: an electron of a trapped ion ends up in another energy
level). -/
noncomputable def qubitLeakChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2 ⊕ Unit) :=
  ⟨Fin 2, ![(compIncl : Matrix (ZMod 2 ⊕ Unit) (ZMod 2) ℂ) *
      Matrix.diagonal (fun a : ZMod 2 => if a = 0 then 1 else ((√(1 - p) : ℝ) : ℂ)),
    ((√p : ℝ) : ℂ) • (Matrix.single (Sum.inr ()) (1 : ZMod 2) (1 : ℂ) :
      Matrix (ZMod 2 ⊕ Unit) (ZMod 2) ℂ)]⟩

theorem isTP_qubitLeakChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (qubitLeakChannel p).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ i : Fin 2, _ = _
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Fin.sum_univ_two, qubitLeakChannel, Matrix.mul_apply, Fintype.sum_sum_type,
        F2.sum_univ_two,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hp,
      Real.mul_self_sqrt (sub_nonneg.mpr hp1)]

/-- **A leaked level that decays to the ground state acts as amplitude damping** (Gottesman,
Section 15.6.1, p. 299: "the leakage error acts like a regular error (amplitude damping in this
example), and doesn't need to be treated separately"). Leakage of `|1⟩` with probability `p`,
followed by the decay of the leaked level to `|0⟩` (the swap LRU with fresh state `|0⟩`), is
the amplitude damping channel with decay probability `p`. -/
theorem swapLRU_comp_qubitLeakChannel_map (p : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ((swapLRU (L := Unit) 0).comp (qubitLeakChannel p)).map ρ =
      (amplitudeDampingChannel p).map ρ := by
  rw [KrausFamily.map_comp, swapLRU_map]
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [KrausFamily.map_apply, Fin.sum_univ_two, qubitLeakChannel, amplitudeDampingChannel,
      Matrix.mul_apply, Fintype.sum_sum_type, F2.sum_univ_two, single_apply, leakProb]

/-! ### Leaked qubits spoil the locations until the next LRU -/

/-- **Leakage reduction contains leakage** (Gottesman, Section 15.6.2, p. 299: "If qubits are
constantly being replaced, leakage is automatically contained. Any gates involving a leaked
qubit before it is replaced may still be wrong, but that is no worse than the error propagation
that could occur from a regular error"). Ordinary faults occur at locations, leakage events at
sources `s`; a leakage event spoils every location of its window `window s`, the locations from
the leakage to the next LRU on that qubit, at most `m` of them. If the joint distribution of
faults and leakage events is local stochastic with rates `p` and `q`, and every location has
total rate `p l + ∑ q s` over the windows containing it at most `P ≤ r ^ m`, then the faulty
locations form a local stochastic fault path with rate `r`. -/
theorem isLocalStochastic_leakageWindows {Loc Src : Type*} [Fintype Loc] [DecidableEq Loc]
    [Fintype Src] [DecidableEq Src] (window : Src → Finset Loc) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ s, #(window s) ≤ m) {v : Finset (Loc ⊕ Src) → ℝ} {p : Loc → ℝ} {q : Src → ℝ}
    (hv : IsLocalStochastic v (Sum.elim p q)) {P r : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ l, p l + ∑ s with l ∈ window s, q s ≤ P) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hPr : P ≤ r ^ m) :
    IsLocalStochastic (eventPathWeight (Sum.elim (fun l => {l}) window) v) fun _ => r := by
  refine hv.pathWeight _ hm0 (fun e => ?_) hP0 (fun l => ?_) hr0 hr1 hPr
  · rcases e with l | s
    · simpa using Nat.succ_le_of_lt hm0
    · exact hm s
  · refine le_of_eq_of_le ?_ (hP l)
    rw [sum_filter, sum_filter, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, mem_singleton, sum_ite_eq, mem_univ, ↓reduceIte, Sum.elim_inr,
      add_right_inj]
    exact sum_congr rfl fun _ _ => rfl

end Leakage

end Leakage

/-! ## Part 3: biased noise (Section 15.7) -/

namespace BiasedNoise

open Matrix Kronecker
open scoped Real

/-! ### Exponentials of involutions and of commuting Hamiltonians -/

section Exp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The exponential of a multiple of an involution: `exp (z A) = cosh z + sinh z A` when
`A * A = 1`. -/
theorem exp_smul_of_mul_self_eq_one {A : 𝔸} (hA : A * A = 1) (z : ℂ) :
    NormedSpace.exp (z • A) = Complex.cosh z • (1 : 𝔸) + Complex.sinh z • A := by
  have hpow : ∀ k : ℕ, A ^ (2 * k) = 1 := fun k => by rw [pow_mul, sq, hA, one_pow]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • A)
  have he : HasSum (fun k => ((2 * k).factorial⁻¹ : ℂ) • (z • A) ^ (2 * k))
      (Complex.cosh z • (1 : 𝔸)) := by
    refine ((Complex.hasSum_cosh z).smul_const (1 : 𝔸)).congr_fun fun k => ?_
    rw [smul_pow, hpow, smul_smul, div_eq_inv_mul]
  have ho : HasSum (fun k => ((2 * k + 1).factorial⁻¹ : ℂ) • (z • A) ^ (2 * k + 1))
      (Complex.sinh z • A) := by
    refine ((Complex.hasSum_sinh z).smul_const A).congr_fun fun k => ?_
    rw [smul_pow, pow_succ A, hpow, one_mul, smul_smul, div_eq_inv_mul]
  exact h.unique (he.even_add_odd ho)

/-- **An error that commutes with the Hamiltonian may be moved to any time** (Gottesman,
Section 15.7.1, p. 301: "When the Hamiltonian commutes with the error, it doesn't matter when
the error occurs relative to the gate"). If `H` commutes with `E`, inserting `E` after evolving
for time `s` and then for time `t` is the same as applying `E` after the whole evolution. -/
theorem exp_mul_mul_exp_of_commute [NormedAlgebra ℚ 𝔸] {H E : 𝔸} (h : Commute H E) (s t : ℂ) :
    NormedSpace.exp (s • H) * E * NormedSpace.exp (t • H) =
      E * NormedSpace.exp ((s + t) • H) := by
  have hc : Commute (NormedSpace.exp (s • H)) E := (h.smul_left s).exp_left
  rw [hc.eq, mul_assoc, ← NormedSpace.exp_add_of_commute
    (((Commute.refl H).smul_left s).smul_right t), add_smul]

end Exp

/-! ### Two-qubit gates -/

/-- The permutation of the computational basis performed by the CNOT gate, control first:
`(a, b) ↦ (a, b + a)`. -/
def cnotPerm (x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.1, x.2 + x.1)

theorem cnotPerm_cnotPerm (x : ZMod 2 × ZMod 2) : cnotPerm (cnotPerm x) = x := by
  obtain ⟨a, b⟩ := x
  simp only [cnotPerm, Prod.mk.injEq, true_and]
  rw [add_assoc, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

/-- The CNOT gate, control first: the permutation matrix of `cnotPerm`. -/
def cnot : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  of fun x y => if y = cnotPerm x then 1 else 0

theorem cnot_mul_apply (M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) (x y) :
    (cnot * M) x y = M (cnotPerm x) y := by
  simp [cnot, Matrix.mul_apply]

theorem mul_cnot_apply (M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) (x y) :
    (M * cnot) x y = M x (cnotPerm y) := by
  rw [Matrix.mul_apply, sum_eq_single (cnotPerm y)]
  · simp [cnot, cnotPerm_cnotPerm]
  · intro u _ hu
    have : y ≠ cnotPerm u := fun h => hu (by rw [h, cnotPerm_cnotPerm])
    simp [cnot, this]
  · simp

/-- Conjugation by the CNOT permutes the entries. -/
theorem cnot_mul_mul_cnot_apply (M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) (x y) :
    (cnot * M * cnot) x y = M (cnotPerm x) (cnotPerm y) := by
  rw [mul_cnot_apply, cnot_mul_apply]

theorem cnot_mul_cnot : cnot * cnot = 1 := by
  ext x y
  rw [cnot_mul_apply]
  simp [cnot, Matrix.one_apply, cnotPerm_cnotPerm, eq_comm]

theorem conjTranspose_cnot : cnotᴴ = cnot := by
  ext x y
  have hxy : x = cnotPerm y ↔ y = cnotPerm x :=
    ⟨fun h => by rw [h, cnotPerm_cnotPerm], fun h => by rw [h, cnotPerm_cnotPerm]⟩
  by_cases h : y = cnotPerm x <;> simp [cnot, hxy, h, cnotPerm_cnotPerm]

/-- The tensor product `P ⊗ Q` of one-qubit operators, first factor on the control. -/
theorem kronecker_cnotPerm_apply (A B : Matrix (ZMod 2) (ZMod 2) ℂ) (x y) :
    (A ⊗ₖ B) (cnotPerm x) (cnotPerm y) = A x.1 y.1 * B (x.2 + x.1) (y.2 + y.1) :=
  rfl

private theorem zmod_two_one_add_one' : (1 : ZMod 2) + 1 = 0 := rfl

/-- The Pauli `Z` is an involution. -/
theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [pauliZ]

/-- **CNOT propagation of a target phase error** (Gottesman, Section 15.7.1, p. 300): a `Z` error
on the target before a CNOT becomes `Z ⊗ Z` after it. -/
theorem cnot_mul_one_kronecker_pauliZ_mul_cnot :
    cnot * ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ) * cnot = pauliZ ⊗ₖ pauliZ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_mul_mul_cnot_apply, kronecker_cnotPerm_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [pauliZ, zmod_two_one_add_one']

/-- A `Z` error on the control commutes with the CNOT. -/
theorem cnot_mul_pauliZ_kronecker_one_mul_cnot :
    cnot * (pauliZ ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) * cnot = pauliZ ⊗ₖ 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_mul_mul_cnot_apply, kronecker_cnotPerm_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [pauliZ, Matrix.one_apply, zmod_two_one_add_one']

/-- **CNOT propagation of a control bit flip** (Gottesman, Section 15.7.1, p. 300): an `X`
error on the control before a CNOT becomes `X ⊗ X` after it. -/
theorem cnot_mul_pauliX_kronecker_one_mul_cnot :
    cnot * (pauliX ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) * cnot = pauliX ⊗ₖ pauliX := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_mul_mul_cnot_apply, kronecker_cnotPerm_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [pauliX, Matrix.one_apply, zmod_two_one_add_one']

/-- An `X` error on the target commutes with the CNOT. -/
theorem cnot_mul_one_kronecker_pauliX_mul_cnot :
    cnot * ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliX) * cnot = 1 ⊗ₖ pauliX := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [cnot_mul_mul_cnot_apply, kronecker_cnotPerm_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [pauliX, zmod_two_one_add_one']

/-- The Hadamard gate. -/
noncomputable def hadamard : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (((√2)⁻¹ : ℝ) : ℂ) • of fun a b => if a = 1 ∧ b = 1 then -1 else 1

private theorem sqrt_two_inv_mul_self : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- **The Hadamard exchanges bit flips and phase flips** (Gottesman, Section 15.7.1, p. 300:
"The Hadamard switches X and Z errors"). -/
theorem hadamard_mul_pauliZ_mul_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  simp only [hadamard, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_two_inv_mul_self]
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [pauliZ, pauliX, Matrix.mul_apply, F2.sum_univ_two, zmod_two_one_add_one'] <;> norm_num

theorem hadamard_mul_pauliX_mul_hadamard : hadamard * pauliX * hadamard = pauliZ := by
  simp only [hadamard, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sqrt_two_inv_mul_self]
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    norm_num [pauliZ, pauliX, Matrix.mul_apply, F2.sum_univ_two]

/-! ### Implementing the CNOT by a Hamiltonian -/

/-- The CNOT is the Hamiltonian `½ (I + Z) ⊗ I + ½ (I - Z) ⊗ X` of Gottesman, Section 15.7.1,
p. 301. -/
theorem cnot_eq_hamiltonian :
    cnot = ((2⁻¹ : ℂ) • (1 + pauliZ)) ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ) +
      ((2⁻¹ : ℂ) • (1 - pauliZ)) ⊗ₖ pauliX := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [cnot, cnotPerm, pauliZ, pauliX, zmod_two_one_add_one'] <;> norm_num

/-- The evolution `exp (-i t CNOT) = cos t - i sin t CNOT` under the CNOT Hamiltonian. -/
noncomputable def cnotEvolution (t : ℝ) : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  (Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • cnot

theorem cnotEvolution_eq_exp (t : ℝ) :
    cnotEvolution t = NormedSpace.exp ((-(t : ℂ) * Complex.I) • cnot) := by
  let _ : NormedRing (Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  rw [show NormedSpace.exp ((-(t : ℂ) * Complex.I) • cnot) =
      Complex.cosh (-(t : ℂ) * Complex.I) • 1 + Complex.sinh (-(t : ℂ) * Complex.I) • cnot from
      exp_smul_of_mul_self_eq_one cnot_mul_cnot _, Complex.cosh_mul_I, Complex.sinh_mul_I,
    Complex.cos_neg, Complex.sin_neg, cnotEvolution, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  module

/-- The evolutions form a one-parameter group. -/
theorem cnotEvolution_mul (s t : ℝ) :
    cnotEvolution s * cnotEvolution t = cnotEvolution (s + t) := by
  simp only [cnotEvolution, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, cnot_mul_cnot, Real.cos_add, Real.sin_add]
  push_cast
  match_scalars
  · linear_combination (Complex.sin t * Complex.sin s) * Complex.I_sq
  · ring

theorem conjTranspose_cnotEvolution (t : ℝ) : (cnotEvolution t)ᴴ = cnotEvolution (-t) := by
  simp only [cnotEvolution, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    conjTranspose_cnot, Real.cos_neg, Real.sin_neg, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  match_scalars <;> ring

theorem cnotEvolution_pi_div_two : cnotEvolution (π / 2) = (-Complex.I) • cnot := by
  simp [cnotEvolution]

/-- Expansion of a conjugation by the CNOT evolution. -/
theorem cnotEvolution_mul_mul_cnotEvolution_neg (t : ℝ)
    (E : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) :
    cnotEvolution t * E * cnotEvolution (-t) =
      ((Real.cos t : ℂ) ^ 2) • E + (Complex.I * Real.cos t * Real.sin t) • (E * cnot - cnot * E)
        + ((Real.sin t : ℂ) ^ 2) • (cnot * E * cnot) := by
  simp only [cnotEvolution, Real.cos_neg, Real.sin_neg, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  push_cast
  match_scalars
  · ring
  · ring
  · ring
  · linear_combination (-Complex.sin t ^ 2) * Complex.I_sq

/-- The commutator of a target phase flip with the CNOT. -/
theorem smul_commutator_cnot :
    Complex.I • (((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ) * cnot -
      cnot * ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ)) = -((1 - pauliZ) ⊗ₖ pauliY) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, mul_cnot_apply,
    cnot_mul_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [cnotPerm, pauliZ, pauliY, pauliX, Matrix.mul_apply, F2.sum_univ_two,
      zmod_two_one_add_one'] <;> ring

private theorem cos_pi_div_four_sq : ((Real.cos (π / 4) : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
  rw [Real.cos_pi_div_four, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt zero_le_two]
  push_cast
  ring

private theorem sin_pi_div_four_sq : ((Real.sin (π / 4) : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
  rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, cos_pi_div_four_sq]

private theorem cos_mul_sin_pi_div_four :
    ((Real.cos (π / 4) : ℝ) : ℂ) * ((Real.sin (π / 4) : ℝ) : ℂ) = 2⁻¹ := by
  rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, ← sq, cos_pi_div_four_sq]

/-- **A phase error in the middle of a CNOT is not a phase error** (Gottesman, Section 15.7.1,
eqs. (15.12)-(15.13), p. 301). Implement the CNOT by the Hamiltonian `CNOT` for a time `π / 2`
and let a `Z` error hit the target at time `π / 4`. Relative to the ideal gate the error is
`½ (I ⊗ Z - (I - Z) ⊗ Y + Z ⊗ Z)`, which contains a `Y` component on the target. -/
theorem cnotEvolution_mul_pauliZ_mul_cnotEvolution :
    cnotEvolution (π / 4) * ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ) * cnotEvolution (π / 4) =
      ((2⁻¹ : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ - (1 - pauliZ) ⊗ₖ pauliY
        + pauliZ ⊗ₖ pauliZ)) * cnotEvolution (π / 2) := by
  have hsplit : cnotEvolution (π / 4) = cnotEvolution (-(π / 4)) * cnotEvolution (π / 2) := by
    rw [cnotEvolution_mul]
    ring_nf
  nth_rewrite 2 [hsplit]
  rw [← Matrix.mul_assoc, cnotEvolution_mul_mul_cnotEvolution_neg,
    cnot_mul_one_kronecker_pauliZ_mul_cnot, cos_pi_div_four_sq, sin_pi_div_four_sq,
    mul_assoc, cos_mul_sin_pi_div_four]
  congr 1
  rw [show Complex.I * 2⁻¹ = 2⁻¹ * Complex.I by ring, ← smul_smul, smul_commutator_cnot]
  module

/-- The error `½ (I ⊗ Z - (I - Z) ⊗ Y + Z ⊗ Z)` of eq. (15.13) is not diagonal in the
computational basis: it is not a pure phase error. -/
theorem not_isDiag_midCnotError :
    ¬ Matrix.IsDiag ((2⁻¹ : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ
        - (1 - pauliZ) ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)) := by
  intro h
  have h1 := @h ((1 : ZMod 2), (0 : ZMod 2)) ((1 : ZMod 2), (1 : ZMod 2)) (by decide)
  simp [pauliZ, pauliY, pauliX, Matrix.mul_apply, F2.sum_univ_two,
    zmod_two_one_add_one']
    at h1

/-! ### No bias-preserving CNOT for qubits -/

section MidGate

variable {n : Type*} [Fintype n]

/-- The net error, relative to the ideal gate `U 1`, when a gate is implemented by a continuous
path of unitaries `U` from `U 0 = 1` and an error `P` strikes at time `t`: the actual operation
is `U 1 * (U t)ᴴ * P * U t`, that is `midGateError U P t * U 1` (Gottesman, Section 15.7.1,
p. 301). -/
def midGateError (U : ℝ → Matrix n n ℂ) (P : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  U 1 * (U t)ᴴ * P * U t * (U 1)ᴴ

/-- Products of diagonal matrices are diagonal. -/
theorem isDiag_mul {A B : Matrix n n ℂ} (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : i = k
  · subst hk
    rw [hB hij, mul_zero]
  · rw [hA hk, zero_mul]

/-- **Diagonal gates preserve the bias** (Gottesman, Section 15.7.1, p. 301: "In the case of
pure phase errors, that means using diagonal Hamiltonians"). If the whole path of a gate is
diagonal, a diagonal (phase-type) error at any time remains a diagonal error. -/
theorem isDiag_midGateError_of_isDiag {U : ℝ → Matrix n n ℂ} (hU : ∀ t, (U t).IsDiag)
    {P : Matrix n n ℂ} (hP : P.IsDiag) (t : ℝ) : (midGateError U P t).IsDiag :=
  isDiag_mul (isDiag_mul (isDiag_mul (isDiag_mul (hU 1) (hU t).conjTranspose) hP) (hU t))
    (hU 1).conjTranspose

/-- The evolution under a diagonal Hamiltonian is diagonal. -/
theorem isDiag_exp_smul_of_isDiag [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsDiag) (z : ℂ) :
    (NormedSpace.exp (z • H)).IsDiag := by
  rw [← (isDiag_iff_diagonal_diag H).mp hH, ← diagonal_smul, Matrix.exp_diagonal]
  exact isDiag_diagonal _

end MidGate

/-- The CNOT conjugates diagonal matrices to diagonal matrices: it maps phase errors to phase
errors (Gottesman, Section 15.7.1, p. 300). -/
theorem isDiag_cnot_mul_mul_cnot {D : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ}
    (hD : D.IsDiag) : (cnot * D * cnot).IsDiag := by
  intro x y hxy
  rw [cnot_mul_mul_cnot_apply]
  exact hD fun h => hxy (by rw [← cnotPerm_cnotPerm x, h, cnotPerm_cnotPerm])

/-- **No continuous implementation of the CNOT on qubits preserves phase errors** (Gottesman,
Section 15.7.1, p. 301: "For qubits, this is an unavoidable problem with CNOT gates"). Let `U`
be a continuous path of two-qubit unitaries with `U 0 = 1` and `U 1 = c • CNOT`. Then for some
time `t ∈ [0, 1]` a phase error `Z` on the target at time `t` results in an error that is not
diagonal, i.e. not a pure phase error. The reason: if all these errors were diagonal, so would
be `(U t)ᴴ (I ⊗ Z) U t`, an involution, whose diagonal entries `± 1` could not change
continuously from those of `I ⊗ Z` at `t = 0` to those of `Z ⊗ Z` at `t = 1`. -/
theorem exists_not_isDiag_midGateError_cnot
    (U : ℝ → Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) (hU : ContinuousOn U (Set.Icc 0 1))
    (hunit : ∀ t ∈ Set.Icc (0 : ℝ) 1, (U t)ᴴ * U t = 1) (h0 : U 0 = 1) {c : ℂ}
    (h1 : U 1 = c • cnot) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (midGateError U ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ) t).IsDiag := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  set S := Set.Icc (0 : ℝ) 1 with hS
  set Zt : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
    (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ pauliZ with hZt
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have h1S : (1 : ℝ) ∈ S := ⟨zero_le_one, le_rfl⟩
  -- the phase `c` has modulus one
  have hc : c * star c = 1 := by
    have h := hunit 1 h1S
    rw [h1, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      conjTranspose_cnot, cnot_mul_cnot] at h
    have h' := congrFun (congrFun h ((0 : ZMod 2), (0 : ZMod 2))) ((0 : ZMod 2), (0 : ZMod 2))
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h'
    rw [mul_comm]
    exact h'
  -- the error pulled back to the beginning of the gate
  let f : ℝ → Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ := fun t => (U t)ᴴ * Zt * U t
  have hCE : ∀ t, cnot * midGateError U Zt t * cnot = f t := by
    intro t
    have e : cnot * midGateError U Zt t * cnot =
        (star c * c) • ((cnot * cnot) * ((U t)ᴴ * Zt * U t) * (cnot * cnot)) := by
      simp only [midGateError, h1, conjTranspose_smul, conjTranspose_cnot, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [e, cnot_mul_cnot, Matrix.one_mul, Matrix.mul_one, mul_comm, hc, one_smul]
  have hdiag : ∀ t ∈ S, (f t).IsDiag := fun t ht => by
    rw [← hCE t]
    exact isDiag_cnot_mul_mul_cnot (hcon t ht)
  have hZZ : Zt * Zt = 1 := by
    rw [hZt, ← mul_kronecker_mul, Matrix.one_mul, pauliZ_mul_pauliZ, one_kronecker_one]
  have hsq : ∀ t ∈ S, f t * f t = 1 := fun t ht => by
    have hr : U t * (U t)ᴴ = 1 := mul_eq_one_comm.mp (hunit t ht)
    calc f t * f t = (U t)ᴴ * Zt * (U t * (U t)ᴴ) * Zt * U t := by
          simp only [f, Matrix.mul_assoc]
      _ = 1 := by
          rw [hr, Matrix.mul_one, Matrix.mul_assoc (U t)ᴴ, hZZ, Matrix.mul_one, hunit t ht]
  -- the entry at `(1, 0)` is continuous and squares to one
  let x₀ : ZMod 2 × ZMod 2 := ((1 : ZMod 2), (0 : ZMod 2))
  have hent : ∀ i j, ContinuousOn (fun t => U t i j) S := fun i j =>
    continuousOn_pi.mp (continuousOn_pi.mp hU i) j
  have hcont : ContinuousOn (fun t => f t x₀ x₀) S := by
    simp only [f, Matrix.mul_apply, conjTranspose_apply]
    exact continuousOn_finsetSum _ fun u _ => (continuousOn_finsetSum _ fun v _ =>
      ((hent v x₀).star.mul continuousOn_const)).mul (hent u x₀)
  have hsq' : Set.EqOn ((fun t => f t x₀ x₀) ^ 2) ((fun _ => (1 : ℂ)) ^ 2) S := by
    intro t ht
    have h := congrFun (congrFun (hsq t ht) x₀) x₀
    rw [Matrix.mul_apply, sum_eq_single x₀ (fun u _ hu => by rw [hdiag t ht (Ne.symm hu), zero_mul])
      (by simp)] at h
    simp only [Pi.pow_apply, sq]
    rw [h, one_apply_eq, mul_one]
  have hf0 : f 0 x₀ x₀ = 1 := by
    simp [f, h0, hZt, x₀, pauliZ]
  have hf1 : f 1 x₀ x₀ = -1 := by
    have hE1 : midGateError U Zt 1 = Zt := by
      have hr : U 1 * (U 1)ᴴ = 1 := mul_eq_one_comm.mp (hunit 1 h1S)
      simp only [midGateError]
      rw [hr, Matrix.one_mul, Matrix.mul_assoc, hr, Matrix.mul_one]
    rw [← hCE 1, hE1, hZt, cnot_mul_one_kronecker_pauliZ_mul_cnot]
    simp [x₀, pauliZ]
  rcases isPreconnected_Icc.eq_or_eq_neg_of_sq_eq hcont continuousOn_const hsq'
      (fun _ => one_ne_zero) with h | h
  · have := h h1S
    simp only [hf1] at this
    norm_num at this
  · have := h h0S
    simp only [hf0, Pi.neg_apply] at this
    norm_num at this

/-! ### Preparations and measurements that only see phase errors -/

/-- The state `|+⟩`. -/
noncomputable def plusState : ZMod 2 → ℂ := fun _ => (((√2)⁻¹ : ℝ) : ℂ)

/-- A bit flip does nothing to `|+⟩` (Gottesman, Section 15.7.2, p. 301: "The only possible
error on `|+⟩` is a `Z` error, since `X` does nothing"). -/
theorem pauliX_mulVec_plusState : pauliX *ᵥ plusState = plusState := by
  ext a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [pauliX, plusState, mulVec, dotProduct, F2.sum_univ_two, zmod_two_one_add_one']

/-- A phase flip does change `|+⟩`. -/
theorem pauliZ_mulVec_plusState_ne : pauliZ *ᵥ plusState ≠ plusState := by
  intro h
  have h1 := congrFun h 1
  simp only [pauliZ, plusState, mulVec, dotProduct, F2.sum_univ_two, diagonal_apply] at h1
  norm_num at h1
  have h2 : (((√2 : ℝ)) : ℂ)⁻¹ = 0 := by linear_combination -h1 / 2
  simp at h2

/-- The projections of a measurement in the `X` basis. -/
noncomputable def xProj (s : Bool) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (2⁻¹ : ℂ) • (1 + (if s then -1 else 1 : ℂ) • pauliX)

theorem pauliX_mul_pauliX : pauliX * pauliX = (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [pauliX, Matrix.mul_apply, zmod_two_one_add_one']

/-- **Only phase errors change the outcome of an `X` measurement** (Gottesman, Section 15.7.2,
p. 301): a bit flip before an `X` measurement leaves the outcome probabilities unchanged. -/
theorem trace_xProj_mul_pauliX_conj (s : Bool) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (xProj s * (pauliX * ρ * pauliXᴴ)).trace = (xProj s * ρ).trace := by
  have hXh : pauliXᴴ = (pauliX : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    ext a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp [pauliX, zmod_two_one_add_one']
  have hcomm : xProj s * pauliX = pauliX * xProj s := by
    simp only [xProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
  rw [hXh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, pauliX_mul_pauliX, Matrix.mul_one]

end BiasedNoise

/-! ## Part 4: fault tolerance for dominant phase errors (Section 15.7.2) -/

namespace PhaseRepetition

/-- Majority vote over `n` bits with threshold `t`: the decoded bit is `1` exactly when more
than `t` bits are `1`. -/
def majority (t : ℕ) {n : ℕ} (x : Fin n → ZMod 2) : ZMod 2 :=
  if t < #(univ.filter fun i => x i = 1) then 1 else 0

private theorem zmod_two_eq_zero_iff_ne_one (a : ZMod 2) : a = 0 ↔ a ≠ 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> decide

/-- **The phase repetition code corrects up to `t` phase errors.** In the repetition code of
length `2 t + 1` for phase errors (Gottesman, Section 15.7.2, p. 301, with the 3-qubit code of
Section 2.2.3 for `t = 1`), the `X` measurement outcomes of the qubits are the copies `b` of
the logical bit, flipped by the phase errors `e`. Majority decoding recovers `b` if and only if
at most `t` qubits suffered a phase error. -/
theorem majority_add_eq_iff (t : ℕ) (b : ZMod 2) (e : Fin (2 * t + 1) → ZMod 2) :
    majority t (fun i => b + e i) = b ↔ #(univ.filter fun i => e i = 1) ≤ t := by
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * t + 1))))
    (fun i => e i = 1)
  rw [card_univ, Fintype.card_fin] at hcard
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [zero_add, majority]
    split_ifs with h
    · simp only [one_ne_zero, false_iff, not_le]
      exact h
    · simp only [true_iff]
      omega
  · have hfl : (univ.filter fun i => (1 : ZMod 2) + e i = 1) = univ.filter fun i => ¬ e i = 1 := by
      ext i
      rcases F2.eq_zero_or_eq_one (e i) with h | h <;> simp [h]
    simp only [majority, hfl]
    split_ifs with h
    · simp only [true_iff]
      omega
    · simp only [zero_ne_one, false_iff, not_le]
      omega

/-- Under independent phase errors of probability `p` on each of `n` qubits, the probability of
more than `t` errors is the tail of the binomial distribution. -/
theorem sum_faultWeight_card_gt (n t : ℕ) (p : ℝ) :
    ∑ Φ : Finset (Fin n) with t < #Φ, faultWeight (fun _ => p) Φ =
      ∑ j ∈ Icc (t + 1) n, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  have hw : ∀ Φ : Finset (Fin n), faultWeight (fun _ => p) Φ = p ^ #Φ * (1 - p) ^ (n - #Φ) :=
    fun Φ => by rw [faultWeight, prod_const, prod_const, card_compl, Fintype.card_fin]
  rw [sum_filter, ← powerset_univ]
  simp_rw [hw]
  rw [sum_powerset_apply_card (f := fun j => if t < j then p ^ j * (1 - p) ^ (n - j) else 0),
    card_univ, Fintype.card_fin]
  simp only [smul_ite, smul_zero, nsmul_eq_mul]
  rw [← sum_filter]
  have hI : (range (n + 1)).filter (fun j => t < j) = Icc (t + 1) n := by
    ext j
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hI]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc]

/-- The failure probability of the phase repetition code of length `n` with majority decoding
is at most `C(n, t + 1) p ^ (t + 1)` (Gottesman, Lemma 1.2 (a)). -/
theorem sum_faultWeight_card_gt_le (n t : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ Φ : Finset (Fin n) with t < #Φ, faultWeight (fun _ => p) Φ ≤
      (n.choose (t + 1) : ℝ) * p ^ (t + 1) := by
  rw [sum_faultWeight_card_gt]
  exact binomial_tail_le n t h0 h1

/-- The logical phase error rate of the 3-qubit phase code under independent dephasing. -/
def repFail (p : ℝ) : ℝ :=
  3 * p ^ 2 - 2 * p ^ 3

/-- The 3-qubit phase code with majority decoding fails with probability `3 p² - 2 p³`. -/
theorem sum_faultWeight_three (p : ℝ) :
    ∑ Φ : Finset (Fin 3) with 1 < #Φ, faultWeight (fun _ => p) Φ = repFail p := by
  rw [sum_faultWeight_card_gt, show Icc (1 + 1) 3 = {2, 3} by decide, sum_insert (by decide),
    sum_singleton, repFail]
  norm_num [Nat.choose]
  ring

/-- Below `1/2` one level of encoding reduces the phase error rate. -/
theorem repFail_lt_self {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : repFail p < p := by
  unfold repFail
  nlinarith [mul_pos (mul_pos h0 (by linarith : (0 : ℝ) < 1 - p))
    (by linarith : (0 : ℝ) < 1 - 2 * p)]

/-- At `1/2` encoding does not help. -/
theorem repFail_half : repFail (1 / 2) = 1 / 2 := by
  norm_num [repFail]

/-- Above `1/2` (and below `1`) one level of encoding increases the phase error rate. -/
theorem lt_repFail_self {p : ℝ} (h0 : 1 / 2 < p) (h1 : p < 1) : p < repFail p := by
  unfold repFail
  nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < p) (by linarith : (0 : ℝ) < 1 - p))
    (by linarith : (0 : ℝ) < 2 * p - 1)]

/-- Concatenation decreases the phase error rate geometrically below `1/2`. -/
theorem iterate_repFail_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1 / 2) (L : ℕ) :
    0 ≤ repFail^[L] p ∧ repFail^[L] p ≤ (3 * p - 2 * p ^ 2) ^ L * p := by
  have hθ0 : 0 ≤ 3 * p - 2 * p ^ 2 := by nlinarith
  have hθ1 : 3 * p - 2 * p ^ 2 ≤ 1 := by nlinarith
  induction L with
  | zero => simp [h0]
  | succ L ih =>
    obtain ⟨hq0, hq⟩ := ih
    set q := repFail^[L] p
    have hqp : q ≤ p := hq.trans (mul_le_of_le_one_left h0 (pow_le_one₀ hθ0 hθ1))
    rw [Function.iterate_succ_apply']
    have hrep : repFail q = q ^ 2 * (3 - 2 * q) := by unfold repFail; ring
    refine ⟨by rw [hrep]; exact mul_nonneg (sq_nonneg q) (by linarith), ?_⟩
    have hmono : 3 * q - 2 * q ^ 2 ≤ 3 * p - 2 * p ^ 2 := by nlinarith
    calc repFail q = q * (3 * q - 2 * q ^ 2) := by unfold repFail; ring
      _ ≤ q * (3 * p - 2 * p ^ 2) := mul_le_mul_of_nonneg_left hmono hq0
      _ ≤ (3 * p - 2 * p ^ 2) ^ L * p * (3 * p - 2 * p ^ 2) :=
          mul_le_mul_of_nonneg_right hq hθ0
      _ = (3 * p - 2 * p ^ 2) ^ (L + 1) * p := by ring

/-- **Threshold `1/2` for the concatenated phase repetition code under pure dephasing.** If the
physical phase error rate is below `1/2`, the logical phase error rate of the `L`-fold
concatenated 3-qubit phase code tends to `0`; at `1/2` it stays `1/2`
(`repFail_half`) and above it grows (`lt_repFail_self`). This is the code-capacity version of
the improvement for dephasing noise discussed in Gottesman, Section 15.7.2, pp. 301-304. -/
theorem tendsto_iterate_repFail {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1 / 2) :
    Filter.Tendsto (fun L => repFail^[L] p) Filter.atTop (nhds 0) := by
  have hθ0 : 0 ≤ 3 * p - 2 * p ^ 2 := by nlinarith
  have hθ1 : 3 * p - 2 * p ^ 2 < 1 := by nlinarith
  have hlim : Filter.Tendsto (fun L : ℕ => (3 * p - 2 * p ^ 2) ^ L * p) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const p
  exact squeeze_zero (fun L => (iterate_repFail_le h0 h1 L).1)
    (fun L => (iterate_repFail_le h0 h1 L).2) hlim

/-! ### The threshold surface for biased noise -/

/-- The region of the threshold surface obtained by `L` levels of a phase-correcting code with
recursion `p ↦ C p²` for phase errors, which multiplies the rate of the non-phase errors it does
not correct by the number `A` of locations of an extended rectangle, followed by an outer code
of threshold `pT` for general errors (Gottesman, Section 15.7.2, p. 304: "instead of a
threshold value, there is a threshold surface in the space of phase and non-phase error
rates"). -/
def InThresholdRegion (C A pT pZ pX : ℝ) : Prop :=
  ∃ L : ℕ, C⁻¹ * (C * pZ) ^ (2 ^ L) + A ^ L * pX < pT

/-- The threshold region is closed downwards in the non-phase rate. -/
theorem InThresholdRegion.mono_pX {C A pT pZ pX pX' : ℝ} (hA : 0 ≤ A)
    (h : InThresholdRegion C A pT pZ pX) (hle : pX' ≤ pX) : InThresholdRegion C A pT pZ pX' := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, lt_of_le_of_lt (by gcongr) hL⟩

/-- The threshold region is closed downwards in the phase rate. -/
theorem InThresholdRegion.mono_pZ {C A pT pZ pZ' pX : ℝ} (hC : 0 < C) (hZ : 0 ≤ pZ')
    (h : InThresholdRegion C A pT pZ pX) (hle : pZ' ≤ pZ) : InThresholdRegion C A pT pZ' pX := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, lt_of_le_of_lt ?_ hL⟩
  gcongr

/-- **Below the phase threshold, small non-phase rates are tolerated.** If `C pZ < 1` and the
outer threshold is positive, there is `δ > 0` such that every non-phase rate below `δ` lies in
the threshold region. Because the uncorrected non-phase errors are amplified by `A ^ L`, `δ`
shrinks as `pZ` approaches the phase threshold: the protocol helps only when the phase error
rate dominates (Gottesman, Section 15.7.2, p. 304). -/
theorem exists_pos_inThresholdRegion {C A pT pZ : ℝ} (hC : 0 < C) (hA : 0 < A) (hpT : 0 < pT)
    (hZ0 : 0 ≤ pZ) (hZ : C * pZ < 1) :
    ∃ δ > 0, ∀ pX, pX < δ → InThresholdRegion C A pT pZ pX := by
  have hlim : Filter.Tendsto (fun L : ℕ => C⁻¹ * (C * pZ) ^ (2 ^ L)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hC.le hZ0) hZ).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa using h1.const_mul C⁻¹
  obtain ⟨L, hL⟩ := (hlim.eventually (gt_mem_nhds (half_pos hpT))).exists
  refine ⟨pT / 2 / A ^ L, by positivity, fun pX hpX => ⟨L, ?_⟩⟩
  have hAL : 0 < A ^ L := pow_pos hA L
  have : A ^ L * pX < pT / 2 := by
    rw [lt_div_iff₀ hAL] at hpX
    linarith
  linarith

end PhaseRepetition
