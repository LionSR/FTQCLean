/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.PlanarFaults

/-!
# Noise with separate rates for gates, idle steps, measurements and preparations

The simulations of `1009.3686` use a separate failure probability for every kind of operation: `p₂`
for the `CNOT` gates, `p_I` for the idle steps and `p_M` for the measurements. This file defines the
corresponding noise for the syndrome extraction circuit of `1009.3686`, Fig. 1, in which all rounds
use the same ancillas.

* A `CNOT` gate fails with probability `gate` and is then followed by one of the fifteen Pauli
  errors on its two qubits, all equally likely.
* An idle qubit fails with probability `idle` and then suffers `X`, `Y` or `Z`, all equally likely.
  The data qubits are idle during the measurement of the ancillas, and some qubits at the boundary
  are idle in a `CNOT` layer.
* The measurement of an ancilla fails in one of two ways. With probability `project` it reports the
  wrong eigenstate and leaves the ancilla in it. This is the failure of `1009.3686`, p. 2. With
  probability `misread` it reports the wrong eigenstate but leaves the ancilla in the right one.
* The final measurement of a data qubit is wrong with probability `project + misread`.
* The preparation of a qubit before the first round yields the orthogonal state with probability
  `prep`.

A round of the circuit consists of the four `CNOT` layers and the measurement of the ancillas. The
data qubits are idle in the step before every round except the first one. Before the first round
they are prepared in a product state, `|0⟩` or `|+⟩` on every data qubit. They are finally measured
in the same step as the ancillas of the last round.

## Main definitions

* `PlanarCode.OpRates`: the failure probabilities.
* `PlanarCode.OpFault`, `PlanarCode.OpSite`: the single errors and the operations.
* `PlanarCode.OpRates.rate`: their probabilities.
* `PlanarCode.OpRates.noise`: the distribution of the set of errors.

## Main results

* `PlanarCode.OpRates.isLocalStochastic_noise`: the noise is local stochastic with the rates of the
  single errors.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ}

/-- **The failure probabilities of the operations.** -/
structure OpRates where
  /-- The failure probability of a `CNOT` gate, `p₂` in `1009.3686`. -/
  gate : ℝ
  /-- The failure probability of an idle qubit in one step, `p_I` in `1009.3686`. -/
  idle : ℝ
  /-- The probability that a measurement projects into the wrong eigenstate and reports it, `p_M` in
  `1009.3686`. -/
  project : ℝ
  /-- The probability that a measurement reports the wrong eigenstate and leaves the qubit in the
  right one. -/
  misread : ℝ
  /-- The probability that the preparation of a qubit yields the orthogonal state. -/
  prep : ℝ

/-- The numbers are probabilities: they are not negative, and each operation fails with probability
at most one. -/
structure OpRates.IsValid (e : OpRates) : Prop where
  /-- The gate rate is not negative. -/
  gate_nonneg : 0 ≤ e.gate
  /-- The idle rate is not negative. -/
  idle_nonneg : 0 ≤ e.idle
  /-- The rate of wrong projections is not negative. -/
  project_nonneg : 0 ≤ e.project
  /-- The rate of misreports is not negative. -/
  misread_nonneg : 0 ≤ e.misread
  /-- The preparation rate is not negative. -/
  prep_nonneg : 0 ≤ e.prep
  /-- A gate fails with probability at most one. -/
  gate_le : e.gate ≤ 1
  /-- An idle qubit fails with probability at most one. -/
  idle_le : e.idle ≤ 1
  /-- A measurement fails with probability at most one. -/
  meas_le : e.project + e.misread ≤ 1
  /-- A preparation fails with probability at most one. -/
  prep_le : e.prep ≤ 1

/-- **The single errors** of the circuit. The first summand contains the errors of the data qubits
before every round (the wrong preparation of a data qubit before the first round is one of them), of
the `CNOT` gates, of the idle qubits at the boundary, the wrong projections and the wrong final
readouts. The second summand contains the wrong preparation of the ancilla `a` and the wrong report
`(r, a)` of the measurement of the ancilla `a` in round `r`. -/
abbrev OpFault (m C T : ℕ) : Type := Fault .nondemolition m C T ⊕ (Anc m C ⊕ Fin T × Anc m C)

/-- The operations that can fail: those of the circuit, and the preparations of the ancillas before
the first round. -/
abbrev OpSite (m C T : ℕ) : Type := Site .nondemolition m C T ⊕ Anc m C

instance : DecidableEq (OpFault m C T) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance : DecidableEq (OpSite m C T) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The operation to which an error belongs. The two failures of a measurement belong to the same
operation. -/
def OpFault.site : OpFault m C T → OpSite m C T
  | Sum.inl μ => Sum.inl μ.site
  | Sum.inr (Sum.inl a) => Sum.inr a
  | Sum.inr (Sum.inr (r, a)) => Sum.inl (.outcome r a)

namespace OpRates

variable (e : OpRates) (σ : SinglePauliType)

/-- The probability of an error in the first summand of `OpFault`. The Pauli operator `σ` exchanges
the two eigenstates of the basis in which the data qubits are prepared and finally measured. Before
the first round only the error `σ` occurs on a data qubit, with the probability of a wrong
preparation. -/
noncomputable def baseRate : Fault .nondemolition m C T → ℝ
  | .idle r _ _ τ => if r.val = 0 then (if τ = σ then e.prep else 0) else e.idle / 3
  | .prep _ _ _ => 0
  | .before _ _ _ _ => 0
  | .cnot _ _ _ => e.gate / 15
  | .rest _ _ _ => e.idle / 3
  | .after _ _ _ _ => 0
  | .outcome _ _ => e.project
  | .final _ => e.project + e.misread

/-- **The probability of a single error.** -/
noncomputable def rate : OpFault m C T → ℝ
  | Sum.inl μ => e.baseRate σ μ
  | Sum.inr (Sum.inl _) => e.prep
  | Sum.inr (Sum.inr _) => e.misread

/-- **The noise**: the operations fail independently, each with its probability, and a failing
operation suffers one of its errors. The value at `Φ` is the probability that `Φ` is the set of
errors that happen. -/
noncomputable def noise : Finset (OpFault m C T) → ℝ :=
  exclusiveWeight OpFault.site (e.rate σ)

variable {e} {σ}

theorem baseRate_nonneg (he : e.IsValid) (μ : Fault .nondemolition m C T) :
    0 ≤ e.baseRate σ μ := by
  have h1 := he.gate_nonneg
  have h2 := he.idle_nonneg
  have h3 := he.project_nonneg
  have h4 := he.misread_nonneg
  have h5 := he.prep_nonneg
  cases μ <;> simp only [baseRate] <;> (try split_ifs) <;> positivity

theorem rate_nonneg (he : e.IsValid) (μ : OpFault m C T) : 0 ≤ e.rate σ μ := by
  rcases μ with μ | a | ⟨r, a⟩
  exacts [baseRate_nonneg he μ, he.prep_nonneg, he.misread_nonneg]

/-- The errors of one operation have total probability at most one. -/
theorem sum_rate_site_le (he : e.IsValid) (s : OpSite m C T) :
    ∑ μ : OpFault m C T with OpFault.site μ = s, e.rate σ μ ≤ 1 := by
  classical
  have h3 : (Fintype.card SinglePauliType : ℝ) = 3 := by
    exact_mod_cast (by decide : Fintype.card SinglePauliType = 3)
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have base : ∀ (s : Site .nondemolition m C T) (c : ℝ), c ≤ 1 →
      (∀ μ : Fault .nondemolition m C T, μ.site = s → e.baseRate σ μ ≤ c * μ.rate 1) →
      (∑ μ : Fault .nondemolition m C T,
        if OpFault.site (Sum.inl μ : OpFault m C T) = Sum.inl s then
          e.rate σ (Sum.inl μ) else 0) ≤ c := by
    intro s c hc h
    have h1 := Fault.sum_rate_site (m := m) (C := C) (T := T) 1 s
    calc _ ≤ ∑ μ : Fault .nondemolition m C T, if μ.site = s then c * μ.rate 1 else 0 := by
          refine sum_le_sum fun μ _ => ?_
          by_cases hμ : μ.site = s
          · simpa only [OpFault.site, hμ, ite_true, rate] using h μ hμ
          · simp [OpFault.site, hμ]
      _ = c := by rw [← sum_filter, ← mul_sum, h1, mul_one]
  rcases s with s | a
  · have hanc : (∑ a : Anc m C,
        if OpFault.site (Sum.inr (Sum.inl a) : OpFault m C T) = Sum.inl s then
          e.rate σ (Sum.inr (Sum.inl a) : OpFault m C T) else 0) = 0 :=
      sum_eq_zero fun a _ => ite_eq_right fun h => by cases h
    have hmis : ∀ s : Site .nondemolition m C T, (∀ r a, s ≠ .outcome r a) →
        (∑ x : Fin T × Anc m C,
          if OpFault.site (Sum.inr (Sum.inr x) : OpFault m C T) = Sum.inl s then
            e.rate σ (Sum.inr (Sum.inr x) : OpFault m C T) else 0) = 0 := fun s hs =>
      sum_eq_zero fun x _ => ite_eq_right fun h => hs x.1 x.2 (Sum.inl_injective h).symm
    rw [hanc, zero_add]
    cases s with
    | idle r i q =>
      rw [hmis _ (by simp), add_zero]
      by_cases hr : r.val = 0
      · refine le_trans (le_of_eq ?_) he.prep_le
        rw [sum_eq_single (.idle r i q σ)]
        · simp [OpFault.site, Fault.site, rate, baseRate, hr]
        · intro μ _ hμ
          cases μ with
          | idle r' i' q' τ =>
            by_cases h : (Fault.idle r' i' q' τ : Fault .nondemolition m C T).site = .idle r i q
            · obtain ⟨rfl, rfl, rfl⟩ : r' = r ∧ i' = i ∧ q' = q := by simpa [Fault.site] using h
              have h1 : τ ≠ σ := fun h => hμ (h ▸ rfl)
              simp [rate, baseRate, hr, h1]
            · simp [OpFault.site, h]
          | _ => simp [OpFault.site, Fault.site]
        · simp
      · refine (base _ e.idle he.idle_le fun μ hμ => ?_).trans he.idle_le
        cases μ <;> simp only [Fault.site, reduceCtorEq, Site.idle.injEq] at hμ
        simp only [baseRate, hμ.1, hr, ite_false, Fault.rate]
        linarith
    | prep r i a => exact i.elim0
    | before r i a => exact i.elim0
    | cnot r g =>
      rw [hmis _ (by simp), add_zero]
      refine (base _ e.gate he.gate_le fun μ hμ => ?_).trans he.gate_le
      cases μ <;> simp only [Fault.site, reduceCtorEq] at hμ
      simp only [baseRate, Fault.rate]
      linarith
    | rest r ρ =>
      rw [hmis _ (by simp), add_zero]
      refine (base _ e.idle he.idle_le fun μ hμ => ?_).trans he.idle_le
      cases μ <;> simp only [Fault.site, reduceCtorEq] at hμ
      simp only [baseRate, Fault.rate]
      linarith
    | after r i a => exact i.elim0
    | outcome r a =>
      refine le_trans (add_le_add (base _ e.project ?_ fun μ hμ => ?_) (le_of_eq ?_)) he.meas_le
      · linarith [he.meas_le, he.misread_nonneg]
      · cases μ <;> simp only [Fault.site, reduceCtorEq] at hμ
        simp only [baseRate, Fault.rate]
        linarith
      · rw [sum_eq_single (r, a)]
        · simp [OpFault.site, rate]
        · intro x _ hx
          refine ite_eq_right fun h => hx ?_
          have h1 := Sum.inl_injective h
          simp only [Site.outcome.injEq] at h1
          exact Prod.ext h1.1 h1.2
        · simp
    | final q =>
      rw [hmis _ (by simp), add_zero]
      refine (base _ (e.project + e.misread) he.meas_le fun μ hμ => ?_).trans he.meas_le
      cases μ <;> simp only [Fault.site, reduceCtorEq] at hμ
      simp only [baseRate, Fault.rate]
      linarith
  · simp only [OpFault.site, rate, Sum.inr.injEq, sum_ite_eq', mem_univ, ite_true, reduceCtorEq,
      ite_false, sum_const_zero, zero_add, add_zero]
    exact he.prep_le

/-- **The noise is local stochastic** with the rates of the single errors. -/
theorem isLocalStochastic_noise (he : e.IsValid) :
    IsLocalStochastic (e.noise σ : Finset (OpFault m C T) → ℝ) (e.rate σ) :=
  isLocalStochastic_exclusiveWeight (rate_nonneg he) fun s => sum_rate_site_le he s

end OpRates

end PlanarCode
