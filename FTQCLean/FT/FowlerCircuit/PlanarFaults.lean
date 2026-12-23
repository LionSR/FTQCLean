/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredRecords
import FTQCLean.FT.FowlerCircuit.PlanarSchedule
import FTQCLean.FT.Noise.Exclusive

/-!
# Circuit noise in the syndrome extraction of the planar surface code

This file attaches the noise model of Fowler (`1206.0800`, p. 2) to the circuit of
`PlanarSchedule.lean`. Every operation fails with probability `p`, independently of the others:

* the preparation of an ancilla produces the orthogonal state with probability `p`;
* a single-qubit gate, or the identity on an idle qubit, is followed by one of the Pauli errors `X`,
  `Y`, `Z` with probability `p / 3` each;
* a `CNOT` gate is followed by one of the fifteen nontrivial two-qubit Pauli errors with
  probability `p / 15` each;
* a measurement reports the wrong outcome with probability `p`. The measured qubit is not used
  again, so a wrong outcome is the same as an error just before the measurement that anticommutes
  with the measured operator. Reused ancillas are treated in `PlanarCode.outcomeLawR_eq`.

A round consists of `prep` preparation steps, `single` steps of single-qubit gates on the ancillas,
four `CNOT` layers, `single` steps of single-qubit gates and one measurement step. During the steps
other than the `CNOT` layers all data qubits are idle. Two cycles are of interest.

* `Cycle.standard` has one preparation step and one single-qubit step before and after the `CNOT`
  gates. This is the circuit drawn in `1206.0800`, Fig. 2, where the ancillas of the `X`-checks
  undergo Hadamard gates while the ancillas of the `Z`-checks are idle.
* `Cycle.nondemolition` has none of these: a round consists of the `CNOT` layers and one
  measurement step. This is the circuit of `1009.3686`, Fig. 1, where the ancillas are measured
  without being destroyed, from which `1206.0800` quotes the largest error rate of a line.

In the `CNOT` layers the qubits at the boundary that have no gate are idle and fail as well.

## Main definitions

* `PlanarCode.Cycle`: the steps of a round.
* `PlanarCode.Fault`, `PlanarCode.Fault.site`, `PlanarCode.Fault.rate`: the single errors, the
  operation they belong to, and their probabilities.
* `PlanarCode.noise cyc p`: the distribution of the set of errors.
* `PlanarCode.faultModel`, `PlanarCode.detectors`: the errors as Pauli operators in the circuit,
  and the detection events of the `Z`-checks together with the logical readout.

## Main results

* `PlanarCode.isLocalStochastic_noise`: the noise is local stochastic with the rates of the single
  errors.
-/

open FlatCircuit Finset

namespace PlanarCode

variable {m C T : ℕ}

/-- The steps of a round besides the four `CNOT` layers and the measurement: the number of
preparation steps (zero or one) and the number of steps of single-qubit gates on the ancillas before
and after the `CNOT` gates. -/
structure Cycle where
  /-- The number of preparation steps. -/
  prep : ℕ
  /-- The number of single-qubit steps before the `CNOT` gates, equal to the number after them. -/
  single : ℕ
  /-- There is at most one preparation step. -/
  prep_le : prep ≤ 1

/-- The number of steps of a round in which all data qubits are idle: preparation, single-qubit
gates on the ancillas, and measurement. -/
def Cycle.idles (cyc : Cycle) : ℕ := cyc.prep + 2 * cyc.single + 1

/-- The cycle of Fowler `1206.0800`, Fig. 2: preparation, a single-qubit step, the four `CNOT`
layers, a single-qubit step, and measurement. -/
def Cycle.standard : Cycle := ⟨1, 1, le_rfl⟩

/-- The cycle of `1009.3686`, Fig. 1: the four `CNOT` layers and a measurement that does not destroy
the ancilla. -/
def Cycle.nondemolition : Cycle := ⟨0, 0, Nat.zero_le 1⟩

/-- The fifteen nontrivial Pauli errors after a `CNOT` gate, as a pair of Pauli errors (or none) on
the ancilla and on the data qubit. -/
abbrev PairError : Type := {τ : Option SinglePauliType × Option SinglePauliType // τ ≠ (none, none)}

/-- The single errors of the `T` rounds of syndrome extraction. -/
inductive Fault (cyc : Cycle) (m C T : ℕ) : Type
  /-- An error on an idle data qubit, before the `CNOT` layers of round `r`. -/
  | idle (r : Fin T) (i : Fin cyc.idles) (q : Data m C) (τ : SinglePauliType)
  /-- A wrong preparation of an ancilla. -/
  | prep (r : Fin T) (i : Fin cyc.prep) (a : Anc m C)
  /-- An error on an ancilla in a single-qubit step before the `CNOT` layers. -/
  | before (r : Fin T) (i : Fin cyc.single) (a : Anc m C) (τ : SinglePauliType)
  /-- An error after a `CNOT` gate. -/
  | cnot (r : Fin T) (g : Gate m C) (τ : PairError)
  /-- An error on a boundary qubit without a gate in one of the `CNOT` layers. -/
  | rest (r : Fin T) (ρ : Rest m C) (τ : SinglePauliType)
  /-- An error on an ancilla in a single-qubit step after the `CNOT` layers. -/
  | after (r : Fin T) (i : Fin cyc.single) (a : Anc m C) (τ : SinglePauliType)
  /-- A wrong outcome of the measurement of an ancilla. -/
  | outcome (r : Fin T) (a : Anc m C)
  /-- A wrong outcome of the final measurement of a data qubit. -/
  | final (q : Data m C)
  deriving DecidableEq

/-- The operations of the circuit that can fail. -/
inductive Site (cyc : Cycle) (m C T : ℕ) : Type
  /-- An idle step of a data qubit. -/
  | idle (r : Fin T) (i : Fin cyc.idles) (q : Data m C)
  /-- The preparation of an ancilla. -/
  | prep (r : Fin T) (i : Fin cyc.prep) (a : Anc m C)
  /-- A single-qubit step of an ancilla before the `CNOT` layers. -/
  | before (r : Fin T) (i : Fin cyc.single) (a : Anc m C)
  /-- A `CNOT` gate. -/
  | cnot (r : Fin T) (g : Gate m C)
  /-- A boundary qubit without a gate in one of the `CNOT` layers. -/
  | rest (r : Fin T) (ρ : Rest m C)
  /-- A single-qubit step of an ancilla after the `CNOT` layers. -/
  | after (r : Fin T) (i : Fin cyc.single) (a : Anc m C)
  /-- The measurement of an ancilla. -/
  | outcome (r : Fin T) (a : Anc m C)
  /-- The final measurement of a data qubit. -/
  | final (q : Data m C)
  deriving DecidableEq

namespace Fault

variable {cyc : Cycle}

/-- The operation to which an error belongs. -/
def site : Fault cyc m C T → Site cyc m C T
  | idle r i q _ => .idle r i q
  | prep r i a => .prep r i a
  | before r i a _ => .before r i a
  | cnot r g _ => .cnot r g
  | rest r ρ _ => .rest r ρ
  | after r i a _ => .after r i a
  | outcome r a => .outcome r a
  | final q => .final q

/-- The errors as elements of a sum of product types. -/
def toSum : Fault cyc m C T →
    (Fin T × Fin cyc.idles × Data m C × SinglePauliType) ⊕ (Fin T × Fin cyc.prep × Anc m C) ⊕
    (Fin T × Fin cyc.single × Anc m C × SinglePauliType) ⊕ (Fin T × Gate m C × PairError) ⊕
    (Fin T × Rest m C × SinglePauliType) ⊕ (Fin T × Fin cyc.single × Anc m C × SinglePauliType) ⊕
    (Fin T × Anc m C) ⊕ Data m C
  | idle r i q τ => .inl (r, i, q, τ)
  | prep r i a => .inr (.inl (r, i, a))
  | before r i a τ => .inr (.inr (.inl (r, i, a, τ)))
  | cnot r g τ => .inr (.inr (.inr (.inl (r, g, τ))))
  | rest r ρ τ => .inr (.inr (.inr (.inr (.inl (r, ρ, τ)))))
  | after r i a τ => .inr (.inr (.inr (.inr (.inr (.inl (r, i, a, τ))))))
  | outcome r a => .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, a)))))))
  | final q => .inr (.inr (.inr (.inr (.inr (.inr (.inr q))))))

theorem toSum_injective : Function.Injective (toSum : Fault cyc m C T → _) := by
  intro μ ν h
  cases μ <;> cases ν <;> simp_all [toSum]

noncomputable instance : Fintype (Fault cyc m C T) := Fintype.ofInjective _ toSum_injective

theorem site_surjective : Function.Surjective (site : Fault cyc m C T → Site cyc m C T)
  | .idle r i q => ⟨idle r i q .X, rfl⟩
  | .prep r i a => ⟨prep r i a, rfl⟩
  | .before r i a => ⟨before r i a .X, rfl⟩
  | .cnot r g => ⟨cnot r g ⟨(some .X, none), by simp⟩, rfl⟩
  | .rest r ρ => ⟨rest r ρ .X, rfl⟩
  | .after r i a => ⟨after r i a .X, rfl⟩
  | .outcome r a => ⟨outcome r a, rfl⟩
  | .final q => ⟨final q, rfl⟩

instance : Finite (Site cyc m C T) := Finite.of_surjective _ site_surjective

noncomputable instance : Fintype (Site cyc m C T) := Fintype.ofFinite _

/-- The probability of a single error (Fowler `1206.0800`, p. 2). -/
noncomputable def rate (p : ℝ) : Fault cyc m C T → ℝ
  | idle _ _ _ _ => p / 3
  | prep _ _ _ => p
  | before _ _ _ _ => p / 3
  | cnot _ _ _ => p / 15
  | rest _ _ _ => p / 3
  | after _ _ _ _ => p / 3
  | outcome _ _ => p
  | final _ => p

theorem rate_nonneg {p : ℝ} (hp : 0 ≤ p) (μ : Fault cyc m C T) : 0 ≤ rate p μ := by
  cases μ <;> simp only [rate] <;> positivity

/-- The errors of one operation have total probability `p`. -/
theorem sum_rate_site (p : ℝ) (s : Site cyc m C T) :
    ∑ μ : Fault cyc m C T with μ.site = s, rate p μ = p := by
  have h3 : (Fintype.card SinglePauliType : ℝ) = 3 := by
    exact_mod_cast (by decide : Fintype.card SinglePauliType = 3)
  have h15 : (Fintype.card PairError : ℝ) = 15 := by
    exact_mod_cast (by decide : Fintype.card PairError = 15)
  have one : ∀ (μ₀ : Fault cyc m C T), (∀ μ : Fault cyc m C T, μ.site = s ↔ μ = μ₀) →
      rate p μ₀ = p → ∑ μ : Fault cyc m C T with μ.site = s, rate p μ = p := by
    intro μ₀ h1 h2
    simp only [h1, filter_eq' univ μ₀, mem_univ, ite_true, sum_singleton, h2]
  have many : ∀ {L : Type} [Fintype L] (f : L → Fault cyc m C T) (c : ℝ),
      Function.Injective f → (∀ μ : Fault cyc m C T, μ.site = s ↔ ∃ l, f l = μ) →
      (∀ l, rate p (f l) = p / c) → (Fintype.card L : ℝ) = c → c ≠ 0 →
      ∑ μ : Fault cyc m C T with μ.site = s, rate p μ = p := by
    intro L _ f c hf h1 h2 h3 hc
    have h4 : (univ.filter fun μ : Fault cyc m C T => μ.site = s) = univ.image f := by
      ext μ
      simp [h1]
    rw [h4, sum_image fun _ _ _ _ h => hf h, sum_congr rfl fun l _ => h2 l, sum_const, card_univ,
      nsmul_eq_mul, h3]
    field_simp
  cases s with
  | idle r i q =>
    refine many (fun τ => idle r i q τ) 3 (fun _ _ h => by simpa using h) (fun μ => ?_)
      (fun _ => rfl) h3 (by norm_num)
    cases μ <;> simp [site, eq_comm]
  | prep r i a =>
    refine one (prep r i a) (fun μ => ?_) rfl
    cases μ <;> simp [site]
  | before r i a =>
    refine many (fun τ => before r i a τ) 3 (fun _ _ h => by simpa using h) (fun μ => ?_)
      (fun _ => rfl) h3 (by norm_num)
    cases μ <;> simp [site, eq_comm]
  | cnot r g =>
    refine many (fun τ => cnot r g τ) 15 (fun _ _ h => by simpa using h) (fun μ => ?_)
      (fun _ => rfl) h15 (by norm_num)
    cases μ <;> simp [site, eq_comm]
  | rest r ρ =>
    refine many (fun τ => rest r ρ τ) 3 (fun _ _ h => by simpa using h) (fun μ => ?_)
      (fun _ => rfl) h3 (by norm_num)
    cases μ <;> simp [site, eq_comm]
  | after r i a =>
    refine many (fun τ => after r i a τ) 3 (fun _ _ h => by simpa using h) (fun μ => ?_)
      (fun _ => rfl) h3 (by norm_num)
    cases μ <;> simp [site, eq_comm]
  | outcome r a =>
    refine one (outcome r a) (fun μ => ?_) rfl
    cases μ <;> simp [site]
  | final q =>
    refine one (final q) (fun μ => ?_) rfl
    cases μ <;> simp [site]

end Fault

/-- **The circuit noise** of Fowler `1206.0800`: every operation independently fails with
probability `p`, and then suffers one of its errors, all of them equally likely. The value at `Φ` is
the probability that `Φ` is the set of errors that happen. -/
noncomputable def noise (cyc : Cycle) (p : ℝ) : Finset (Fault cyc m C T) → ℝ :=
  exclusiveWeight Fault.site (Fault.rate p)

/-- The circuit noise is local stochastic with the rates of the single errors. -/
theorem isLocalStochastic_noise (cyc : Cycle) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (noise (m := m) (C := C) (T := T) cyc p) (Fault.rate p) :=
  isLocalStochastic_exclusiveWeight (Fault.rate_nonneg hp0) fun s =>
    (Fault.sum_rate_site p s).trans_le hp1

/-! ### The errors as Pauli operators in the circuit -/

/-- The qubits of the circuit. -/
abbrev Qubit (m C T : ℕ) : Type := ParallelSched.Qb (Data m C) (XCheck m C) (ZCheck m C) T

/-- The ancilla `a` of round `r`. -/
def ancQubit (r : Fin T) : Anc m C → Qubit m C T
  | Sum.inl a => ParallelSched.xa r a
  | Sum.inr b => ParallelSched.zb r b

/-- The Pauli error that anticommutes with the operator measured on an ancilla and exchanges its two
preparation states: `Z` for an `X`-check and `X` for a `Z`-check. -/
def ancFlip : Anc m C → SinglePauliType
  | Sum.inl _ => .Z
  | Sum.inr _ => .X

/-- The Pauli operator of an optional error on the qubit `j`. -/
def optPauli (o : Option SinglePauliType) (j : Qubit m C T) : Pauli (Qubit m C T) :=
  o.elim 1 fun τ => τ.toPauli j

namespace Fault

variable {cyc : Cycle}

/-- The layer before which an error happens: errors of the preparation, of idle data qubits and of
the first single-qubit steps precede the first `CNOT` layer of the round, errors after a gate in
layer `k` precede layer `k + 1`, and errors of the last single-qubit steps and of the measurement
precede the measurement layer. -/
def layer : Fault cyc m C T → ℕ
  | idle r _ _ _ => 5 * r.val
  | prep r _ _ => 5 * r.val
  | before r _ _ _ => 5 * r.val
  | cnot r g _ => 5 * r.val + g.layer.val + 1
  | rest r ρ _ => 5 * r.val + ρ.layer.val + 1
  | after r _ _ _ => 5 * r.val + 4
  | outcome r _ => 5 * r.val + 4
  | final _ => 5 * T

/-- The Pauli operator of an error. -/
def pauli : Fault cyc m C T → Pauli (Qubit m C T)
  | idle _ _ q τ => τ.toPauli (Sum.inl q)
  | prep r _ a => (ancFlip a).toPauli (ancQubit r a)
  | before r _ a τ => τ.toPauli (ancQubit r a)
  | cnot r g τ => optPauli τ.val.1 (ancQubit r g.anc) * optPauli τ.val.2 (Sum.inl g.data)
  | rest r ρ τ => τ.toPauli (Sum.elim Sum.inl (ancQubit r) ρ.qubit)
  | after r _ a τ => τ.toPauli (ancQubit r a)
  | outcome r a => (ancFlip a).toPauli (ancQubit r a)
  | final q => SinglePauliType.X.toPauli (Sum.inl q)

theorem layer_le (μ : Fault cyc m C T) : μ.layer ≤ 5 * T := by
  cases μ <;> simp only [layer] <;> omega

end Fault

variable (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T)

/-- The circuit: `T` rounds of parallel syndrome extraction followed by the measurement of all data
qubits, with the instructions of each layer in the order given by the serialization `O`. -/
abbrev circuit : FlatCircuit (Qubit m C T) := (sched m C).circ O

/-- **The fault model** of the circuit: every single error as a Pauli operator at its step. -/
noncomputable def faultModel (cyc : Cycle) : FaultModel (circuit O) where
  Mech := Fault cyc m C T
  step μ := (sched m C).layerFin O μ.layer
  pauli := Fault.pauli
  roFlip _ := 0

/-- The logical `Z` operator on the left column of horizontal data qubits. -/
def leftColumn : Data m C → F2
  | Sum.inl (_, c) => if c.val = 0 then 1 else 0
  | Sum.inr _ => 0

/-- The detection events `(t, b)` of the `Z`-checks, for `0 ≤ t ≤ T`, and the logical readout, the
parity of the final readouts of the left column. -/
noncomputable def detectors :
    DetectorData (circuit O) (Fin (T + 1) × ZCheck m C) Unit where
  det := Matrix.of fun d => (sched m C).eventRow O d.1 d.2
  obs := Matrix.of fun _ => (sched m C).readoutRow O leftColumn

end PlanarCode
