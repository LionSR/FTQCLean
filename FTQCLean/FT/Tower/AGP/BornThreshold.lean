/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.BornPrep
import FTQCLean.FT.Tower.AGP.Threshold

/-!
# The threshold of Aliferis, Gottesman and Preskill for the Born rule

The threshold of `FTQCLean.FT.Tower.AGP.Threshold` compares outcome distributions of the
two-bit model of CSS circuits with classical control. This file identifies them with the Born
rule, on every level of the tower:

* the ideal outcome distribution of a circuit `C` is the Born rule of `C` without faults
  (`AGP.ClassicalControlCircuit.noisyA_ideal_eq_bornLaw`);
* the outcome distribution of a realization at the level `k` is the Born rule of the level `k`
  with its Pauli faults (`AGP.ClassicalControlCircuit.noisyA_out_eq_bornLaw`);
* so the threshold holds for the Born rule (`AGP.born_statDist_le_of_static`,
  `AGP.born_toleratesRate`).

The hypothesis is that every qubit of `C` is prepared before it is used, whatever the record
(`AGP.PrepFirstA ∅ C.prog`); it passes to every level of the tower (`AGP.prepFirstA_tower`).

**Differences from Theorem 3 of the paper.**

* Those of `FTQCLean.FT.Tower.AGP.Threshold`: the constant `1 / 38923`; CSS circuits of
  preparations, `CNOT`s, measurements, rests and classical control, without the gates by
  injection of Section 9.
* The noise consists of Pauli faults, fixed in advance of the outcomes.
* The classical control (the choice of an accepted ancilla, the Pauli corrections) is free of
  faults. The paper makes the same assumption ("classical computation is reliable", Section 4,
  after Theorem 1).
* The circuit `C` uses every qubit only after its preparation (`AGP.PrepFirstA ∅ C.prog`). The
  paper does not state this as a hypothesis; it is the convention of its circuits: a
  0-preparation prepares a qubit in a standard state, a 0-measurement measures it destructively
  (Section 2), and qubits are discarded and replaced by fresh qubits (Section 1). The two-bit
  version `AGP.toleratesRate` does not need it.
* The Born rule is that of the initial state `|0…0⟩` and of the Kraus operators of the outcomes
  of the locations (`AGP.arecDist`).

Source: P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218v3, Theorem 3.
-/

open Finset

namespace AGP

open CSSTower

section Law

variable {α Out : Type} [Fintype α] [DecidableEq α] [Fintype Out] [DecidableEq Out]
  {R : Type} [Fintype R] [DecidableEq R]

omit [Fintype Out] in
/-- The law of a function of a function of the tape. -/
theorem lawOf_comp (f : R → Out) (g : (α → Bool) → R) (x : Out) :
    lawOf (fun ω => f (g ω)) x = ∑ y with f y = x, lawOf g y := by
  unfold lawOf
  rw [← sum_div, ← Nat.cast_sum]
  congr 2
  rw [card_eq_sum_card_fiberwise (f := g) (t := {y | f y = x}) fun ω hω => by
    simpa using hω]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_filter] at hy
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hy.2, h⟩⟩

end Law

namespace ClassicalControlCircuit

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The Born rule of a circuit** with the Pauli faults `F`: the Born probabilities of the
records with the readout `x`. -/
noncomputable def bornLaw (C : ClassicalControlCircuit Out) [Fintype C.Q] (F : C.L → Fault) (x :
    Out) : ℝ :=
  ∑ ρ with C.readout ρ = x, arecDist C.basis F ctlM C.prog ρ

omit [Fintype Out] in
/-- **The two-bit model of a circuit is its Born rule**, if every qubit is prepared before it is
used. -/
theorem lawOf_outcome_eq_bornLaw (C : ClassicalControlCircuit Out) [Fintype C.Q] (hP : PrepFirstA ∅
    C.prog)
    (F : C.L → Fault) : lawOf (C.outcome F) = C.bornLaw F := by
  funext x
  rw [bornLaw, show C.outcome F = fun ω => C.readout (C.fin F ω).r from rfl, lawOf_comp]
  refine sum_congr rfl fun ρ _ => ?_
  rw [arecDist_eq_lawOf Prod.mk C.basis F C.prog C.nodup hP ρ]
  rfl

theorem noisyA_ideal_eq_bornLaw (C : ClassicalControlCircuit Out) [Fintype C.Q] (hP : PrepFirstA ∅
    C.prog) :
    (noisyA C).ideal = C.bornLaw 0 :=
  C.lawOf_outcome_eq_bornLaw hP 0

theorem noisyA_out_eq_bornLaw (C : ClassicalControlCircuit Out) [Fintype C.Q] (hP : PrepFirstA ∅
    C.prog)
    {Φ : Finset C.L} (r : (noisyA C).Real Φ) : (noisyA C).out r = C.bornLaw r.val :=
  C.lawOf_outcome_eq_bornLaw hP r.val

end ClassicalControlCircuit

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- The qubits of every level of the tower are finite. -/
@[reducible] def towerFintype (C : ClassicalControlCircuit Out) [Fintype C.Q] : ∀ k, Fintype (tower
    C k).Q
  | 0 => inferInstanceAs (Fintype C.Q)
  | k + 1 =>
    letI := towerFintype C k
    inferInstanceAs (Fintype (FQ (tower C k).Q (tower C k).L))

omit [Fintype Out] [DecidableEq Out] in
/-- **Every qubit of every level of the tower is prepared before it is used**, if every qubit of
the circuit is. -/
theorem prepFirstA_tower (C : ClassicalControlCircuit Out) (hP : PrepFirstA ∅ C.prog) :
    ∀ k, PrepFirstA ∅ (tower C k).prog
  | 0 => hP
  | k + 1 => prepFirstA_ft (prepFirstA_tower C hP k)

/-- **The outcome distribution of a realization at the level `k` is a Born rule**: that of the
level `k` of the tower with the Pauli faults of the realization. -/
theorem noisyA_tower_out_eq_bornLaw (C : ClassicalControlCircuit Out) [Fintype C.Q] (hP : PrepFirstA
    ∅ C.prog)
    (k : ℕ) {Φ : Finset (tower C k).L} (r : (noisyA (tower C k)).Real Φ) :
    letI := towerFintype C k
    (noisyA (tower C k)).out r = (tower C k).bornLaw r.val :=
  letI := towerFintype C k
  (tower C k).noisyA_out_eq_bornLaw (prepFirstA_tower C hP k) r

/-- **The accuracy of the tower for the Born rule** (`AGP.statDist_le_of_static` with the Born
rule of the ideal circuit): over a circuit `C` in which every qubit is prepared before it is
used and the wiring does not depend on the faults, under every adversarial local stochastic noise
of rate at most `p ≤ 1 / 38923` on the level `k`, the outcome distribution is within
`T (38923 p) ^ (2 ^ k) / 38923` of the Born rule of `C`. By
`AGP.noisyA_tower_out_eq_bornLaw`, the outcome distribution is a mixture of Born rules of the
level `k`. -/
theorem born_statDist_le_of_static (C : ClassicalControlCircuit Out) [Fintype C.Q] (hP : PrepFirstA
    ∅ C.prog)
    (hC : ∀ F, C.ctx F = C.ctx 0) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 38923) (k : ℕ)
    (ν : AdvNoise (noisyA (tower C k)) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (C.bornLaw 0) ≤ Fintype.card C.L * ((38923 * p) ^ (2 ^ k) / 38923) := by
  rw [← C.noisyA_ideal_eq_bornLaw hP]
  exact statDist_le_of_static C hC hp0 hp k ν hν

/-- **The threshold for the Born rule** (`AGP.toleratesRate` with the Born rule of the ideal
circuit): over a CSS circuit `C` with classical control in which every qubit is prepared before
it is used, for every rate `p < 1 / 38923` and every `ε > 0`, from some level on the outcome
distribution under every adversarial local stochastic noise of rate at most `p` is within `ε` of
the Born rule of `C`. -/
theorem born_toleratesRate (C : ClassicalControlCircuit Out) [Fintype C.Q] (hP : PrepFirstA ∅
    C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 1 / 38923) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ ν : AdvNoise (noisyA (tower C k)) I, (∀ l, ν.rate l ≤ p) →
      statDist ν.out (C.bornLaw 0) ≤ ε := by
  rw [← C.noisyA_ideal_eq_bornLaw hP]
  exact toleratesRate (I := I) C hp0 hp ε hε

end AGP
