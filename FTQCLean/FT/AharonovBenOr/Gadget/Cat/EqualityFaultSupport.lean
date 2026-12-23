/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualitySchedule

/-!
# Single-location Pauli support in the addressed dit verifier

Candidate wires are controls throughout. A phase on one verifier can feed
back only to the two candidate sites addressed by that verifier. Candidate
dit shifts never spread to other candidate wires in this schedule.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

/-- The same native gates as the comparator core, listed individually.
The Boolean records the sign of the SUM as well as its endpoint. -/
noncomputable def stepGate (edges : Addresses I K) (b : K × Bool) :
    UnitaryCircuit (geometry edges) (System I K p) :=
  if b.2 then addGate p edges b else (addGate p edges b).adjoint

noncomputable def steps (edges : Addresses I K) :
    List (K × Bool) → UnitaryCircuit (geometry edges) (System I K p)
  | [] => UnitaryCircuit.id _ _
  | b :: bs => (stepGate p edges b).comp (steps edges bs)

def comparisonSteps (ks : List K) : List (K × Bool) :=
  ks.flatMap fun k => [(k, false), (k, true)]

theorem steps_comparisonSteps (edges : Addresses I K) (ks : List K) :
    (steps p edges (comparisonSteps ks)).op = (core p edges ks).op := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [comparisonSteps, List.flatMap_cons, List.cons_append, List.nil_append,
      steps, core, UnitaryCircuit.op_comp]
    rw [show List.flatMap (fun j : K => [(j, false), (j, true)]) ks = comparisonSteps ks from rfl,
      ih, Matrix.mul_assoc]
    rfl

def afterInteraction (b : K × Bool) (remaining : List K) : List (K × Bool) :=
  (if b.2 then [] else [(b.1, true)]) ++ comparisonSteps remaining

abbrev Error (I K : Type) (p : ℕ) := QuditPauli p (Site I K)

def evolve (edges : Addresses I K) (b : K × Bool) (P : Error I K p) : Error I K p :=
  if b.2 then QuditPauli.sumGateFun (control edges b) (target b) P
  else QuditPauli.sumGateInvFun (control edges b) (target b) P

private theorem addGate_global (edges : Addresses I K) (b : K × Bool) :
    (addGate p edges b).op =
      QuditClifford.sumGateMatrix (control edges b) (target b) (control_ne_target edges b) := by
  rw [addGate_op]
  ext y x
  rw [QuditClifford.sumGateMatrix, Qudit.permMatrix_apply]
  simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq, addEquiv]

theorem stepGate_mul_error (edges : Addresses I K) (b : K × Bool) (P : Error I K p) :
    (stepGate p edges b).op * P.toMatrix =
      (evolve p edges b P).toMatrix * (stepGate p edges b).op := by
  have hc := control_ne_target edges b
  have ha (Q : Error I K p) :
      (addGate p edges b).op * Q.toMatrix =
        (QuditPauli.sumGateFun (control edges b) (target b) Q).toMatrix *
          (addGate p edges b).op := by
    rw [addGate_global, ← QuditPauliAut.sumGate_apply _ _ hc]
    exact QuditClifford.sumGateMatrix_mul_toMatrix _ _ hc Q
  by_cases h : b.2
  · simpa only [stepGate, evolve, h, ite_true] using ha P
  · rw [stepGate, ite_eq_right h, UnitaryCircuit.op_adjoint, evolve, ite_eq_right h]
    let U := (addGate p edges b).op
    let Q := QuditPauli.sumGateInvFun (control edges b) (target b) P
    change Uᴴ * P.toMatrix = Q.toMatrix * Uᴴ
    have hQ := ha Q
    have hinv := QuditPauli.sumGateFun_sumGateInvFun hc P
    change QuditPauli.sumGateFun (control edges b) (target b) Q = P at hinv
    rw [hinv] at hQ
    have hU : U * Uᴴ = 1 := by
      have hm : U ∈ Matrix.unitaryGroup _ ℂ := (addGate p edges b).op_mem_unitaryGroup
      exact Matrix.mem_unitaryGroup_iff.mp hm
    have hU' : Uᴴ * U = 1 := by
      have hm : U ∈ Matrix.unitaryGroup _ ℂ := (addGate p edges b).op_mem_unitaryGroup
      exact Matrix.mem_unitaryGroup_iff'.mp hm
    calc
      Uᴴ * P.toMatrix = Uᴴ * (P.toMatrix * U) * Uᴴ := by
        simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = Q.toMatrix * Uᴴ := by rw [← hQ, ← Matrix.mul_assoc Uᴴ, hU', Matrix.one_mul]

/-- Candidate support is confined to the addressed endpoints, with no
phase on any other verifier. Verifier dit shifts can be more widely
distributed because the candidate wires are controls. -/
def Confined (edges : Addresses I K) (k : K) (P : Error I K p) : Prop :=
  (∀ i, i ≠ (edges k).1 → i ≠ (edges k).2 →
    P.x (.inl i) = 0 ∧ P.z (.inl i) = 0) ∧
  (∀ j, j ≠ k → P.z (.inr j) = 0)

omit [Fintype I] [Fintype K] in
theorem confined_of_interaction (edges : Addresses I K) (b : K × Bool) (P : Error I K p)
    (h : ∀ s ∉ pair edges b, P.x s = 0 ∧ P.z s = 0) : Confined p edges b.1 P := by
  constructor
  · intro i hl hr
    apply h
    cases hb : b.2 <;> simp [control, target, hb, hl, hr]
  · intro j hj
    exact (h (.inr j) (by simp [control, target, hj])).2

omit [Fintype I] [Fintype K] in
private theorem evolve_confined (edges : Addresses I K) (k : K) (b : K × Bool) (P : Error I K p)
    (h : Confined p edges k P) : Confined p edges k (evolve p edges b P) := by
  constructor
  · intro i hl hr
    have hx := (h.1 i hl hr).1
    have hz := (h.1 i hl hr).2
    have ht : (Sum.inl i : Site I K) ≠ target b := by simp [target]
    have hc : (Sum.inl i : Site I K) = control edges b → b.1 ≠ k := by
      intro he hk
      cases hb : b.2
      · exact hl (by simpa [control, hb, hk] using he)
      · exact hr (by simpa [control, hb, hk] using he)
    by_cases hi : (Sum.inl i : Site I K) = control edges b
    · have hzt : P.z (target b) = 0 := h.2 b.1 (hc hi)
      rw [hi] at hx hz
      by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
        QuditPauli.sumGateInvFun,
        hi, hzt, hx, hz]
    · by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
        QuditPauli.sumGateInvFun, Function.update_of_ne ht, Function.update_of_ne hi, hx, hz]
  · intro j hj
    have he := h.2 j hj
    by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
      QuditPauli.sumGateInvFun, control, he]

omit [Fintype I] [Fintype K] in
private theorem evolve_candidate_x (edges : Addresses I K) (b : K × Bool) (P : Error I K p)
    (i : I) : (evolve p edges b P).x (.inl i) = P.x (.inl i) := by
  by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun,
    QuditPauli.sumGateInvFun, target]

/-- Through any actual suffix of the addressed verifier, an internal
two-output Pauli can affect at most the two candidate endpoints of its
faulty comparison. The candidate dit-shift vector is unchanged. -/
theorem contained_suffix (edges : Addresses I K) (b : K × Bool) (suffix : List K)
    (P : Error I K p) (h : ∀ s ∉ pair edges b, P.x s = 0 ∧ P.z s = 0) :
    ∃ Q : Error I K p, Confined p edges b.1 Q ∧ (∀ i, Q.x (.inl i) = P.x (.inl i)) ∧
      (steps p edges (afterInteraction b suffix)).op * P.toMatrix =
        Q.toMatrix * (steps p edges (afterInteraction b suffix)).op := by
  have run (bs : List (K × Bool)) (P : Error I K p) (hP : Confined p edges b.1 P) :
      ∃ Q : Error I K p, Confined p edges b.1 Q ∧ (∀ i, Q.x (.inl i) = P.x (.inl i)) ∧
        (steps p edges bs).op * P.toMatrix = Q.toMatrix * (steps p edges bs).op := by
    induction bs generalizing P with
    | nil => exact ⟨P, hP, fun _ => rfl, by simp [steps]⟩
    | cons j js ih =>
      obtain ⟨Q, hQ, hx, he⟩ := ih (evolve p edges j P) (evolve_confined p edges b.1 j P hP)
      refine ⟨Q, hQ, fun i => (hx i).trans (evolve_candidate_x p edges j P i), ?_⟩
      rw [steps, UnitaryCircuit.op_comp, Matrix.mul_assoc, stepGate_mul_error,
        ← Matrix.mul_assoc, he, Matrix.mul_assoc]
  exact run _ _ (confined_of_interaction p edges b P h)

end FTQCLean.AharonovBenOr.Cat.Equality
