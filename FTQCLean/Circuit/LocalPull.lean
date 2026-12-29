/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.TimedCore
import FTQCLean.Semantics.ParityLaw
import FTQCLean.Quantum.Channel.Operations

/-!
# Backward propagation through a parallel measurement layer

Summing over all records gives a unital Heisenberg map for a circuit with Hermitian
measurements. A parallel layer enlarges the support of an observable only by the gates
meeting it. Two observables multiply through the layer whenever no instruction meets both.
-/

open Matrix Finset FTQCLean.Semantics

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Op" => Matrix (ι → F2) (ι → F2) ℂ

/-- The Kraus index is precisely the record, without trailing unused bits. -/
noncomputable def recordFamily (m : FlatCircuit ι) : KrausFamily (ι → F2) (ι → F2) :=
  ⟨Fin m.numMeas → F2, m.branchOp⟩

theorem recordFamily_isTP {m : FlatCircuit ι} (h : m.MeasHermitian) : m.recordFamily.IsTP := by
  rw [KrausFamily.isTP_iff_forall_trace_map]
  intro X
  rw [KrausFamily.map_apply, Matrix.trace_sum]
  exact m.sum_trace_branchOp h X

/-- Heisenberg map for the whole record space. -/
noncomputable def pull (m : FlatCircuit ι) : Op →ₗ[ℂ] Op := m.recordFamily.adjoint.map

theorem pull_apply (m : FlatCircuit ι) (P : Op) :
    m.pull P = ∑ r, (m.branchOp r)ᴴ * P * m.branchOp r := by
  simp only [pull, recordFamily, KrausFamily.map_apply, KrausFamily.adjoint,
    conjTranspose_conjTranspose]
  rfl

theorem pull_one {m : FlatCircuit ι} (h : m.MeasHermitian) : m.pull 1 = 1 := by
  rw [pull_apply]
  simp only [Matrix.mul_one]
  exact KrausFamily.isTP_iff_effect_eq_one.mp (recordFamily_isTP h)

@[simp] theorem pull_nil (P : Op) : pull [] P = P := by
  rw [pull_apply]
  change (∑ _ : Fin 0 → F2, (1 : Op)ᴴ * P * 1) = P
  rw [Fintype.sum_unique, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem pull_append (m n : FlatCircuit ι) (P : Op) : pull (m ++ n) P = m.pull (n.pull P) := by
  rw [pull_apply, ← (splitRecord m n).symm.sum_comp, Fintype.sum_prod_type,
    pull_apply m, pull_apply n]
  simp only [branchOp_splitRecord_symm, conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

private theorem pull_cons (g : CircuitInstr ι) (m : FlatCircuit ι) (P : Op) :
    pull (g :: m) P = pull [g] (m.pull P) := pull_append [g] m P

variable {m : FlatCircuit ι} {g : CircuitInstr ι} {U V T : Finset ι}
  {P Q : Matrix (ι → F2) (ι → F2) ℂ}

private theorem singleton_support (g : CircuitInstr ι) (r : Fin (numMeas [g]) → F2) :
    (branchOp [g] r).IsSupportedOn g.support := by
  cases g with
  | gate g => simpa only [branchOp, Matrix.one_mul, CircuitInstr.support_gate] using
      g.isSupportedOn_toMatrix
  | mpp W =>
    rw [branchOp, branchOp, Matrix.one_mul]
    exact W.isSupportedOn_measProj _

private theorem inside_compl (h : Disjoint U V) : V ⊆ Uᶜ :=
  fun _ hi => mem_compl.mpr (disjoint_left.mp h.symm hi)

private theorem pull_singleton_supported (hp : P.IsSupportedOn T) (hg : g.support ⊆ T) :
    (pull [g] P).IsSupportedOn T := by
  rw [pull_apply, ← mem_supportedOperators_iff]
  apply sum_mem
  intro r _
  have hr := (singleton_support g r).mono hg
  exact mem_supportedOperators_iff.mpr ((hr.conjTranspose.mul hp).mul hr)

private theorem pull_out_left (hp : P.IsSupportedOn U) (hd : Disjoint g.support U) (Q : Op) :
    pull [g] (P * Q) = P * pull [g] Q := by
  rw [pull_apply, pull_apply, Matrix.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← Matrix.mul_assoc, (singleton_support g r).conjTranspose.commute_of_disjoint hp hd]
  simp only [Matrix.mul_assoc]

private theorem pull_out_right (hq : Q.IsSupportedOn V) (hd : Disjoint g.support V) (P : Op) :
    pull [g] (P * Q) = pull [g] P * Q := by
  rw [pull_apply, pull_apply, Matrix.sum_mul]
  refine sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_assoc, (singleton_support g r).commute_of_disjoint hq hd]

private theorem pull_fixed (hg : MeasHermitian [g]) (hp : P.IsSupportedOn U)
    (hd : Disjoint g.support U) : pull [g] P = P := by
  simpa only [Matrix.mul_one, pull_one hg] using pull_out_left hp hd 1

/-- To propagate through a moment it suffices to include the supports of the
instructions meeting the original observable. -/
theorem pull_supported (hd : Moment.IsDisjoint m) (hh : m.MeasHermitian)
    (hp : P.IsSupportedOn U) (hu : U ⊆ T)
    (hc : ∀ g ∈ m, Disjoint g.support U ∨ g.support ⊆ T) :
    (m.pull P).IsSupportedOn T := by
  induction m generalizing T with
  | nil => simpa only [pull_nil] using hp.mono hu
  | cons g m ih =>
    obtain ⟨hg, hd⟩ := Moment.isDisjoint_cons.mp hd
    obtain ⟨hhg, hh⟩ := (measHermitian_append_iff [g] m).mp hh
    rw [pull_cons]
    have ht := ih hd hh hu (fun i hi => hc i (List.mem_cons_of_mem g hi))
    rcases hc g List.mem_cons_self with h | h
    · have hs := ih hd hh (T := g.supportᶜ) (inside_compl h) (fun i hi =>
        Or.inr (inside_compl (hg i hi)))
      rwa [pull_fixed hhg hs disjoint_compl_right]
    · exact pull_singleton_supported ht h

/-- Exact factorization in a disjoint layer, also for local nonunitary measurements.
The supports of the two input observables need not themselves be disjoint. -/
theorem pull_mul (hd : Moment.IsDisjoint m) (hh : m.MeasHermitian)
    (hp : P.IsSupportedOn U) (hq : Q.IsSupportedOn V)
    (hc : ∀ g ∈ m, Disjoint g.support U ∨ Disjoint g.support V) :
    m.pull (P * Q) = m.pull P * m.pull Q := by
  induction m with
  | nil => simp only [pull_nil]
  | cons g m ih =>
    obtain ⟨hg, hd⟩ := Moment.isDisjoint_cons.mp hd
    obtain ⟨hhg, hh⟩ := (measHermitian_append_iff [g] m).mp hh
    have hs : ∀ i ∈ m, i.support ⊆ g.supportᶜ := fun i hi => inside_compl (hg i hi)
    rw [pull_cons, pull_cons g m P, pull_cons g m Q,
      ih hd hh (fun i hi => hc i (List.mem_cons_of_mem g hi))]
    rcases hc g List.mem_cons_self with h | h
    · have h' := pull_supported hd hh hp (T := g.supportᶜ) (inside_compl h)
        (fun i hi => Or.inr (hs i hi))
      rw [pull_out_left h' disjoint_compl_right, pull_fixed hhg h' disjoint_compl_right]
    · have h' := pull_supported hd hh hq (T := g.supportᶜ) (inside_compl h)
        (fun i hi => Or.inr (hs i hi))
      rw [pull_out_right h' disjoint_compl_right, pull_fixed hhg h' disjoint_compl_right]

end FlatCircuit
