/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.SameRecord

/-!
# Phase transport through pulse layers

A Z pattern can be moved across a whole array layer, preserving the
complete measured word and each branch operator up to sign, provided
it vanishes at that layer's basis changes. For legal array controls
these sites are precisely the atoms addressed by Hadamards.
-/

open Matrix Finset Pauli FlatCircuit FTQCLean.Semantics

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params} {c : Conf A}

local notation "Bits" => A → F2
local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

/-- Include CNOT targets so that phase transport works even before
validating a schedule. CNOT is not a legal Raman command. -/
def phaseTarget : CliffordGate A → Option A
  | .H i | .CNOT _ i _ => some i
  | _ => none

/-- Sites where an emitted instruction can change a Z error. -/
def changes : Op A → Finset A
  | .raman gs => (gs.filterMap phaseTarget).toFinset
  | _ => ∅

theorem mem_changes {o : Op A} (hv : (Machine params A).valid c o = true) (i : A) :
    i ∈ changes o ↔ CircuitInstr.gate (.H i) ∈ (Machine params A).emit c o := by
  cases o with
  | raman gs =>
    change i ∈ (gs.filterMap phaseTarget).toFinset ↔
      CircuitInstr.gate (.H i) ∈ gs.map CircuitInstr.gate
    simp only [List.mem_toFinset, List.mem_filterMap, List.mem_map, CircuitInstr.gate.injEq]
    simp only [Machine, Bool.and_eq_true, List.all_eq_true] at hv
    constructor
    · rintro ⟨g, hg, he⟩
      have h := hv.1 g hg
      cases g <;> simp_all [phaseTarget, isSingleQubitRaman]
    rintro ⟨g, hg, rfl⟩
    exact ⟨_, hg, rfl⟩
  | rydberg ps =>
    change i ∈ (∅ : Finset A) ↔ CircuitInstr.gate (.H i) ∈ emitRydberg ps
    simp only [notMem_empty, emitRydberg, List.mem_filterMap, false_iff]
    rintro ⟨p, _, he⟩
    split_ifs at he
    cases he
  | measure qs =>
    change i ∈ (∅ : Finset A) ↔
      CircuitInstr.gate (.H i) ∈ qs.map (fun q => CircuitInstr.mpp (Pauli.Z q))
    simp
  | move | wait =>
    change i ∈ (∅ : Finset A) ↔ CircuitInstr.gate (.H i) ∈ ([] : FlatCircuit A)
    simp

private def Passes (x : Bits) (X : Mat) : Prop :=
  X * toMatrix (ofZ x) = toMatrix (ofZ x) * X ∨
    X * toMatrix (ofZ x) = -(toMatrix (ofZ x) * X)

private theorem Passes.mul {x : Bits} {P Q : Mat} (hp : Passes x P) (hq : Passes x Q) :
    Passes x (P * Q) := by
  unfold Passes
  rw [Matrix.mul_assoc P Q, ← Matrix.mul_assoc (toMatrix (ofZ x))]
  rcases hp with h | h <;> rcases hq with h' | h' <;>
    simp [h', ← Matrix.mul_assoc, h]

private theorem passes_gate (g : CliffordGate A) (x : Bits)
    (hx : ∀ i, phaseTarget g = some i → x i = 0) :
    Passes x g.toMatrix := by
  by_cases hp : ∃ P, g = .pauli P
  · obtain ⟨P, rfl⟩ := hp
    change Passes x (toMatrix P)
    rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp (ofZ x : Pauli A).toSymp) with h₀ | h₁
    · exact Or.inl (toMatrix_mul_eq_iff.mpr h₀)
    exact Or.inr (toMatrix_mul_eq_neg_iff.mpr h₁)
  have he : g.apply (ofZ x) = ofZ x := by
    cases g with
    | H j =>
      have hj := hx j rfl
      ext i <;> first | by_cases hi : i = j <;> simp [CliffordGate.apply, hadamardFun, hi, hj]
                       | simp [CliffordGate.apply, hadamardFun]
    | S j => ext i <;> simp [CliffordGate.apply, phaseFun]
    | CNOT c t _ =>
      have ht := hx t rfl
      ext i <;> simp [CliffordGate.apply, cnotFun, ht]
    | CZ a b _ => ext i <;> simp [CliffordGate.apply, czFun]
    | pauli P => exact (hp ⟨P, rfl⟩).elim
  exact Or.inl (by rw [CliffordGate.toMatrix_mul_toMatrix, he])

private theorem passes_primitive (o : Op A) (x : Bits) (hx : ∀ i ∈ changes o, x i = 0)
    (u : CircuitInstr A) (hu : u ∈ (Machine params A).emit c o) :
    match u with
    | .gate g => Passes x g.toMatrix
    | .mpp P => ∀ b, Passes x (measProj P b) := by
  cases o with
  | move | wait => contradiction
  | rydberg ps =>
    change u ∈ emitRydberg ps at hu
    simp only [emitRydberg, List.mem_filterMap] at hu
    obtain ⟨p, _, he⟩ := hu
    split_ifs at he
    · obtain rfl := Option.some.inj he
      exact passes_gate _ _ fun _ h => nomatch h
  | raman gs =>
    change u ∈ gs.map CircuitInstr.gate at hu
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    exact passes_gate g x fun i hi => hx i (List.mem_toFinset.mpr
      (List.mem_filterMap.mpr ⟨g, hg, hi⟩))
  | measure qs =>
    change u ∈ qs.map (fun i => CircuitInstr.mpp (Pauli.Z i)) at hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    intro b
    exact Or.inl (by rw [measProj_mul_toMatrix]; simp [Symp.form_apply])

theorem move_phase (params : Params) (c : Conf A) (o : Op A)
    {x : Bits} (hx : ∀ i ∈ changes o, x i = 0) :
    let E : FlatCircuit A := (Machine params A).emit c o
    SameRecord ([kick x] ++ E) (E ++ [kick x]) := by
  suffices ∀ m : FlatCircuit A, (∀ u ∈ m, u ∈ (Machine params A).emit c o) →
      ∀ r, Passes x (m.branchOp r) from SameRecord.cross x (this _ fun _ hu => hu)
  intro m hm r
  induction m with
  | nil => exact Or.inl (by change 1 * _ = _ * 1; rw [Matrix.one_mul, Matrix.mul_one])
  | cons u m ih =>
    have h := passes_primitive (params := params) (c := c) o x hx u (hm u List.mem_cons_self)
    have ht := ih (fun v hv => hm v (List.mem_cons_of_mem _ hv))
    cases u with
    | gate g => exact (ht r).mul h
    | mpp P =>
      change Fin (numMeas m + 1) → F2 at r
      change ∀ b, Passes x (measProj P b) at h
      exact (ht (fun i => r i.succ)).mul (h (r 0))

end AtomArray.Transport
