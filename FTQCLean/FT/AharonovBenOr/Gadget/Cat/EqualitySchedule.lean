/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Preparation

/-!
# Addressed SUM gates for nondestructive dit comparisons

The candidate and the verifier registers have disjoint site types. For each
addressed pair of candidate sites, inverse SUM from the first site and SUM
from the second write their difference into that pair's own verifier.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

abbrev Site (I K : Type) := I ⊕ K
abbrev System (I K : Type) (p : ℕ) : Site I K → Type := fun _ => ZMod p
abbrev Packet (I K : Type) (p : ℕ) := Config (System I K p)
abbrev Addresses (I K : Type) := K → I × I
abbrev Candidate (I : Type) (p : ℕ) := I → ZMod p
abbrev Record (K : Type) (p : ℕ) := K → ZMod p

def pack (x : Candidate I p) (r : Record K p) : Packet I K p := fun
  | .inl i => x i
  | .inr k => r k

def split : Candidate I p × Record K p ≃ Packet I K p where
  toFun a := pack p a.1 a.2
  invFun y := (fun i => y (.inl i), fun k => y (.inr k))
  left_inv _ := rfl
  right_inv y := by funext s; cases s <;> rfl

def diff (edges : Addresses I K) (x : Candidate I p) : Record K p :=
  fun k => x (edges k).2 - x (edges k).1

def control (edges : Addresses I K) (b : K × Bool) : Site I K :=
  .inl (if b.2 then (edges b.1).2 else (edges b.1).1)

def target (b : K × Bool) : Site I K := .inr b.1

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem control_ne_target (edges : Addresses I K) (b : K × Bool) :
    control edges b ≠ target b := by simp [control, target]

abbrev pair (edges : Addresses I K) (b : K × Bool) : Finset (Site I K) :=
  {control edges b, target b}

abbrev geometry (edges : Addresses I K) : Geometry (Site I K) where
  Cell := K × Bool
  cell := pair edges
  cost _ := 1

private def cAt (edges : Addresses I K) (b : K × Bool) : ↥(pair edges b) :=
  ⟨control edges b, by simp⟩

private def tAt (edges : Addresses I K) (b : K × Bool) : ↥(pair edges b) :=
  ⟨target b, by simp⟩

omit [Fintype I] [Fintype K] in
private theorem cAt_ne_tAt (edges : Addresses I K) (b : K × Bool) :
    cAt edges b ≠ tAt edges b := by
  intro h
  exact control_ne_target edges b (congrArg Subtype.val h)

def addEquiv (edges : Addresses I K) (b : K × Bool) : Equiv.Perm (Packet I K p) :=
  QuditClifford.sumEquiv (control edges b) (target b) (control_ne_target edges b)

noncomputable def addGate (edges : Addresses I K) (b : K × Bool) :
    UnitaryCircuit (geometry edges) (System I K p) :=
  UnitaryCircuit.gate b
    (QuditClifford.sumGateMatrix (cAt edges b) (tAt edges b) (cAt_ne_tAt edges b))
    (QuditClifford.sumGateMatrix_mem_unitaryGroup _ _ _)

omit [Fintype I] [Fintype K] in
private theorem local_sum_iff (edges : Addresses I K) (b : K × Bool) (y x : Packet I K p) :
    ((∀ j ∉ pair edges b, y j = x j) ∧
      (fun j : ↥(pair edges b) => y j.val) =
        QuditClifford.sumEquiv (cAt edges b) (tAt edges b) (cAt_ne_tAt edges b)
          (fun j => x j.val)) ↔ y = addEquiv p edges b x := by
  constructor
  · rintro ⟨hout, hin⟩
    funext j
    by_cases hj : j ∈ pair edges b
    · rcases Finset.mem_insert.mp hj with hc | ht
      · subst j
        simpa [addEquiv, QuditClifford.sumEquiv, cAt, tAt, control_ne_target] using
          congrFun hin (cAt edges b)
      · have h := Finset.mem_singleton.mp ht
        subst j
        simpa [addEquiv, QuditClifford.sumEquiv, cAt, tAt] using congrFun hin (tAt edges b)
    · have ht : j ≠ target b := fun eq => hj (by simp [eq])
      exact (hout j hj).trans (Function.update_of_ne ht _ _).symm
  · rintro rfl
    constructor
    · intro j hj
      exact Function.update_of_ne (fun he => hj (by simp [he])) _ _
    · funext ⟨j, hj⟩
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;>
        simp [addEquiv, QuditClifford.sumEquiv, cAt, tAt, control_ne_target]

theorem addGate_op (edges : Addresses I K) (b : K × Bool) :
    (addGate p edges b).op = forwardMatrix (addEquiv p edges b) := by
  rw [addGate, UnitaryCircuit.op_gate]
  ext y x
  rw [place_apply, QuditClifford.sumGateMatrix, Qudit.permMatrix_apply]
  have hf : forwardMatrix (addEquiv p edges b) y x =
      if y = addEquiv p edges b x then 1 else 0 := by
    simp [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]
  rw [hf]
  change (if (∀ j ∉ pair edges b, y j = x j) then
      (if (fun j : ↥(pair edges b) => y j.val) =
        QuditClifford.sumEquiv (cAt edges b) (tAt edges b) (cAt_ne_tAt edges b)
          (fun j => x j.val) then 1 else 0) else 0) =
      (if y = addEquiv p edges b x then 1 else 0)
  by_cases h : ∀ j ∉ pair edges b, y j = x j
  · rw [ite_eq_left h]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    exact propext ⟨fun he => (local_sum_iff p edges b y x).mp ⟨h, he⟩,
      fun he => ((local_sum_iff p edges b y x).mpr he).2⟩
  · exact (ite_eq_right h).trans
      (ite_eq_right (fun he => h ((local_sum_iff p edges b y x).mpr he).1)).symm

private theorem subGate_op (edges : Addresses I K) (b : K × Bool) :
    (addGate p edges b).adjoint.op = forwardMatrix (addEquiv p edges b).symm := by
  rw [UnitaryCircuit.op_adjoint, addGate_op]
  rw [forwardMatrix, Matrix.conjTranspose_permMatrix]
  rfl

/-- Subtract the first candidate dit and add the second, into the same
verifier. The order parameter lists the actual addressed comparisons. -/
noncomputable def core (edges : Addresses I K) :
    List K → UnitaryCircuit (geometry edges) (System I K p)
  | [] => UnitaryCircuit.id _ _
  | k :: ks => (((addGate p edges (k, false)).adjoint).comp
      (addGate p edges (k, true))).comp (core edges ks)

def before (edges : Addresses I K) (A : Finset K) (y : Packet I K p) : Packet I K p :=
  pack p (fun i => y (.inl i))
    (fun k => y (.inr k) - if k ∈ A then diff p edges (fun i => y (.inl i)) k else 0)

omit [Fintype I] [Fintype K] in
private theorem before_insert (edges : Addresses I K) (A : Finset K) (k : K) (hk : k ∉ A)
    (y : Packet I K p) :
    addEquiv p edges (k, false) ((addEquiv p edges (k, true)).symm (before p edges A y)) =
      before p edges (insert k A) y := by
  funext s
  cases s with
  | inl i =>
    simp [addEquiv, QuditClifford.sumEquiv, target, before, pack]
  | inr j =>
    by_cases hj : j = k
    · subst j
      simp [addEquiv, QuditClifford.sumEquiv, control, target, before, pack, diff, hk]
      ring
    · simp [addEquiv, QuditClifford.sumEquiv, target, before, pack, hj]

/-- Evaluation of the actual addressed sequence, on an arbitrary input
whose verifier registers may already be populated. -/
theorem core_mulVec (edges : Addresses I K) (ks : List K) (hn : ks.Nodup)
    (ψ : Packet I K p → ℂ) :
    (core p edges ks).op *ᵥ ψ = fun y => ψ (before p edges ks.toFinset y) := by
  induction ks generalizing ψ with
  | nil =>
    rw [core, UnitaryCircuit.op_id, Matrix.one_mulVec]
    funext y
    congr 1
    funext s
    cases s <;> simp [before, pack]
  | cons k ks ih =>
    rw [core, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec, ih (List.nodup_cons.mp hn).2,
      UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec, addGate_op, subGate_op,
      forwardMatrix_mulVec, forwardMatrix_mulVec]
    funext y
    rw [List.toFinset_cons]
    change ψ (addEquiv p edges (k, false)
      ((addEquiv p edges (k, true)).symm (before p edges ks.toFinset y))) = _
    rw [before_insert p edges ks.toFinset k (by simpa using (List.nodup_cons.mp hn).1)]

end FTQCLean.AharonovBenOr.Cat.Equality
