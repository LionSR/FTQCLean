/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.Effects

/-!
# Ancilla readout of one binary Z check

Give one fresh target to a row. Visit its support serially with
data-control CNOTs, prepare the target in |0⟩ and read it in Z. The
fixed-outcome Kraus operator is the row projector on the data. No other
data parity is read.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace LatticeSurgery.Seam.Bulk

variable {Q : Type} [Fintype Q] [DecidableEq Q]

private def sites (q : Q) : Finset (Option Q) := {none,some q}

def geometry (Q : Type) [DecidableEq Q] : Geometry (Option Q) where
  Cell := Q
  cell := sites
  cost _ := 1

abbrev System (Q : Type) : Option Q → Type := fun _ => F2

private def cnot (q : Q) : KrausGate (sites q) (System Q) (System Q) :=
  .single fun y x =>
    let a := ⟨none,by simp [sites]⟩
    let d := ⟨some q,by simp [sites]⟩
    if y a = x a + x d ∧ y d = x d then 1 else 0

def layer (q : Q) : Layer (geometry Q) KrausGate (System Q) (System Q) := .single q (cnot q)

def pack (a : F2) (x : Q → F2) : Option Q → F2
  | none => a
  | some q => x q

private theorem layer_apply (q : Q) (i : (layer q).Index) (y : Option Q → F2) (a : F2)
    (x : Q → F2) : (layer q).kraus KrausGate.ev i y (pack a x) =
      if y = pack (a+x q) x then 1 else 0 := by
  erw [Layer.kraus_single (Γ := geometry Q) KrausGate.ev q (cnot q) i,place_apply]
  change (if ∀ w ∉ sites q, y w = pack a x w then
    (if y none = a + x q ∧ y (some q) = x q then 1 else 0) else 0) = _
  have ok : ((∀ w ∉ sites q, y w = pack a x w) ∧ y none = a+x q ∧ y (some q) = x q) ↔
      y = pack (a+x q) x := by
    constructor
    · rintro ⟨rest,anc,data⟩
      funext w
      cases w with
      | none => exact anc
      | some v =>
        by_cases h : v=q
        · subst v; exact data
        · exact rest (some v) (by simp [sites,h])
    · rintro rfl
      refine ⟨?_,rfl,rfl⟩
      rintro (q'|q') free
      · simp [sites] at free
      · rfl
  simp only [← ok,ite_and]

/-- Data qubits in the supplied order each control one CNOT to the fresh
target. Sequential layers cannot collide at the shared target. -/
def couplings : List Q → Circuit (geometry Q) KrausGate (System Q) (System Q)
  | [] => .done _
  | q::qs => .step (layer q) fun _ => couplings qs

theorem couplings_apply (qs : List Q) (i : (couplings qs).Index) (y : Option Q → F2)
    (a : F2) (x : Q → F2) : (couplings qs).kraus KrausGate.ev i y (pack a x) =
      if y = pack (a + (qs.map x).sum) x then 1 else 0 := by
  induction qs generalizing a with
  | nil => simp [couplings,Circuit.kraus,Matrix.one_apply]
  | cons q qs ih =>
    obtain ⟨j,k⟩ := i
    change ((couplings qs).kraus KrausGate.ev k * (layer q).kraus KrausGate.ev j) y (pack a x) = _
    rw [Matrix.mul_apply]
    simp only [layer_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,ih,
      List.map_cons,List.sum_cons,add_assoc]

noncomputable def supportOrder (u : Q → F2) := (univ.filter (fun q => u q = 1)).toList

omit [DecidableEq Q] in
theorem sum_support (u x : Q → F2) : ((supportOrder u).map x).sum = u ⬝ᵥ x := by
  classical
  rw [supportOrder,Finset.sum_map_toList,sum_filter,dotProduct]
  apply sum_congr rfl
  intro q _
  rcases F2.eq_zero_or_eq_one (u q) with h|h <;> simp [h]

private def oneIndex (q : Q) : (layer q).Index :=
  ⟨fun b => by
    obtain ⟨b,h⟩ := b
    obtain rfl := mem_singleton.mp (show b ∈ ({q} : Finset Q) from h)
    exact (), fun _ => ()⟩

def couplingIndex : (qs : List Q) → (couplings qs).Index
  | [] => ()
  | q::qs => ⟨oneIndex q,couplingIndex qs⟩

omit [Fintype Q] in
private theorem oneIndex_eq (q : Q) (i : (layer q).Index) : i = oneIndex q := by
  apply Prod.ext
  · funext b
    obtain ⟨b,h⟩ := b
    obtain rfl := mem_singleton.mp (show b ∈ ({q} : Finset Q) from h)
    rfl
  · funext w; rfl

omit [Fintype Q] in
/-- The serial CNOTs carry no hidden outcomes. -/
theorem unique_couplings (qs : List Q) (i j : (couplings qs).Index) : i=j := by
  induction qs with
  | nil => exact Subsingleton.elim (α := Unit) i j
  | cons q qs ih =>
    obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    have ab := (oneIndex_eq q a).trans (oneIndex_eq q b).symm
    subst b
    exact Sigma.ext rfl (heq_of_eq (ih i j))

/-- Incoming |0⟩ target ket and outgoing ⟨b| target bra applied to the
actual circuit matrix. Both patch and bridge basis labels pass through. -/
noncomputable def read (u : Q → F2) (b : F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  ((couplings (supportOrder u)).kraus KrausGate.ev (couplingIndex _)).submatrix (pack b) (pack 0)

theorem read_eq (u : Q → F2) (b : F2) : read u b = Pauli.measProj (Pauli.ofZ u) b := by
  rw [zproj]
  ext y x
  rw [read,Matrix.submatrix_apply,couplings_apply,sum_support,zero_add,diagonal_apply]
  have h : pack b y = pack (u ⬝ᵥ x) x ↔ b = u ⬝ᵥ x ∧ y=x := by
    constructor
    · intro eq
      exact ⟨congrFun eq none,funext fun q => congrFun eq (some q)⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [h]
  split_ifs <;> simp_all

end LatticeSurgery.Seam.Bulk
