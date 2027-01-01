/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.UnivTower

/-!
# The locations of a circuit with feed-forward in another order

A circuit is a set of locations with time steps (Gottesman, Definition 10.1). A circuit with
feed-forward (`MTower.FCircuit`) lists its locations in one program order and ranks its decisions.
A *listing* of the circuit lists the same locations in another order that gives the same branch
operators, with ranks for which the flags of a location depend on earlier outcomes only. The order
of the circuit itself is one listing (`QHam.Listing.self`); a schedule of the circuit gives another
(`LateMagic.Sched.listing`). Qubits, locations, flags and readout do not change, hence neither do
the records, the ideal effects and the ideal outcome distribution.

## Main definitions

* `QHam.Listing`: a listing of a circuit with feed-forward.
* `QHam.relist`: the circuit with its locations in the order of a listing.

## Main statements

* `QHam.Listing.qrec_eq`: a listing changes no record.
* `QHam.adaptLaw_relist`: a listing changes no ideal outcome distribution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Section 15.8.3 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower ATower MTower MInj

variable {Out : Type}

/-- **A listing of the locations of a circuit with feed-forward**: a program with the same
locations and the same branch operators for all flags and faults, and ranks of the locations which
increase along it and for which the flags are causal. -/
structure Listing (A : FCircuit Out) where
  /-- The locations in the order of the listing. -/
  prog : List (A.C.L × CSSTower.Op A.C.Q)
  perm : prog.Perm A.C.prog
  /-- The rank of every location. -/
  rk : A.C.L → ℕ
  sorted : prog.Pairwise fun x y => rk x.1 ≤ rk y.1
  flags : ∀ κ κ' s, (∀ j, rk j < rk s → κ j = κ' j) →
    A.had κ s = A.had κ' s ∧ A.ph κ s = A.ph κ' s
  skprod_eq : ∀ (had ph : A.C.L → Bool) (F : A.C.L → Fault) (m : A.C.L → Bool),
    skprod A.C.basis had ph A.C.dg F prog m = skprod A.C.basis had ph A.C.dg F A.C.prog m

/-- **The order of the circuit itself.** -/
abbrev Listing.self (A : FCircuit Out) : Listing A where
  prog := A.C.prog
  perm := .refl _
  rk := A.rk
  sorted := A.causal.sorted
  flags := A.causal.flags
  skprod_eq _ _ _ _ := rfl

/-- **The circuit with feed-forward in the order of a listing**: the same qubits, locations, flags
and readout. -/
abbrev relist (A : FCircuit Out) (Λ : Listing A) : FCircuit Out where
  C :=
    { A.C with
      prog := Λ.prog
      nodup := (Λ.perm.map Prod.fst).nodup_iff.mpr A.C.nodup
      complete := fun l => (Λ.perm.map Prod.fst).mem_iff.mpr (A.C.complete l) }
  had := A.had
  ph := A.ph
  rk := Λ.rk
  causal := ⟨Λ.sorted, Λ.flags⟩

variable {A : FCircuit Out} (Λ : Listing A)

/-- **A listing changes no record.** -/
theorem Listing.qrec_eq (F : A.C.L → Fault) (m : A.C.L → Bool) :
    qrec A.C.basis F Λ.prog m = qrec A.C.basis F A.C.prog m :=
  qrec_perm A.C.basis F Λ.perm (relist A Λ).C.nodup m

/-- **A listing changes no ideal outcome distribution.** -/
theorem adaptLaw_relist [DecidableEq Out] (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) :
    (relist A Λ).adaptLaw ρ = A.adaptLaw ρ := by
  funext x
  unfold FCircuit.adaptLaw
  refine sum_congr rfl fun r _ => ?_
  congr 1
  unfold recDistI
  refine sum_congr rfl fun m _ => ?_
  have h1 : (reflag (relist A Λ).C (A.had r) (A.ph r) A.C.readout).qrecord 0 m =
      (reflag A.C (A.had r) (A.ph r) A.C.readout).qrecord 0 m := Λ.qrec_eq 0 m
  have h2 : (reflag (relist A Λ).C (A.had r) (A.ph r) A.C.readout).krausOf 0 m =
      (reflag A.C (A.had r) (A.ph r) A.C.readout).krausOf 0 m := Λ.skprod_eq _ _ 0 m
  rw [h1, h2]

end QHam
