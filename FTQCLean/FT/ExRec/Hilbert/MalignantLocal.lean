/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.MalignantF

/-!
# Malignancy in Hilbert space is a property of the exRec

Gottesman's Definition 14.7 speaks of a set of locations *of an exRec* and of faults at those
locations. The definitions `MBSim.Malignant` and `MBSim.MalignantF` quantify over fault paths
and realizations of the whole `FT(C)`. This file proves that they only see the exRec:

* correctness of the exRec of `j` in a realization depends only on the maps of the gadget of `j`,
  of its leading EC gadgets and of its trailing EC gadgets that are not cut
  (`Realization.correctAtF_congr`, `Realization.correctAt_congr`);
* a realization can be replaced by one whose fault path is the set of its faults inside the exRec,
  given any fault-free realization for the other locations (`Realization.exists_restrict`);
* so, when `FT(C)` has a fault-free realization, a set `S` is malignant exactly when it lies in
  the (truncated) exRec and some realization of the fault path `S` makes the exRec incorrect
  (`malignantF_iff_exists_realization`, `malignant_iff_exists_realization`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3, 14.5–14.8.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

section Restrict

variable {n : ℕ} {B Lk Le Lg : Type} {Λ : Layout n B Lk} [DecidableEq Lk] [DecidableEq Le]
  [DecidableEq Lg]

/-- The faults of the EC gadget of a link of the exRec of `j` are the same in a fault path and in
its restriction to that exRec. -/
theorem ecFaults_faultsIn_of_mem [Fintype Le] {j : Fin (n + 2)} {cut : Lk → Bool} {k : Lk}
    (hk : Λ.W.cons k = j ∨ (Λ.W.prod k = j ∧ cut k = false)) (Φ : Finset (Site n Lk Le Lg)) :
    ecFaults (Λ.W.faultsIn Φ j cut) k = ecFaults Φ k := by
  ext a
  simp [ecFaults, DagExRec.Wiring.faultsIn, hk]

/-- The EC gadget of a link outside the exRec of `j` has no fault in the restriction of a fault
path to that exRec. -/
theorem ecFaults_faultsIn_of_not_mem [Fintype Le] {j : Fin (n + 2)} {cut : Lk → Bool} {k : Lk}
    (hk : ¬ (Λ.W.cons k = j ∨ (Λ.W.prod k = j ∧ cut k = false)))
    (Φ : Finset (Site n Lk Le Lg)) :
    ecFaults (Λ.W.faultsIn Φ j cut) k = ecFaults (∅ : Finset (Site n Lk Le Lg)) k := by
  ext a
  simp only [ecFaults, DagExRec.Wiring.faultsIn, mem_filter, mem_univ, true_and,
    DagExRec.Wiring.inExRec_ec, notMem_empty, iff_false, not_and]
  exact fun _ => hk

/-- The faults of the gadget of `j` are the same in a fault path and in its restriction to the
exRec of `j`. -/
theorem gadFaults_faultsIn_self [Fintype Lg] {j : Fin (n + 2)} {cut : Lk → Bool}
    (Φ : Finset (Site n Lk Le Lg)) :
    gadFaults (Λ.W.faultsIn Φ j cut) j = gadFaults Φ j := by
  ext a
  simp [gadFaults, DagExRec.Wiring.faultsIn]

/-- The gadget of a location other than `j` has no fault in the restriction of a fault path to
the exRec of `j`. -/
theorem gadFaults_faultsIn_of_ne [Fintype Lg] {j j' : Fin (n + 2)} {cut : Lk → Bool} (h : j' ≠ j)
    (Φ : Finset (Site n Lk Le Lg)) :
    gadFaults (Λ.W.faultsIn Φ j cut) j' = gadFaults (∅ : Finset (Site n Lk Le Lg)) j' := by
  ext a
  simp [gadFaults, DagExRec.Wiring.faultsIn, h]

omit [DecidableEq Lk] [DecidableEq Le] [DecidableEq Lg] in
/-- A set of locations of the exRec of `j` truncated by `cut` is its own restriction to that
exRec. -/
theorem faultsIn_eq_self_of_subset [Fintype Lk] [Fintype Le] [Fintype Lg] {j : Fin (n + 2)}
    {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)} (hS : S ⊆ Λ.W.exRec j cut) :
    Λ.W.faultsIn S j cut = S :=
  filter_true_of_mem fun _ hx => Λ.W.mem_exRec.mp (hS hx)

end Restrict

namespace MBSim

open HilbertStrip

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C Λ Xb R Le Lg}

namespace Realization

variable {Φ Φ' : Finset (Site n Lk Le Lg)}

/-- The rectangle of `j` truncated by `cut` only depends on the gadget of `j` and on the EC
gadgets of its output links that are not cut. -/
theorem rectK_congr (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) (hg : r'.gad j = r.gad j)
    (hout : ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k) :
    r'.rectK j cut = r.rectK j cut := by
  unfold rectK listK
  rw [hg]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  have := (Finset.mem_filter.1 (Finset.mem_toList.1 hk)).2
  exact hout k this.1 this.2

/-- The data of a correct exRec with fresh blocks carry over to a realization with the same
gadget of `j`, the same leading EC gadgets and the same trailing EC gadgets that are not cut. -/
theorem correctAtF_of_congr (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) (hg : r'.gad j = r.gad j)
    (hin : ∀ k, Λ.W.cons k = j → r'.ec k = r.ec k)
    (hout : ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k)
    (h : r.CorrectAtF j cut) : r'.CorrectAtF j cut := by
  obtain ⟨d⟩ := h
  have hc : CorrectOn P.dec d.Pi d.Pf (C.gate j) (r'.rectK j cut) := by
    rw [rectK_congr r' r j cut hg hout]
    exact fun a => ⟨d.A a, d.rect a⟩
  exact ⟨{ d with
    A := fun a => (hc a).choose
    lead := fun k hk => by rw [hin k hk]; exact d.lead k hk
    rect := fun a => (hc a).choose_spec }⟩

/-- **Correctness of an exRec with fresh blocks only depends on the maps of the exRec**: two
realizations (of any fault paths) with the same gadget of `j`, the same leading EC gadgets and
the same trailing EC gadgets that are not cut are correct together. -/
theorem correctAtF_congr (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) (hg : r'.gad j = r.gad j)
    (hin : ∀ k, Λ.W.cons k = j → r'.ec k = r.ec k)
    (hout : ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k) :
    r'.CorrectAtF j cut ↔ r.CorrectAtF j cut :=
  ⟨correctAtF_of_congr r r' j cut hg.symm (fun k hk => (hin k hk).symm)
      fun k hk hc => (hout k hk hc).symm,
    correctAtF_of_congr r' r j cut hg hin hout⟩

/-- **Correctness of an exRec only depends on the maps of the exRec** (blocks prepared at the
first location). -/
theorem correctAt_congr (r' : P.Realization Φ') (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) (hg : r'.gad j = r.gad j)
    (hin : ∀ k, Λ.W.cons k = j → r'.ec k = r.ec k)
    (hout : ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k) :
    r'.CorrectAt j cut ↔ r.CorrectAt j cut := by
  unfold CorrectAt
  rw [rectK_congr r' r j cut hg hout]
  refine exists_congr fun Pf => exists_congr fun Q => and_congr_right' <| and_congr_right' <|
    and_congr_right' <| and_congr_left' <| forall_congr' fun k => forall_congr' fun hk => ?_
  rw [hin k hk]

omit [Fintype Lk] in
/-- **Restriction of a realization to an exRec**: given a fault-free realization `r0`, every
realization `r` has a companion whose fault path is the set of the faults of `r` inside the
exRec of `j` truncated by `cut`, with the same maps on that exRec. -/
theorem exists_restrict (r0 : P.Realization ∅) (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) :
    ∃ r' : P.Realization (Λ.W.faultsIn Φ j cut), r'.gad j = r.gad j ∧
      (∀ k, Λ.W.cons k = j → r'.ec k = r.ec k) ∧
      ∀ k, Λ.W.prod k = j → cut k = false → r'.ec k = r.ec k := by
  let r' : P.Realization (Λ.W.faultsIn Φ j cut) :=
    { ec := fun k => if Λ.W.cons k = j ∨ (Λ.W.prod k = j ∧ cut k = false) then r.ec k
        else r0.ec k
      gad := fun j' => if j' = j then r.gad j' else r0.gad j'
      ec_adm := fun k => by
        by_cases hk : Λ.W.cons k = j ∨ (Λ.W.prod k = j ∧ cut k = false)
        · rw [ite_eq_left hk, ecFaults_faultsIn_of_mem hk]
          exact r.ec_adm k
        · rw [ite_eq_right hk, ecFaults_faultsIn_of_not_mem hk]
          exact r0.ec_adm k
      gad_adm := fun j' => by
        by_cases h : j' = j
        · subst h
          rw [ite_eq_left rfl, gadFaults_faultsIn_self]
          exact r.gad_adm j'
        · rw [ite_eq_right h, gadFaults_faultsIn_of_ne h]
          exact r0.gad_adm j' }
  exact ⟨r', ite_eq_left rfl, fun k hk => ite_eq_left (Or.inl hk),
    fun k hk hc => ite_eq_left (Or.inr ⟨hk, hc⟩)⟩

end Realization

/-- **Definition 14.7 on the exRec, per-block preparation**: when `FT(C)` has a fault-free
realization, `S` is malignant for the exRec of `j` truncated by `cut` exactly when it is a set of
locations of that exRec and some realization of the fault path `S` makes the exRec incorrect. -/
theorem malignantF_iff_exists_realization (h0 : Nonempty (P.Realization ∅)) {j : Fin (n + 2)}
    {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)} :
    P.MalignantF j cut S ↔
      S ⊆ Λ.W.exRec j cut ∧ ∃ r : P.Realization S, ¬ r.CorrectAtF j cut := by
  refine ⟨fun h => ⟨h.subset_exRec_cut, ?_⟩, fun ⟨hS, r, hc⟩ =>
    ⟨S, r, faultsIn_eq_self_of_subset hS, hc⟩⟩
  obtain ⟨Φ, r, rfl, hc⟩ := h
  obtain ⟨r', hg, hin, hout⟩ := Realization.exists_restrict h0.some r j cut
  exact ⟨r', (Realization.correctAtF_congr r' r j cut hg hin hout).not.mpr hc⟩

/-- **Definition 14.7 on the exRec** (blocks prepared at the first location). -/
theorem malignant_iff_exists_realization (h0 : Nonempty (P.Realization ∅)) {j : Fin (n + 2)}
    {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)} :
    P.Malignant j cut S ↔
      S ⊆ Λ.W.exRec j cut ∧ ∃ r : P.Realization S, ¬ r.CorrectAt j cut := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hS, r, hc⟩ => ⟨S, r, faultsIn_eq_self_of_subset hS, hc⟩⟩
  · obtain ⟨Φ, -, rfl, -⟩ := h
    exact fun x hx => Λ.W.mem_exRec.mpr (mem_filter.mp hx).2
  · obtain ⟨Φ, r, rfl, hc⟩ := h
    obtain ⟨r', hg, hin, hout⟩ := Realization.exists_restrict h0.some r j cut
    exact ⟨r', (Realization.correctAt_congr r' r j cut hg hin hout).not.mpr hc⟩

end MBSim

end HilbertMB
