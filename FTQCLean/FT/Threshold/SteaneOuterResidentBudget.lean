/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterResidentLayout

/-! # Discharging the incoming-error condition from a single physical budget

An upstream fault may affect many rows on one inner column. All seven ECs
then run cleanly. A fault inside a consumer half-round can leave a residual
only in the row that owns the charged address. The two cases use one
global address set through the factory, latency interval and complete EC. -/

open Finset Matrix Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.FactoryHistory Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Resident

def leafSupport (E : Frames) : Finset (Wire × Wire) := univ.filter fun w => w.2 ∈ (E w.1).support

theorem affected_one {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (ok : LowerOK h.factory) : (affected h Φ).card ≤ 1 := by
  have low := Outer.affected_one h.factory ins.factory (card_toLeft_le.trans one) ok
  by_cases empty : Φ = ∅
  · simp [affected,empty]
  obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr empty
  have eq : Φ = {s} := eq_singleton_iff_unique_mem.mpr
    ⟨hs,fun t ht => card_le_one_iff.mp one ht hs⟩
  rw [affected,eq,singleton_biUnion]
  rcases s with f | w | u
  · have single : Φ.toLeft = {f} := by
      ext l
      simp [eq]
    simpa only [Outer.affected,single,singleton_biUnion,columns] using low
  · simp [columns]
  · simp [columns]

theorem incoming_support {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (a : Axis) : Supported (incoming h a) (affected h Φ) := by
  apply held_support
  · intro j i hi
    have bound := (final_support h.factory a ins.factory).1 j hi
    obtain ⟨l,hl,hit⟩ := mem_biUnion.mp bound
    exact mem_biUnion.mpr ⟨prep l,mem_toLeft.mp hl,hit⟩
  · intro k j i hit
    exact mem_biUnion.mpr ⟨waitSite k j i,ins.wait k j i hit,by simp [columns,waitSite]⟩

private theorem active_hit {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (j : Wire) {i : Wire} (hi : i ∈ (normalizedEC (h.ec j)).activeColumns) :
    ∃ s : Layout.ThreeRound.Address, ecSite j s.1 s.2.1 s.2.2 ∈ Φ ∧ ecColumn (h.ec j) s = i := by
  have few (p a) : (h.ec j p a).charged.card ≤ 1 := card_le_one_iff.mpr fun hx hy => by
    have eq := card_le_one_iff.mp one (ins.ec j p a _ hx) (ins.ec j p a _ hy)
    simpa only [ecSite,Sum.inr.injEq,Prod.mk.injEq,true_and] using eq
  obtain ⟨s,hit,col⟩ := active_source _ few hi
  exact ⟨s,ins.ec j s.1 s.2.1 _ hit,col⟩

theorem consumer_input {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (ok : LowerOK h.factory) (a : Axis) (j : Wire) :
    ((incoming h a j).support ∪ (normalizedEC (h.ec j)).activeColumns).card ≤ 1 := by
  apply (card_le_card (t := affected h Φ) _).trans (affected_one ins one ok)
  apply union_subset (incoming_support ins a j)
  intro i hi
  obtain ⟨s,hp,col⟩ := active_hit ins one j hi
  exact mem_biUnion.mpr ⟨ecSite j s.1 s.2.1 s.2.2,hp,by simpa [ecSite,columns] using col.symm⟩

theorem residual_leaves {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (ok : LowerOK h.factory) (a : Axis) :
    leafSupport (outgoing h.ec (incoming h a)) ⊆ ecLeaves h Φ := by
  intro w hw
  obtain ⟨j,i⟩ := w
  have hin := (mem_filter.mp hw).2
  have act := ((normalizedEC (h.ec j)).active_bounds (incoming h a j)).2
    (consumer_input ins one ok a j) hin
  obtain ⟨s,hit,col⟩ := active_hit ins one j act
  exact mem_image.mpr ⟨(j,s),mem_toRight.mpr (mem_toRight.mpr hit),Prod.ext rfl col⟩

theorem one_fault {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (a : Axis) (g : Gates h a) (r : Record h) (d : Old × Old → ℂ)
    (live : factoryWeight r d ≠ 0) (accepted : r.report.lower = true) :
    r.report.ok = true ∧
    (leafSupport (outgoing h.ec (incoming h a))).card ≤ 1 ∧
    port h a g r true d = (factoryWeight r d * rowWeight h.ec (incoming h a) r.ec) •
      applyFrames (outgoing h.ec (incoming h a)) (target a) := by
  have nz : lowerWeight h.factory r.lower *
      applyFrames (detectorFrame h.factory) zero r.verifier ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul live)) (right_ne_zero_of_mul live)
  have eq : r.report = historyFlags h.factory := actual_flags _ _ _ nz
  have hok := (lower_flag h.factory).mp (eq ▸ accepted)
  have cert := good_result h.factory a ins.factory
    (Outer.affected_one _ ins.factory (card_toLeft_le.trans one) hok)
  have yes : r.report.ok = true := Bool.and_eq_true_iff.mpr ⟨accepted,eq ▸ cert.1⟩
  exact ⟨yes,(card_le_card (residual_leaves ins one hok a)).trans ((leaves_card h Φ).trans one),
    by rw [port,ite_eq_left yes,transfer]⟩

/-- With every EC address clear, an accepted one-fault factory or handoff
disturbance is physically corrected. Each remaining central Pauli contributes
its signed phase to the unnormalized joint transcript. -/
theorem corrected_upstream {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (one : Φ.card ≤ 1) (clear : Φ.toRight.toRight = ∅) (ok : LowerOK h.factory)
    (a : Axis) (g : Gates h a) (r : Record h) (d : Old × Old → ℂ) :
    let E := outgoing h.ec (incoming h a)
    consume h a g r d = (factoryWeight r d * rowWeight h.ec (incoming h a) r.ec *
      ∏ j, Pauli.phaseChar (E j).phase) • target a := by
  let E := outgoing h.ec (incoming h a)
  have no : leafSupport E = ∅ := subset_empty.mp (by
    simpa only [ecLeaves,clear,image_empty] using residual_leaves ins one ok a)
  have scalar (j : Wire) : E j = Pauli.scalar (E j).phase := by
    apply GenPauli.weight_eq_zero.mp
    rw [GenPauli.weight_eq_card_support,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have mem : (j,i) ∈ leafSupport E := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp only [no,notMem_empty] at mem
  have mat (j : Wire) : Pauli.toMatrix (E j) =
      Pauli.phaseChar (E j).phase • (1 : Matrix Word Word ℂ) :=
    (congrArg Pauli.toMatrix (scalar j)).trans (Pauli.toMatrix_scalar _)
  rw [transfer]
  change _ • applyFrames E (target a) = _
  rw [← frames_matrix,frameMatrix]
  simp only [mat,piKronecker_pi_smul,piKronecker_one,Matrix.smul_mulVec,one_mulVec,smul_smul]
  rfl

end Steane713.Ancilla.Preparation.Outer.Resident
