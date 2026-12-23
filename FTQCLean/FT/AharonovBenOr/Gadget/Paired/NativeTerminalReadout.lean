/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.CoherentReadoutSupport

/-!
# Terminal readout from addressed native replacement paths

The ideal circuit may attach phases to basis symbols. A replacement
is charged at every report coordinate in its forward influence, not
just at its original location.
-/

open Matrix Finset ManyBody
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RepeatedExtraction

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "X" => (fun _ : Wire I => ZMod p)

noncomputable section

/-- Matrix entries of an addressed operator copy every untouched
symbol. Dependence on the retained coordinates need not factor. -/
theorem readoutCopyOutside_of_supported {L : Finset (Wire I)} {D : Finset I}
    {M : Matrix W W ℂ} (hM : M ∈ ManyBody.supportedOperators X L) (hL : L ⊆ region D) :
    ReadoutCopyOutside D M := by
  intro raw input hm j i hi
  by_contra hh
  exact hm (ManyBody.apply_eq_zero_of_mem_supportedOperators hM
    (fun h => hi ((mem_region D (j, i)).mp (hL h))) hh)

/-- A sequence of ideal symbol-preserving operations need not be
the identity: diagonal phases are allowed. -/
theorem idealTerminal_copy (gs : List (Gate X))
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op) :
    ReadoutCopyOutside (∅ : Finset I) (eval gs) := by
  induction gs with
  | nil => exact readoutCopyOutside_one
  | cons g rest ih =>
    have hr := ih (fun a ha => hg a (List.mem_cons_of_mem _ ha))
    simpa only [eval, empty_union] using
      readoutCopyOutside_mul hr (hg g List.mem_cons_self)

/-- Factor the actual native branch relative to its ideal suffix.
The allowed footprint is that of the propagated replacement, in
addition to any coordinates deliberately changed by the ideal map. -/
theorem nativeTerminal_path_copy {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K) (u : P.Outcome)
    {D A : Finset I} (hA : ReadoutCopyOutside A (eval gs))
    (hD : historyForward (P.steps u) ⊆ region D) :
    ReadoutCopyOutside (D ∪ A) (P.operator u) := by
  obtain ⟨M, hM, heq⟩ := evalHistory_factor (P.steps u)
  rw [P.steps_schedule] at heq
  change ReadoutCopyOutside (D ∪ A) (evalHistory (P.steps u))
  rw [heq]
  exact readoutCopyOutside_mul (readoutCopyOutside_of_supported hM hD) hA

/-- For a fixed located pattern, a column set closed under the
scheduled gates certifies the footprint for *every* internal record.
A shared gate touching a dirty port must be entirely covered. -/
theorem nativeTerminal_forward_subset {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K) (u : P.Outcome) {D : Finset I}
    (hm : ∀ i, P.marked i = true → (gs[i]).ports ⊆ region D)
    (hc : ∀ g ∈ gs, Disjoint (region D) g.ports ∨ g.ports ⊆ region D) :
    historyForward (P.steps u) ⊆ region D := by
  apply historyForward_subset_of_closed
  · intro t ht
    obtain ⟨i, hi, hp⟩ := (P.steps_faultPorts u t).mp ht
    exact hm i hi hp
  · simpa only [P.steps_schedule] using hc

/-- For ideal gates that copy *all* computational-basis symbols,
entangling phases can spread phase support, but cannot relay altered
symbols to a clean port. It is therefore enough to bound the original
marked ports, even when the ideal phase gates cross columns. -/
theorem terminalHistory_copy_of_faultPorts (steps : List (Step X)) {D : Finset I}
    (hg : ∀ g ∈ steps.map Step.gate, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hf : faultPorts steps ⊆ region D) :
    ReadoutCopyOutside D (evalHistory steps) := by
  induction steps with
  | nil =>
    exact readoutCopyOutside_mono (empty_subset D) readoutCopyOutside_one
  | cons step rest ih =>
    have hr : ∀ g ∈ rest.map Step.gate, ReadoutCopyOutside (∅ : Finset I) g.op :=
      fun g h => hg g (List.mem_cons_of_mem _ h)
    cases step with
    | ideal g =>
      have hs := readoutCopyOutside_mul (ih hr hf) (hg g List.mem_cons_self)
      simpa only [evalHistory, Step.op, union_empty] using hs
    | replaced g F hF =>
      have hrest : faultPorts rest ⊆ region D := subset_union_right.trans hf
      have hhead : g.ports ⊆ region D := subset_union_left.trans hf
      have hs := readoutCopyOutside_mul (ih hr hrest)
        (readoutCopyOutside_of_supported hF hhead)
      simpa only [evalHistory, Step.op, union_self] using hs

/-- A fully summed native replacement pattern, followed by a correlated
classical report kernel, implements exact destructive logical readout
whenever its addressed support lies within the decoding radius. No
completeness or copy hypothesis is imposed separately on each outcome. -/
theorem nativeTerminal_eq_ideal {R : Type} {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (k : PairReportKernel (p := p) E)
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hf : ∀ u, faultPorts (P.steps u) ⊆ region D)
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k
      (applyReadoutResponse (fun u => P.operator u * readoutCode α hα d) ψ) q =
      idealOutput (fun r => ψ (r, q)) := by
  apply decodedReferenceBlock_eq_ideal_of_support
  · intro u raw report hk v hv
    apply readoutCopyOutside_report_support α hi hα hd hcard k _ _ hk v hv
    exact terminalHistory_copy_of_faultPorts (P.steps u)
      (by simpa only [P.steps_schedule] using hg) (hf u)
  · exact readoutBasisComplete_of_encoded_kraus _ (readoutCode_isometry α hi hα hd)
      P.operator P.operator_complete

/-- Charge original marked locations once, then project their physical
ports to paired report columns. Idle locations are not erased. -/
def terminalMarkedColumns {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K) : Finset I :=
  (univ.filter fun i => P.marked i = true).biUnion fun i => (gs[i]).ports.image Prod.snd

theorem nativeTerminal_marked_ports {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (i : Fin gs.length) (hi : P.marked i = true) :
    (gs[i]).ports ⊆ region (terminalMarkedColumns P) := by
  intro t ht
  apply (mem_region _ _).mpr
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, mem_image_of_mem _ ht⟩

/-- A schedule whose locations are each confined to one column is
closed under every union of whole columns. -/
theorem terminalColumns_closed {gs : List (Gate X)}
    (hport : ∀ g ∈ gs, ∃ i, g.ports ⊆ region ({i} : Finset I)) (D : Finset I) :
    ∀ g ∈ gs, Disjoint (region D) g.ports ∨ g.ports ⊆ region D := by
  intro g hg
  obtain ⟨i, hi⟩ := hport g hg
  by_cases hd : i ∈ D
  · exact Or.inr (hi.trans (region_mono (singleton_subset_iff.mpr hd)))
  · left
    rw [Finset.disjoint_left]
    intro t ht ht'
    have hti : t.2 = i := mem_singleton.mp ((mem_region _ _).mp (hi ht'))
    exact hd (hti ▸ (mem_region _ _).mp ht)

/-- With one column per addressed location, even a shared two-wire
fault consumes at most one column. Duplicate or idle addresses do
not inflate the support cardinality. -/
theorem terminalMarkedColumns_card_le {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (hport : ∀ g ∈ gs, ∃ i, g.ports ⊆ region ({i} : Finset I)) :
    (terminalMarkedColumns P).card ≤ (univ.filter fun i => P.marked i = true).card := by
  unfold terminalMarkedColumns
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ i ∈ univ.filter (fun j => P.marked j = true), 1 := by
      apply sum_le_sum
      intro i _
      obtain ⟨j, hj⟩ := hport gs[i] (List.getElem_mem i.isLt)
      have hs : (gs[i]).ports.image Prod.snd ⊆ {j} := by
        rintro _ ht
        obtain ⟨t, hpt, rfl⟩ := mem_image.mp ht
        exact (mem_region _ _).mp (hj hpt)
      simpa only [card_singleton] using card_le_card hs
    _ = _ := by simp

/-- In the column-local native schedule no extra influence premise
is needed. The physical mark count and later classical report error
count alone certify the exact logical/reference instrument. -/
theorem columnLocalTerminal_eq_ideal {R : Type} {gs : List (Gate X)}
    {K : Fin gs.length → Type} [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {E : Finset I}
    (k : PairReportKernel (p := p) E)
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hport : ∀ g ∈ gs, ∃ i, g.ports ⊆ region ({i} : Finset I))
    (hb : 2 * ((univ.filter fun i => P.marked i = true).card + E.card) ≤
      Fintype.card I - (d + 1))
    (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k
      (applyReadoutResponse (fun u => P.operator u * readoutCode α hα d) ψ) q =
      idealOutput (fun r => ψ (r, q)) := by
  apply nativeTerminal_eq_ideal P α hi hα hd (D := terminalMarkedColumns P) k hg
  · intro u t ht
    obtain ⟨i, hi, hp⟩ := (P.steps_faultPorts u t).mp ht
    exact nativeTerminal_marked_ports P i hi hp
  · exact (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add_right (terminalMarkedColumns_card_le P hport) _))).trans hb

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
