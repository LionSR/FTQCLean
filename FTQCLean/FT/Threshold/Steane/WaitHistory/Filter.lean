/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.WaitHistory.Instrument

/-!
# Residual support at a shared EC

Data waits, coupling faults and candidate faults can change the data or a report.
On arbitrary input the syndrome representative at the exit is supported on the
affected columns if there is at most one such column. With at most one column in
the union of incoming error and waits, the actual output satisfies that bound.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

def EC.columns (h : EC) : Finset Wire := univ.filter fun j =>
  ∃ p a, (∃ k, j ∈ (pauli ((h p a).waits k)).support) ∨
    ∃ t b, j ∈ (pauli ((h p a).labels t b)).support

theorem EC.mem_columns (h : EC) (j : Wire) : j ∈ h.columns ↔
    ∃ p a, (∃ k, j ∈ (pauli ((h p a).waits k)).support) ∨
      ∃ t b, j ∈ (pauli ((h p a).labels t b)).support := by simp [EC.columns]

def atWire (P : Pauli Wire) (j : Wire) : F2 × F2 := (P.x j,P.z j)

private theorem clock_quiet {w : Waits} {j : Wire} (quiet : ∀ k, j ∉ (pauli (w k)).support)
    (cs : List Clock) (P : Pauli Wire) : atWire (accumulate w cs P) j = atWire P j := by
  induction cs generalizing P with
  | nil => rfl
  | cons k ks ih =>
    have hz := quiet k
    simp only [GenPauli.mem_support, not_or, not_not] at hz
    change atWire (accumulate w ks (pauli (w k) * P)) j = _
    rw [ih]
    simp [atWire, hz.1, hz.2]

private theorem added_quiet (f : Extraction.Labels) (a : Axis) (b : Bool) (j : Wire)
    (clean : ∀ t, j ∉ (pauli (f t b)).support) :
    atWire (Extraction.dataWord f a b) j = 0 ∧ (Extraction.measuredWord f a b).x j = 0 := by
  have x t : (pauli (f t b)).x j = 0 := by
    have h := clean t
    simp only [GenPauli.mem_support, not_or, not_not] at h
    exact h.1
  have z t : (pauli (f t b)).z j = 0 := by
    have h := clean t
    simp only [GenPauli.mem_support, not_or, not_not] at h
    exact h.2
  cases a <;> cases b <;>
    simp [Extraction.dataWord, Extraction.measuredWord, Extraction.inBasis,
      Extraction.propagatedData, Extraction.pre, Extraction.post, Extraction.candidateWord,
      atWire, Extraction.Labels.operator, Extraction.signed, Pauli.transversalHFun, x, z]

private theorem half_quiet (c : Check) (a : Axis) {j : Wire}
    (quiet : ∀ k, j ∉ (pauli (c.waits k)).support)
    (clean : ∀ t, j ∉ (pauli (c.labels t c.backup)).support) (P : Pauli Wire) :
    c.word a P j = component a P.x P.z j ∧ atWire (c.exiting a P) j = atWire P j := by
  let h := c.toHalf
  have seen : atWire (h.seen P) j = atWire P j := clock_quiet quiet _ P
  have proj : component a (h.seen P).x (h.seen P).z j = component a P.x P.z j := by
    have hx := congrArg (fun v : F2 × F2 => v.1) seen
    have hz := congrArg (fun v : F2 × F2 => v.2) seen
    cases a with
    | bit => exact hx
    | phase => exact hz
  cases eq : c.extraction with
  | none =>
    exact ⟨by simpa only [Check.word,eq] using proj, by
      simpa only [Check.exiting,eq,Half.out] using (clock_quiet quiet _ (h.seen P)).trans seen⟩
  | some f =>
    have loc := added_quiet f a h.backup j (by simpa only [Check.labels,eq,Option.getD_some]
      using clean)
    have dx := congrArg (fun v : F2 × F2 => v.1) loc.1
    have dz := congrArg (fun v : F2 × F2 => v.2) loc.1
    change (Extraction.dataWord f a h.backup).x j = 0 at dx
    change (Extraction.dataWord f a h.backup).z j = 0 at dz
    have unchanged : atWire (Extraction.dataWord f a h.backup * h.seen P) j =
        atWire (h.seen P) j := by simp [atWire, dx, dz]
    constructor
    · simp only [Check.word, eq, Extraction.observed, Pi.add_apply]
      change component a (h.seen P).x (h.seen P).z j + _ = _
      rw [show (Extraction.measuredWord f a c.backup).x j = 0 from loc.2, add_zero]
      exact proj
    · simpa only [Check.exiting, eq, Extraction.out] using
        (clock_quiet quiet _ _).trans (unchanged.trans seen)

private theorem round_quiet {h : Round} {j : Wire}
    (quiet : ∀ a k, j ∉ (pauli ((h a).waits k)).support)
    (clean : ∀ a t, j ∉ (pauli ((h a).labels t (h a).backup)).support) (P : Pauli Wire) :
    ((h.words P).1 j,(h.words P).2 j) = atWire P j ∧ atWire (h.out P) j = atWire P j := by
  obtain ⟨ba,bb⟩ := half_quiet (h .bit) .bit (quiet .bit) (clean .bit) P
  obtain ⟨za,zb⟩ := half_quiet (h .phase) .phase (quiet .phase) (clean .phase)
    ((h .bit).exiting .bit P)
  have second := congrArg (fun v : F2 × F2 => v.2) bb
  exact ⟨Prod.ext ba (za.trans second), zb.trans bb⟩

/-- Only the coupled bank can change the data or syndrome word. Its spare
still contributes to the measured amplitude in the physical branch. -/
def EC.activeColumns (h : EC) : Finset Wire := univ.filter fun j =>
  ∃ p a, (∃ k, j ∈ (pauli ((h p a).waits k)).support) ∨
    ∃ t, j ∈ (pauli ((h p a).labels t (h p a).backup)).support

theorem EC.active_subset (h : EC) : h.activeColumns ⊆ h.columns := by
  intro j hj
  obtain ⟨p,a,hit⟩ := (mem_filter.mp hj).2
  apply (h.mem_columns j).mpr
  refine ⟨p,a,hit.imp_right ?_⟩
  rintro ⟨t,ht⟩
  exact ⟨t,_,ht⟩

theorem EC.quiet_active {h : EC} {j : Wire} (hj : j ∉ h.activeColumns) (P : Pauli Wire) :
    ((h.picked P).1 j,(h.picked P).2 j) = atWire P j ∧
      atWire (h.beforeFrame P) j = atWire P j := by
  have q (p a k) : j ∉ (pauli ((h p a).waits k)).support := fun hk =>
    hj (mem_filter.mpr ⟨mem_univ _,p,a,Or.inl ⟨k,hk⟩⟩)
  have c (p a t) : j ∉ (pauli ((h p a).labels t (h p a).backup)).support := fun ht =>
    hj (mem_filter.mpr ⟨mem_univ _,p,a,Or.inr ⟨t,ht⟩⟩)
  obtain ⟨_,b₁⟩ := round_quiet (q .first) (c .first) P
  obtain ⟨a₂,b₂⟩ := round_quiet (q .middle) (c .middle) (h.middleIn P)
  obtain ⟨a₃,b₃⟩ := round_quiet (q .last) (c .last) (h.lastIn P)
  have prev := b₂.trans b₁
  refine ⟨?_, b₃.trans prev⟩
  dsimp only [EC.picked]
  split
  · exact a₂.trans b₁
  · exact a₃.trans prev

theorem EC.quiet {h : EC} {j : Wire} (hj : j ∉ h.columns) (P : Pauli Wire) :
    ((h.picked P).1 j,(h.picked P).2 j) = atWire P j ∧
      atWire (h.beforeFrame P) j = atWire P j := h.quiet_active (fun m => hj (h.active_subset m)) P

private theorem recover {x : Word} {S : Finset Wire} (hs : S.card ≤ 1)
    (zero : ∀ j ∉ S, x j = 0) : Hamming743.decoder (report x) = x := by
  apply Hamming743.isSyndromeDecoder_decoder
  apply (Finset.card_le_card (t := S) ?_).trans hs
  intro j hj
  by_contra out
  exact (mem_filter.mp hj).2 (zero j out)

private theorem correction_report (u x : Word) :
    report (-Hamming743.decoder (report u) + x) = report (x - u) := by
  change Hamming743.checkMatrix *ᵥ _ = Hamming743.checkMatrix *ᵥ _
  rw [mulVec_add, mulVec_neg, mulVec_sub]
  change -report (Hamming743.decoder (report u)) + report x = _
  change -report (Hamming743.decoder (report u)) + report x = report x - report u
  rw [report_decoder, sub_eq_add_neg, add_comm]

/-- Canonical representative used at a bad producer's retained output. -/
def canon (P : Pauli Wire) := representative (syndromeOf P)

private theorem filter_columns (S : Finset Wire) (P F : Pauli Wire) (W : Label)
    (quiet : ∀ j ∉ S, (W.1 j, W.2 j) = atWire P j ∧ atWire F j = atWire P j) :
    let Q := (representative (labelSector W))⁻¹ * F
    (S.card ≤ 1 → (canon Q).support ⊆ S) ∧ ((P.support ∪ S).card ≤ 1 → Q.support ⊆ S) := by
  dsimp only
  have qx (j : Wire) (hj : j ∉ S) : F.x j = W.1 j := by
    have eq := (quiet j hj).2.trans (quiet j hj).1.symm
    exact congrArg Prod.fst eq
  have qz (j : Wire) (hj : j ∉ S) : F.z j = W.2 j := by
    have eq := (quiet j hj).2.trans (quiet j hj).1.symm
    exact congrArg Prod.snd eq
  constructor
  · intro one
    have delta {x u : Word} (hz : ∀ j ∉ S, x j = u j) :
        Hamming743.decoder (report (-Hamming743.decoder (report u) + x)) = x - u := by
      rw [correction_report]
      exact recover one fun j hj => by simp [hz j hj]
    intro j hj
    by_contra out
    simp only [canon, representative, syndromeOf, xz, GenPauli.mul_x,
      GenPauli.mul_z, GenPauli.inv_x, GenPauli.inv_z, GenPauli.ofX_x, GenPauli.ofX_z,
      GenPauli.ofZ_x, GenPauli.ofZ_z, zero_add, add_zero, GenPauli.mem_support] at hj
    simp [delta qx, delta qz, qx j out, qz j out] at hj
  · intro one
    have zero (j : Wire) (hj : j ∉ P.support ∪ S) : W.1 j = 0 ∧ W.2 j = 0 := by
      obtain ⟨hp,hw⟩ := not_or.mp (fun hh => hj (mem_union.mpr hh))
      simp only [GenPauli.mem_support, not_or, not_not] at hp
      have eq := (quiet j hw).1
      exact ⟨(congrArg Prod.fst eq).trans hp.1, (congrArg Prod.snd eq).trans hp.2⟩
    have hx := recover one (x := W.1) fun j hj => (zero j hj).1
    have hz := recover one (x := W.2) fun j hj => (zero j hj).2
    intro j hj
    by_contra out
    simp [representative, xz, hx, hz, qx j out, qz j out,
      CharTwo.add_self_eq_zero] at hj

theorem EC.active_bounds (h : EC) (P : Pauli Wire) :
    (h.activeColumns.card ≤ 1 → (canon (h.out P)).support ⊆ h.activeColumns) ∧
    ((P.support ∪ h.activeColumns).card ≤ 1 → (h.out P).support ⊆ h.activeColumns) :=
  filter_columns h.activeColumns P (h.beforeFrame P) (h.picked P) (fun _ hj => h.quiet_active hj P)

theorem EC.canon_support (h : EC) (P : Pauli Wire) (one : h.columns.card ≤ 1) :
    (canon (h.out P)).support ⊆ h.columns :=
  (filter_columns h.columns P (h.beforeFrame P) (h.picked P) (fun _ hj => h.quiet hj P)).1 one

/-- A correctable input and local faults whose total column support is correctable
leaves errors only on affected columns. This also covers pristine input. -/
theorem EC.out_support (h : EC) (P : Pauli Wire) (one : (P.support ∪ h.columns).card ≤ 1) :
    (h.out P).support ⊆ h.columns :=
  (filter_columns h.columns P (h.beforeFrame P) (h.picked P) (fun _ hj => h.quiet hj P)).2 one

end Steane713.Syndrome.WaitHistory
