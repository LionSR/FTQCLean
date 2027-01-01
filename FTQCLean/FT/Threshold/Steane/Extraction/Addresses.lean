/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Extraction.Gates

/-! # Physical addresses with signed extraction, wait or verifier labels -/

open Finset Steane713.Ancilla Steane713.Syndrome.WaitHistory

namespace Steane713.Syndrome.Extraction

inductive Address
  | extraction (pin : Pin) (bank : Bool) (j : Wire)
  | wait (clock : Clock) (j : Wire)
  | verifier (bank : Bool) (j : Wire)
  deriving DecidableEq

def Address.site : Address → Layout.Site
  | .extraction t b j => t.site b j
  | .wait k j => k.site j
  | .verifier b j => .factory b (.check (.readOrWait j true))

/-- Pick one label witnessing each represented site. Either factor of a pair
can charge the enabled address; the inverse uses its data factor. -/
def address : Layout.Site → Option Address
  | .factory b (.check (.readOrWait j true)) => some (.verifier b j)
  | .factory .. => none
  | .factoryWait k j => some (.wait (.factory k) j)
  | .convert .data j => some (.wait .convert j)
  | .disabledWait .data j => some (.wait .disabled j)
  | .read .data j => some (.wait .read j)
  | .convert (.candidate b) j => some (.extraction .convert b j)
  | .disabledWait (.candidate b) j => some (.extraction .disabled b j)
  | .read (.candidate b) j => some (.extraction .readout b j)
  | .enabled j => some (.extraction .gateData false j)
  | .enabledSpareWait j => some (.extraction .spare false j)

private theorem returned (s : Layout.Site) : (address s).map Address.site =
    if (address s).isSome then some s else none := by
  cases s with
  | factory b q =>
    cases q with
    | encode => rfl
    | check q => cases q with
      | readOrWait j v => cases v <;> rfl
      | gate | wait => rfl
  | factoryWait | enabled | enabledSpareWait => rfl
  | convert t j | disabledWait t j | read t j => cases t <;> rfl

def covered : Finset Layout.Site := univ.filter fun s => (address s).isSome

private def isNew (s : Layout.Site) : Bool := match address s with
  | some (.extraction ..) => true
  | _ => false

def newAddresses : Finset Layout.Site := univ.filter fun s => isNew s = true

theorem coverage (s : Layout.Site) : s ∈ covered ↔ ∃ t : Address, t.site = s := by
  simp only [covered, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨t,eq⟩ := Option.isSome_iff_exists.mp h
    have r := returned s
    rw [eq] at r
    exact ⟨t,Option.some.inj r⟩
  · rintro ⟨t,rfl⟩
    cases t with
    | verifier => rfl
    | wait k j => cases k <;> rfl
    | extraction t b j => cases t <;> rfl

/-- The two factories contribute fourteen covered verifier readouts and
468 other factory sites, which have no internal fault label in this model. -/
theorem address_counts : newAddresses.card = 56 ∧ covered.card = 224 ∧
    (univ \ covered).card = 468 := by
  have counts : newAddresses.card = 56 ∧ covered.card = 224 := by decide +kernel
  refine ⟨counts.1, counts.2, ?_⟩
  rw [card_sdiff_of_subset (subset_univ covered), card_univ, Layout.location_count, counts.2]

end Steane713.Syndrome.Extraction
