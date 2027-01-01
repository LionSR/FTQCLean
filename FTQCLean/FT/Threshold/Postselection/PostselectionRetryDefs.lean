/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Noise.CorrelatedFactory

/-!
# Definitions of local retry slots

The definitions that the statement of `FTQCLean.RetrySlots.isLocalStochastic_delivered` uses,
kept apart from the proofs in `FTQCLean.FT.Threshold.Postselection.PostselectionRetry` so that a
reader can check the statement in `comparator/FTQCComparator/Postselection/Challenge.lean` against
this file (and `FTQCLean.FaultRecordLaw` in `FTQCLean.FT.Threshold.Noise.CorrelatedFactory`) alone.

## Main definitions

* `FTQCLean.RetrySlots`: slots that retry on their own, with `m + 1` attempts in pairwise
  disjoint regions and rejections read off a shared record.
* `FTQCLean.RetrySlots.Delivers`: slot `i` delivers its first accepted attempt, or its last.
* `FTQCLean.RetrySlots.Certifies`: every rejection on a branch of positive probability has a
  physical witness in its own attempt.
* `FTQCLean.RetrySlots.delivered`, `FTQCLean.RetrySlots.deliveredJoint`: the delivered fault
  set and its joint law with the record.
-/

open Finset

namespace FTQCLean

/-- Slots that retry on their own: `m + 1` attempts per slot in pairwise disjoint regions,
virtual locations embedded in every attempt, and rejections read off a shared record. -/
structure RetrySlots (Loc Ω X K : Type*) (m : ℕ) where
  /-- The slot of a virtual location. -/
  slot : X → K
  /-- The physical region of attempt `j` of slot `i`. -/
  region : K → Fin (m + 1) → Finset Loc
  /-- Regions of different attempts, in the same or in different slots, are disjoint. -/
  separate : ∀ i j i' j', (i, j) ≠ (i', j') → Disjoint (region i j) (region i' j')
  /-- The physical location of a virtual location in attempt `j`. -/
  emb : X → Fin (m + 1) → Loc
  emb_mem : ∀ v j, emb v j ∈ region (slot v) j
  /-- Distinct virtual locations of a slot sit at distinct physical locations. -/
  emb_inj : ∀ v v' j, slot v = slot v' → emb v j = emb v' j → v = v'
  /-- The record rejects attempt `j` of slot `i`. -/
  reject : K → Fin (m + 1) → Ω → Prop
  /-- The physical witnesses of a rejection. -/
  rejectWitness : K → Fin (m + 1) → Finset (Finset Loc)
  rejectFits : ∀ i j S, S ∈ rejectWitness i j → S ⊆ region i j

namespace RetrySlots

variable {Loc Ω X K : Type*} {m : ℕ}
variable (c : RetrySlots Loc Ω X K m)

/-- Slot `i` delivers attempt `j`: all earlier attempts are rejected, and `j` is accepted or is
the last attempt. -/
def Delivers (i : K) (j : Fin (m + 1)) (o : Ω) : Prop :=
  (∀ j' < j, c.reject i j' o) ∧ (¬ c.reject i j o ∨ j = Fin.last m)

/-- Every positive branch has a physical witness for every rejection. -/
def Certifies [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (a : FaultRecordLaw Loc Ω) : Prop :=
  ∀ F o i j, 0 < a.joint F o → c.reject i j o → ∃ S ∈ c.rejectWitness i j, S ⊆ F

variable [Fintype X]

/-- The delivered fault set: the virtual locations faulty in the delivered attempt. -/
noncomputable def delivered (F : Finset Loc) (o : Ω) : Finset X := by
  classical
  exact univ.filter fun v => ∃ j, c.Delivers (c.slot v) j o ∧ c.emb v j ∈ F

variable [Fintype Loc] [DecidableEq Loc] [Fintype Ω]

/-- The joint law of the delivered faults and the record. -/
noncomputable def deliveredJoint (a : FaultRecordLaw Loc Ω) (D : Finset X) (o : Ω) : ℝ := by
  classical
  exact ∑ F with c.delivered F o = D, a.joint F o

end RetrySlots

end FTQCLean
