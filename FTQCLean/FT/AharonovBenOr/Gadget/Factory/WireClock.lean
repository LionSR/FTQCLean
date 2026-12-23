/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.Schedule

/-!
# Physical wire lifetimes on the native factory schedule

An occurrence is a position in the actual native list. Wire names are
physical: swaps change values but do not rename their data ports. The
live sets come from initialization and measurement in the prefix.
-/

namespace FTQCLean.AharonovBenOr.FactoryWireClock

open PreparedFactory.Schedule (Step)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

/-- The complete finite set of addressable quantum wires. The external
reference is carried by the branch maps and has no clocked fault port. -/
inductive Wire (I : Type) [Fintype I] where
  | word (block : Fin 5) (i : I)
  | preliminary (lane : I) (site : PrivateRejectionFlags.CompilerSite I p)
  | paired (lane : I) (site : PairedReplacement.LaneSite I p)
  | scratch (i : I)
  deriving DecidableEq, Fintype

/-- The paired flag occupies its own site in each compiled lane. -/
def pairedFlag (i : I) : Wire p I := .paired i (PrivateRejectionFlags.flagSite p)

/-- The original probe inputs to the final private copy circuit. -/
def pairedSource (s : Bool × I) : Wire p I :=
  .word (if s.1 then 2 else 1) s.2

/-- A fresh physical wire allocated by the operation. The raw copy
target and its later compiler raw address are the same wire. -/
def birth : Step I p → Option (Wire p I)
  | .initializeResource b i | .initializeSeed b i => some (.word b i)
  | .initializePreCopy j i => some (.preliminary j (.raw (some i)))
  | .initializePreWorkspace j s => some (.preliminary j s)
  | .initializeFinalCopy j i => some (.paired j (.raw (some i)))
  | .initializeFinalWorkspace j s => some (.paired j s)
  | .initializeSwapScratch i => some (.scratch i)
  | _ => none

/-- A measured flag leaves the quantum live set. The report remains in
the classical output and does not acquire further quantum wait slots. -/
def retirement : Step I p → Option (Wire p I)
  | .flagReadout i => some (pairedFlag p i)
  | _ => none

def couplingPort (i : I) : FlaggedCoupling.Port → Wire p I
  | .data => .word 0 i
  | .target => .word 2 i
  | .reject => .preliminary i (PrivateRejectionFlags.flagSite p)

def selectionPort : ElementarySwap.Site I → Wire p I
  | (i, some .data) => .word 0 i
  | (i, some .target) => .word 4 i
  | (i, some .reject) => pairedFlag p i
  | (i, none) => .scratch i

/-- Native addresses from the gate itself, including both copy ports
and the separate flag and scratch wires. -/
noncomputable def ports : Step I p → Finset (Wire p I)
  | .initializeResource b i | .initializeSeed b i | .seedFourier b i => {.word b i}
  | .fill b g => g.addressed.ports.image (.word b)
  | .head .sum12 i => {.word 0 i, .word 1 i}
  | .head .sum34 i => {.word 2 i, .word 3 i}
  | .head .firstFourier i | .inverseFourier i | .selectedIdle i => {.word 0 i}
  | .head .thirdFourier i => {.word 2 i}
  | .initializePreCopy j i => {.preliminary j (.raw (some i))}
  | .preliminaryCopy j i => {.word 3 i, .preliminary j (.raw (some i))}
  | .initializePreWorkspace j s => {.preliminary j s}
  | .prePredicate j g => g.addressed.ports.image (.preliminary j)
  | .coupling j g => (g.addressed p).ports.image (couplingPort p j)
  | .initializeFinalCopy j i => {.paired j (.raw (some i))}
  | .finalCopy j i => {pairedSource p i, .paired j (.raw (some i))}
  | .initializeFinalWorkspace j s => {.paired j s}
  | .finalPredicate j g => g.addressed.ports.image (.paired j)
  | .initializeSwapScratch i => {.scratch i}
  | .swap g => g.ports.image (selectionPort p)
  | .flagReadout i => {pairedFlag p i}

/-- Phase labels are separate from coverage decisions. -/
inductive Phase where
  | preparation | forward | preliminaryAllocation | preliminaryCopy | preliminaryArithmetic
  | coupling | inverse | pairedAllocation | pairedCopy | pairedArithmetic | scratchAllocation
  | selection | selectedDelay | readout
  deriving DecidableEq

def phase : Step I p → Phase
  | .initializeResource .. | .initializeSeed .. | .seedFourier .. | .fill .. => .preparation
  | .head .. => .forward
  | .initializePreCopy .. | .initializePreWorkspace .. => .preliminaryAllocation
  | .preliminaryCopy .. => .preliminaryCopy
  | .prePredicate .. => .preliminaryArithmetic
  | .coupling .. => .coupling
  | .inverseFourier .. => .inverse
  | .initializeFinalCopy .. | .initializeFinalWorkspace .. => .pairedAllocation
  | .finalCopy .. => .pairedCopy
  | .finalPredicate .. => .pairedArithmetic
  | .initializeSwapScratch .. => .scratchAllocation
  | .swap .. => .selection
  | .selectedIdle .. => .selectedDelay
  | .flagReadout .. => .readout

def allocated (xs : List (Step I p)) : Finset (Wire p I) := (xs.filterMap (birth p)).toFinset
def retired (xs : List (Step I p)) : Finset (Wire p I) := (xs.filterMap (retirement p)).toFinset

def live (xs : List (Step I p)) : Finset (Wire p I) := allocated p xs \ retired p xs

theorem mem_allocated {xs : List (Step I p)} {w : Wire p I} :
    w ∈ allocated p xs ↔ ∃ g ∈ xs, birth p g = some w := by
  simp [allocated, List.mem_filterMap]

theorem mem_retired {xs : List (Step I p)} {w : Wire p I} :
    w ∈ retired p xs ↔ ∃ g ∈ xs, retirement p g = some w := by
  simp [retired, List.mem_filterMap]

theorem allocated_append (xs ys : List (Step I p)) :
    allocated p (xs ++ ys) = allocated p xs ∪ allocated p ys := by
  simp [allocated, List.filterMap_append, List.toFinset_append]

theorem retired_append (xs ys : List (Step I p)) :
    retired p (xs ++ ys) = retired p xs ∪ retired p ys := by
  simp [retired, List.filterMap_append, List.toFinset_append]

theorem live_snoc (xs : List (Step I p)) (g : Step I p) :
    live p (xs ++ [g]) = (allocated p xs ∪ (birth p g).toFinset) \
      (retired p xs ∪ (retirement p g).toFinset) := by
  rw [live, allocated_append, retired_append]
  cases hb : birth p g <;> cases hr : retirement p g <;> simp [allocated, retired, hb, hr]

theorem no_retirement_of_mem {xs : List (Step I p)} {w : Wire p I}
    (hw : ∀ i, w ≠ pairedFlag p i) : w ∉ retired p xs := by
  rintro h
  obtain ⟨g, _, hg⟩ := (mem_retired p).mp h
  cases g <;> simp only [retirement, reduceCtorEq, Option.some.injEq] at hg
  exact hw _ hg.symm

/-- A schedule index includes duplicate gate labels at distinct times. -/
abbrev Occurrence (xs : List (Step I p)) := Fin xs.length

def operation {xs : List (Step I p)} (t : Occurrence p xs) : Step I p := xs[t.val]
def before {xs : List (Step I p)} (t : Occurrence p xs) : List (Step I p) := xs.take t.val
def through {xs : List (Step I p)} (t : Occurrence p xs) : List (Step I p) := xs.take (t.val + 1)

theorem through_eq {xs : List (Step I p)} (t : Occurrence p xs) :
    through p t = before p t ++ [operation p t] :=
  List.take_succ_eq_append_getElem t.isLt

/-- A quantum wait is scheduled after the active operation on a site
still live and outside that operation's ports. -/
def IsWait {xs : List (Step I p)} (t : Occurrence p xs) (w : Wire p I) : Prop :=
  w ∈ live p (through p t) ∧ w ∉ ports p (operation p t)

/-- Distinct physical cases at a native occurrence. A touched absent
wire is recorded separately so that classification by itself never
assumes that a declared gate has valid live ports. -/
inductive SiteClass where
  | initializer | readout | activeGate | wait | alreadyRead | absent | unavailablePort
  deriving DecidableEq

noncomputable def classify {xs : List (Step I p)} (t : Occurrence p xs)
    (w : Wire p I) : SiteClass :=
  let g := operation p t
  if birth p g = some w then .initializer
  else if retirement p g = some w then
    if w ∈ live p (before p t) then .readout else .unavailablePort
  else if w ∈ ports p g then
    if w ∈ live p (before p t) then .activeGate else .unavailablePort
  else if w ∈ live p (through p t) then .wait
  else if w ∈ retired p (through p t) then .alreadyRead
  else .absent

theorem birth_mem_ports {g : Step I p} {w : Wire p I} (h : birth p g = some w) :
    w ∈ ports p g := by
  cases g <;> simp_all [birth, ports]

theorem retirement_mem_ports {g : Step I p} {w : Wire p I}
    (h : retirement p g = some w) : w ∈ ports p g := by
  cases g <;> simp_all [retirement, ports]

/-- A site disjoint from the current operation has the same
quantum lifetime status on both sides of that occurrence. -/
theorem live_through_iff_of_disjoint {xs : List (Step I p)} (t : Occurrence p xs)
    (w : Wire p I) (h : w ∉ ports p (operation p t)) :
    w ∈ live p (through p t) ↔ w ∈ live p (before p t) := by
  have hb : birth p (operation p t) ≠ some w := fun h' => h (birth_mem_ports p h')
  have hr : retirement p (operation p t) ≠ some w := fun h' => h (retirement_mem_ports p h')
  rw [through_eq, live_snoc, live]
  simp [hb, hr]

theorem classify_wait_iff {xs : List (Step I p)} (t : Occurrence p xs) (w : Wire p I) :
    classify p t w = .wait ↔ IsWait p t w := by
  by_cases hp : w ∈ ports p (operation p t)
  · by_cases hb : birth p (operation p t) = some w <;>
      by_cases hr : retirement p (operation p t) = some w <;>
      by_cases h : w ∈ live p (before p t) <;> simp [classify, IsWait, hp, hb, hr, h]
  · have hb : birth p (operation p t) ≠ some w := fun h => hp (birth_mem_ports p h)
    have hr : retirement p (operation p t) ≠ some w := fun h => hp (retirement_mem_ports p h)
    by_cases h : w ∈ live p (through p t)
    · simp [classify, IsWait, hp, hb, hr, h]
    · by_cases hr' : w ∈ retired p (through p t) <;> simp [classify, IsWait, hp, hb, hr, h, hr']

/-- A contiguous schedule slice provides position-preserving maps,
not just membership of a gate label. -/
structure Slice (xs body : List (Step I p)) where
  prior : List (Step I p)
  suffix : List (Step I p)
  split : xs = prior ++ body ++ suffix

def Slice.at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : Occurrence p xs :=
  ⟨s.prior.length + t.val, by
    have ht := t.isLt
    have hs := congrArg List.length s.split
    simp only [List.length_append] at hs
    omega⟩

theorem Slice.at_injective {xs body : List (Step I p)} (s : Slice p xs body) :
    Function.Injective (s.at p) := by
  intro t u h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change s.prior.length + t.val = s.prior.length + u.val at h'
  omega

/-- Membership is determined by the position, even when two gates
carry the same label. -/
def Slice.Contains {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p xs) : Prop :=
  s.prior.length ≤ t.val ∧ t.val < s.prior.length + body.length

theorem Slice.at_exists {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p xs) (h : s.Contains p t) : ∃ j, s.at p j = t := by
  obtain ⟨hl, hr⟩ := h
  refine ⟨⟨t.val - s.prior.length, by omega⟩, Fin.ext ?_⟩
  exact Nat.add_sub_of_le hl

/-- Gates with no allocation or readout preserve the incoming live
inventory at every internal prefix. -/
theorem live_append_quiet (prior body : List (Step I p)) (n : ℕ)
    (hb : ∀ g ∈ body, birth p g = none)
    (hr : ∀ g ∈ body, retirement p g = none) :
    live p (prior ++ body.take n) = live p prior := by
  have h₁ : allocated p (body.take n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨g, hg, he⟩ := (mem_allocated p).mp hw
    rw [hb g (List.mem_of_mem_take hg)] at he
    cases he
  have h₂ : retired p (body.take n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨g, hg, he⟩ := (mem_retired p).mp hw
    rw [hr g (List.mem_of_mem_take hg)] at he
    cases he
  simp only [live, allocated_append, retired_append, h₁, h₂, Finset.union_empty]

theorem Slice.operation_at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : operation p (s.at p t) = operation p t := by
  have h := congrArg (fun ys : List (Step I p) => ys[s.prior.length + t.val]?) s.split
  have ht := t.isLt
  rw [List.getElem?_append_left (by simp [ht]), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem ht] at h
  change xs[(s.at p t).val]? = some body[t.val] at h
  rw [List.getElem?_eq_getElem (s.at p t).isLt] at h
  exact Option.some.inj h

theorem Slice.before_at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : before p (s.at p t) = s.prior ++ before p t := by
  unfold before
  change xs.take (s.prior.length + t.val) = _
  calc
    xs.take (s.prior.length + t.val) =
        (s.prior ++ body ++ s.suffix).take (s.prior.length + t.val) :=
      congrArg (List.take (s.prior.length + t.val)) s.split
    _ = _ := by
      rw [List.take_append_of_le_length (by simp [Nat.le_of_lt t.isLt]), List.take_append]
      simp

theorem Slice.through_at {xs body : List (Step I p)} (s : Slice p xs body)
    (t : Occurrence p body) : through p (s.at p t) = s.prior ++ through p t := by
  rw [through_eq, s.before_at, s.operation_at, List.append_assoc, ← through_eq]

end FTQCLean.AharonovBenOr.FactoryWireClock
