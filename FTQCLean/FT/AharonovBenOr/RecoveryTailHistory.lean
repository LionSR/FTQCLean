/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedFaultHistory
import FTQCLean.FT.AharonovBenOr.RecoveryWeylSet

/-!
# An arbitrary fault set in the actual compiled recovery tail

The schedule includes the private report and conditional exchange
gates and an explicit list of final waits. The charged set is the image
of the original marked physical ports on data coordinates.
-/

open Matrix
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Ports" => PrivateReports.Site I p
local notation "TailGate" => Gate (fun _ : Ports => ZMod p)

/-- Physical tail gates followed by the explicitly scheduled waits. -/
noncomputable def tailWithWaits (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) : List TailGate :=
  tailGates C q order ++ waits.map waitGate

private theorem eval_waits (waits : List Ports) :
    eval (waits.map waitGate) = 1 := by
  induction waits with
  | nil => rfl
  | cons s rest ih => simp only [List.map_cons, eval, waitGate, Matrix.mul_one, ih]

theorem eval_tailWithWaits (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) :
    eval (tailWithWaits C q order waits) = eval (tailGates C q order) := by
  rw [tailWithWaits, eval_append, eval_waits, Matrix.one_mul]

/-- Each addressed gate of this concrete tail has all ports in one lane,
including conditional swaps and the added wait positions. -/
theorem tailWithWaits_ports (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) (g : TailGate)
    (hg : g ∈ tailWithWaits C q order waits) :
    ∃ i : I, g.ports ⊆ PrivateReports.laneSites i := by
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, _, hi⟩ := PrivateReports.reportAndUse_lane C q order hu
    exact ⟨i, hi⟩
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    exact ⟨s.1, Finset.singleton_subset_iff.mpr
      ((PrivateReports.mem_laneSites s.1 s).mpr rfl)⟩

/-- A marked chronological replacement history of the real tail. -/
structure TailHistory (C : LinearCode (ZMod p) I) (q : ℕ)
    (order : List I) (waits : List Ports) where
  steps : List (Step (fun _ : Ports => ZMod p))
  schedule_eq : steps.map Step.gate = tailWithWaits C q order waits

/-- Distinct coordinates of the marked locations. Several replacements
in the same lane contribute only one coordinate. -/
def TailHistory.coordinates {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports} (H : TailHistory C q order waits) : Finset I :=
  (faultPorts H.steps).image Prod.fst

private theorem laneRegion_closed (D : Finset I) (g : TailGate)
    (h : ∃ i : I, g.ports ⊆ PrivateReports.laneSites i) :
    Disjoint (laneRegion D) g.ports ∨ g.ports ⊆ laneRegion D := by
  obtain ⟨i, hi⟩ := h
  by_cases hb : i ∈ D
  · right
    intro s hs
    have hsi := (PrivateReports.mem_laneSites i s).mp (hi hs)
    exact (mem_laneRegion D s).mpr (hsi.symm ▸ hb)
  · left
    exact Finset.disjoint_left.mpr fun s hs hg =>
      hb (((PrivateReports.mem_laneSites i s).mp (hi hg)) ▸ (mem_laneRegion D s).mp hs)

/-- Arbitrarily many marked replacements in the concrete compiled
tail are one joint factor confined to their original union of lanes. -/
theorem TailHistory.factor {C : LinearCode (ZMod p) I} {q : ℕ}
    {order : List I} {waits : List Ports} (H : TailHistory C q order waits) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion H.coordinates),
      evalHistory H.steps = E * eval (tailGates C q order) := by
  obtain ⟨E, hE, hEq⟩ := evalHistory_factor H.steps
  have hF : faultPorts H.steps ⊆ laneRegion H.coordinates := by
    intro s hs
    exact (mem_laneRegion _ _).mpr (Finset.mem_image_of_mem _ hs)
  have hclosed (g : TailGate) (hg : g ∈ H.steps.map Step.gate) :
      Disjoint (laneRegion H.coordinates) g.ports ∨ g.ports ⊆ laneRegion H.coordinates :=
    laneRegion_closed _ g (tailWithWaits_ports C q order waits g (H.schedule_eq ▸ hg))
  exact ⟨E, ManyBody.supportedOperators_mono (historyForward_subset_of_closed _ hF hclosed) hE,
    by rwa [H.schedule_eq, eval_tailWithWaits] at hEq⟩

/-- At the ordinary dit radius before the tail, simultaneous tail faults
give a Weyl span on the union of their data coordinates on every actual
raw branch. The ket remains unnormalized throughout. -/
theorem TailHistory.recovered {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (e b : W) (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × C → ℂ) (raw : Raw I p) :
    selectRaw raw (runTail C s.visits e b ψ (evalHistory H.steps)) ∈
      weylSetSpan H.coordinates (extendCode C ψ) := by
  obtain ⟨E, hE, hEq⟩ := H.factor
  apply selectRaw_weylSetSpan
  rw [hEq, runTail_mul, runTail_ideal C q s.visits s.visits_nodup s.all_visits s.order
    s.order_nodup s.all_lanes e b he hd ψ]
  have hw := outputAction_union ∅ H.coordinates E hE (extendCode C ψ) _
    (dataSpectator_mem_empty (extendCode C ψ) (idealSpectator C q e b))
  rwa [Finset.empty_union] at hw

end FTQCLean.AharonovBenOr.RecoveryFaultSets
