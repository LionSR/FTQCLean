/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NativeRecoveryLedger
import FTQCLean.FT.Threshold.RecordedRectangleReduction

/-!
# Owned native recovery locations and inherited local stochasticity

A rectangle owns occurrences, not ports. Its bad event is determined by
the actual four support unions, and is pushed forward from the original
fault draw together with the original instrument record.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

/-- Each child schedule is embedded in the physical clock, with a
unique owner for every included location. The local schedules may
have different types and may act on the same data coordinates. -/
structure OwnedRecovery {K : Type} (N : K → Type) (L I : Type) where
  tag : ∀ j, N j ↪ L
  separate : ∀ {j k}, j ≠ k → ∀ u v, tag j u ≠ tag k v
  footprint : (j : K) → N j → RecoveryMasks I
  inputDit : K → Finset I
  inputPhase : K → Finset I
  radiusDit : K → ℕ
  radiusPhase : K → ℕ

namespace OwnedRecovery

variable {K L I : Type} {N : K → Type} (R : OwnedRecovery N L I)
variable [DecidableEq L] [∀ j, Fintype (N j)]

/-- Restrict the single global draw to the actual local occurrence clock. -/
def draw (j : K) (F : Finset L) : Finset (N j) :=
  Finset.univ.filter fun t => R.tag j t ∈ F

@[simp]
theorem mem_draw {j : K} {F : Finset L} {t : N j} :
    t ∈ R.draw j F ↔ R.tag j t ∈ F := by
  simp [draw]

theorem draw_mono (j : K) {F G : Finset L} (h : F ⊆ G) :
    R.draw j F ⊆ R.draw j G :=
  fun _ ht => R.mem_draw.mpr (h (R.mem_draw.mp ht))

variable [DecidableEq I]

/-- The conservative bad predicate is the failure of the local
certificate, rather than a claim that every bad rectangle corrupts. -/
def Bad (j : K) (s : Finset (N j)) : Prop :=
  ¬ (RecoveryMasks.ofOccurrences (R.footprint j) s).Fits
    (R.inputDit j) (R.inputPhase j) (R.radiusDit j) (R.radiusPhase j)

instance badDecidable (j : K) (s : Finset (N j)) : Decidable (R.Bad j s) := by
  unfold Bad
  infer_instance

omit [DecidableEq L] [(j : K) → Fintype (N j)] in
theorem Bad.mono {j : K} {s t : Finset (N j)} (h : R.Bad j s) (hst : s ⊆ t) :
    R.Bad j t := by
  intro ht
  obtain ⟨hX, hT, hZ, hU⟩ := RecoveryMasks.ofOccurrences_mono (R.footprint j) hst
  exact h (ht.mono hX hT hZ hU)

variable [Fintype K]

/-- Badness depends on ownership and the draw, not on the measurement record. -/
def badParents (F : Finset L) : Finset K :=
  Finset.univ.filter fun j => R.Bad j (R.draw j F)

@[simp]
theorem mem_badParents {F : Finset L} {j : K} :
    j ∈ R.badParents F ↔ R.Bad j (R.draw j F) := by
  simp [badParents]

theorem badParents_mono {F G : Finset L} (h : F ⊆ G) :
    R.badParents F ⊆ R.badParents G :=
  fun j hj => R.mem_badParents.mpr ((R.mem_badParents.mp hj).mono R (R.draw_mono j h))

theorem good_of_not_mem_badParents {F : Finset L} {j : K}
    (hj : j ∉ R.badParents F) :
    R.draw j F ∈ RecoveryMasks.certifiedPatterns
      (R.footprint j) Finset.univ (R.inputDit j) (R.inputPhase j)
      (R.radiusDit j) (R.radiusPhase j) := by
  apply RecoveryMasks.mem_certifiedPatterns.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  exact not_not.mp fun h => hj (R.mem_badParents.mpr h)

variable [∀ j, DecidableEq (N j)]

/-- Enumerate only minimal failing subsets, not all supersets or
all subsets of a uniform cardinality. -/
def minimalBad (j : K) : Finset (Finset (N j)) :=
  Finset.univ.filter fun s => R.Bad j s ∧ ∀ t ∈ s.powerset.erase s, ¬ R.Bad j t

omit [DecidableEq L] [Fintype K] in
theorem mem_minimalBad {j : K} {s : Finset (N j)} :
    s ∈ R.minimalBad j ↔ R.Bad j s ∧ ∀ t ⊂ s, ¬ R.Bad j t := by
  simp only [minimalBad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Finset.mem_powerset]
  constructor
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun t ht => hm t ⟨ht.ne, ht.subset⟩⟩
  · rintro ⟨hb, hm⟩
    exact ⟨hb, fun t ht => hm t (Finset.ssubset_iff_subset_ne.mpr ⟨ht.2, ht.1⟩)⟩

omit [DecidableEq L] [Fintype K] in
theorem exists_minimalBad_subset (j : K) (s : Finset (N j)) (hs : R.Bad j s) :
    ∃ t ∈ R.minimalBad j, t ⊆ s := by
  revert hs
  refine Finset.strongInductionOn s ?_
  intro s ih hs
  by_cases h : s ∈ R.minimalBad j
  · exact ⟨s, h, Subset.rfl⟩
  · have hnot : ¬ ∀ t ⊂ s, ¬ R.Bad j t :=
      fun hall => h (R.mem_minimalBad.mpr ⟨hs, hall⟩)
    obtain ⟨t, h⟩ := not_forall.mp hnot
    have hts : t ⊂ s := by
      by_contra hn
      exact h (fun ht => (hn ht).elim)
    have ht : R.Bad j t := not_not.mp fun hn => h (fun _ => hn)
    obtain ⟨v, hv, hvt⟩ := ih t hts ht
    exact ⟨v, hv, hvt.trans hts.subset⟩

/-- Minimal witnesses mapped into the original, shared physical clock. -/
def witnesses (j : K) : Finset (Finset L) :=
  (R.minimalBad j).image (Finset.map (R.tag j))

theorem witness_exists_of_bad {F : Finset L} {j : K} (h : j ∈ R.badParents F) :
    ∃ w ∈ R.witnesses j, w ⊆ F := by
  obtain ⟨t, ht, htd⟩ := R.exists_minimalBad_subset j _ (R.mem_badParents.mp h)
  refine ⟨t.map (R.tag j), Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
  intro l hl
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hl
  exact R.mem_draw.mp (htd hu)

theorem bad_of_witness {F : Finset L} {j : K} {w : Finset L}
    (hw : w ∈ R.witnesses j) (hf : w ⊆ F) : j ∈ R.badParents F := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
  refine R.mem_badParents.mpr ((R.mem_minimalBad.mp ht).1.mono R ?_)
  intro u hu
  exact R.mem_draw.mpr (hf (Finset.mem_map.mpr ⟨u, hu, rfl⟩))

omit [Fintype K] in
theorem witnesses_disjoint {j k : K} (hjk : j ≠ k) {s t : Finset L}
    (hs : s ∈ R.witnesses j) (ht : t ∈ R.witnesses k) : Disjoint s t := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
  apply Finset.disjoint_left.mpr
  intro l hl hr
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hl
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hr
  exact R.separate hjk u v (hu.trans hv.symm)

section Law

variable [Fintype L] [DecidableEq K] {Ω : Type} [Fintype Ω]

/-- The exact certificate propagates a heterogeneous local stochastic
bound. No assumption of independence is made at either level. -/
theorem localStochastic (a : FTQCLean.FaultRecordLaw L Ω) :
    IsLocalStochastic (fun S => ∑ o, a.pushJoint (fun F _ => R.badParents F) S o)
      (fun j => a.budget (R.witnesses j)) := by
  classical
  apply a.pushJoint_localStochastic (fun F _ => R.badParents F) (fun _ => R.witnesses)
  · intro T F o _ hT
    have hex (j : K) (hj : j ∈ T) := R.witness_exists_of_bad (hT hj)
    choose g hg using hex
    let G (j : K) : Finset L := if h : j ∈ T then g j h else ∅
    have hG (j : K) (hj : j ∈ T) : G j ∈ R.witnesses j ∧ G j ⊆ F := by
      simpa only [G, dite_eq_left hj] using hg j hj
    exact ⟨G, hG, fun j hj k hk hjk => R.witnesses_disjoint hjk (hG j hj).1 (hG k hk).1⟩
  · intro T j hj
    exact le_rfl

/-- A new local stochastic law is obtained without discarding the
original record or resampling the lower-level draw. -/
noncomputable def promote (a : FTQCLean.FaultRecordLaw L Ω) : FTQCLean.FaultRecordLaw K Ω :=
  a.pushLaw (fun F _ => R.badParents F) (fun j => a.budget (R.witnesses j)) (R.localStochastic a)

theorem promote_event (a : FTQCLean.FaultRecordLaw L Ω) (E : Finset K → Ω → Prop) :
    (R.promote a).jointEventMass E = a.jointEventMass (fun F o => E (R.badParents F) o) :=
  a.pushLaw_jointEventMass _ _ (R.localStochastic a) E

/-- Two levels act on one original draw and one original record. -/
theorem promote_twice {J Y : Type} {M : J → Type} [DecidableEq Y]
    [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (Q : OwnedRecovery M K Y) (a : FTQCLean.FaultRecordLaw L Ω) (T : Finset J) (o : Ω) :
    (Q.promote (R.promote a)).joint T o =
      a.pushJoint (fun F _ => Q.badParents (R.badParents F)) T o :=
  a.pushJoint_pushLaw (fun F _ => R.badParents F) (fun S _ => Q.badParents S)
    _ (R.localStochastic a) T o

omit [Fintype K] [DecidableEq K] in
/-- If fewer than `d` owned faults cannot break the support test,
the exact minimal-witness rate starts at order `d`. -/
theorem budget_le_card_mul_pow (a : FTQCLean.FaultRecordLaw L Ω) (j : K) (d : ℕ)
    (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hr : ∀ l, a.rates l ≤ η)
    (hsafe : ∀ s : Finset (N j), s.card < d → ¬ R.Bad j s) :
    a.budget (R.witnesses j) ≤ (R.witnesses j).card * η ^ d := by
  classical
  calc a.budget (R.witnesses j)
      ≤ ∑ _w ∈ R.witnesses j, η ^ d := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
        have hsd : d ≤ s.card := by
          by_contra! hlt
          exact hsafe s hlt (R.mem_minimalBad.mp hs).1
        calc
          _ ≤ η ^ (s.map (R.tag j)).card := by
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun l _ => a.stochastic.rate_nonneg l) (fun l _ => hr l)
          _ ≤ η ^ d := by
            rw [Finset.card_map, show s.card = d + (s.card - d) by omega, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg hη _) (pow_le_one₀ hη hη1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Law

section Native

open FeedbackGate AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault
open FTQCLean.AharonovBenOr.NativeKrausPattern (selected)

omit [DecidableEq I] [Fintype K] in
/-- Pull the four actual stage marks back from the single draw. This
is the equality required by the native history certificate. -/
theorem selected_native_draw {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (R : OwnedRecovery (fun _ : K => RecoveryClock.Location A B C D) L I)
    (j : K) (F : Finset L) :
    selected (RecoveryClock.mark
      (fun a => decide (R.tag j (Sum.inl a) ∈ F))
      (fun b => decide (R.tag j (Sum.inr (Sum.inl b)) ∈ F))
      (fun c => decide (R.tag j (Sum.inr (Sum.inr (Sum.inl c))) ∈ F))
      (fun d => decide (R.tag j (Sum.inr (Sum.inr (Sum.inr d))) ∈ F))) = R.draw j F := by
  apply RecoveryClock.selected_eq_of_restrictions <;> simp

/-- The declarations for one physical two-half recovery, including
the supplied incoming support budgets. -/
structure NativeSchedule (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  ditCode : LinearCode (ZMod p) I
  phaseCode : LinearCode (ZMod p) I
  ditRadius : ℕ
  phaseRadius : ℕ
  ditSchedule : Schedule I
  phaseSchedule : Schedule I
  ditWaits : List (PrivateReports.Site I p)
  phaseWaits : List (PrivateReports.Site I p)
  ditInput : Finset I
  phaseInput : Finset I

variable [Fintype I] {p : ℕ} [Fact p.Prime]

/-- The type of all actually addressed occurrences of the recovery. -/
abbrev NativeSchedule.Clock (s : NativeSchedule I p) :=
  nativeRecoveryLocation s.ditCode s.phaseCode s.ditRadius s.phaseRadius
    s.ditSchedule s.phaseSchedule s.ditWaits s.phaseWaits

/-- Use exactly the physical footprint of each local gate, not a
surrogate count or an arbitrary repeated-use upper bound. -/
noncomputable def ofNative (S : K → NativeSchedule I p)
    (tag : ∀ j, (S j).Clock ↪ L)
    (hsep : ∀ {j k}, j ≠ k → ∀ u v, tag j u ≠ tag k v) :
    OwnedRecovery (fun j => (S j).Clock) L I where
  tag := tag
  separate := hsep
  footprint j := nativeRecoveryFootprint (S j).ditCode (S j).phaseCode
    (S j).ditRadius (S j).phaseRadius (S j).ditSchedule (S j).phaseSchedule
    (S j).ditWaits (S j).phaseWaits
  inputDit j := (S j).ditInput
  inputPhase j := (S j).phaseInput
  radiusDit j := (S j).ditRadius
  radiusPhase j := (S j).phaseRadius

/-- A single injection of the dependent schedule concatenation is
enough to derive unique physical ownership. Cross-rectangle
disjointness is not a second premise in this representation. -/
noncomputable def ofNativeEmbedding (S : K → NativeSchedule I p)
    (clock : (Σ j, (S j).Clock) ↪ L) : OwnedRecovery (fun j => (S j).Clock) L I :=
  ofNative S (fun j => (Function.Embedding.sigmaMk j).trans clock)
    (fun h u v he => h (congrArg Sigma.fst (clock.injective
      (show clock ⟨_, u⟩ = clock ⟨_, v⟩ from he))))

end Native

end OwnedRecovery

end FTQCLean.AharonovBenOr.RecoveryFaultSets
