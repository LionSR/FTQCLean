/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionFaultHistory

/-!
# Charging disturbances of supplied targets to the extraction itself

An arbitrary one-wire matrix can be absorbed at the first touching
location. Earlier gates commute even when replaced. No resampling or
factorization of the replacement distribution occurs. We then extend
the construction by linearity to coherent errors with different
supports, and iterate it for multiple damaged target digits.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport ManyBody FeedbackGate RepeatedExtraction RecoveryFaultLocations

noncomputable section

section FirstTouch

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private theorem original_ports (a : Step X) :
    a.op ∈ ManyBody.supportedOperators X a.gate.ports := by
  cases a with
  | ideal g => exact g.supported
  | replaced _ _ h => exact h

private theorem ports_tail (a : Step X) (l : List (Step X)) :
    faultPorts l ⊆ faultPorts (a :: l) := by
  cases a
  · exact Subset.rfl
  · exact subset_union_right

private theorem precompose (l : List (Step X)) (i : S) (D : Finset S)
    (ht : ∃ g ∈ l.map Step.gate, i ∈ g.ports)
    (hc : ∀ g ∈ l.map Step.gate, i ∈ g.ports → g.ports ⊆ D)
    {E : Matrix (Config X) (Config X) ℂ} (hE : E ∈ ManyBody.supportedOperators X {i}) :
    ∃ l' : List (Step X), l'.map Step.gate = l.map Step.gate ∧
      faultPorts l' ⊆ faultPorts l ∪ D ∧ evalHistory l' = evalHistory l * E := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    by_cases h : i ∈ a.gate.ports
    · have h' := ManyBody.supportedOperators_mono (singleton_subset_iff.mpr h) hE
      let b := Step.replaced a.gate (a.op * E) (mul_mem (original_ports a) h')
      refine ⟨b :: l, rfl, union_subset ((hc _ List.mem_cons_self h).trans subset_union_right)
        ((ports_tail a l).trans subset_union_left), ?_⟩
      exact (Matrix.mul_assoc _ _ _).symm
    · have ht' : ∃ g ∈ l.map Step.gate, i ∈ g.ports := by
        obtain ⟨g, hg, hi⟩ := ht
        rcases List.mem_cons.mp hg with rfl | hm
        · contradiction
        · exact ⟨g, hm, hi⟩
      obtain ⟨l', he, hf, ho⟩ := ih ht' (fun g hg => hc g (List.mem_cons_of_mem _ hg))
      refine ⟨a :: l', by simp only [List.map_cons, he], ?_, ?_⟩
      · cases a with
        | ideal => exact hf
        | replaced =>
          exact union_subset (subset_union_left.trans subset_union_left)
            (hf.trans (union_subset_union subset_union_right Subset.rfl))
      · have hd : Disjoint {i} a.gate.ports := disjoint_singleton_left.mpr h
        have hcom := ManyBody.commute_of_mem_supportedOperators_of_disjoint hE (original_ports a) hd
        rw [evalHistory, evalHistory, ho, Matrix.mul_assoc, hcom.eq, Matrix.mul_assoc]

end FirstTouch

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] {s : Schedule I}

local notation "Wire" => RepeatedExtraction.Site I I
local notation "Reg" => (fun _ : Wire => ZMod p)
local notation "In" => RepeatedExtraction.Basis I I p
local notation "Op" => Matrix In In ℂ

theorem ExtractionHistory.absorb (H : ExtractionHistory s p) (u : Wire)
    {E : Op} (hE : E ∈ ManyBody.supportedOperators Reg {u}) :
    ∃ K : ExtractionHistory s p, K.coordinates ⊆ H.coordinates ∪ {u.2} ∧
      evalHistory K.steps = evalHistory H.steps * E := by
  have ht : ∃ g ∈ H.steps.map Step.gate, u ∈ g.ports := by
    rw [H.schedule_eq, addressedExtraction, extractionSchedule, List.map_map]
    let v := (u.1.getD u.2, u.2)
    refine ⟨_, List.mem_map.mpr ⟨v, s.all_visits v, rfl⟩, ?_⟩
    change u ∈ {(none, v.2), (some v.1, v.2)}
    rcases u with ⟨_ | j, i⟩ <;> simp [v]
  have hc : ∀ g ∈ H.steps.map Step.gate, u ∈ g.ports → g.ports ⊆ columns {u.2} := by
    rw [H.schedule_eq]
    intro g hg hu
    rcases extraction_columns_closed {u.2} s.visits g hg with hd | hs
    · exact False.elim (disjoint_left.mp hd (by simp) hu)
    · exact hs
  obtain ⟨l, hl, hf, ho⟩ := precompose _ u _ ht hc hE
  refine ⟨⟨l, hl.trans H.schedule_eq⟩, ?_, ho⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  rcases mem_union.mp (hf hj) with h | h
  · exact mem_union_left _ (mem_image_of_mem _ h)
  · exact mem_union_right _ ((mem_columns _ _).mp h)

/-- Coordinate budget in a linear space of *actual* histories. Distinct
summands can have distinct touched sites. -/
def extractionSpace (s : Schedule I) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Submodule ℂ (Matrix (RepeatedExtraction.Basis I I p) (RepeatedExtraction.Basis I I p) ℂ) :=
  Submodule.span ℂ {M | ∃ H : ExtractionHistory s p,
    H.coordinates.card ≤ n ∧ M = evalHistory H.steps}

theorem ExtractionHistory.mem {n : ℕ} (H : ExtractionHistory s p) (h : H.coordinates.card ≤ n) :
    evalHistory H.steps ∈ extractionSpace s p n :=
  Submodule.subset_span ⟨H, h, rfl⟩

theorem extractionSpace_mono {n m : ℕ} (h : n ≤ m) :
    extractionSpace s p n ≤ extractionSpace s p m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H, hH, rfl⟩
  exact H.mem (hH.trans h)

theorem extractionSpace_one {n : ℕ} {A E : Op}
    (hA : A ∈ extractionSpace s p n) (hE : E ∈ siteErrors Reg 1) :
    A * E ∈ extractionSpace s p (n + 1) := by
  change A ∈ (extractionSpace s p (n + 1)).comap (LinearMap.mulRight ℂ E)
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨H, hH, rfl⟩
  change E ∈ (extractionSpace s p (n + 1)).comap (LinearMap.mulLeft ℂ (evalHistory H.steps))
  rw [siteErrors_eq_span] at hE
  refine (Submodule.span_le.mpr ?_) hE
  intro B hB
  change B.opSupport.card ≤ 1 at hB
  change evalHistory H.steps * B ∈ extractionSpace s p (n + 1)
  rcases Nat.eq_zero_or_pos B.opSupport.card with hz | hp
  · obtain ⟨c, rfl⟩ := opSupport_eq_empty_iff.mp (card_eq_zero.mp hz)
    rw [Matrix.mul_smul, Matrix.mul_one]
    exact Submodule.smul_mem _ _ (H.mem (hH.trans (Nat.le_succ _)))
  · obtain ⟨i, hi⟩ := card_eq_one.mp (show B.opSupport.card = 1 by omega)
    have h := isSupportedOn_opSupport B
    rw [hi] at h
    obtain ⟨K, hK, he⟩ := H.absorb i (ManyBody.mem_supportedOperators_iff.mpr h)
    rw [← he]
    apply K.mem
    exact (card_le_card hK).trans ((card_union_le _ _).trans
      (Nat.add_le_add hH (by simp)))

/-- Paying an arbitrary coherent target or input error by its weight.
The original history need not be clean. -/
theorem extractionSpace_mul {n m : ℕ} {A E : Op}
    (hA : A ∈ extractionSpace s p n) (hE : E ∈ siteErrors Reg m) :
    A * E ∈ extractionSpace s p (n + m) := by
  induction m generalizing E with
  | zero =>
    rw [siteErrors_eq_span] at hE
    change E ∈ (extractionSpace s p n).comap (LinearMap.mulLeft ℂ A)
    refine (Submodule.span_le.mpr ?_) hE
    intro B hB
    change B.opSupport.card ≤ 0 at hB
    obtain ⟨c, rfl⟩ := opSupport_eq_empty_iff.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hB))
    change A * (c • 1) ∈ extractionSpace s p n
    rw [Matrix.mul_smul, Matrix.mul_one]
    exact Submodule.smul_mem _ _ hA
  | succ m ih =>
    change E ∈ (extractionSpace s p (n + (m + 1))).comap (LinearMap.mulLeft ℂ A)
    refine (Submodule.span_le.mpr ?_) (siteErrors_add_le_span_mul m 1 hE)
    rintro _ ⟨B, hB, C, hC, rfl⟩
    change A * (Bᴴ * C) ∈ extractionSpace s p (n + (m + 1))
    rw [← Matrix.mul_assoc, ← Nat.add_assoc]
    exact extractionSpace_one (ih (conjTranspose_mem_siteErrors hB)) hC

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets
