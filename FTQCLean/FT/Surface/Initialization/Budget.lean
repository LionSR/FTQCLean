/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Prepare
import FTQCLean.FT.Surface.Live.Relay.Ledger

/-!
# Joint Pauli support of a noisy preparation

The two error components of a marked CNOT need not be independent.
If their union covers a fixed set then one covers at least half.
Pay for that alternative and its subset before any faults are drawn.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Bell (Contact)

variable {Ω I J V : Type}

/-- A local-stochastic bound with its region of physical witnesses.
The event simultaneously requests all the specified sites. -/
def Charges (path : Ω → Finset I) (ρ : I → ℝ) (R : Finset I)
    (marks : Ω → Finset J) (r : ℝ) : Prop :=
  ∀ U, Witnessed path ρ R (fun ω => U ⊆ marks ω) (r ^ U.card)

namespace Charges

variable {path : Ω → Finset I} {ρ : I → ℝ} {R : Finset I} {marks : Ω → Finset J} {r : ℝ}

theorem mono {R' : Finset I} {other : Ω → Finset J} {s : ℝ} (h : Charges path ρ R marks r)
    (reg : R ⊆ R') (sub : ∀ ω, other ω ⊆ marks ω) (hr : 0 ≤ r) (b : r ≤ s) :
    Charges path ρ R' other s := fun U =>
  (h U).mono reg (fun ω e => e.trans (sub ω)) (pow_le_pow_left₀ hr b _)

theorem transfer {E : Ω → Prop} {b : ℝ} {S : Finset J}
    (h : Charges path ρ R marks r) (pos : ∀ i, 0 ≤ ρ i)
    (w : Witnessed marks (fun _ => r) S E b) : Witnessed path ρ R E b := by
  classical
  obtain ⟨F, _, hit, cost⟩ := w
  refine (Witnessed.biUnion pos F (fun U _ => h U)).mono
    (biUnion_subset.mpr fun _ _ => Subset.rfl) hit ?_
  simpa only [BadFamily.enumerator, prod_const] using cost

theorem direct [Fintype I] (path : Ω → Finset I) (ρ : I → ℝ) (pos : ∀ i, 0 ≤ ρ i)
    (b : ∀ i, ρ i ≤ r) : Charges path ρ univ path r := by
  intro U
  refine ⟨{U}, fun S h => (mem_singleton.mp h) ▸ subset_univ U,
    fun ω h => ⟨U, mem_singleton_self _, h⟩, ?_⟩
  simpa only [BadFamily.enumerator, sum_singleton, prod_const] using
    Finset.prod_le_prod₀ (s := U) (fun i _ => pos i) (fun i _ => b i)

noncomputable def sideRate (r : ℝ) := (r / 4) ^ 2

theorem side_le {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : sideRate r ≤ r := by
  unfold sideRate
  nlinarith

theorem either [DecidableEq J] {other : Ω → Finset J}
    (pos : ∀ i, 0 ≤ ρ i) (hr : 0 ≤ r) (hu : r ≤ 1)
    (a : Charges path ρ R marks (sideRate r)) (b : Charges path ρ R other (sideRate r)) :
    Charges path ρ R (fun ω => marks ω ∪ other ω) r := by
  classical
  intro U
  rcases U.eq_empty_or_nonempty with e | ne
  · subst U
    exact (Witnessed.top R).mono Subset.rfl (fun _ _ => trivial) (by simp)
  let F := U.powerset.filter fun S => U.card ≤ 2 * S.card
  let many (x : Ω → Finset J) (ω : Ω) := ∃ S ∈ F, S ⊆ x ω
  have charge (x : Ω → Finset J) (h : Charges path ρ R x (sideRate r)) :
      Witnessed path ρ R (many x) ((r / 2) ^ U.card) := by
    refine (Witnessed.biUnion pos F (fun S _ => h S)).mono
      (biUnion_subset.mpr fun _ _ => Subset.rfl) (fun _ t => t) ?_
    calc
      _ ≤ ∑ _S ∈ F, (r / 4) ^ U.card := by
        refine sum_le_sum fun S hS => ?_
        rw [sideRate, ← pow_mul]
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (mem_filter.mp hS).2
      _ ≤ 2 ^ U.card * (r / 4) ^ U.card := by
        rw [sum_const, nsmul_eq_mul]
        have t : F.card ≤ 2 ^ U.card :=
          (card_filter_le _ _).trans_eq (card_powerset U)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast t) (by positivity)
      _ = (r / 2) ^ U.card := by rw [← mul_pow]; congr 1; ring
  refine ((charge marks a).or pos (charge other b)).mono (union_subset Subset.rfl Subset.rfl)
    (fun ω h => ?_) ?_
  · have le : U.card ≤ (U ∩ marks ω).card + (U ∩ other ω).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro u hu'
      rcases mem_union.mp (h hu') with x|x
      · exact mem_union_left _ (mem_inter.mpr ⟨hu', x⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hu', x⟩)
    have enough (x : Ω → Finset J) (k : U.card ≤ 2 * (U ∩ x ω).card) : many x ω :=
      ⟨_, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, k⟩, inter_subset_right⟩
    by_cases t : U.card ≤ 2 * (U ∩ marks ω).card
    · exact Or.inl (enough marks t)
    exact Or.inr (enough other (by omega))
  · rw [← two_mul]
    have t : (2 : ℝ) ≤ 2 ^ U.card := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) ne.card_pos
    refine (mul_le_mul_of_nonneg_right t (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    ring

end Charges

end LatticeSurgery.Seam.Parallel.Initialization
