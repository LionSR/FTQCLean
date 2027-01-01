/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.CriticalLoss

/-!
# Optimal loss on disjoint stars of critical conflicts

A center may be confusable with many equal-weight patterns. Their
probabilities must be added before comparison with the center.
If a lighter alternative exists the center can be forced by further
conflicts. The result allows arbitrary dependencies in the fault law.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise Capacity

namespace StabCode

variable {ι κ I : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {S : StabCode ι} {t d : ℕ} {U : Finset κ → Pauli ι} {μ : Finset κ → ℝ}

/-- A disjoint collection of stars. Every critical conflict is an edge
or touches a center with a strictly lighter neighbor. -/
structure CriticalStars (S : StabCode ι) (U : Finset κ → Pauli ι) (t : ℕ) (I : Type) where
  center : I → Finset κ
  leaves : I → Finset (Finset κ)
  size : ∀ i, (center i).card = t
  small : ∀ i, ∀ Y ∈ leaves i, Y.card ≤ t
  disjoint : ∀ i j, i ≠ j →
    Disjoint (insert (center i) (leaves i)) (insert (center j) (leaves j))
  edge : ∀ i, ∀ Y ∈ leaves i, S.Conflict U (center i) Y
  hits : ∀ X Y : Finset κ, X.card ≤ t → Y.card ≤ t → S.Conflict U X Y →
    ∃ i, (center i = X ∧ (Y ∈ leaves i ∨ ∃ Z ∈ leaves i, Z.card < t)) ∨
      (center i = Y ∧ (X ∈ leaves i ∨ ∃ Z ∈ leaves i, Z.card < t))

namespace CriticalStars

variable (A : S.CriticalStars U t I)

/-- If the center has a lighter neighbor, discarding the center
should be at least as cheap as discarding all its neighbors. -/
def Ordered (μ : Finset κ → ℝ) : Prop :=
  ∀ i, (∃ Z ∈ A.leaves i, Z.card < t) → μ (A.center i) ≤ ∑ Y ∈ A.leaves i, μ Y

/-- Cost of the best of the two choices on each star. -/
noncomputable def cost [Fintype I] (μ : Finset κ → ℝ) : ℝ :=
  ∑ i, min (μ (A.center i)) (∑ Y ∈ A.leaves i, μ Y)

omit [Fintype κ] in
theorem center_notMem (i : I) : A.center i ∉ A.leaves i := by
  intro h
  have he := (A.edge i _ h).2
  simp at he

variable [Fintype I]

private theorem pay (hn : ∀ X, 0 ≤ μ X)
    (hu : ∀ X : Finset κ, (U X).support.card ≤ X.card)
    {w : Pauli ι → ℝ} (hw : S.ErrorPrices t w) :
    A.cost μ ≤ ∑ X, μ X * w (U X) := by
  let T (i : I) := insert (A.center i) (A.leaves i)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.biUnion T))
    (fun _ _ _ => mul_nonneg (hn _) (hw.nonneg _)))
  rw [sum_biUnion (show (↑(univ : Finset I) : Set I).PairwiseDisjoint T from
    fun i _ j _ => A.disjoint i j)]
  refine sum_le_sum fun i _ => ?_
  rw [show T i = insert (A.center i) (A.leaves i) from rfl, sum_insert (A.center_notMem i)]
  let a := w (U (A.center i))
  let b := ∑ Y ∈ A.leaves i, μ Y
  have hs : b * (1 - a) ≤ ∑ Y ∈ A.leaves i, μ Y * w (U Y) := by
    unfold b
    rw [sum_mul]
    refine sum_le_sum fun Y hY => mul_le_mul_of_nonneg_left ?_ (hn _)
    have hp := hw.pair ((hu _).trans (A.size i).le) ((hu _).trans (A.small _ _ hY))
      (A.edge i _ hY).1 (A.edge i _ hY).2
    exact sub_le_iff_le_add'.mpr hp
  by_cases ha : a ≤ 1
  · let c := min (μ (A.center i)) b
    calc
      _ = c * a + c * (1 - a) := by change c = _; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (hw.nonneg _))
        ((mul_le_mul_of_nonneg_right (min_le_right ..) (sub_nonneg.mpr ha)).trans hs)
  · refine (min_le_left ..).trans ?_
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (hn _) (le_of_not_ge ha))
      (sum_nonneg fun _ _ => mul_nonneg (hn _) (hw.nonneg _))

omit [Fintype κ] in
private theorem discard (ho : A.Ordered μ) :
    ∃ F : Finset (Finset κ), ∑ X ∈ F, μ X = A.cost μ ∧
      ∀ X Y : Finset κ, X.card ≤ t → Y.card ≤ t → S.Conflict U X Y → X ∈ F ∨ Y ∈ F := by
  let D (i : I) := if μ (A.center i) ≤ ∑ Y ∈ A.leaves i, μ Y then
    {A.center i} else A.leaves i
  have hsub (i) : D i ⊆ insert (A.center i) (A.leaves i) := by
    unfold D
    split <;> simp
  refine ⟨univ.biUnion D, ?_, ?_⟩
  · rw [sum_biUnion (show (↑(univ : Finset I) : Set I).PairwiseDisjoint D from
      fun i _ j _ h => (A.disjoint i j h).mono (hsub i) (hsub j))]
    refine sum_congr rfl fun i _ => ?_
    unfold D
    split
    · rename_i h
      rw [sum_singleton, min_eq_left h]
    · rename_i h
      rw [min_eq_right (le_of_not_ge h)]
  · have take (i) (Y) (h : Y ∈ A.leaves i ∨ ∃ Z ∈ A.leaves i, Z.card < t) :
        A.center i ∈ univ.biUnion D ∨ Y ∈ univ.biUnion D := by
      by_cases hw : μ (A.center i) ≤ ∑ Y ∈ A.leaves i, μ Y
      · exact .inl (mem_biUnion.mpr ⟨i, mem_univ _, by simp [D, hw]⟩)
      · exact .inr (mem_biUnion.mpr ⟨i, mem_univ _, by
          rw [show D i = A.leaves i from ite_eq_right hw]
          exact h.resolve_right (fun h => hw (ho _ h))⟩)
    intro X Y hx hy hc
    obtain ⟨i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := A.hits X Y hx hy hc
    · exact take i Y h
    · exact (take i X h).symm

/-- Exact optimal price on the critical layers. The entire residual
interval is bounded by the probability of faults above weight `t`. -/
theorem bounds [DecidableEq ι] {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hd : S.DistGE d) (ht : t < d)
    (hu' : ∀ X : Finset κ, (U X).support.card ≤ X.card)
    (V : Encoder S.codeSpace B)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ L : KrausFamily B B, L.IsTP → 1 - entFidelity L.map ≤ loss L)
    (hu : ∀ L : KrausFamily B B, L.IsTP → loss L ≤ diamondNorm (LinearMap.id - L.map) / 2)
    (hn : ∀ X, 0 ≤ μ X) (hs : ∑ X, μ X = 1) (ho : A.Ordered μ) :
    A.cost μ ≤ lawOptimum V U loss μ ∧
      lawOptimum V U loss μ ≤ A.cost μ + ∑ X with t < X.card, μ X := by
  have ha := forces_of_prices hd ht V hn hs (fun _ hw => A.pay hn hu' hw)
  obtain ⟨F, hf, hb⟩ := A.discard ho
  obtain ⟨D, hD, hh⟩ := CriticalLoss.decoder_of_blocks V F hb
  refine lawOptimum_bounds V U loss hl hu hn hs ha hD ?_
  rw [← hf]
  exact hh μ hn hs

end CriticalStars

end StabCode
