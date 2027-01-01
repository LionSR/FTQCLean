/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.FaultLaw

/-!
# Sharp critical loss for a specified pattern of Pauli faults

If the number of discarded masks is also a lower bound for every
feasible price function, all quantum recoveries have a matching
infidelity floor. One fixed recovery attains the leading coefficient
in half diamond distance. The bounds hold for arbitrary probabilities
with stated lower and upper point masses, without symmetry assumptions.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise

namespace StabCode

variable {ι κ B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype κ] {S : StabCode ι} {t d c : ℕ} {U : Finset κ → Pauli ι}
  {V : Encoder S.codeSpace B} {D : KrausFamily (ι → F2) B}

/-- Two labels are incompatible at a common syndrome. -/
def Conflict (S : StabCode ι) (U : Finset κ → Pauli ι) (X Y : Finset κ) : Prop :=
  (U X)⁻¹ * U Y ∈ S.normalizer ∧ ((U X)⁻¹ * U Y).toSymp ∉ S.hat

/-- A matched lower and upper certificate, independent of a probability law. -/
structure CriticalLoss (S : StabCode ι) (U : Finset κ → Pauli ι) (t c : ℕ) : Prop where
  lower : ∀ w, S.ErrorPrices t w → (c : ℝ) ≤ ∑ X : Finset κ with X.card ≤ t, w (U X)
  blocks : ∃ F : Finset (Finset κ), F.card ≤ c ∧ (∀ X ∈ F, X.card = t) ∧
    ∀ X Y : Finset κ, X.card ≤ t → Y.card ≤ t → S.Conflict U X Y → X ∈ F ∨ Y ∈ F

namespace CriticalLoss

variable {μ : Finset κ → ℝ} {a : ℝ}

theorem forces (h : S.CriticalLoss U t c) (hd : S.DistGE d) (ht : t < d)
    (V : Encoder S.codeSpace B) (hn : ∀ X, 0 ≤ μ X) (hs : ∑ X, μ X = 1)
    (ha : 0 ≤ a) (hl : ∀ X : Finset κ, X.card ≤ t → a ≤ μ X) :
    Forces V U μ (a * c) := by
  apply forces_of_prices hd ht V hn hs
  intro w hw
  refine (mul_le_mul_of_nonneg_left (h.lower _ hw) ha).trans ?_
  rw [Finset.mul_sum, sum_filter]
  refine sum_le_sum fun X _ => ?_
  split
  · rename_i hX
    exact mul_le_mul_of_nonneg_right (hl X hX) (hw.nonneg _)
  · exact mul_nonneg (hn X) (hw.nonneg _)

omit [DecidableEq ι] [Fintype κ] in
open scoped Classical in
private theorem success (F : Finset (Finset κ))
    (hb : ∀ X Y : Finset κ, X.card ≤ t → Y.card ≤ t → S.Conflict U X Y → X ∈ F ∨ Y ∈ F)
    {T : Finset (Finset κ)} (h : S.Rivals U T) :
    ∑ X ∈ T, (if X.card ≤ t ∧ X ∉ F then 1 else 0 : ℝ) ≤ 1 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hc : (T.filter fun X => X.card ≤ t ∧ X ∉ F).card ≤ 1 := by
    by_contra! hcard
    obtain ⟨X, hx, Y, hy, hne⟩ := one_lt_card.mp hcard
    obtain ⟨hx, hx', hX⟩ := mem_filter.mp hx
    obtain ⟨hy, hy', hY⟩ := mem_filter.mp hy
    exact (hb _ _ hx' hy' ⟨h.sector _ hx _ hy, h.distinct hx hy hne⟩).elim hX hY
  exact_mod_cast hc

/-- Discard any vertex cover of the critical conflicts. -/
theorem decoder_of_blocks (V : Encoder S.codeSpace B) (F : Finset (Finset κ))
    (hb : ∀ X Y : Finset κ, X.card ≤ t → Y.card ≤ t → S.Conflict U X Y → X ∈ F ∨ Y ∈ F) :
    ∃ D : KrausFamily (ι → F2) B, D.IsTP ∧ ∀ μ : Finset κ → ℝ,
      (∀ X, 0 ≤ μ X) → ∑ X, μ X = 1 →
      diamondNorm (LinearMap.id - (lawChannel V U μ D).map) / 2 ≤
        ∑ X ∈ F, μ X + ∑ X with t < X.card, μ X := by
  classical
  let q (X : Finset κ) : ℝ := if X.card ≤ t ∧ X ∉ F then 1 else 0
  have hq (X) : 0 ≤ q X := ite_nonneg zero_le_one le_rfl
  obtain ⟨D, hd, hr⟩ := exists_profile_decoder (U := U) V hq (fun _ => success F hb)
  refine ⟨D, hd, fun μ hn hs => ?_⟩
  let E (X) := KrausFamily.single (toMatrix (U X) * V.toMatrix)
  have hi (X) : (E X).IsTP := isTP_iff_effect_eq_one.mpr
    ((effect_single _).trans (error_isometry V _))
  have hx (X) : diamondNorm (LinearMap.id - (D.comp (E X)).map) / 2 ≤ 1 - q X :=
    hr _ (hi X) (q X) (by unfold q; split <;> norm_num)
      (fun _ => Submodule.subset_span ⟨X, le_refl (q X), rfl⟩)
  rw [lawChannel, map_comp_mixture hn]
  refine (Capacity.half_diamondNorm_average_le hn hs _).trans ?_
  have he : F = univ.filter (fun X => X ∈ F) := by ext; simp
  conv_rhs => lhs; rw [he, sum_filter]
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun X _ => (mul_le_mul_of_nonneg_left (hx X) (hn X)).trans ?_
  by_cases hX : X ∈ F
  · rw [ite_eq_left hX, show q X = 0 by simp [q, hX], sub_zero, mul_one]
    exact le_add_of_nonneg_right (ite_nonneg (hn _) le_rfl)
  · by_cases hw : X.card ≤ t <;> simp [q, hX, hw, show t < X.card ↔ ¬ X.card ≤ t from not_le.symm]

/-- A single decoder independent of the law pays for at most `c` masks
at weight `t`, plus all heavier faults. -/
theorem decoder (h : S.CriticalLoss U t c) (V : Encoder S.codeSpace B) :
    ∃ D : KrausFamily (ι → F2) B, D.IsTP ∧ ∀ (μ : Finset κ → ℝ) (a : ℝ),
      (∀ X, 0 ≤ μ X) → ∑ X, μ X = 1 → 0 ≤ a → (∀ X, X.card = t → μ X ≤ a) →
      diamondNorm (LinearMap.id -
        (D.comp (mixture μ fun X => toMatrix (U X) * V.toMatrix)).map) / 2 ≤
          a * c + ∑ X with t < X.card, μ X := by
  classical
  obtain ⟨F, hc, hf, hb⟩ := h.blocks
  obtain ⟨D, hD, hh⟩ := decoder_of_blocks V F hb
  refine ⟨D, hD, fun μ a hn hs ha hu => ?_⟩
  have hf' : ∑ X ∈ F, μ X ≤ a * c := by
    calc
      _ ≤ ∑ _X ∈ F, a := sum_le_sum fun X h => hu _ (hf _ h)
      _ = a * F.card := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) ha
  exact (hh μ hn hs).trans (add_le_add_left hf' _)

end CriticalLoss

end StabCode
