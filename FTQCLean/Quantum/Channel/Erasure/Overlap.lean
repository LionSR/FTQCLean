/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Converse
import FTQCLean.FT.Erasure.Pattern.DisjointPairing

/-!
# Upper bounds from the sites surviving two erasures

The losses in two copies of a channel may overlap. The no-cloning
argument still bounds the sum of coherent informations, charging
only sites received in *both* copies. This yields a dual formulation
of the converse and applies to arbitrary quantum encoders.
-/

open Finset

namespace Capacity

variable {n d M g : ℕ}

/-- Erasing more inputs can only decrease coherent information. -/
theorem erasureCoherent_antitone (Ω : EuclideanSpace ℂ (∀ v, Fin (siteDim n d M g v))) :
    Antitone (erasureCoherent Ω) := by
  intro E F h
  have ht : dataSites Fᶜ ⊆ dataSites Eᶜ :=
    Finset.map_subset_map.2 (compl_le_compl h)
  have he := Entropy.regionEntropy_cond_anti (disjoint_dataSites_refSite Eᶜ).symm ht Ω
  rw [union_comm refSite, union_comm refSite] at he
  unfold erasureCoherent
  linarith only [he]

/-- No-cloning charges just the common survivors. The lost regions
need not be disjoint. -/
theorem erasureCoherent_add_le_union {Ω : EuclideanSpace ℂ (∀ v, Fin (siteDim n d M g v))}
    (hΩ : ‖Ω‖ = 1) (E F : Finset (Fin n)) :
    erasureCoherent Ω E + erasureCoherent Ω F ≤ 2 * #(E ∪ F)ᶜ * Real.log d := by
  have he : (E ∪ F) \ E ⊆ F := by
    intro i hi
    exact (mem_union.1 (mem_sdiff.1 hi).1).resolve_left (mem_sdiff.1 hi).2
  exact (add_le_add le_rfl (erasureCoherent_antitone Ω he)).trans
    (erasureCoherent_add_le hΩ subset_union_left)

end Capacity

namespace PatternLoss

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- An upper bound on the minimum expected number of common survivors,
in dual form. Any joint law with both marginals w and expected overlap
at most b certifies this by averaging the pointwise inequality. -/
def CommonBound (loss : Ω → Finset ι) (w : Ω → ℝ) (b : ℝ) : Prop :=
  ∀ (f : Finset ι → ℝ) (L : ℝ), 0 ≤ L →
    (∀ E F, f E + f F ≤ 2 * #(E ∪ F)ᶜ * L) →
      ∑ a, w a * f (loss a) ≤ b * L

theorem CommonBound.nonneg {loss : Ω → Finset ι} {w : Ω → ℝ} {b : ℝ}
    (h : CommonBound loss w b) : 0 ≤ b := by
  simpa using h (fun _ => 0) 1 zero_le_one (fun _ _ => by simp)

theorem CommonBound.mono {loss : Ω → Finset ι} {w : Ω → ℝ} {b c : ℝ}
    (h : CommonBound loss w b) (hbc : b ≤ c) : CommonBound loss w c :=
  fun f L hL hf => (h f L hL hf).trans (mul_le_mul_of_nonneg_right hbc hL)

end PatternLoss

/-- When two copies can avoid erasing any common sites, the bound is
the number of sites minus twice the mean loss. -/
theorem ErasurePairing.commonBound {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {loss : Ω → Finset ι} {w : Ω → ℝ} (Q : ErasurePairing loss w) (hn : ∑ a, w a = 1) :
    PatternLoss.CommonBound loss w
      ((Fintype.card ι : ℝ) - 2 * ∑ a, w a * (loss a).card) := by
  intro f L _ h
  refine Q.sum_le hn f fun H E hE => ?_
  simpa only [union_sdiff_of_subset hE] using h E (H \ E)
