/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.PairCount
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap

/-!
# Noncommuting pairs under a measured Clifford circuit

Keep the labels spanning all possible adjoint observables on one
branch. A projective measurement removes anticommuting labels, then
adds at most one central direction for its known outcome. The number
of noncommuting pairs never increases.
-/

open Module Submodule

namespace Symp

variable {δ A : Type} [Fintype δ] [Fintype A]

local notation "Space" => Submodule F2 (Symp δ F2)

theorem pairCount_mono {V W : Space} (hle : V ≤ W) : pairCount V ≤ pairCount W := by
  let J := W ⊓ dual W
  have hi : V ⊓ J ≤ V ⊓ dual V :=
    inf_le_inf le_rfl (inf_le_right.trans (dual_le_dual hle))
  have hu : V ⊔ J ≤ W := sup_le hle inf_le_left
  have h₁ := finrank_mono hi
  have h₂ := finrank_mono hu
  have h₃ := finrank_sup_add_finrank_inf_eq V J
  unfold pairCount
  unfold J at *
  omega

theorem finrank_le_card_add_pairs (V : Space) :
    finrank F2 V ≤ Fintype.card δ + pairCount V := by
  have := finrank_mono (inf_le_right : V ⊓ dual V ≤ dual V)
  have := finrank_add_finrank_dual V
  unfold pairCount
  omega

theorem twice_pairs_le (V : Space) : 2 * pairCount V ≤ finrank F2 V := by
  unfold pairCount
  omega

/-- A map preserving the commutator on the surviving labels preserves
the noncommuting pairs. Its kernel can only remove central directions. -/
theorem pairCount_map (V : Space) (f : Symp δ F2 →ₗ[F2] Symp A F2)
    (hf : ∀ v ∈ V, ∀ w ∈ V, form (f v) (f w) = form v w) :
    pairCount (V.map f) = pairCount V := by
  have h₁ : (V ⊓ dual V : Space).map f = V.map f ⊓ dual (V.map f) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, mem_dual.mpr ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (hf v hv x hx.1).trans (mem_dual.mp hx.2 v hv)
    rintro ⟨⟨x, hx, rfl⟩, ht⟩
    refine ⟨x, ⟨hx, mem_dual.mpr fun v hv => ?_⟩, rfl⟩
    rw [← hf v hv x hx]
    exact mem_dual.mp ht _ ⟨_, hv, rfl⟩
  have h₂ : (V ⊓ dual V) ⊓ LinearMap.ker f = V ⊓ LinearMap.ker f := by
    refine le_antisymm (inf_le_inf_right _ inf_le_left)
      (le_inf (le_inf inf_le_left ?_) inf_le_right)
    rintro x ⟨hx, hker⟩
    refine mem_dual.mpr fun v hv => ?_
    rw [← hf v hv x hx, LinearMap.mem_ker.mp hker, map_zero]
  have h₃ := V.finrank_map_add_finrank_inf_ker f
  have h₄ := (V ⊓ dual V : Space).finrank_map_add_finrank_inf_ker f
  rw [h₁, h₂] at h₄
  unfold pairCount
  omega

/-- Labels after pulling through a fixed outcome of a Pauli measurement. -/
def read (b : Symp δ F2) (V : Space) : Space :=
  (V ⊓ LinearMap.ker (form b)) ⊔ F2 ∙ b

theorem finrank_read_le (b : Symp δ F2) (V : Space) :
    finrank F2 (read b V) ≤ finrank F2 V + 1 := by
  have hd : finrank F2 (F2 ∙ b) ≤ 1 := by
    by_cases hb : b = 0
    · rw [span_singleton_eq_bot.mpr hb, finrank_bot]
      exact Nat.zero_le _
    exact (finrank_span_singleton hb).le
  have hi := finrank_mono (inf_le_left : V ⊓ LinearMap.ker (form b) ≤ V)
  have hs := finrank_sup_add_finrank_inf_eq (V ⊓ LinearMap.ker (form b) : Space) (F2 ∙ b)
  unfold read
  omega

theorem pairCount_read_le (b : Symp δ F2) (V : Space) :
    pairCount (read b V) ≤ pairCount V := by
  let W := (V ⊓ LinearMap.ker (form b) : Space)
  let J := W ⊓ dual W
  let L := F2 ∙ b
  have he : W ⊔ L ≤ LinearMap.ker (form b) :=
    sup_le inf_le_right ((span_singleton_le_iff_mem _ _).mpr (form_self _))
  have hl : L ≤ dual (W ⊔ L) := by
    refine (span_singleton_le_iff_mem _ _).mpr (mem_dual.mpr fun v hv => ?_)
    rw [form_comm]
    exact he hv
  have hh : J ⊔ L ≤ (W ⊔ L) ⊓ dual (W ⊔ L) := by
    refine le_inf (sup_le_sup inf_le_left le_rfl) (sup_le ?_ hl)
    intro v hv
    apply mem_dual.mpr
    intro w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp hw
    rw [map_add, LinearMap.add_apply, mem_dual.mp hv.2 x hx, zero_add, form_comm]
    exact mem_dual.mp (hl hy) _ (mem_sup_left hv.1)
  have h₁ := finrank_mono hh
  have h₂ := finrank_sup_add_finrank_inf_eq W L
  have h₃ := finrank_sup_add_finrank_inf_eq J L
  have h₄ := finrank_mono (inf_le_inf_right L (show J ≤ W from inf_le_left))
  refine le_trans ?_ (pairCount_mono (show W ≤ V from inf_le_left))
  change pairCount (W ⊔ L) ≤ pairCount W
  unfold pairCount
  unfold J at *
  omega

end Symp
