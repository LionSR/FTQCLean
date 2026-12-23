/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.StepPatches

/-!
# One noisy pass on mixed inputs defined only by their complementary marginal
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

theorem one_pass_state (g : W.letters)
    {ρ : Act Q (side W.arity R) (side W.arity R)}
    {σ : Act Q (side (grid W.arity S) R) (side (grid W.arity S) R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k) σ
      (withReference (KrausFamily.single (h.code.columns W.arity)) ρ)) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, withReference ((compareBlocks h.code h.recovery W.arity).comp
      (z.operate (z.flags F) d)) σ = withReference (KrausFamily.single g.val.val) ρ := by
  let _ := h.universal.alphabet_size
  obtain ⟨s, hx, he⟩ := hin
  intro z F hn d
  exact (h.step_patches g (k := k) hx F hn d).recover
    ((h.range.compare_tp _).comp (z.operate_tp _ _)) (h.code.columns_gram _)
    (ClosedSubgroupTangent.conjTranspose_mul_self' g.val.property) hs hp he

theorem clean_state (g : W.letters) (hk : k ≤ q)
    {ρ : Act Q (side W.arity R) (side W.arity R)}
    {σ : Act Q (side (grid W.arity S) R) (side (grid W.arity S) R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k) σ
      (withReference (KrausFamily.single (h.code.columns W.arity)) ρ)) :
    withReference (h.step g).ideal σ =
      withReference (KrausFamily.single (h.code.columns W.arity * g.val.val)) ρ := by
  let _ := h.universal.alphabet_size
  obtain ⟨s, hx, he⟩ := hin
  have hv : (h.code.columns W.arity * g.val.val)ᴴ * (h.code.columns W.arity * g.val.val) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h.code.columns _)ᴴ,
      h.code.columns_gram, Matrix.one_mul]
    exact ClosedSubgroupTangent.conjTranspose_mul_self' g.val.property
  exact (h.clean_patches g hx hk).recover (h.step g).ideal_tp (h.code.columns_gram _)
    hv hs hp he

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
