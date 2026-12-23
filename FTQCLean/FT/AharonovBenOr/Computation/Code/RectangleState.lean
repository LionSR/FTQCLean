/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.StateSpread

/-!
# Physical marginal for the larger-spread clause on general deviated states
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

theorem larger_state (g : W.letters) (hl : 1 < ℓ)
    {ρ : Act Q (side W.arity R) (side W.arity R)}
    {σ : Act Q (side (grid W.arity S) R) (side (grid W.arity S) R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k) σ
      (withReference (KrausFamily.single (h.code.columns W.arity)) ρ))
    (htp : ρ.trace = 1) (hts : σ.trace = 1) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, Deviation (blocksOf W.arity S) (fun _ => F.card * ℓ)
      (withReference (z.operate (z.flags F) d) σ)
      (withReference (KrausFamily.single (h.code.columns W.arity * g.val.val)) ρ) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  have hk : k ≤ q := le_trans (Nat.le_add_right k F.card)
    ((Nat.le_mul_of_pos_right _ h.positive).trans hn)
  have he := ref_congr (h.step_encoded g) ρ
  rw [ref_comp] at he
  have hclean := (h.clean_state g hk hp hs hin).trans he.symm
  rw [← he]
  exact (h.rectangleSpread hl g).accumulate_state (h.step_timed g) hp htp hs hts hin
    hclean F hn d

end Definition20

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem passes_cost (g : W.letters) (hr : 0 < r) :
    (h.step g).ticks < (h.guarded r g).ticks := by
  change (h.guarded 0 g).ticks < _
  rw [guarded_time, guarded_time]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega)
    (Net.ticks_pos h.recovery)) _

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
