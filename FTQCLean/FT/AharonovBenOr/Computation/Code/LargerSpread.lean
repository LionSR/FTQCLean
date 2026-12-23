/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.PaperRectangle

/-!
# The marginal conclusion for Definition 17 with its full numerical premise

A fixed fault set may drive an arbitrary joint channel on each struck row.
The proof adds occurrences one at a time.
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

theorem larger_spread (g : W.letters) (hl : 1 < ℓ)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    let z := h.stepRows g
    ∀ (F : Finset z.net.Live), (k + F.card) * ℓ ≤ q →
    ∀ d : z.Fault F, Deviation (blocksOf W.arity S) (fun _ => F.card * ℓ)
      (probe ((z.operate (z.flags F) d).comp D))
      (probe (KrausFamily.single (h.code.columns W.arity * g.val.val))) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  have hk : k ≤ q := le_trans (Nat.le_add_right k F.card)
    ((Nat.le_mul_of_pos_right _ h.positive).trans hn)
  have hc := h.step_channel g hk hd (h.probe_blocks hin)
  have hs := (h.rectangleSpread hl g).accumulate (h.step_timed g) hd hin
    (hc.trans (h.step_encoded g).symm) F hn d
  change Deviation _ _ (probe ((z.operate (z.flags F) d).comp D))
    (probe ((h.step g).ideal.comp (KrausFamily.single (h.code.columns W.arity)))) at hs
  rwa [probe_congr (h.step_encoded g)] at hs

end Definition20

/-- The arithmetic used for the first insertion in the proof on page 1265. -/
def insertion (q ℓ k : ℕ) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → (q / 2 + (i - 1)) * ℓ ≤ q - ℓ

theorem larger_budget_gap : 2 * 1 * 2 ≤ (4 : ℕ) ∧ ¬ insertion 4 2 1 := by
  refine ⟨by decide, fun h => ?_⟩
  have hh := h 1 le_rfl le_rfl
  omega

theorem unit_budget (h : 2 * k ≤ q) : insertion q 1 k := by
  intro i hi he
  omega

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
