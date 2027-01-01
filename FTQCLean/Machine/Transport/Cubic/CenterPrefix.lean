/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.SubsetPrior
import FTQCLean.Machine.Transport.Cubic.CenterEntropy

/-!
# A predictable mixture with no penalty for a long horizon

Choose letters independently before executing the controller.
On a given path only the positions already visited can matter.
All unobserved suffixes sum out. The price paid on that path
therefore involves its own launch and pulse counts.
-/

open Finset Real AtomArray.Transport.PhaseNoise.Feedback

namespace AtomArray.Transport.CenterLetter

variable {t p : ℕ}

private def inspected (t p : ℕ) (X : List Point) : Finset (CenterLetter t p) :=
  univ.filter fun k => k.1.val < X.length

private theorem card_inspected (t p : ℕ) (X : List Point) :
    (inspected t p X).card ≤ X.length * (4 * 2 ^ t) ^ 2 := by
  let f : ↥(inspected t p X) → CenterLetter t X.length :=
    fun k => (⟨k.val.1.val, (mem_filter.mp k.property).2⟩, k.val.2)
  have hi : Function.Injective f := by
    intro k j he
    have h₂ := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun i => i.1.val) he)) h₂)
  simpa only [Fintype.card_coe, cardinality] using Fintype.card_le_of_injective f hi

private theorem decode_inspected (V : Finset (CenterLetter t p)) (X : List Point) :
    decode (V ∩ inspected t p X) X = decode V X := by
  ext w
  simp only [decode, mem_biUnion, mem_inter]
  refine ⟨fun ⟨k, hk, hw⟩ => ⟨k, hk.1, hw⟩, ?_⟩
  rintro ⟨k, hk, hw⟩
  refine ⟨k, ⟨hk, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, hw⟩
  by_contra hn
  simp [read, hn] at hw

/-- The expected value of any nonnegative function of the decoded
centers dominates its value at any posterior choice of `s` letters,
after charging a quarter of the realized spatial work. This holds for
every horizon `p` without a multiplicative constant. -/
theorem prior (t p : ℕ) :
    ∃ π₀ : Finset (CenterLetter t p) → ℝ, (∀ V, 0 ≤ π₀ V) ∧ (∑ V, π₀ V = 1) ∧
      ∀ (X : List Point) (L s : ℕ), (L = 0 → X.length = 0) →
        ∀ V : Finset (CenterLetter t p), V.card ≤ s →
          ∀ F : Finset Point → ℝ, (∀ Z, 0 ≤ F Z) →
            F (decode V X) ≤ exp (centerWork t X.length L s / 4) *
              ∑ W, π₀ W * F (decode W X) := by
  obtain ⟨P, hn, hs, hc⟩ := exists_subset_prior (ι := CenterLetter t p)
    (zero_lt_one.trans_le (one_le_centerOdds t))
  refine ⟨P, hn, hs, ?_⟩
  intro X L s hl V hv F hF
  have hcard : (V ∩ inspected t p X).card ≤ L * s := by
    by_cases h : L = 0
    · refine (card_le_card inter_subset_right).trans ((card_inspected t p X).trans ?_)
      simp [hl h, h]
    exact (card_le_card inter_subset_left).trans (hv.trans
      (by simpa using Nat.mul_le_mul_right s (Nat.pos_of_ne_zero h)))
  refine (hc (inspected t p X) V (fun W => F (decode W X)) (fun W => hF _) ?_).trans
    (mul_le_mul_of_nonneg_right (center_price t X.length L s (card_inspected t p X) hcard)
      (sum_nonneg fun W _ => mul_nonneg (hn _) (hF _)))
  intro W hw
  rw [← decode_inspected W, hw, decode_inspected]

end AtomArray.Transport.CenterLetter
