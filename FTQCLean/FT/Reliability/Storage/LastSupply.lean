/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.FreshQubits

/-!
# Paying for a return at the end of a period

In the last round, k pure qubits multiply the admissible terminal
support dimension by 2^k. Thus a bound on the growth of the support
under unitary control alone can be converted directly into a bound
on the frequency of resets.
-/

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Nonempty A]
  {N : KrausFamily X X} {g b k : ℕ} {p : List (Round X)}

private theorem singleton (hn : N.IsTP) :
    Stores A g [fresh hn k] b ↔ 0 < b ∧ 0 < profile A N g ∧ profile A N g ≤ b * 2 ^ k := by
  rw [stores_cons]
  constructor
  · rintro ⟨m, hs, ht⟩
    obtain ⟨hf, hp, hk⟩ := fresh_step_iff.mp hs
    have hm := (stores_nil.mp ht).2
    exact ⟨hf.1.trans_le hm, hp, hk.trans (Nat.mul_le_mul_right _ hm)⟩
  rintro ⟨hb, hp, hk⟩
  let m := min b (profile A N g)
  have hf : Fits A X m := ⟨lt_min hb hp, (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    (imageSize_of_pos hp).output_fits.2⟩
  refine ⟨m, fresh_step_iff.mpr ⟨hf, hp, ?_⟩, stores_nil.mpr ⟨hf, min_le_left _ _⟩⟩
  rcases le_total b (profile A N g) with h | h
  · simpa only [m, min_eq_left h] using hk
  rw [show m = profile A N g from min_eq_right h]
  exact Nat.le_mul_of_pos_right _ (by positivity)

/-- Moving the last supply to the terminal support bound changes
neither the input dimension nor any of the preceding controls. -/
theorem last_supply (hn : N.IsTP) :
    Stores A g (p ++ [fresh hn k]) b ↔ Stores A g (p ++ [fresh hn 0]) (b * 2 ^ k) := by
  rw [stores_append, stores_append, singleton, singleton]
  simp [Nat.pos_iff_ne_zero]

/-- A fixed period with k qubits supplied at its end can be repeated
exactly when the gauge can be kept within a factor 2^k of its initial
dimension without that last supply. -/
theorem returns_last (hn : N.IsTP) :
    Returns A g (p ++ [fresh hn k]) ↔ Stores A g (p ++ [fresh hn 0]) (g * 2 ^ k) :=
  returns_iff.trans (last_supply hn)

end Reliability.ExactMemory
