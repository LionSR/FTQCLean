/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.Schedule

/-!
# How many faults can be tolerated per reset?

At width n and average budget k, consider all periodic protocols for
one protected qubit. Both the sizes and the positions of the supplies
may vary. Optimize the average number of correctable faults between
positive supplies, allowing arbitrary noiseless unitaries between
faults. The code at the start of the period can have any gauge dimension.
-/

open Real

noncomputable section

namespace Reliability.ExactMemory.LocalFaults.Supply

/-- Average fault budget per positive supply, with a bound on the
average number of pure qubits supplied on those occasions. Include
zero even when no nonempty protocol fits. -/
def Achievable (n k : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (g : ℕ) (s : List (ℕ × ℕ)),
    Fintype.card ι = n ∧ Returns F2 g (s.map (stage ι)) ∧ 0 < occasions s ∧
      qubits s ≤ k * occasions s ∧ x = (faults s : ℝ) / occasions s

/-- Supremum of the achievable averages. -/
def gain (n k : ℕ) : ℝ := sSup {x | Achievable n k x}

variable {n k t : ℕ} {a b c p x : ℝ}

theorem Bound.average (h : Bound n c a b) (hx : Achievable n k x) :
    c * x ≤ a * k + b := by
  rcases hx with rfl | ⟨ι, _, _, g, s, rfl, hs, hl, hk, rfl⟩
  · rw [mul_zero]
    exact add_nonneg (mul_nonneg h.cost (Nat.cast_nonneg _)) h.fixed
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hl : (0 : ℝ) < occasions s)]
  refine (h.period hs).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) h.cost) _

theorem Achievable.half (hx : Achievable n k x) : x ≤ midpoint n := by
  simpa only [midpoint, one_mul, zero_mul, zero_add] using (Bound.half n).average hx

theorem gain_bounded (n k : ℕ) : BddAbove {x | Achievable n k x} :=
  ⟨(midpoint n : ℝ), fun _ hx ↦ Achievable.half hx⟩

theorem Achievable.le_gain (hx : Achievable n k x) : x ≤ gain n k :=
  le_csSup (gain_bounded _ _) hx

theorem gain_nonneg (n k : ℕ) : 0 ≤ gain n k :=
  Achievable.le_gain (Or.inl rfl)

theorem gain_half (n k : ℕ) : gain n k ≤ midpoint n :=
  csSup_le ⟨0, Or.inl rfl⟩ fun _ hx ↦ Achievable.half hx

theorem gain_mono (n : ℕ) (h : k ≤ t) : gain n k ≤ gain n t := by
  refine csSup_le ⟨0, Or.inl rfl⟩ fun x hx ↦ Achievable.le_gain ?_
  rcases hx with h₀ | ⟨ι, hi, hd, g, s, he, hs, hl, hk, hx⟩
  · exact Or.inl h₀
  exact Or.inr ⟨ι, hi, hd, g, s, he, hs, hl, hk.trans (Nat.mul_le_mul_right _ h), hx⟩

theorem Bound.gain_le (h : Bound n c a b) (hc : 0 < c) (k : ℕ) :
    c * gain n k ≤ a * k + b := by
  rw [mul_comm, ← le_div_iff₀ hc]
  refine csSup_le ⟨0, Or.inl rfl⟩ fun x hx ↦ (le_div_iff₀ hc).mpr ?_
  rw [mul_comm]
  exact h.average hx

/-- All distributions of the supply obey this one-parameter family
of inequalities. -/
theorem gain_entropy (n k : ℕ) (hp : 0 < p) (hp' : p < 1 / 2) :
    negLogit p * (gain n k - 1) ≤ log 2 * k + (n + 1) * intercept p := by
  linarith only [(Bound.entropy n hp hp').gain_le (negLogit_pos hp hp') k]

theorem gain_square (n k : ℕ) :
    2 * gain n k * (gain n k - 1) ≤ (n + 1) * log 2 * k := by
  rcases le_or_gt (gain n k) 1 with h | h
  · have := log_pos (by norm_num : (1 : ℝ) < 2)
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (gain_nonneg n k))
      (sub_nonpos.mpr h)).trans (by positivity)
  have he := (Bound.quadratic n (gain n k) (by linarith)).gain_le (by linarith) k
  linarith only [he]

theorem gain_sqrt (n k : ℕ) :
    gain n k ≤ 1 + √(((n : ℝ) + 1) * log 2 * k / 2) := by
  have := log_pos (by norm_num : (1 : ℝ) < 2)
  rcases le_or_gt (gain n k) 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [← sub_le_iff_le_add', le_sqrt' (by linarith)]
  linarith only [gain_square n k, h]

end Reliability.ExactMemory.LocalFaults.Supply

end
