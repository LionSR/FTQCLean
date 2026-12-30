/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Redundancy

/-!
# Checking quantum redundancy budgets with integer arithmetic

A direct binomial recurrence avoids expanding Pascal's triangle in
the kernel. Each step updates the current shell and the accumulated
volume. The certificate checks both rounded costs by adjacent powers.
-/

open Finset

namespace QCode.Redundancy

variable {q n t r u : ℕ}

/-- The current shell and the cumulative volume. -/
def count (q n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | i + 1 =>
    let (a,b) := count q n i
    let a' := a * (q ^ 2 - 1) * (n - i) / (i + 1)
    (a', b + a')

theorem count_eq (q n t : ℕ) :
    count q n t = ((q ^ 2 - 1) ^ t * n.choose t,quditVolume q t n) := by
  induction t with
  | zero => simp [count,quditVolume]
  | succ t ih =>
    have he : (q ^ 2 - 1) ^ t * n.choose t * (q ^ 2 - 1) * (n - t) / (t + 1) =
        (q ^ 2 - 1) ^ (t + 1) * n.choose (t + 1) := by
      rw [mul_right_comm _ (n.choose t),← pow_succ,mul_assoc,← Nat.choose_succ_right_eq,
        ← mul_assoc,Nat.mul_div_cancel _ (Nat.succ_pos t)]
    rw [count,ih]
    simp only [he,quditVolume,sum_range_succ]

/-- Certify a nontrivial lower cost `r` and sufficient cost `u` by
checking both adjacent powers for each. -/
def check (q n t r u : ℕ) : Bool :=
  let a := (count q n t).2
  let b := ((count q n (2 * t)).2 - 1) / (q - 1)
  decide (r ≤ n ∧ u < n ∧ q ^ (r - 1) < a ∧ a ≤ q ^ r ∧ q ^ (u - 1) < b ∧ b ≤ q ^ u)

private theorem exact_cost (hq : 2 ≤ q) {v : ℕ} (hl : q ^ (r - 1) < v) (hu : v ≤ q ^ r) :
    Nat.clog q v = r := by
  have hh := (Nat.lt_clog_iff_pow_lt hq).mpr hl
  have ha := Nat.clog_le_of_le_pow hu
  omega

/-- Exact budgets, a lower bound against all codes, and existence
of a code attaining the certified upper budget. -/
theorem checked (hq : IsPrimePow q) (h : check q n t r u) :
    packing q n t = r ∧ sufficient q n t = u ∧
    r ≤ optimal q n t ∧ optimal q n t ≤ u ∧ Feasible q n (n - u) t := by
  simp only [check,count_eq,decide_eq_true_eq] at h
  obtain ⟨hr,hu,h1,h2,h3,h4⟩ := h
  have hp : packing q n t = r := exact_cost hq.one_lt h1 h2
  have he : sufficient q n t = u := exact_cost hq.one_lt h3 h4
  have hl := lower hq.one_lt n t
  have hh := upper hq n t
  have h0 : 0 < u := by
    by_contra! hf
    rw [show u = 0 by omega] at h3 h4
    exact (not_lt_of_ge h4) h3
  exact ⟨hp,he,by omega,by omega,feasible hq (by omega) (by omega)⟩

/-- The savings from projective counting alone are at most one
register compared to the ordinary volume test. -/
theorem comparison (hq : 2 ≤ q) (n t : ℕ) :
    sufficient q n t ≤ Nat.clog q (quditVolume q (2 * t) n) ∧
    Nat.clog q (quditVolume q (2 * t) n) ≤ sufficient q n t + 1 := by
  refine ⟨Nat.clog_mono_right _ (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)),?_⟩
  have h := lines_eq q n t
  have hp : lines q n t ≤ q ^ sufficient q n t := Nat.le_pow_clog hq _
  have hq0 : 0 < q := by omega
  have h1 : 0 < q ^ sufficient q n t := by positivity
  apply Nat.clog_le_of_le_pow
  rw [pow_succ']
  have hu := Nat.mul_le_mul_left (q - 1) hp
  rw [h,Nat.sub_mul,one_mul] at hu
  have h2 := Nat.le_mul_of_pos_left (q ^ sufficient q n t) hq0
  omega

end QCode.Redundancy
