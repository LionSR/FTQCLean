/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Etemadi

/-!
# The Ottaviani–Skorokhod inequality

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent summands under a product law:

**Theorem** (`Ottaviani.ottaviani`). If `Pr[|S_n - S_k| < α] ≥ c` for every `k ≤ n`, then
`c · Pr[max_{k ≤ n} |S_k| ≥ 2α] ≤ Pr[|S_n| > α]`.

**Proof.** Let `k` be the first time with `|S_k| ≥ 2α`. If `|S_n| ≤ α`, then `|S_n - S_k| ≥ α`,
which has probability at most `1 - c`. By `Etemadi.prob_le_of_firstTime`,
`Pr[max |S_k| ≥ 2α] ≤ Pr[|S_n| > α] + (1 - c) Pr[max |S_k| ≥ 2α]`.
-/

open Finset EfronStein KolmogorovMaximal Etemadi

namespace Ottaviani

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

open Classical in
/-- **The Ottaviani–Skorokhod inequality.** -/
theorem ottaviani (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (a c : ℝ)
    (hc : ∀ k ≤ n, c ≤ E r (fun x => if |S φ n x - S φ k x| < a then 1 else 0)) :
    c * E r (fun x => if ∃ k ≤ n, 2 * a ≤ |S φ k x| then 1 else 0) ≤
      E r (fun x => if a < |S φ n x| then 1 else 0) := by
  have h := prob_le_of_firstTime hr0 hr1 (q := 1 - c) (P := fun k x => 2 * a ≤ |S φ k x|)
    (D := fun k x => ¬|S φ n x - S φ k x| < a) (X := fun x => a < |S φ n x|)
    (fun k x y hxy => by rw [S_congr φ le_rfl hxy]) (fun k x y hxy => by rw [sub_congr φ k x y hxy])
    (fun k hk => by rw [E_not hr1]; linarith [hc k hk]) (fun _ h => h)
    fun k _ x _ hk _ => or_iff_not_imp_left.2 fun hn hlt => by
      have := abs_sub_abs_le_abs_sub (S φ k x) (S φ n x)
      rw [abs_sub_comm] at this
      linarith
  linarith

end Ottaviani
