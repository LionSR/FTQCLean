/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.RationalPrices
import FTQCLean.FT.Surface.FowlerCircuit.BlossomDecoder

/-!
# First passage with integer weights

A common interface for the reset and repeated-measurement circuit graphs
of Fowler (arXiv:1206.0800, Fig. 2) and Wang, Fowler and Hollenberg
(arXiv:1009.3686, Fig. 1). All integer weights refer to the verified
Edmonds decoder of `BlossomDecoder`.
-/

open Finset ComposableFT MatchingGraph

namespace FowlerCircuit

namespace Directed

abbrev Exponents := LineKind → Bool → ℕ

def powers (α : ℚ) (n : Exponents) : Rates :=
  fun k s => if n k s = 0 then 0 else α ^ n k s

theorem cast_powers (α : ℚ) (n : Exponents) (k : LineKind) (s : Bool) :
    (powers α n k s : ℝ) = powWeight α n k s := by
  by_cases h : n k s = 0 <;> simp [powers, powWeight, h]

end Directed

open FowlerCircuit.Directed

variable {b : CheckBasis} {m T : ℕ}

section Patch

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  [DecidableEq ι] {P : DistProblem Con Obs ι}
  {G : MatchingGraph P Point}

/-- The finite test controls the actual integer-weight decoder on *any*
patch graph. The abstract boundary factor stays at two. -/
theorem IsPatchGraph.weightedBlossom_firstPassage (hG : IsPatchGraph b m T G)
    (hpos : Function.Injective G.pos)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q)
    {r : LineKind → Bool → ℝ} (hr : ∀ k s, 0 ≤ r k s)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e)
    {n : Exponents} (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    {α t : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {A E : Table} (test : Prices b r (powWeight α n) t A E) :
    (hG.weightedBlossomDecoder n hn hlong).failProb w ≤
      10 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  classical
  have hd := hG.isMinCost_weightedBlossomDecoder hpos hn hlong hα hα1
  rw [hd.1.failProb_eq_failProb]
  exact hG.failProb_firstPassage hw hr (powWeight_nonneg hα.le n)
    (powWeight_le_one hα.le hα1.le n) (fun k s hk => powWeight_pos hα (hn k s hk))
    (hlong.imp_left fun h s => powWeight_pos hα (h s)) hrate test hd

end Patch

/-- The failure envelope vanishes for equal distance and duration. -/
theorem tendsto_firstPassage {t : ℝ} (ht : 1 < t) :
    Filter.Tendsto (fun n : ℕ =>
      10 * (((n + 1 : ℕ) : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1) / t ^ (n + 1 + 1))
      Filter.atTop (nhds 0) := by
  have h (k : ℕ) := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (abs_lt.2 ⟨by have : 0 < t := by linarith
                  exact lt_trans (by norm_num) (inv_pos.mpr this),
      inv_lt_one_of_one_lt₀ ht⟩ : |t⁻¹| < 1)).comp (Filter.tendsto_add_atTop_nat 2)
  have h2 := ((h 2).add (h 1)).const_mul 10
  rw [add_zero, mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply,inv_pow,div_eq_mul_inv]
  push_cast
  ring

end FowlerCircuit
