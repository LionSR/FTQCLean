/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Latin.Plan
import FTQCLean.FT.Readout.Bounds.SparseCut
import FTQCLean.FT.Readout.Bounds.DepthOptimum

/-!
# Optimal depth at power-law redundancy

A finite inequality on the unused light layers certifies the exact
depth of a uniform Latin-square clock against all codes in its
budget. Even when fanout and data operations can be interleaved
arbitrarily, the same lower bound applies. When the group size is a
power of two, nearly every control is necessary at that deadline.
-/

open StabCode

namespace PauliReadout

variable {n u r b d c h A A' G T : ℕ}

/-- If the advantage from using lighter columns and the early
work together cannot pay for two full ticks, there is no way to
finish before `h+d`. -/
theorem Relaxed.deadline_of_cap (hx : Relaxed n (n - r) A' G T) (ha : min A' n ≤ A)
    (hd : 2 ≤ d) (hw : d * A ≤ 3 * u * n)
    (hm : allowance r u + r * 2 ^ h < 2 * A) :
    h + d ≤ T := by
  by_contra! he
  have hu : T - (h + 1) ≤ d - 2 := by omega
  have hi := (hx.sparse_cut u h).2
  have hh := Nat.mul_le_mul hu ha
  have hb := congrArg (· * A) (Nat.sub_add_cancel hd)
  linarith

/-- At a fixed fanout deadline, lower the control budget only
by charging saved work. The gate inequality counts the necessary
copying gates as well. -/
theorem Direct.price (hx : Direct n (n - r) A' G T) (ht : T ≤ h + d)
    (hd : 2 ≤ d) (hw : d * A ≤ 3 * u * n) (hh : r * 2 ^ h ≤ A) :
    A ≤ A' + allowance r u / (d - 1) ∧
    3 * u * n + A ≤ G + r + allowance r u + allowance r u / (d - 1) := by
  obtain ⟨B, hb, h₁, h₂⟩ := hx.sparse_cut u h
  have h₃ := Nat.mul_le_mul_right B (show T - (h + 1) ≤ d - 1 by omega)
  have h₄ : A - B ≤ allowance r u / (d - 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d - 1)).mpr
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    have he := congrArg (A * ·) (Nat.sub_add_cancel (by omega : 1 ≤ d))
    linarith
  omega

namespace Latin

theorem saturated (hc : c * (b * d) = b ^ (2 * u)) :
    d * (3 * u * b * c) = 3 * u * b ^ (2 * u) := by
  rw [← hc]
  ring

/-- **Exact minimum** with the row, control and timing budgets
optimized over all distance-three stabilizers at this payload.
There is no purity or minimality hypothesis on competitors. -/
theorem minimum (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b) (hd : 3 * u ≤ d) (hd' : d ∣ b)
    (hc : c * (b * d) = b ^ (2 * u)) (hheight : c ≤ 2 ^ h)
    (hm : allowance (3 * u * b) u + 3 * u * b * 2 ^ h < 2 * (3 * u * b * c)) :
    leastDepth (b ^ (2 * u)) (b ^ (2 * u) - 3 * u * b) (3 * u * b * c) = h + d := by
  obtain ⟨⟨G, hG⟩, ht⟩ := leastDepth_spec (direct hu hb he hd hd' hc hheight)
  exact le_antisymm ht (hG.relaxed.deadline_of_cap (min_le_left _ _)
    (by omega : 2 ≤ d) (saturated hc).le hm)

/-- **Only two possible depths** under the weaker allowance
criterion. This also handles group sizes just over a power of two. -/
theorem within_one (hu : 2 ≤ u) (hb : 0 < b) (he : 2 ∣ b) (hd : 3 * u ≤ d) (hd' : d ∣ b)
    (hc : c * (b * d) = b ^ (2 * u))
    (hm : allowance (3 * u * b) u < 3 * u * b * c) :
    let t := leastDepth (b ^ (2 * u)) (b ^ (2 * u) - 3 * u * b) (3 * u * b * c)
    t ≤ Nat.clog 2 c + d ∧ Nat.clog 2 c + d ≤ t + 1 := by
  have ht := direct hu hb he hd hd' hc (Nat.le_pow_clog (by decide) _)
  obtain ⟨⟨G, hG⟩, ht⟩ := leastDepth_spec ht
  refine ⟨ht, ?_⟩
  have hi := (hG.relaxed.sparse_cut u (Nat.clog 2 c)).2
  have hp : 0 < c := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hm)
  have hh := Nat.mul_lt_mul_of_pos_left (clog_small hp) (show 0 < 3 * u * b by positivity)
  have hd₁ : 3 ≤ d := by omega
  have hb₁ := congrArg (· * (3 * u * b * c)) (Nat.sub_add_cancel hd₁)
  by_contra! hbad
  have he₁ : leastDepth (b ^ (2 * u)) (b ^ (2 * u) - 3 * u * b) (3 * u * b * c) -
      (Nat.clog 2 c + 1) ≤ d - 3 := by omega
  have h₁ := Nat.mul_le_mul he₁ (min_le_left (3 * u * b * c) (b ^ (2 * u)))
  linarith [saturated hc]

end Latin
end PauliReadout
