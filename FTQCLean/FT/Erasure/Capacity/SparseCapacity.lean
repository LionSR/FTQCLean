/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.SparseBlocks
import FTQCLean.FT.Erasure.Capacity.SquarePacking
import FTQCLean.FT.Erasure.Capacity.RestrictionCapacity

/-!
# Sparse stabilizer rates from one finite block

The two check bounds are uniform in array length. Distance and the
negative log of the failure probability grow at least on the supplied
scale. For independent groups and a fixed inner code this scale is
the square root of the physical length.
-/

open Finset Filter Real GallagerOuter
open scoped Topology

namespace PatternLoss

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
  {loss : ∀ n, Ω n → Finset (Fin n)} {μ : ∀ n, Ω n → ℝ}
  {W : ℕ} {x : ℕ → ℝ} {R : ℝ}

/-- Uniformly bounded check weight and degree, with explicit scales for
distance and reliability. Both the constant c and check bound W must be
fixed before taking the length limit. -/
def SparseRate (loss : ∀ n, Ω n → Finset (Fin n)) (μ : ∀ n, Ω n → ℝ)
    (W : ℕ) (x : ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ S : StabCode (Fin n),
    S.HasBoundedChecks W W ∧ R * n ≤ S.numLogical ∧
    (∃ d : ℕ, c * x n ≤ d ∧ S.DistGE d) ∧
    erasureFailure (loss n) S (μ n) ≤ exp (-(c * x n))

/-- Operational consequence with a flag-only decoder. -/
theorem SparseRate.stabilizerAchievable (h : SparseRate loss μ W x R)
    (hμ : ∀ n a, 0 ≤ μ n a) (h₁ : ∀ n, ∑ a, μ n a = 1) (hx : Tendsto x atTop atTop) :
    StabilizerAchievable loss μ R := by
  obtain ⟨c, hc, hs⟩ := h
  have he := tendsto_exp_neg_atTop_nhds_zero.comp (hx.const_mul_atTop hc)
  intro ε hε
  filter_upwards [hs, he.eventually_lt_const hε] with n hn hε'
  obtain ⟨S, _, hk, _, hf⟩ := hn
  obtain ⟨U, D, hd, hl⟩ := exists_fidelity_of_failure (loss n) S (hμ n) (h₁ n)
  refine ⟨_, S, rfl, U, D, ?_, hd, hl.trans (hf.trans hε'.le)⟩
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (Nat.cast_nonneg n)).trans hk

variable {α : ℕ → Type} [∀ n, Fintype (α n)] [∀ n, DecidableEq (α n)]
  {β : Type} [Fintype β] [DecidableEq β] {m r : ℕ} {T : StabCode (Fin m)}

/-- **Amplification at all sufficiently large sizes.** Disjoint trigger
groups need only dominate the losses on their associated inner blocks.
They may leave a remainder of unused sites and triggers. -/
theorem sparse_rate_of_blocks (hr : 14 ≤ r) (hm : 0 < m)
    (E : ∀ n, Finset (α n) → Finset (Fin n)) (p : ∀ n, α n → ℝ)
    (hp : ∀ n j, 0 ≤ p n j) (hp' : ∀ n j, p n j ≤ 1)
    (inner : Finset β → Finset (Fin m))
    (h : ∀ n t : ℕ, size r * m * t ^ 2 ≤ n →
      ∃ (a : Sites r t × Fin m ↪ Fin n) (e : Sites r t × β ↪ α n),
        (∀ A i, (univ.filter fun j => a (i, j) ∈ E n A) ⊆
          inner (univ.filter fun j => e (i, j) ∈ A)) ∧
        ∀ i, erasureFailure inner T (faultWeight fun j => p n (e (i, j))) ≤ blockBudget r)
    (hR : R * ((size r * m : ℕ) : ℝ) < ((payload r * T.numLogical : ℕ) : ℝ)) :
    SparseRate E (fun n => faultWeight (p n)) (2 * r * m) (fun n => √n) R := by
  obtain ⟨c, hc, ht⟩ := square_packing (Nat.mul_pos (size_pos hr) hm) hR
  refine ⟨c, hc, ?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨t, hfit, hrate, hdist, herr⟩ := hn
  obtain ⟨a, e, hdom, hprob⟩ := h n t hfit
  obtain ⟨S, hW, hk, hd, he⟩ := sparse_blocks hr hm (E n) (p n) (hp n) (hp' n) a e inner hdom hprob
  refine ⟨S, hW, hrate.trans (Nat.cast_le.mpr ?_), ⟨t + 1, hdist, hd⟩, he.trans ?_⟩
  · rwa [Nat.mul_right_comm (payload r)] at hk
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)) herr
  rw [Nat.mul_right_comm (size r)] at hfit
  exact (Nat.le_mul_of_pos_right _ hm).trans hfit

/-- Rate margin for m copies of a register with at most d logical
qubits per copy, expressed in qubits per copy. -/
theorem outer_rate_margin_of_le {k d : ℕ} (hr : 14 ≤ r) (hm : 0 < m)
    {δ : ℝ} (hδ : 28 * (d : ℝ) < δ * r) (hk : (R + δ) * m ≤ k)
    (hc : (k : ℝ) ≤ (m : ℝ) * d) :
    R * ((size r * m : ℕ) : ℝ) < ((payload r * k : ℕ) : ℝ) := by
  have hs : (0 : ℝ) < size r := Nat.cast_pos.mpr (size_pos hr)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hb : (r : ℝ) * size r ≤ r * (payload r : ℝ) + 28 * size r := by
    exact_mod_cast redundancy hr
  push_cast
  apply lt_of_mul_lt_mul_left _ hr'.le
  linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 28 * (size r : ℝ) by positivity),
    mul_lt_mul_of_pos_right hδ (show 0 < m * (size r : ℝ) by positivity),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ r * (size r : ℝ) by positivity)]

/-- At most 28/r of the inner rate is spent on outer checks. -/
theorem outer_rate_margin (hr : 14 ≤ r) (hm : 0 < m)
    {δ : ℝ} (hδ : 28 < δ * r) (hk : (R + δ) * m ≤ T.numLogical) :
    R * ((size r * m : ℕ) : ℝ) < ((payload r * T.numLogical : ℕ) : ℝ) := by
  have hc : (T.numLogical : ℝ) ≤ m := by
    exact_mod_cast (show T.numLogical ≤ m from (Nat.sub_le _ _).trans (Fintype.card_fin _).le)
  exact outer_rate_margin_of_le (d := 1) hr hm (by simpa using hδ) hk (by simpa using hc)

/-- Choose the outer checks before selecting an inner code. Only the
target rate and the guaranteed inner rate enter this choice. -/
theorem exists_outer_margin {x : ℝ} (hR : 0 ≤ R) (hx : R < x) :
    ∃ r : ℕ, 14 ≤ r ∧ ∀ {m k : ℕ}, 0 < m → x * m ≤ k →
      R * ((size r * m : ℕ) : ℝ) < ((payload r * k : ℕ) : ℝ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max 14 (28 * x / (x - R)))
  obtain ⟨hr₀, hδ⟩ := max_lt_iff.mp hr
  have hr₁ : 14 ≤ r := by exact_mod_cast hr₀.le
  rw [div_lt_iff₀ (sub_pos.mpr hx)] at hδ
  have hs : (0 : ℝ) < size r := Nat.cast_pos.mpr (size_pos hr₁)
  have hb : (r : ℝ) * size r ≤ r * (payload r : ℝ) + 28 * size r := by
    exact_mod_cast redundancy hr₁
  have he : R * size r < x * payload r := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg r)
    linarith only [mul_lt_mul_of_pos_right hδ hs, mul_le_mul_of_nonneg_left hb (hR.trans hx.le)]
  refine ⟨r, hr₁, fun {m k} hm hk => ?_⟩
  push_cast
  linarith only [mul_lt_mul_of_pos_right he (Nat.cast_pos.mpr hm),
    mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (payload r))]

end PatternLoss
