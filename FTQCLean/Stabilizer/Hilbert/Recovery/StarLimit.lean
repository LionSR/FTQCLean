/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.CriticalStars
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Low-noise limit of the weighted star formula

Each mask probability may have a different coefficient at its
nominal order. On stars containing a lighter mask we only need
one such mask to have positive leading probability.
-/

open Filter
open scoped Topology
open Finset Matrix Pauli KrausFamily IndependentNoise Capacity

namespace StabCode

variable {ι κ I : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {S : StabCode ι} {t d : ℕ} {U : Finset κ → Pauli ι} {μ : Finset κ → ℝ}
  {w : Finset κ → ℝ} {ν : ℝ → Finset κ → ℝ}

/-- Pointwise leading behavior in the number of marked locations. -/
def PatternScaling (ν : ℝ → Finset κ → ℝ) (w : Finset κ → ℝ) : Prop :=
  ∀ X, Tendsto (fun p => ν p X / p ^ X.card) (𝓝[>] 0) (𝓝 (w X))

omit [Fintype κ] [DecidableEq κ] in
theorem PatternScaling.higher (hw : PatternScaling ν w) {X} (ht : t < X.card) :
    Tendsto (fun p => ν p X / p ^ t) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (hw X).mul (hi.pow (X.card - t))
  rw [zero_pow (by omega : X.card - t ≠ 0), mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 0 < p := hp
  rw [show p ^ X.card = p ^ (X.card - t) * p ^ t by
    rw [← pow_add, Nat.sub_add_cancel ht.le]]
  field_simp

omit [DecidableEq κ] in
theorem PatternScaling.tail (hw : PatternScaling ν w) (t : ℕ) :
    Tendsto (fun p => (∑ X with t < X.card, ν p X) / p ^ t) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [Finset.sum_div]
  have h (X : Finset κ) (hx : X ∈ univ.filter (fun X : Finset κ => t < X.card)) :=
    hw.higher (X := X) (mem_filter.mp hx).2
  simpa using tendsto_finsetSum _ h

namespace CriticalStars

variable (A : S.CriticalStars U t I)

/-- A lighter alternative forces full payment for the center. Otherwise
one takes the smaller of the two leading masses. -/
noncomputable def term (w : Finset κ → ℝ) (i : I) :=
  if ∃ Y ∈ A.leaves i, Y.card < t then w (A.center i)
  else min (w (A.center i)) (∑ Y ∈ A.leaves i, w Y)

omit [Fintype κ] in
theorem eventually_ordered [Finite I] (hw : PatternScaling ν w)
    (hn : ∀ᶠ p in 𝓝[>] 0, ∀ X, 0 ≤ ν p X)
    (hpos : ∀ i, (∃ Y ∈ A.leaves i, Y.card < t) →
      ∃ Y ∈ A.leaves i, Y.card < t ∧ 0 < w Y) :
    ∀ᶠ p in 𝓝[>] 0, A.Ordered (ν p) := by
  unfold Ordered
  refine eventually_all.mpr fun i => ?_
  by_cases h : ∃ Y ∈ A.leaves i, Y.card < t
  · obtain ⟨Y, hY, ht, hy⟩ := hpos i h
    have hz := hw.higher (X := A.center i) (ht.trans_eq (A.size i).symm)
    filter_upwards [self_mem_nhdsWithin, hn, hz.eventually_lt (hw Y) hy] with p hp hp' hh
    intro _
    have hlt : 0 < p := hp
    exact ((div_lt_div_iff_of_pos_right (pow_pos hlt _)).mp hh).le.trans
      (single_le_sum (fun X _ => hp' X) hY)
  · exact Eventually.of_forall fun _ hh => (h hh).elim

variable [Fintype I]

omit [Fintype κ] in
theorem tendsto_cost (hw : PatternScaling ν w) (ho : ∀ᶠ p in 𝓝[>] 0, A.Ordered (ν p)) :
    Tendsto (fun p => A.cost (ν p) / p ^ t) (𝓝[>] 0) (𝓝 (∑ i, A.term w i)) := by
  simp_rw [cost, Finset.sum_div]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h := hw (A.center i)
  rw [A.size i] at h
  unfold term
  split
  · rename_i ht
    refine h.congr' ?_
    filter_upwards [ho] with p hp
    rw [min_eq_left (hp i ht)]
  · rename_i ht
    have hh (Y : Finset κ) (hY : Y ∈ A.leaves i) :
        Tendsto (fun p => ν p Y / p ^ t) (𝓝[>] 0) (𝓝 (w Y)) := by
      have hy : Y.card = t := (A.small i Y hY).eq_of_not_lt fun h => ht ⟨Y, hY, h⟩
      simpa only [hy] using hw Y
    refine (h.min (tendsto_finsetSum _ hh)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have h₀ : 0 < p := hp
    rw [← Finset.sum_div, min_div_div_right (pow_nonneg h₀.le _)]

/-- **Exact leading loss with unequal and correlated fault weights.**
This infimum permits an arbitrary rate-dependent quantum recovery. -/
theorem tendsto_lawOptimum [DecidableEq ι] {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hd : S.DistGE d) (ht : t < d)
    (hu' : ∀ X : Finset κ, (U X).support.card ≤ X.card)
    (V : Encoder S.codeSpace B)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ L : KrausFamily B B, L.IsTP → 1 - entFidelity L.map ≤ loss L)
    (hu : ∀ L : KrausFamily B B, L.IsTP → loss L ≤ diamondNorm (LinearMap.id - L.map) / 2)
    (hw : PatternScaling ν w) (hn : ∀ᶠ p in 𝓝[>] 0, ∀ X, 0 ≤ ν p X)
    (hs : ∀ᶠ p in 𝓝[>] 0, ∑ X, ν p X = 1)
    (hpos : ∀ i, (∃ Y ∈ A.leaves i, Y.card < t) →
      ∃ Y ∈ A.leaves i, Y.card < t ∧ 0 < w Y) :
    Tendsto (fun p => lawOptimum V U loss (ν p) / p ^ t)
      (𝓝[>] 0) (𝓝 (∑ i, A.term w i)) := by
  have ho := A.eventually_ordered hw hn hpos
  have h := A.tendsto_cost hw ho
  have h' := h.add (hw.tail t)
  rw [add_zero] at h'
  have hb : ∀ᶠ p in 𝓝[>] 0,
      A.cost (ν p) / p ^ t ≤ lawOptimum V U loss (ν p) / p ^ t ∧
      lawOptimum V U loss (ν p) / p ^ t ≤
        A.cost (ν p) / p ^ t + (∑ X with t < X.card, ν p X) / p ^ t := by
    filter_upwards [self_mem_nhdsWithin, hn, hs, ho] with p hp hn' hs' ho'
    have h₀ : 0 < p := hp
    obtain ⟨ha, hb⟩ := A.bounds hd ht hu' V loss hl hu hn' hs' ho'
    rw [← add_div]
    exact ⟨div_le_div_of_nonneg_right ha (pow_nonneg h₀.le _),
      div_le_div_of_nonneg_right hb (pow_nonneg h₀.le _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h h'
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end CriticalStars

variable {q : ℝ → κ → ℝ} {ρ : κ → ℝ}

/-- Location-dependent rates need only have a first-order limit. -/
def RateScaling (q : ℝ → κ → ℝ) (ρ : κ → ℝ) : Prop :=
  ∀ i, Tendsto (fun p => q p i / p) (𝓝[>] 0) (𝓝 (ρ i))

omit [Fintype κ] [DecidableEq κ] in
theorem RateScaling.tendsto_zero (h : RateScaling q ρ) (i : κ) :
    Tendsto (fun p => q p i) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (h i).mul hi
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact div_mul_cancel₀ _ (show 0 < p from hp).ne'

theorem RateScaling.pattern (h : RateScaling q ρ) :
    PatternScaling (fun p => faultWeight (q p)) (fun X => ∏ i ∈ X, ρ i) := by
  intro X
  have hf := tendsto_finsetProd X (fun i _ => h i)
  have hg := tendsto_finsetProd Xᶜ (fun i _ => (h.tendsto_zero i).const_sub 1)
  simp only [sub_zero, prod_const_one] at hg
  have hh := hf.mul hg
  rw [mul_one] at hh
  refine hh.congr' (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [prod_div_distrib, prod_const, faultWeight, div_mul_eq_mul_div]

/-- **Independent faults at different rates.** No lower bound is needed
at locations outside the lighter alternatives that force a center. -/
theorem CriticalStars.tendsto_independent [Fintype I] (A : S.CriticalStars U t I)
    [DecidableEq ι] {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hd : S.DistGE d) (ht : t < d)
    (hu' : ∀ X : Finset κ, (U X).support.card ≤ X.card)
    (V : Encoder S.codeSpace B)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ L : KrausFamily B B, L.IsTP → 1 - entFidelity L.map ≤ loss L)
    (hu : ∀ L : KrausFamily B B, L.IsTP → loss L ≤ diamondNorm (LinearMap.id - L.map) / 2)
    (hr : RateScaling q ρ) (hn : ∀ᶠ p in 𝓝[>] 0, ∀ i, 0 ≤ q p i)
    (hpos : ∀ i, (∃ Y ∈ A.leaves i, Y.card < t) →
      ∃ Y ∈ A.leaves i, Y.card < t ∧ ∀ j ∈ Y, 0 < ρ j) :
    Tendsto (fun p => lawOptimum V U loss (faultWeight (q p)) / p ^ t)
      (𝓝[>] 0) (𝓝 (∑ i, A.term (fun X => ∏ j ∈ X, ρ j) i)) := by
  refine A.tendsto_lawOptimum hd ht hu' V loss hl hu hr.pattern ?_
    (Eventually.of_forall (fun _ => sum_faultWeight _)) ?_
  · have hh : ∀ᶠ p in 𝓝[>] 0, ∀ i, q p i < 1 :=
      eventually_all.mpr fun i => (hr.tendsto_zero i).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hn, hh] with p hp hp'
    exact faultWeight_nonneg hp (fun i => (hp' i).le)
  · intro i h
    obtain ⟨Y, hh, hy, hp⟩ := hpos i h
    exact ⟨Y, hh, hy, prod_pos hp⟩

end StabCode
