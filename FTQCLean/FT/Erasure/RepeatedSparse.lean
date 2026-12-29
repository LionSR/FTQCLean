/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.PatternCapacity
import FTQCLean.FT.Erasure.SparseCapacity

/-!
# Sparse stabilizers attain the repeated-array stabilizer threshold

An inner block spans as many arrays as its rate and reliability require.
Failures on disjoint groups of copies multiply exactly. Interleaving a
high-rate sparse outer code therefore preserves the regularized rate,
even when every individual array has arbitrary spatial correlations.
-/

open Finset Filter Real GallagerOuter SmallSetFlip
open scoped Topology

namespace PatternLoss

variable {ι Ω ν κ γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
  {X : Ω → Finset ι} {u : Ω → ℝ} {m n r t : ℕ} {R : ℝ}

open Classical in
/-- Exact cylinder probabilities for events reading disjoint groups
of i.i.d. symbols. Unused coordinates are unrestricted. -/
theorem productWeight_block_events (hu : ∑ a, u a = 1) (e : γ × κ ↪ ν)
    (P : (κ → Ω) → Prop) [DecidablePred P] (C : Finset γ) :
    (∑ a with ∀ i ∈ C, P (fun j => a (e (i, j))), productWeight ν u a) =
      (∑ b with P b, productWeight κ u b) ^ C.card := by
  let f (x : γ × κ → Ω) : ℝ := if ∀ i ∈ C, P (fun j => x (i, j)) then 1 else 0
  have he := productWeight_restrict hu e f
  have hl : (∑ a with ∀ i ∈ C, P (fun j => a (e (i, j))), productWeight ν u a) =
      ∑ a, productWeight ν u a * f (a ∘ e) := by
    simp only [f, Function.comp_apply, mul_ite, mul_one, mul_zero, sum_filter]
  rw [hl, he, ← (Equiv.curry γ κ Ω).symm.sum_comp]
  let g (i : γ) (b : κ → Ω) := productWeight κ u b * if i ∈ C then (if P b then 1 else 0) else 1
  have hg (i : γ) : ∑ b, g i b = if i ∈ C then ∑ b with P b, productWeight κ u b else 1 := by
    by_cases hi : i ∈ C
    · simp [hi, g, sum_filter]
    simp [hi, g, sum_productWeight _ hu]
  have hsum := Fintype.prod_sum g
  simp only [hg, Fintype.prod_ite_mem, prod_const] at hsum
  rw [hsum]
  refine sum_congr rfl fun x _ => ?_
  simp only [g, prod_mul_distrib, Fintype.prod_ite_mem, prod_boole, f, productWeight,
    DiscreteEntropy.iid, Fintype.prod_prod_type]
  congr 2

variable (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)

include hp hu in
/-- Place the inner blocks on disjoint groups, in any order. -/
theorem sparse_parallel_blocks (hr : 14 ≤ r) (e : Sites r t × Fin m ↪ Fin n)
    (T : StabCode (ι × Fin m)) (ht : 0 < Fintype.card ι * m)
    (hf : erasureFailure (parallel (Fin m) X) T (productWeight (Fin m) u) ≤ blockBudget r) :
    ∃ W : StabCode (ι × Fin n),
      W.HasBoundedChecks (2 * r * (Fintype.card ι * m)) (2 * r * (Fintype.card ι * m)) ∧
      payload r * t ^ 2 * T.numLogical ≤ W.numLogical ∧ W.DistGE (t + 1) ∧
      erasureFailure (parallel (Fin n) X) W (productWeight (Fin n) u) ≤
        ((size r * t ^ 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := by
  classical
  let a : Sites r t × (ι × Fin m) ↪ ι × Fin n :=
    ⟨fun y => (y.2.1, e (y.1, y.2.2)), by
      rintro ⟨i, x, j⟩ ⟨i', x', j'⟩ he
      change (x, e (i, j)) = (x', e (i', j')) at he
      have hh : (i, j) = (i', j') := e.injective (Prod.mk.inj he).2
      exact Prod.ext (Prod.mk.inj hh).1 (Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj hh).2)⟩
  let P (z : Fin m → Ω) := ¬ T.CorrectsErasure (parallel (Fin m) X z)
  let B (z : Fin n → Ω) := univ.filter fun i => P (fun j => z (e (i, j)))
  have hB : IsLocalStochasticSet (productWeight (Fin n) u) B (blockBudget r) := by
    intro C
    have h := productWeight_block_events hu e P C
    have h₀ : 0 ≤ ∑ b with P b, productWeight (Fin m) u b :=
      sum_nonneg fun _ _ => productWeight_nonneg _ hp _
    refine le_trans ?_ (pow_le_pow_left₀ h₀ hf C.card)
    refine le_of_eq (Eq.trans ?_ h)
    refine sum_congr ?_ fun _ _ => rfl
    ext z
    simp [B, subset_iff]
  refine sparse_blocks_of_local hr ht T (by simp) (parallel (Fin n) X)
    (productWeight_nonneg _ hp) a B hB ?_
  intro z i hi
  have he : (univ.filter fun j => a (i, j) ∈ parallel (Fin n) X z) =
      parallel (Fin m) X (fun j => z (e (i, j))) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_parallel]
    rfl
  rw [he]
  exact not_not.mp fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Sparse performance in logical qubits per array, with a common
length-independent bound on check weight and qubit degree. -/
def SparseRepeatedRate (X : Ω → Finset ι) (u : Ω → ℝ) (R : ℝ) : Prop :=
  ∃ W : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ S : StabCode (ι × Fin n),
    S.HasBoundedChecks W W ∧ R * n ≤ S.numLogical ∧
    (∃ d : ℕ, c * √n ≤ d ∧ S.DistGE d) ∧
    erasureFailure (parallel (Fin n) X) S (productWeight (Fin n) u) ≤ exp (-(c * √n))

include hp hu in
/-- One fixed finite inner code suffices for all large block lengths. -/
theorem sparse_parallel_of_inner (hr : 14 ≤ r) (hm : 0 < m)
    (T : StabCode (ι × Fin m)) (ht : 0 < Fintype.card ι * m)
    (hf : erasureFailure (parallel (Fin m) X) T (productWeight (Fin m) u) ≤ blockBudget r)
    (hR : R * ((size r * m : ℕ) : ℝ) < ((payload r * T.numLogical : ℕ) : ℝ)) :
    SparseRepeatedRate X u R := by
  obtain ⟨c, hc, hs⟩ := square_packing (Nat.mul_pos (size_pos hr) hm) hR
  refine ⟨2 * r * (Fintype.card ι * m), c, hc, ?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨t, hfit, hrate, hdist, herr⟩ := hn
  rw [Nat.mul_right_comm (size r)] at hfit
  let e : Sites r t × Fin m ↪ Fin n := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [Fintype.card_prod, Fintype.card_fin, card_sites]; exact hfit))
  obtain ⟨S, hW, hk, hd, he⟩ := sparse_parallel_blocks hp hu hr e T ht hf
  refine ⟨S, hW, hrate.trans (Nat.cast_le.mpr ?_), ⟨t + 1, hdist, hd⟩, he.trans ?_⟩
  · rwa [Nat.mul_right_comm (payload r)] at hk
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)) herr
  exact (Nat.le_mul_of_pos_right _ hm).trans hfit

include hp hu in
/-- **Sparsity costs no asymptotic rate.** The inner array size, the
joint loss law and the gap to the optimal stabilizer rate may affect
the constants, but the number of independent repetitions may not. -/
theorem repeated_sparse (hR : 0 ≤ R) (hr : R < repeatedRate X u) :
    SparseRepeatedRate X u R := by
  let δ := (repeatedRate X u - R) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨r, hr'⟩ := exists_nat_gt (max 14 (28 * (Fintype.card ι : ℝ) / δ))
  obtain ⟨hr₀, hrδ⟩ := max_lt_iff.mp hr'
  have hr₁ : 14 ≤ r := by exact_mod_cast hr₀.le
  rw [div_lt_iff₀ hδ, mul_comm (r : ℝ)] at hrδ
  obtain ⟨c, hc, hs⟩ := repeated_below (X := X) hp hu (R := R + δ)
    (by positivity) (by unfold δ; linarith)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul 2
  rw [mul_zero] at he
  obtain ⟨m, ⟨⟨T, hk, hf⟩, hm⟩, he'⟩ :=
    ((hs.and (eventually_gt_atTop 0)).and (he.eventually_lt_const (blockBudget_pos r))).exists
  have hT : T.numLogical ≤ Fintype.card ι * m := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (Nat.le_add_left T.numLogical T.rank).trans_eq T.rank_add_numLogical
  have ht : 0 < Fintype.card ι * m :=
    lt_of_lt_of_le (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)) hT
  refine sparse_parallel_of_inner hp hu hr₁ hm T ht (hf.trans he'.le)
    (outer_rate_margin_of_le hr₁ hm hrδ hk ?_)
  rw [mul_comm]
  exact_mod_cast hT

include hp hu in
/-- Above threshold even the probability that the observed erasure is
exactly correctable decays exponentially, with no check restriction. -/
theorem repeated_above_failure (hr : repeatedRate X u < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (S : StabCode (ι × Fin m)), R * m ≤ S.numLogical →
      1 - exp (-(c * m)) ≤
        erasureFailure (parallel (Fin m) X) S (productWeight (Fin m) u) := by
  obtain ⟨c, hc, he⟩ := repeated_above hp hu hr
  refine ⟨c, hc, fun m S hk => ?_⟩
  obtain ⟨U⟩ := QCode.nonempty_encoder S.codeSpace
  rw [S.finrank_codeSpace] at U
  obtain ⟨D, hd, hf⟩ := (optimal_fidelity (parallel (Fin m) X) (productWeight_nonneg _ hp) U).1
  exact (sub_le_sub_left (hf.symm.trans_le (he m S hk U hd)) _).trans
    (failure_bounds _ S (productWeight_nonneg _ hp) (sum_productWeight _ hu)).1

include hp hu in
theorem SparseRepeatedRate.le (h : SparseRepeatedRate X u R) : R ≤ repeatedRate X u := by
  by_contra! hr
  obtain ⟨_, c, hc, h⟩ := h
  obtain ⟨d, hd, he⟩ := repeated_above_failure hp hu hr
  have he₁ := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  have he₂ := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  obtain ⟨m, ⟨S, _, hk, _, hf⟩, hm⟩ := (h.and ((he₁.add he₂).eventually_lt_const
    (show (0 : ℝ) + 0 < 1 by norm_num))).exists
  simp only [Function.comp_apply] at hm
  linarith only [hm, (he m S hk).trans hf]

include hp hu in
/-- Joint complement symmetry is the sole obstruction at mean half
loss, even when both receivers separately require sparse codes of
growing distance at a common positive rate. -/
theorem HalfLoss.sparse_pair_iff (h : HalfLoss X u) :
    (∃ R : ℝ, 0 < R ∧ SparseRepeatedRate X u R ∧
      SparseRepeatedRate (fun a => (X a)ᶜ) u R) ↔ ¬ComplementSymmetric X u := by
  constructor
  · rintro ⟨R, hr, hh, _⟩ hs
    exact hr.not_ge (((hh.le hp hu).trans (repeatedRate_le_quantumCapacity hp hu)).trans_eq
      (hs.quantumCapacity_zero hp hu))
  rw [complementSymmetric_iff]
  push Not
  rintro ⟨T, ht⟩
  have ht' := abs_pos.mpr ht
  refine ⟨|supportGap X u T| / 2, by positivity, repeated_sparse hp hu (by positivity) ?_,
    repeated_sparse hp hu (by positivity) ?_⟩
  · exact (half_lt_self ht').trans_le ((h.abs_supportGap_le hu T).trans
      (stabilizerOptimum_le_repeatedRate _ hp hu))
  have hh := h.compl.abs_supportGap_le hu T
  rw [supportGap_compl, abs_neg] at hh
  exact (half_lt_self ht').trans_le (hh.trans (stabilizerOptimum_le_repeatedRate _ hp hu))

end PatternLoss
