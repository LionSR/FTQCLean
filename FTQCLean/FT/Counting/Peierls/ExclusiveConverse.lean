/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.ExclusiveCrossing
import FTQCLean.FT.Decoding.DecoderFailure

/-!
# A decoder-independent lower bound for matching graphs

Independent exclusive locations along many boundary crossings give
an exponentially contracting upper bound on the advantage of every
syndrome decoder. The decoder can use all checks jointly, and faults
at the other locations need not be rare.
-/

open Finset IndependentAmbiguity

namespace MatchingGraph

variable {Con Obs ι V I : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)
  [Fintype I] [DecidableEq I] [DecidableEq ι] {σ : ι → I} {q : ι → ℝ}
  {m : ℕ} {p : ℝ}

private def score (dec : Decoder P) (σ : ι → I) (x : I → Option ι) : ℝ :=
  if dec.Fails (F2.indicator (choicePath σ x)) then -1 else 1

private theorem score_mean (dec : Decoder P) :
    ∑ x, productWeight (siteProb σ q) x * score dec σ x =
      1 - 2 * dec.failProb (exclusiveWeight σ q) := by
  have h := sum_productWeight (sum_siteProb (σ := σ) (q := q))
  rw [Decoder.failProb,sum_exclusiveWeight,← h,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold score productWeight
  split <;> ring

private theorem opposed_crossing (o : Obs) {site : Fin (m + 1) → I} {v : ℕ → V}
    (hinj : Function.Injective site) (hA : v 0 ∈ G.A) (hB : v (m + 1) ∈ G.B)
    (hsep : v (m + 1) ∉ G.A) (dec : Decoder P) :
    Opposed (univ.image site) (G.rowEvent σ site v) (score dec σ) := by
  intro z a x hx y hy
  have hl := G.logical_row o hinj hA hB hsep z hx hy
  have hd := dec.fails_or_fails_add
    (F2.indicator (choicePath σ ((univ.image site).piecewise x z))) hl
  rw [← add_assoc,F2.vec_add_self,zero_add] at hd
  unfold score
  split_ifs <;> norm_num
  tauto

/-- Loss of distinguishing advantage from a single row of length `m+1`. -/
def rowLoss (m : ℕ) (p : ℝ) : ℝ := 2 * (m.choose ((m + 1) / 2) : ℝ) * pairMass m p

/-- Failure forced by `n` disjoint rows. -/
noncomputable def crossingBound (m n : ℕ) (p : ℝ) := (1 - (1 - rowLoss m p) ^ n) / 2

open Classical in
/-- **Exclusive crossing converse.** All sites in the rows are distinct.
At each such site row `r` has an effective bit rate `rate r` between
`p` and `1/2`. The symbols at a site can realize the bit in any way,
including by several mutually exclusive faults. -/
theorem failProb_ge_crossingBound {R : Type*} [Fintype R] (o : Obs)
    (site : R → Fin (m + 1) → I) (v : R → ℕ → V)
    (hinj : Function.Injective (Function.uncurry site))
    (hA : ∀ r, v r 0 ∈ G.A) (hB : ∀ r, v r (m + 1) ∈ G.B)
    (hsep : ∀ r, v r (m + 1) ∉ G.A)
    (hq : ∀ μ, 0 ≤ q μ) (h1 : ∀ i, ∑ μ with σ μ = i, q μ ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (rate : R → ℝ)
    (hl : ∀ r, p ≤ rate r) (hu : ∀ r, rate r ≤ 1 / 2)
    (hbit : ∀ r i b, bernoulliWeight (rate r) b ≤
      ∑ x with G.bitChoice σ (site r i) s(v r i, v r (i + 1 : ℕ)) b x,
        siteProb σ q (site r i) x)
    (dec : Decoder P) :
    crossingBound m (Fintype.card R) p ≤ dec.failProb (exclusiveWeight σ q) := by
  have hi (r) : Function.Injective (site r) :=
    fun _ _ e => (Prod.mk.inj (hinj (a₁ := (r,_)) (a₂ := (r,_)) e)).2
  let S := fun r => univ.image (site r)
  let B := fun r => G.rowEvent σ (site r) (v r)
  have hd (r s : R) (hrs : r ≠ s) : Disjoint (S r) (S s) := by
    apply disjoint_left.mpr
    intro i hir his
    obtain ⟨j,-,hj⟩ := mem_image.mp hir
    obtain ⟨k,-,hk⟩ := mem_image.mp his
    exact hrs (Prod.mk.inj (hinj (a₁ := (r,j)) (a₂ := (s,k)) (hj.trans hk.symm))).1
  have pairs (r) : Pairs (productWeight (siteProb σ q)) (B r) (pairMass m p) :=
    pairs_of_bits (hi r) sum_siteProb
      (fun _ _ _ _ h h' => G.bitChoice_unique h h') hp (hl r) (hu r) (hbit r)
  have hs := IndependentAmbiguity.bound univ S B (siteProb_nonneg hq h1)
    sum_siteProb (pairMass_nonneg hp (by linarith) m) pairs hd
    (f := score dec σ) (M := 1) (fun x => by unfold score; split <;> norm_num)
    (fun r _ => G.opposed_crossing o (hi r) (hA r) (hB r) (hsep r) dec)
  rw [score_mean,mul_one,card_univ,card_patterns] at hs
  unfold crossingBound rowLoss
  linarith

end MatchingGraph
