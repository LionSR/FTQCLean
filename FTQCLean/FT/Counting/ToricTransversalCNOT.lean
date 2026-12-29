/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricSpacetimePathThreshold

/-!
# Two toric blocks coupled by a transversal CNOT

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.3: a transversal CNOT executed at
time `0` propagates the bit flips of block 1 into block 2. The chain
`E_{1,before} + E_{2,before} + E_{2,after}` has the same boundary as the corresponding syndrome
chain, and its horizontal projection identifies the damaged links of block 2 after the gate.
It is decoded by minimum weight; it "has in effect been selected from a distribution in which the
error probabilities are `(2p(1-p), 2q(1-q))` before the gate, and `(p, q)` after the gate".

Here the faults of the two blocks form one fault set on `Loc ⊕ Loc`, with any local stochastic
joint distribution `W`. The combined pattern of block 2 is `(F₁ ∩ B) ∆ F₂` (`combine`), where
`B` is the set of locations before the gate. Its distribution (`pushforward`) is local stochastic
with rate `r₁ + r₂` before the gate and `r₂` after it (`isLocalStochastic_combine`); the bit
flips of block 1 alone keep the rate `r₁` (`isLocalStochastic_left`).

For local stochastic noise the rate of a symmetric difference is `r₁ + r₂`: the probability that
a fixed set lies in `F₁ ∆ F₂` is at most `∏ (r₁ + r₂)`. For independent Bernoulli noise
(`faultWeight r`), `pushforward_combine_faultWeight` proves the exact distributional identity
`pushforward (combine B) (faultWeight r) = faultWeight (combineRateIndep B r)`, where
`combineRateIndep B r l = r₁ + r₂ - 2 r₁ r₂` on `B` (equal to DKLP's exact `2p(1 - p)` when
`r₁ = r₂ = p`) and `r₂` off `B`. The bound on the failure of the decoding of block 2
(`prob_logicalFailure_le_combine`) is the memory bound of DKLP §5.3
(`Toric.Spacetime.prob_logicalFailure_le_pathTail`) at any rates `(p', q')` dominating the
combined rates, instantiated both at `(2p, 2q)` for general local stochastic noise
(`prob_logicalFailure_le_combine_double`) and at DKLP's exact printed `(2p(1 - p), 2q(1 - q))`
for independent noise (`prob_logicalFailure_le_combine_indep`). A faulty gate is included by
raising the rates of the joint distribution on the slice of the gate, as in DKLP's "increasing the
error probability from `p` to `p + p_CNOT`".

DKLP assert that the failure probability is monotone in the error rates; this is not proved for
the decoder, but the counting bound only uses local stochastic rates, which are monotone
(`IsLocalStochastic.mono`).
-/

open Finset
open scoped symmDiff

namespace TransversalCNOT

variable {Loc J : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype J] [DecidableEq J]

/-- The distribution of `f F` when `F` has distribution `W`. -/
def pushforward (f : Finset J → Finset Loc) (W : Finset J → ℝ) (G : Finset Loc) : ℝ :=
  ∑ F with f F = G, W F

omit [DecidableEq J] in
theorem sum_superset_pushforward (f : Finset J → Finset Loc) (W : Finset J → ℝ)
    (S : Finset Loc) :
    ∑ G with S ⊆ G, pushforward f W G = ∑ F with S ⊆ f F, W F := by
  unfold pushforward
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun F => S ⊆ f F)
    (t := univ.filter fun G => S ⊆ G) (g := f) (fun F hF => by simpa using hF)]
  refine sum_congr rfl fun G hG => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [mem_filter, mem_univ, true_and] at hG ⊢
  constructor
  · rintro rfl
    exact ⟨hG, rfl⟩
  · exact fun h => h.2

/-- **Push-forward of local stochastic noise.** If, for every set `S`, the event `S ⊆ f F` is
witnessed by the members of a family `𝒦 S` whose total weight is at most `∏ l ∈ S, r' l`, then
the distribution of `f F` is local stochastic with rates `r'`. -/
theorem isLocalStochastic_pushforward {W : Finset J → ℝ} {r : J → ℝ}
    (hW : IsLocalStochastic W r) (f : Finset J → Finset Loc) (r' : Loc → ℝ)
    (𝒦 : Finset Loc → Finset (Finset J))
    (witness : ∀ S F, S ⊆ f F → ∃ K ∈ 𝒦 S, K ⊆ F)
    (weight : ∀ S, ∑ K ∈ 𝒦 S, ∏ j ∈ K, r j ≤ ∏ l ∈ S, r' l) :
    IsLocalStochastic (pushforward f W) r' where
  nonneg G := sum_nonneg fun F _ => hW.nonneg F
  sum_eq_one := by
    have := sum_superset_pushforward f W ∅
    simp only [empty_subset, filter_true_of_mem, fun x : Finset Loc => mem_univ x,
      fun x : Finset J => mem_univ x, forall_const] at this
    rw [this, hW.sum_eq_one]
  sum_superset_le S := by
    rw [sum_superset_pushforward]
    exact (hW.sum_le_sum_of_exists_subset _ (𝒦 S) fun F hF => witness S F hF).trans (weight S)

/-- The faults of the first block. -/
def left (F : Finset (Loc ⊕ Loc)) : Finset Loc := univ.filter fun l => Sum.inl l ∈ F

/-- The faults of the second block. -/
def right (F : Finset (Loc ⊕ Loc)) : Finset Loc := univ.filter fun l => Sum.inr l ∈ F

/-- The combined pattern `E_{1,before} + E_{2,before} + E_{2,after}` of DKLP §6.3: the faults of
block 1 before the gate (the set `B`), propagated into block 2, added to the faults of block 2.
-/
def combine (B : Finset Loc) (F : Finset (Loc ⊕ Loc)) : Finset Loc := (left F ∩ B) ∆ right F

/-- The rate of the combined pattern: `r₁ + r₂` before the gate, `r₂` after it. -/
def combineRate (B : Finset Loc) (r : Loc ⊕ Loc → ℝ) (l : Loc) : ℝ :=
  (if l ∈ B then r (Sum.inl l) else 0) + r (Sum.inr l)

/-- **The combined pattern of block 2 is local stochastic** (DKLP §6.3), with rate
`r₁ + r₂` before the gate and `r₂` after it. -/
theorem isLocalStochastic_combine {W : Finset (Loc ⊕ Loc) → ℝ} {r : Loc ⊕ Loc → ℝ}
    (hW : IsLocalStochastic W r) (B : Finset Loc) :
    IsLocalStochastic (pushforward (combine B) W) (combineRate B r) := by
  refine isLocalStochastic_pushforward hW (combine B) (combineRate B r)
    (fun S => (S.filter (· ∈ B)).powerset.image fun U => U.disjSum (S \ U)) ?_ ?_
  · intro S F hS
    refine ⟨(S.filter fun l => l ∈ B ∧ Sum.inl l ∈ F).disjSum
      (S \ S.filter fun l => l ∈ B ∧ Sum.inl l ∈ F), mem_image.mpr ⟨_, ?_, rfl⟩, ?_⟩
    · exact mem_powerset.mpr fun l hl => by
        simp only [mem_filter] at hl ⊢
        exact ⟨hl.1, hl.2.1⟩
    · rintro (l | l) hl
      · simp only [inl_mem_disjSum, mem_filter] at hl
        exact hl.2.2
      · simp only [inr_mem_disjSum, mem_sdiff, mem_filter, not_and] at hl
        have hc := hS hl.1
        simp only [combine, mem_symmDiff, mem_inter, left, right, mem_filter, mem_univ,
          true_and] at hc
        rcases hc with ⟨⟨h1, h2⟩, _⟩ | ⟨h, _⟩
        · exact absurd (hl.2 hl.1 h2) (not_not.mpr h1)
        · exact h
  · intro S
    refine (sum_image_le_of_nonneg fun K _ =>
      prod_nonneg fun j _ => hW.rate_nonneg j).trans ?_
    simp only [prod_disjSum]
    simp only [combineRate]
    rw [prod_add]
    refine (sum_le_sum fun U hU => le_of_eq ?_).trans
      (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (filter_subset _ S)) fun U _ _ =>
        mul_nonneg (prod_nonneg fun l _ => by
          split_ifs
          · exact hW.rate_nonneg _
          · exact le_rfl) (prod_nonneg fun l _ => hW.rate_nonneg _))
    have hUB : ∀ l ∈ U, l ∈ B := fun l hl => (mem_filter.mp (mem_powerset.mp hU hl)).2
    exact congrArg (· * _) (prod_congr rfl fun l hl => by simp [hUB l hl])

/-- The faults of block 1 alone keep their rates. -/
theorem isLocalStochastic_left {W : Finset (Loc ⊕ Loc) → ℝ} {r : Loc ⊕ Loc → ℝ}
    (hW : IsLocalStochastic W r) :
    IsLocalStochastic (pushforward left W) fun l => r (Sum.inl l) := by
  refine isLocalStochastic_pushforward hW left _ (fun S => {S.disjSum ∅}) ?_ ?_
  · intro S F hS
    refine ⟨S.disjSum ∅, mem_singleton_self _, ?_⟩
    rintro (l | l) hl
    · simp only [inl_mem_disjSum] at hl
      simpa [left] using hS hl
    · simp at hl
  · intro S
    simp

omit [Fintype Loc] in
/-- The exact combined rate of `(F₁ ∩ B) ∆ F₂` under independent Bernoulli faults with rates `r`:
`r₁ + r₂ - 2 r₁ r₂` before the gate (`l ∈ B`, equal to `2p(1 - p)` when `r₁ = r₂ = p`) and `r₂`
after the gate (`l ∉ B`), as in DKLP §6.3. -/
def combineRateIndep (B : Finset Loc) (r : Loc ⊕ Loc → ℝ) (l : Loc) : ℝ :=
  if l ∈ B then
    r (Sum.inl l) * (1 - r (Sum.inr l)) + (1 - r (Sum.inl l)) * r (Sum.inr l)
  else
    r (Sum.inr l)

omit [Fintype Loc] in
theorem combineRateIndep_eq_of_mem {B : Finset Loc} {r : Loc ⊕ Loc → ℝ} {l : Loc} (hl : l ∈ B) :
    combineRateIndep B r l =
      r (Sum.inl l) + r (Sum.inr l) - 2 * r (Sum.inl l) * r (Sum.inr l) := by
  simp only [combineRateIndep, hl, ↓reduceIte]
  ring

omit [Fintype Loc] in
theorem combineRateIndep_eq_two_mul {B : Finset Loc} {r : Loc ⊕ Loc → ℝ} {l : Loc} {p : ℝ}
    (hl : l ∈ B) (h1 : r (Sum.inl l) = p) (h2 : r (Sum.inr l) = p) :
    combineRateIndep B r l = 2 * p * (1 - p) := by
  rw [combineRateIndep_eq_of_mem hl, h1, h2]
  ring

omit [Fintype Loc] in
theorem combineRateIndep_nonneg {B : Finset Loc} {r : Loc ⊕ Loc → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) (l : Loc) :
    0 ≤ combineRateIndep B r l := by
  unfold combineRateIndep
  split_ifs
  · have h1 := hr0 (Sum.inl l); have h2 := hr1 (Sum.inl l)
    have h3 := hr0 (Sum.inr l); have h4 := hr1 (Sum.inr l)
    nlinarith
  · exact hr0 (Sum.inr l)

omit [Fintype Loc] in
theorem combineRateIndep_le_one {B : Finset Loc} {r : Loc ⊕ Loc → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) (l : Loc) :
    combineRateIndep B r l ≤ 1 := by
  unfold combineRateIndep
  split_ifs
  · have h1 := hr0 (Sum.inl l); have h2 := hr1 (Sum.inl l)
    have h3 := hr0 (Sum.inr l); have h4 := hr1 (Sum.inr l)
    nlinarith
  · exact hr1 (Sum.inr l)

/-- **Exact push-forward of independent Bernoulli noise under a transversal CNOT** (DKLP §6.3):
when the two blocks suffer independent faults with rates `r : Loc ⊕ Loc → ℝ`, the combined pattern
`(F₁ ∩ B) ∆ F₂` of block 2 has exact independent Bernoulli law `faultWeight (combineRateIndep B r)`
with rate `r₁ + r₂ - 2 r₁ r₂` before the gate (`2p(1 - p)` when `r₁ = r₂ = p`) and `r₂` after it. -/
theorem pushforward_combine_faultWeight (B : Finset Loc) (r : Loc ⊕ Loc → ℝ) (G : Finset Loc) :
    pushforward (combine B) (faultWeight r) G = faultWeight (combineRateIndep B r) G := by
  have hfiber : (univ.filter fun F : Finset (Loc ⊕ Loc) => combine B F = G) =
      univ.powerset.image (fun F₁ : Finset Loc => F₁.disjSum ((F₁ ∩ B) ∆ G)) := by
    ext F
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset, subset_univ]
    constructor
    · intro hF
      refine ⟨left F, ?_⟩
      ext (l | l)
      · simp [left]
      · simp only [inr_mem_disjSum, mem_symmDiff, mem_inter]
        have hmem : l ∈ (left F ∩ B) ∆ right F ↔ l ∈ G := by rw [← hF]; rfl
        simp only [mem_symmDiff, mem_inter, right, mem_filter, mem_univ, true_and] at hmem
        tauto
    · rintro ⟨F₁, rfl⟩
      ext l
      simp only [combine, left, right, mem_symmDiff, mem_inter, mem_filter, mem_univ, true_and,
        inl_mem_disjSum, inr_mem_disjSum]
      tauto
  have hinj : Set.InjOn (fun F₁ : Finset Loc => F₁.disjSum ((F₁ ∩ B) ∆ G))
      (((univ : Finset Loc).powerset : Finset (Finset Loc)) : Set (Finset Loc)) := by
    intro F₁ _ F₁' _ h
    ext l
    have hl := Finset.ext_iff.mp h (Sum.inl l)
    simpa only [inl_mem_disjSum] using hl
  rw [pushforward, hfiber, sum_image hinj]
  have hterm : ∀ F₁ : Finset Loc,
      faultWeight r (F₁.disjSum ((F₁ ∩ B) ∆ G)) =
        (∏ l ∈ F₁, r (Sum.inl l) *
          (if (l ∈ B ∧ l ∉ G) ∨ (l ∉ B ∧ l ∈ G) then r (Sum.inr l) else 1 - r (Sum.inr l))) *
        ∏ l ∈ univ \ F₁, (1 - r (Sum.inl l)) *
          (if l ∈ G then r (Sum.inr l) else 1 - r (Sum.inr l)) := by
    intro F₁
    have hfw : faultWeight r (F₁.disjSum ((F₁ ∩ B) ∆ G)) =
        ∏ a : Loc ⊕ Loc, if a ∈ F₁.disjSum ((F₁ ∩ B) ∆ G) then r a else 1 - r a := by
      rw [faultWeight, Finset.prod_ite, filter_mem_eq_inter, univ_inter]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext a; simp
    rw [hfw, Fintype.prod_sum_type, ← prod_mul_distrib]
    have hsplit : ∀ f : Loc → ℝ,
        (∏ l : Loc, f l) = (∏ l ∈ F₁, f l) * ∏ l ∈ univ \ F₁, f l := by
      intro f
      rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ F₁)]
    rw [hsplit]
    congr 1
    · refine prod_congr rfl fun l hl => ?_
      simp only [inl_mem_disjSum, inr_mem_disjSum, hl, ↓reduceIte, mem_symmDiff, mem_inter,
        true_and]
      by_cases hB : l ∈ B <;> by_cases hG : l ∈ G <;> simp [hB, hG]
    · refine prod_congr rfl fun l hl => ?_
      have hnl : l ∉ F₁ := (mem_sdiff.mp hl).2
      simp only [inl_mem_disjSum, inr_mem_disjSum, hnl, ↓reduceIte, mem_symmDiff, mem_inter,
        false_and, false_or, not_false_eq_true, and_true]
  rw [sum_congr rfl fun F₁ _ => hterm F₁, ← prod_add]
  have hfwG : faultWeight (combineRateIndep B r) G =
      ∏ l : Loc, if l ∈ G then combineRateIndep B r l else 1 - combineRateIndep B r l := by
    rw [faultWeight, Finset.prod_ite, filter_mem_eq_inter, univ_inter]
    congr 1
    refine prod_congr ?_ fun _ _ => rfl
    ext l; simp
  rw [hfwG]
  refine prod_congr rfl fun l _ => ?_
  unfold combineRateIndep
  by_cases hB : l ∈ B <;> by_cases hG : l ∈ G <;> simp only [hB, hG, ↓reduceIte, not_true_eq_false,
    not_false_eq_true, and_true, and_false, or_false, or_true] <;> ring

/-- **Exact local-stochastic rates for independent noise under a transversal CNOT** (DKLP §6.3):
`combineRateIndep B r` (`2p(1 - p)` before the gate and `p` after it for uniform rate `p`). -/
theorem isLocalStochastic_combine_faultWeight {r : Loc ⊕ Loc → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) (B : Finset Loc) :
    IsLocalStochastic (pushforward (combine B) (faultWeight r)) (combineRateIndep B r) := by
  have heq : pushforward (combine B) (faultWeight r) = faultWeight (combineRateIndep B r) :=
    funext (pushforward_combine_faultWeight B r)
  rw [heq]
  exact isLocalStochastic_faultWeight (combineRateIndep_nonneg hr0 hr1)
    (combineRateIndep_le_one hr0 hr1)

end TransversalCNOT

namespace Toric.Spacetime

open TransversalCNOT

variable {L T : ℕ}

/-- The fault locations of two blocks have decidable equality (found directly, the instance
search does not reach it). -/
local instance : DecidableEq (Location L T ⊕ Location L T) := instDecidableEqSum

/-- **Decoding block 2 after a transversal CNOT** (DKLP §6.3). Let the faults of the two blocks
have a local stochastic joint distribution `W` with rates `r`, and let `B` be the locations
before the gate. If the combined rates `r₁ [before] + r₂` are at most `p'` on data links and
`q'` on readout links, with costs matched to the odds of `p'` and `q'`, then minimum-weight
decoding of the combined pattern fails with probability at most
`(6/5) T L² (10 √m') ^ L / (1 - 10 √m')`, `m' = max(p' (1 - p'), q' (1 - q'))`. -/
theorem prob_logicalFailure_le_combine
    {W : Finset (Location L T ⊕ Location L T) → ℝ} {r : Location L T ⊕ Location L T → ℝ}
    (hW : IsLocalStochastic W r) (B : Finset (Location L T)) {p' q' : ℝ}
    (hrate : ∀ l, combineRate B r l ≤ Sum.elim (fun _ => p') (fun _ => q') l)
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p' * b ^ (2 * h) = 1 - p') (ov : q' * b ^ (2 * v) = 1 - q')
    (hr : 10 * Real.sqrt (max (p' * (1 - p')) (q' * (1 - q'))) < 1) :
    ∑ G with logicalFailure cut h v G, pushforward (combine B) W G ≤
      6 / 5 * T * L ^ 2 * (10 * Real.sqrt (max (p' * (1 - p')) (q' * (1 - q')))) ^ L /
        (1 - 10 * Real.sqrt (max (p' * (1 - p')) (q' * (1 - q')))) :=
  prob_logicalFailure_le_pathTail ((isLocalStochastic_combine hW B).mono hrate) hL cut h v hb
    oh ov hr

/-- **Rates `(2p, 2q)`** (DKLP §6.3). If each block has rates at most `p` on data links and `q` on
readout links, decoding block 2 after the gate is no worse than a memory with rates `(2p, 2q)`:
with costs matched to the odds of `2p` and `2q`, it fails with probability at most
`(6/5) T L² (10 √m) ^ L / (1 - 10 √m)`, `m = max(2p (1 - 2p), 2q (1 - 2q))`. -/
theorem prob_logicalFailure_le_combine_double
    {W : Finset (Location L T ⊕ Location L T) → ℝ} {r : Location L T ⊕ Location L T → ℝ}
    (hW : IsLocalStochastic W r) (B : Finset (Location L T)) {p q : ℝ}
    (hrate : ∀ l, r l ≤ Sum.elim (Sum.elim (fun _ => p) fun _ => q)
      (Sum.elim (fun _ => p) fun _ => q) l)
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : 2 * p * b ^ (2 * h) = 1 - 2 * p) (ov : 2 * q * b ^ (2 * v) = 1 - 2 * q)
    (hr : 10 * Real.sqrt (max (2 * p * (1 - 2 * p)) (2 * q * (1 - 2 * q))) < 1) :
    ∑ G with logicalFailure cut h v G, pushforward (combine B) W G ≤
      6 / 5 * T * L ^ 2 * (10 * Real.sqrt (max (2 * p * (1 - 2 * p)) (2 * q * (1 - 2 * q)))) ^ L
        / (1 - 10 * Real.sqrt (max (2 * p * (1 - 2 * p)) (2 * q * (1 - 2 * q)))) := by
  refine prob_logicalFailure_le_combine hW B (fun l => ?_) hL cut h v hb oh ov hr
  have h1 := hrate (Sum.inl l)
  have h2 := hrate (Sum.inr l)
  have h0 := hW.rate_nonneg (Sum.inl l)
  unfold combineRate
  rcases l with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 h0 ⊢ <;>
    split_ifs <;> linarith

/-- **Exact DKLP §6.3 independent-noise rates `(2p(1 - p), 2q(1 - q))`**. If the two blocks suffer
independent faults (`faultWeight r`) with data rates `≤ p ≤ 1/2` and readout rates `≤ q ≤ 1/2`,
then the combined pattern of block 2 has exact independent Bernoulli law with rates at most
`p' = 2p(1 - p)` on data links and `q' = 2q(1 - q)` on readout links (attained before the gate when
both blocks have rate `p, q`, and `p ≤ 2p(1 - p), q ≤ 2q(1 - q)` after the gate); decoding block 2
with costs matched to the odds of `(2p(1 - p), 2q(1 - q))` fails with probability at most
`(6/5) T L² (10 √m) ^ L / (1 - 10 √m)`, `m = max(p' (1 - p'), q' (1 - q'))`. -/
theorem prob_logicalFailure_le_combine_indep
    {r : Location L T ⊕ Location L T → ℝ}
    (hr0 : ∀ j, 0 ≤ r j) (B : Finset (Location L T)) {p q : ℝ}
    (hp : p ≤ 1 / 2) (hq : q ≤ 1 / 2)
    (hrate : ∀ l, r l ≤ Sum.elim (Sum.elim (fun _ => p) fun _ => q)
      (Sum.elim (fun _ => p) fun _ => q) l)
    (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : (2 * p * (1 - p)) * b ^ (2 * h) = 1 - 2 * p * (1 - p))
    (ov : (2 * q * (1 - q)) * b ^ (2 * v) = 1 - 2 * q * (1 - q))
    (hr : 10 * Real.sqrt
      (max ((2 * p * (1 - p)) * (1 - 2 * p * (1 - p)))
           ((2 * q * (1 - q)) * (1 - 2 * q * (1 - q)))) < 1) :
    ∑ G with logicalFailure cut h v G, pushforward (combine B) (faultWeight r) G ≤
      6 / 5 * T * L ^ 2 *
        (10 * Real.sqrt
          (max ((2 * p * (1 - p)) * (1 - 2 * p * (1 - p)))
               ((2 * q * (1 - q)) * (1 - 2 * q * (1 - q))))) ^ L /
        (1 - 10 * Real.sqrt
          (max ((2 * p * (1 - p)) * (1 - 2 * p * (1 - p)))
               ((2 * q * (1 - q)) * (1 - 2 * q * (1 - q))))) := by
  have hr1 : ∀ j, r j ≤ 1 := by
    intro j
    have hj := hrate j
    rcases j with (l | l) | (l | l) <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj <;> linarith
  have hls : IsLocalStochastic (pushforward (combine B) (faultWeight r))
      (Sum.elim (fun _ => 2 * p * (1 - p)) (fun _ => 2 * q * (1 - q))) :=
    (isLocalStochastic_combine_faultWeight hr0 hr1 B).mono fun l => by
      have h1 := hrate (Sum.inl l)
      have h2 := hrate (Sum.inr l)
      have h01 := hr0 (Sum.inl l)
      have h02 := hr0 (Sum.inr l)
      unfold combineRateIndep
      rcases l with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢ <;>
        split_ifs <;> nlinarith
  exact prob_logicalFailure_le_pathTail hls hL cut h v hb oh ov hr

end Toric.Spacetime
