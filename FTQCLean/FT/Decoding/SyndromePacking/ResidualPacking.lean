/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.MinimalSupports
import FTQCLean.FT.Counting.Peierls.PeierlsResidual
import FTQCLean.FT.Decoding.Matching.Weights
import FTQCLean.FT.Counting.Peierls.RelativeCyclePeierls
import FTQCLean.FT.Postselection.Gap.MinimumCost

/-!
# Residuals of sparse parity-check decoders

Test local stochasticity on kernel subsets first. Every such subset
of a minimum-cost residual has at least half its cost in faults, even
when it is just part of a connected component. The extension argument
in `SyndromePacking` then handles arbitrary prescribed sites.

The correction itself obeys a stronger linear-in-noise bound. A tilted
moment with required clean and faulty sites controls the newly introduced
part of its support and the part already present in the noise separately.

The residual result gives a small-noise replacement for Xu et al., arXiv:2510.06159v1,
Supplementary Information S1 C, Lemma 18. No column weight bound is used.
-/

open Finset Matrix SmallSetFlip

namespace SyndromePacking

variable {V X Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
  {w : Ω → ℝ} {H : Matrix X V F2} {R : Ω → Finset V} {p q : V → ℝ} {u : ℝ} {a : ℕ}

/-- A stochastic estimate restricted to kernel subsets of a random kernel
word. No inequality on general subsets, independence, or normalization
is required. -/
structure KernelLaw (H : Matrix X V F2) (w : Ω → ℝ) (R : Ω → Finset V) (q : V → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ w ω
  closed : ∀ ω, fiber H 0 (R ω)
  bound : ∀ D, fiber H 0 D → ∑ ω with D ⊆ R ω, w ω ≤ ∏ i ∈ D, q i

/-- Cover an event by the presence of specified kernel subsets. The index
can carry additional labels, such as a partial effective error. -/
theorem KernelLaw.cover {ι : Type*} (h : KernelLaw H w R q) (E : Finset Ω)
    (𝒟 : Finset ι) (C : ι → Finset V) (hc : ∀ D ∈ 𝒟, fiber H 0 (C D))
    (he : ∀ ω ∈ E, ∃ D ∈ 𝒟, C D ⊆ R ω) :
    ∑ ω ∈ E, w ω ≤ ∑ D ∈ 𝒟, ∏ i ∈ C D, q i := by
  classical
  let F (D : ι) := univ.filter fun ω => C D ⊆ R ω
  have hs : E ⊆ 𝒟.biUnion F := by
    intro ω hω
    obtain ⟨D, hD, hsub⟩ := he ω hω
    exact mem_biUnion.mpr ⟨D, hD, mem_filter.mpr ⟨mem_univ _, hsub⟩⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun ω _ _ => h.nonneg ω)).trans
    ((sum_biUnion_le_sum_of_nonneg 𝒟 F w h.nonneg).trans
      (sum_le_sum fun D hD => h.bound _ (hc D hD)))

theorem KernelLaw.subset_le (h : KernelLaw H w R q) (hq : ∀ i, 0 ≤ q i) (T : Finset V)
    (hb : Branches (fiber H 0) q T) :
    ∑ ω with T ⊆ R ω, w ω ≤ ∏ i ∈ T, q i :=
  (h.cover _ _ id (fun _ hD => (mem_completions.mp hD).2.1)
    (fun ω hω => exists_completion (mem_filter.mp hω).2 (h.closed ω))).trans
    (hb.bound hq)

/-- A condition on the row width alone upgrades the kernel-subset
inequalities to the full joint local stochastic property. -/
theorem KernelLaw.localStochastic (h : KernelLaw H w R fun _ => u)
    (hH : H.RowWeightLe (a + 1)) (hu : 0 ≤ u) (hs : a * u ≤ 1) :
    IsLocalStochasticSet w R u := fun T => by
  simpa only [prod_const] using h.subset_le (fun _ => hu) T (kernel_branches hH hu hs T)

variable {Z : Type*} [Fintype X] [Fintype Z] {P : DistProblem X Z V}
  {dec : Decoder P} {ρ : Finset V → ℝ}

/-- Support of the residual as a function of the fault set. -/
def residual (dec : Decoder P) (F : Finset V) := F2.support (dec.residualOfSet F)

theorem residual_closed (hd : dec.IsConsistent) (F : Finset V) :
    fiber P.H 0 (residual dec F) := by
  rw [fiber, residual, F2.indicator_support, Decoder.residualOfSet, mulVec_add, hd,
    F2.vec_add_self]

/-- Heterogeneous error rates and integer decision costs. The Chernoff
parameter `b` can be chosen freely, subject to `b ≥ 1`. -/
theorem minCost_law {c : V → ℕ} (hd : dec.IsMinCost (fun i => c i))
    (hρ : IsLocalStochastic ρ p) {b : ℝ} (hb : 1 ≤ b) :
    KernelLaw P.H ρ (residual dec) (fun i => (1 - p i) / b ^ c i + p i * b ^ c i) := by
  refine ⟨hρ.nonneg, residual_closed hd.1, fun D hD => ?_⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun F _ _ => hρ.nonneg F))
    (LabelledCycles.sum_heavy_le hρ c D hb)
  intro F hF
  have hsub := (mem_filter.mp hF).2
  have hle := hd.cost_le_two_mul (fun _ => by positivity) (F2.indicator F)
    (s := D) (fun _ hi => (F2.mem_support (f := dec.residualOfSet F)).mp (hsub hi)) hD
  have he : (D.filter fun i => F2.indicator F i ≠ 0) = D ∩ F := by
    ext i
    simp
  rw [he] at hle
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  unfold LabelledCycles.labelCost
  exact_mod_cast hle

omit [DecidableEq V] in
theorem minWeight_one (hd : dec.IsMinWeight) : dec.IsMinCost (fun _ => 1) := by
  refine ⟨hd.1, fun f e he => ?_⟩
  rw [DistProblem.cost_one, DistProblem.cost_one]
  exact Nat.cast_le.mpr (hd.2 f e he)

/-- Each fixed kernel subpattern has the optimized half-faulty bound.
Unlike the analogous statement on general subsets, there is no restriction
on row or column weights. -/
theorem minWeight_law (hd : dec.IsMinWeight) (hρ : IsLocalStochastic ρ fun _ => u)
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    KernelLaw P.H ρ (residual dec) fun _ => 2 * Real.sqrt (u * (1 - u)) := by
  rcases hu.eq_or_lt with rfl | hu
  · refine ⟨hρ.nonneg, residual_closed hd.1, fun D hD => ?_⟩
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simp [hρ.sum_eq_one]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun F _ _ => hρ.nonneg F))
      (hρ.sum_nonempty_le.trans ?_)
    · intro F hF
      refine mem_filter.mpr ⟨mem_univ _, ne_empty_iff_nonempty.mp fun hf => ?_⟩
      have hsub := (mem_filter.mp hF).2
      have hle := hd.isClusterHalving.2 (F2.indicator F) (residual dec F) Subset.rfl
        (by intro i _ j hj; exact ((mem_sdiff.mp hj).2 (mem_sdiff.mp hj).1).elim)
      have hs : #(residual dec F) ≤ 0 := by
        simpa only [F2.support_indicator, hf, inter_empty, card_empty, mul_zero] using hle
      exact (not_lt.mpr hs) (card_pos.mpr (hne.mono hsub))
    · simp [prod_const, hne.ne_empty]
  let b := Real.sqrt ((1 - u) / u)
  have hq : 1 ≤ (1 - u) / u := by rw [le_div_iff₀ hu]; linarith
  have hb : 1 ≤ b := by simpa [b] using Real.sqrt_le_sqrt hq
  have he : u * b ^ (2 * 1) = 1 - u := by
    rw [mul_one, show b ^ 2 = (1 - u) / u from Real.sq_sqrt (by linarith)]
    field_simp
  have h := minCost_law (c := fun _ => 1) (minWeight_one hd) hρ hb
  refine ⟨h.nonneg, h.closed, fun D hD => (h.bound D hD).trans ?_⟩
  exact prod_le_prod₀ (fun _ _ => LabelledCycles.factor_nonneg hu.le hb)
    fun _ _ => LabelledCycles.momentFactor_le_of_odds hu.le le_rfl hb he

/-- **Local stochastic minimum-weight residual at low noise.** A replacement
for Xu et al., arXiv:2510.06159v1, Lemma 18, Eq. (31), with an explicit
small-noise condition depending only on row weight. This controls superset
events as in Definition 12, Eq. (19), and includes arbitrary ties. -/
theorem minWeight_residual (hd : dec.IsMinWeight) (hρ : IsLocalStochastic ρ fun _ => u)
    (hH : P.H.RowWeightLe (a + 1)) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hs : a * (2 * Real.sqrt (u * (1 - u))) ≤ 1) :
    IsLocalStochasticSet ρ (residual dec) (2 * Real.sqrt (u * (1 - u))) :=
  (minWeight_law hd hρ hu hu').localStochastic hH (by positivity) hs

/-! ## The support of the decoder's correction -/

/-- The correction, prior to adding the physical error. -/
def correction (dec : Decoder P) (F : Finset V) :=
  F2.support (dec.decode (P.H *ᵥ F2.indicator F))

/-- Moment bound with a set of required faults outside the sites of the
moment. No division by the probability of the required event is needed. -/
theorem pinned_moment (hρ : IsLocalStochastic ρ p) {K S : Finset V} (hKS : Disjoint K S)
    {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ F with K ⊆ F, ρ F * ∏ i ∈ S, (1 + if i ∈ F then f i else 0) ≤
      (∏ i ∈ K, p i) * ∏ i ∈ S, (1 + p i * f i) := by
  have term (F U : Finset V) : (∏ i ∈ U, if i ∈ F then f i else 0) =
      if U ⊆ F then ∏ i ∈ U, f i else 0 := by
    by_cases H : U ⊆ F
    · rw [ite_eq_left H]
      exact prod_congr rfl fun i hi => ite_eq_left (H hi)
    · rw [ite_eq_right H]
      obtain ⟨i, hi, hn⟩ := not_subset.mp H
      exact prod_eq_zero hi (ite_eq_right hn)
  simp_rw [prod_one_add, Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro U hU
  simp_rw [term, mul_ite, mul_zero]
  rw [← sum_filter, filter_filter, ← Finset.sum_mul, prod_mul_distrib, ← mul_assoc,
    ← prod_union (hKS.mono_right (mem_powerset.mp hU))]
  simp_rw [← union_subset_iff]
  exact mul_le_mul_of_nonneg_right (hρ.sum_superset_le _) (prod_nonneg fun i _ => hf i)

variable {b : V → ℝ} {K S D : Finset V}

/-- Require the sites of `K` to be faults, those of `S` to be clean,
and the kernel word `D` to occur in the residual. The forced clean
sites in `D` contribute only their inverse weights. -/
theorem pinned_residual (hρ : IsLocalStochastic ρ p) (hb : ∀ i, 1 ≤ b i)
    (hd : dec.IsMinCost (fun i => Real.log (b i))) (hD : fiber P.H 0 D)
    (hKD : Disjoint K D) (hS : S ⊆ D) :
    ∑ F with K ⊆ F ∧ Disjoint S F ∧ D ⊆ residual dec F, ρ F ≤
      (∏ i ∈ K, p i) * ∏ i ∈ D,
        if i ∈ S then (b i)⁻¹ else (1 - p i) / b i + p i * b i := by
  have hp (i : V) : 0 < b i := zero_lt_one.trans_le (hb i)
  let f i := b i ^ 2 - 1
  have hf (i) : 0 ≤ f i := sub_nonneg.mpr (one_le_pow₀ (hb i))
  have hm := pinned_moment hρ (hKS := hKD.mono_right (sdiff_subset (t := S))) hf
  have he : (∏ i ∈ D, if i ∈ S then (b i)⁻¹ else (1 - p i) / b i + p i * b i) *
      (∏ i ∈ D, b i) = ∏ i ∈ D \ S, (1 + p i * f i) := by
    rw [← prod_mul_distrib, ← prod_sdiff hS]
    suffices (∏ i ∈ S, (if i ∈ S then (b i)⁻¹ else (1 - p i) / b i + p i * b i) * b i) = 1 by
      rw [this, mul_one]
      refine prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (mem_sdiff.mp hi).2]
      unfold f
      rw [add_mul, div_mul_cancel₀ _ (hp i).ne']
      ring
    exact prod_eq_one fun i hi => by rw [ite_eq_left hi, inv_mul_cancel₀ (hp i).ne']
  apply le_of_mul_le_mul_right _ (prod_pos (s := D) fun i _ => hp i)
  rw [mul_assoc, he]
  refine le_trans ?_ hm
  rw [Finset.sum_mul, ← filter_filter, sum_filter]
  refine sum_le_sum fun F _ => ?_
  split
  next hF =>
    obtain ⟨hF, hsub⟩ := hF
    have hle := hd.cost_le_two_mul (fun i => Real.log_nonneg (hb i)) (F2.indicator F)
      (s := D) (fun _ hi => (F2.mem_support (f := dec.residualOfSet F)).mp (hsub hi)) hD
    have hs : (D.filter fun i => F2.indicator F i ≠ 0) =
        (D \ S).filter fun i => i ∈ F := by
      ext i
      simp only [mem_filter, mem_sdiff, F2.indicator_apply]
      by_cases hi : i ∈ F
      · simp [hi, disjoint_right.mp hF hi]
      · simp [hi]
    rw [hs, Finset.mul_sum] at hle
    have h := Real.exp_le_exp.mpr hle
    simp only [Real.exp_sum, Real.exp_log (hp _), two_mul, Real.exp_add, ← sq] at h
    refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) (hρ.nonneg F)
    rw [prod_filter]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ F <;> simp [hi, f]
  next =>
    exact mul_nonneg (hρ.nonneg F) (prod_nonneg fun i _ =>
      add_nonneg zero_le_one (ite_nonneg (hf i) le_rfl))

/-- Pin the intersection `K` between faults and corrections and a set
`S` of newly introduced sites. The extension sum charges no additional
price if each violated check can branch within the moment budget. -/
theorem pinned_correction (hρ : IsLocalStochastic ρ p) (hb : ∀ i, 1 ≤ b i)
    (hd : dec.IsMinCost (fun i => Real.log (b i)))
    (h : Branches (fiber P.H 0) (fun i => (1 - p i) / b i + p i * b i) S) (K : Finset V) :
    ∑ F with K ⊆ F ∧ Disjoint K (residual dec F) ∧ Disjoint S F ∧ S ⊆ residual dec F, ρ F ≤
      (∏ i ∈ K, p i) * ∏ i ∈ S, (b i)⁻¹ := by
  let q i := if i ∈ S then (b i)⁻¹ else (1 - p i) / b i + p i * b i
  have hq (i) : 0 ≤ q i := by
    unfold q
    split
    · exact inv_nonneg.mpr (zero_le_one.trans (hb i))
    · simpa using LabelledCycles.factor_nonneg (c := 1) (hρ.rate_nonneg i) (hb i)
  have h' : Branches (fiber P.H 0) q S := by
    intro U hu hn
    obtain ⟨L, hl, hsum, hhit⟩ := h U hu hn
    refine ⟨L, hl, ?_, hhit⟩
    exact le_trans (le_of_eq (sum_congr rfl fun i hi =>
      ite_eq_right (fun hs => disjoint_left.mp hl hi (hu hs)))) hsum
  let 𝒟 := (completions (fiber P.H 0) S).filter fun D => Disjoint K D
  let E := fun D => univ.filter fun F => K ⊆ F ∧ Disjoint S F ∧ D ⊆ residual dec F
  have hs : (univ.filter fun F => K ⊆ F ∧ Disjoint K (residual dec F) ∧
      Disjoint S F ∧ S ⊆ residual dec F) ⊆ 𝒟.biUnion E := by
    intro F hF
    obtain ⟨hK, hK', hS, hS'⟩ := (mem_filter.mp hF).2
    obtain ⟨D, hD, hsub⟩ := exists_completion hS' (residual_closed hd.1 F)
    exact mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hD, hK'.mono_right hsub⟩,
      mem_filter.mpr ⟨mem_univ _, hK, hS, hsub⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun F _ _ => hρ.nonneg F)).trans
    ((sum_biUnion_le_sum_of_nonneg _ E _ hρ.nonneg).trans ?_)
  calc
    _ ≤ ∑ D ∈ 𝒟, (∏ i ∈ K, p i) * ∏ i ∈ D, q i := by
      refine sum_le_sum fun D hD => ?_
      obtain ⟨hm, hk⟩ := mem_filter.mp hD
      obtain ⟨hS, hd', -⟩ := mem_completions.mp hm
      exact pinned_residual hρ hb hd hd' hk hS
    _ ≤ (∏ i ∈ K, p i) * ∏ i ∈ S, q i := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hρ.rate_nonneg i)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => prod_nonneg fun i _ => hq i)).trans (h'.bound hq)
    _ = _ := by
      congr 1
      exact prod_congr rfl fun _ hi => ite_eq_left hi

/-- **Local stochastic correction for nonuniform decision costs.**
Choose site multipliers `b i ≥ 1` whose logarithms are the costs. To
cover a prescribed set of correction sites, sum over its intersection
with the actual faults. Each site costs `p i` if it was a fault and
`1 / b i` if it was clean. -/
theorem minCost_correction (hρ : IsLocalStochastic ρ p) (hb : ∀ i, 1 ≤ b i)
    (hd : dec.IsMinCost (fun i => Real.log (b i)))
    (h : ∀ S, Branches (fiber P.H 0) (fun i => (1 - p i) / b i + p i * b i) S)
    (T : Finset V) :
    ∑ F with T ⊆ correction dec F, ρ F ≤ ∏ i ∈ T, (p i + (b i)⁻¹) := by
  let E := fun K => univ.filter fun F => K ⊆ F ∧ Disjoint K (residual dec F) ∧
    Disjoint (T \ K) F ∧ T \ K ⊆ residual dec F
  have hs : (univ.filter fun F => T ⊆ correction dec F) ⊆ T.powerset.biUnion E := by
    intro F hF
    have ht := (mem_filter.mp hF).2
    have he (i) (hi : i ∈ T) : i ∈ residual dec F ↔ i ∉ F := by
      have hc := F2.mem_support_iff_eq_one.mp (ht hi)
      rw [residual, F2.mem_support_iff_eq_one, Decoder.residualOfSet, Pi.add_apply, hc]
      simp only [F2.indicator_apply, add_eq_right, ite_eq_right_iff, one_ne_zero, imp_false]
    refine mem_biUnion.mpr ⟨T ∩ F, mem_powerset.mpr inter_subset_left,
      mem_filter.mpr ⟨mem_univ _, inter_subset_right, disjoint_left.mpr ?_,
        disjoint_left.mpr ?_, ?_⟩⟩
    · intro i hi
      exact fun hr => (he i (mem_inter.mp hi).1).mp hr (mem_inter.mp hi).2
    · intro i hi hf
      exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1, hf⟩)
    · intro i hi
      obtain ⟨ht, hn⟩ := mem_sdiff.mp hi
      exact (he i ht).mpr fun hf => hn (mem_inter.mpr ⟨ht, hf⟩)
  rw [prod_add]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun F _ _ => hρ.nonneg F)).trans
    ((sum_biUnion_le_sum_of_nonneg _ E _ hρ.nonneg).trans
      (sum_le_sum fun K _ => pinned_correction hρ hb hd (h _) K))

/-- A convenient scalar condition for the uniform-cost case. -/
theorem minWeight_correction_of_le (hd : dec.IsMinWeight)
    (hρ : IsLocalStochastic ρ fun _ => u) (hH : P.H.RowWeightLe (a + 1))
    (hu : 0 ≤ u) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1)
    (hs : a * ((1 - u) * v ^ 2 + u) ≤ v) :
    IsLocalStochasticSet ρ (correction dec) (u + v) := by
  have hb : 1 ≤ v⁻¹ := (one_le_inv₀ hv).mpr hv'
  have hcost := (minWeight_one hd).const_mul (Real.log_nonneg hb)
  simp only [mul_one] at hcost
  have hq : 0 ≤ (1 - u) / v⁻¹ + u * v⁻¹ := by
    simpa using LabelledCycles.factor_nonneg (c := 1) hu hb
  have hq' : a * ((1 - u) / v⁻¹ + u * v⁻¹) ≤ 1 := by
    apply le_of_mul_le_mul_right _ hv
    rw [one_mul, mul_assoc, add_mul, div_inv_eq_mul, mul_assoc u, inv_mul_cancel₀ hv.ne',
      mul_one, mul_assoc, ← sq]
    exact hs
  intro T
  simpa only [inv_inv, prod_const] using
    minCost_correction hρ (b := fun _ => v⁻¹) (fun _ => hb) hcost
      (kernel_branches hH hq hq') T

/-- **Linear-in-noise bound on minimum-weight corrections.** For row
weight `a + 1` the leading coefficient is `a + 1`. The smaller root
of the moment constraint is written to avoid cancellation near zero.
Compare `Parity.correction_optimal` for sharpness of the coefficient. -/
theorem minWeight_correction (hd : dec.IsMinWeight) (hρ : IsLocalStochastic ρ fun _ => u)
    (hH : P.H.RowWeightLe (a + 1)) (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hs : 4 * (a : ℝ) ^ 2 * u * (1 - u) ≤ 1) :
    IsLocalStochasticSet ρ (correction dec)
      (u + 2 * a * u / (1 + Real.sqrt (1 - 4 * (a : ℝ) ^ 2 * u * (1 - u)))) := by
  rcases hu.eq_or_lt with rfl | hu
  · intro T
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [hρ.sum_eq_one]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun F _ _ => hρ.nonneg F))
      (hρ.sum_nonempty_le.trans ?_)
    · intro F hF
      refine mem_filter.mpr ⟨mem_univ _, ne_empty_iff_nonempty.mp fun hf => ?_⟩
      have hs := (mem_filter.mp hF).2
      have hz := hd.2 0 0 rfl
      have he : dec.decode 0 = 0 := by simpa using hz
      have he' : F2.indicator F = (0 : V → F2) := by ext; simp [hf, F2.indicator_apply]
      obtain ⟨i, hi⟩ := hT
      simpa [correction, he', he] using hs hi
    · simp [hT.ne_empty]
  let r := Real.sqrt (1 - 4 * (a : ℝ) ^ 2 * u * (1 - u))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - 4 * (a : ℝ) ^ 2 * u * (1 - u) := Real.sq_sqrt (by linarith)
  refine minWeight_correction_of_le hd hρ hH hu.le (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity), one_mul]
    have hm := mul_nonneg (show 0 ≤ (a : ℝ) ^ 2 * u by positivity)
      (show 0 ≤ 1 - 2 * u by linarith)
    have h1 : (2 * a * u) ^ 2 ≤ 1 := by nlinarith
    change 2 * a * u ≤ 1 + r
    nlinarith
  · change a * ((1 - u) * (2 * a * u / (1 + r)) ^ 2 + u) ≤ 2 * a * u / (1 + r)
    apply le_of_eq
    field_simp
    nlinarith

/-- A simpler bound, at most twice the sharp leading coefficient. -/
theorem minWeight_correction_linear (hd : dec.IsMinWeight)
    (hρ : IsLocalStochastic ρ fun _ => u) (hH : P.H.RowWeightLe (a + 1))
    (ha : 0 < a) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) (hs : 4 * (a : ℝ) ^ 2 * u * (1 - u) ≤ 1) :
    IsLocalStochasticSet ρ (correction dec) ((2 * a + 1) * u) := by
  refine (minWeight_correction hd hρ hH ha hu hu' hs).mono_rate (by positivity) ?_
  rw [add_mul, one_mul, add_comm u]
  exact add_le_add_left (div_le_self (by positivity) (by simp [Real.sqrt_nonneg])) u

namespace Parity

/-- A single parity check. -/
def check (J : Finset V) : Matrix Unit V F2 := Matrix.of fun _ => F2.indicator J

omit [Fintype V] in
theorem check_row (J : Finset V) (x : Unit) : (check J).row x = F2.indicator J := rfl

theorem check_eval (J : Finset V) (f : V → F2) (x : Unit) :
    (check J *ᵥ f) x = ∑ i ∈ J, f i := by
  simp only [mulVec, dotProduct, check, of_apply, F2.indicator_apply, ite_mul, one_mul, zero_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem check_unit {J : Finset V} {i : V} (hi : i ∈ J) : fiber (check J) 1 {i} := by
  funext x
  rw [row_sum, sum_singleton]
  exact ite_eq_left hi

theorem minimal (J : Finset V) :
    completions (fiber (check J) 1) ∅ = J.image fun i => {i} := by
  ext D
  constructor
  · intro h
    obtain ⟨-, he, hm⟩ := mem_completions.mp h
    have h1 : (∑ i ∈ J, F2.indicator D i) = 1 :=
      (check_eval J _ ()).symm.trans (congrFun he ())
    obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    have hm' : i ∈ D := by simpa using hi'
    exact mem_image.mpr ⟨i, hi, hm _ (empty_subset _) (singleton_subset_iff.mpr hm')
      (check_unit hi)⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    refine mem_completions.mpr ⟨empty_subset _, check_unit hi, fun F _ hf he => ?_⟩
    rcases subset_singleton_iff.mp hf with rfl | rfl
    · have := congrFun he ()
      simp at this
    · rfl

theorem capacity_eq (J : Finset V) (p : V → ℝ) :
    capacity (fiber (check J) 1) p = ∑ i ∈ J, p i := by
  rw [capacity, minimal, sum_image (fun _ _ _ _ h => singleton_injective h)]
  simp

/-- Parity of every coordinate. The observable can be trivial. -/
def problem (V : Type*) [Fintype V] [DecidableEq V] : DistProblem Unit Unit V :=
  ⟨check univ, 0⟩

/-- The only decision made by a minimum-weight decoder is which site
to correct at syndrome one. -/
theorem site [Nonempty V] (d : Decoder (problem V)) (hd : d.IsMinWeight) :
    ∃ i : V, d.decode 1 = F2.indicator {i} ∧ d.decode 0 = 0 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : (problem V).H *ᵥ F2.indicator {v} = 1 := check_unit (mem_univ _)
  have he := hd.1 (F2.indicator {v})
  have hle := hd.2 (F2.indicator {v}) (F2.indicator {v}) rfl
  rw [h1] at he
  rw [h1, F2.hammingNorm_indicator, card_singleton] at hle
  have hne : d.decode 1 ≠ 0 := fun hz => by simp [hz] at he
  have hc : #(F2.support (d.decode 1)) = 1 :=
    (F2.card_support _).trans (le_antisymm hle (hammingNorm_pos_iff.mpr hne))
  obtain ⟨i, hi⟩ := card_eq_one.mp hc
  refine ⟨i, by rw [← hi, F2.indicator_support], ?_⟩
  have hz := hd.2 0 0 rfl
  simpa using hz

theorem residual_iff (d : Decoder (problem V)) (i : V) (h₁ : d.decode 1 = F2.indicator {i})
    (h₀ : d.decode 0 = 0) (F : Finset V) :
    i ∈ residual d F ↔ fiber (check (univ.erase i)) 1 F := by
  have he (s : Unit → F2) : d.decode s i = s () := by
    rcases F2.eq_zero_or_eq_one (s ()) with hs | hs
    · rw [show s = 0 from funext fun x => by cases x; exact hs, h₀]
      rfl
    · rw [show s = 1 from funext fun x => by cases x; exact hs, h₁]
      simp
  rw [residual, F2.mem_support_iff_eq_one, Decoder.residualOfSet, Pi.add_apply, he]
  change F2.indicator F i + (check univ *ᵥ F2.indicator F) () = 1 ↔ _
  rw [check_eval, ← add_sum_erase _ _ (mem_univ i), ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add]
  constructor
  · intro h
    funext x
    rw [check_eval]
    exact h
  · intro h
    exact (check_eval _ _ ()).symm.trans (congrFun h ())

/-- For a parity check, odd parity has maximum probability equal to the
total input rate on the check, capped at one. -/
theorem odd_optimal (J : Finset V) (hp : ∀ i, 0 ≤ p i) :
    IsGreatest {b : ℝ | ∃ ρ, IsLocalStochastic ρ p ∧
      (∑ F with fiber (check J) 1 F, ρ F) = b} (min 1 (∑ i ∈ J, p i)) := by
  let m := ∑ i ∈ J, p i
  let D := max 1 m
  have hD : 1 ≤ D := le_max_left _ _
  have hD' : 0 < D := zero_lt_one.trans_le hD
  let q := fun i => p i / D
  have hq : ∀ i, 0 ≤ q i := fun i => div_nonneg (hp i) hD'.le
  have he : ∑ i ∈ J, q i = min 1 m := by
    unfold q
    rw [← sum_div]
    rcases le_total 1 m with h | h
    · exact (show m / D = min 1 m from by
        rw [min_eq_left h, show D = m from max_eq_right h, div_self (zero_lt_one.trans_le h).ne'])
    · rw [min_eq_right h, show D = 1 from max_eq_left h, div_one]
  have ht : ∀ x, ∑ i ∈ F2.support ((check J).row x), q i ≤ 1 := fun x => by
    rw [check_row, F2.support_indicator, he]
    exact min_le_left _ _
  obtain ⟨ρ, hρ, hcap⟩ := (fiber_optimal 1 hq ht).1
  rw [capacity_eq, he] at hcap
  refine ⟨⟨ρ, hρ.mono (fun i => div_le_self (hp i) hD), hcap⟩, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact le_min ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun F _ _ => hρ.nonneg F)).trans_eq hρ.sum_eq_one)
    ((prob_le_capacity _ hρ).trans_eq (capacity_eq _ _))

/-- **Sharpness at leading order.** For one parity row, whichever site is
corrected when the check fires can have correction probability up to the
sum of all input rates, capped at one. -/
theorem correction_optimal [Nonempty V] (d : Decoder (problem V)) (hd : d.IsMinWeight) :
    ∃ i : V, ∀ p : V → ℝ, (∀ j, 0 ≤ p j) →
      IsGreatest {b : ℝ | ∃ ρ, IsLocalStochastic ρ p ∧
        (∑ F with i ∈ correction d F, ρ F) = b} (min 1 (∑ j, p j)) := by
  obtain ⟨i, h₁, h₀⟩ := site d hd
  refine ⟨i, fun p hp => ?_⟩
  have he (F : Finset V) : i ∈ correction d F ↔ fiber (check univ) 1 F := by
    rw [correction, fiber]
    change i ∈ F2.support (d.decode (check univ *ᵥ F2.indicator F)) ↔ _
    generalize check univ *ᵥ F2.indicator F = s
    rcases F2.eq_zero_or_eq_one (s ()) with h | h
    · rw [show s = 0 from funext fun x => by cases x; exact h]
      simp [h₀]
    · rw [show s = 1 from funext fun x => by cases x; exact h]
      simp [h₁]
  simp_rw [he]
  exact odd_optimal _ hp

/-- The worst decoding-site marginal for any minimum-weight tie rule
is exactly the sum of the other rates capped at one. -/
theorem optimal [Nonempty V] (d : Decoder (problem V)) (hd : d.IsMinWeight) :
    ∃ i : V, ∀ p : V → ℝ, (∀ j, 0 ≤ p j) →
      IsGreatest {b : ℝ | ∃ ρ, IsLocalStochastic ρ p ∧
        (∑ F with i ∈ residual d F, ρ F) = b} (min 1 (∑ j ∈ univ.erase i, p j)) := by
  obtain ⟨i, h₁, h₀⟩ := site d hd
  refine ⟨i, fun p hp => ?_⟩
  simp_rw [residual_iff d i h₁ h₀]
  exact odd_optimal _ hp

/-- **Counterexample to Xu et al., arXiv:2510.06159v1, Lemma 18.**
For one all-ones check on `n ≥ 6` sites, every minimum-weight decoder
admits local stochastic noise of rate `1/(n-1)` whose residual contains
a fixed site with certainty. -/
theorem counterexample (d : Decoder (problem V)) (hd : d.IsMinWeight)
    (hn : 6 ≤ Fintype.card V) :
    let r := ((Fintype.card V - 1 : ℕ) : ℝ)⁻¹
    ∃ ρ, IsLocalStochastic ρ (fun _ => r) ∧
      ¬IsLocalStochasticSet ρ (residual d) (2 * Real.sqrt r) := by
  let n := ((Fintype.card V - 1 : ℕ) : ℝ)
  have hn' : 5 ≤ n := by unfold n; exact_mod_cast (show 5 ≤ Fintype.card V - 1 by omega)
  have hpos : 0 < n := by linarith
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, hi⟩ := optimal d hd
  obtain ⟨ρ, hρ, he⟩ := (hi (fun _ => n⁻¹) (fun _ => inv_nonneg.mpr hpos.le)).1
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
    mul_inv_cancel₀ hpos.ne', min_self] at he
  refine ⟨ρ, hρ, fun h => ?_⟩
  have hle := h {i}
  simp only [singleton_subset_iff, card_singleton, pow_one, he] at hle
  have hsmall : n⁻¹ < 1 / 4 := by rw [inv_eq_one_div]; gcongr; linarith
  change 1 ≤ 2 * Real.sqrt n⁻¹ at hle
  nlinarith [Real.sq_sqrt (inv_nonneg.mpr hpos.le)]

end Parity

end SyndromePacking
