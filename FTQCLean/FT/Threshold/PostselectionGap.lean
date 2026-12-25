/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls

/-!
# Complementary-gap postselection: a Peierls threshold under local stochastic noise

Soft-information postselection keeps a decoded run only when the decoder's correction is
lighter, by at least a margin `g`, than every correction with the same syndrome in another
logical class (the *complementary gap* or *logical gap*; Bombín, Pant, Roberts, Seetharam,
arXiv:2212.00813; the partial gap of Staples, Fu, Thompson, arXiv:2603.08697; Gidney's
cultivation). These works are numerical. This file proves two combinatorial lemmas and the
resulting threshold bounds under local stochastic noise, for every binary distance problem
(`DistProblem`: a detector error model with checks `H` and observables `L`, faults as
coordinates, possibly hyperedges).

## The lemmas

For a fault vector `f` and a correction `x` with the same syndrome in another logical class,
the residual `f + x` is logical, so it has a connected logical component `C`
(`DistProblem.exists_connected_logical_component`). Swapping `x` on `C` gives a correction of
the same syndrome in another class whose weight changes by exactly `2 |C ∩ supp f| - |C|`
(`DistProblem.exists_swap`). Hence:

* `GapAccepts.exists_heavy_of_fail` (**accepted logical failure needs a heavy cluster**): if the
  decoder output `c` passes the gap test with margin `g` and is a logical failure, some
  connected set `C` of size at least the distance has `|C| + g ≤ 2 |C ∩ supp f|`. No minimality
  of `c` is used.
* `exists_heavy_of_not_gapAccepts` (**low gap needs a nearly heavy cluster**): if `c` is of
  minimum weight and fails the gap test, some connected `C` of size at least the distance has
  `|C| + 1 ≤ 2 |C ∩ supp f| + g`.

## The bounds

* `BadFamily.prob_exists_shiftedHalf_le`: the shifted Peierls bound
  `√p ^ s * Pr(∃ C ∈ 𝒞, |C| + t ≤ 2 |C ∩ Φ| + s) ≤ √p ^ t * A (2 λ √p) ^ d / (1 - 2 λ √p)`.
* `Decoder.prob_gapAccepted_fail_le`: accepted logical failures have probability at most
  `√p ^ g * B`, `B = (|Λ| / (e Δ)) (2 e Δ √p) ^ d / (1 - 2 e Δ √p)`, with `Λ = P.anchor` the
  faults flipping an observable; for `Λ = ι` this is the library's Peierls bound for plain
  minimum-weight decoding (`Decoder.IsMinWeight.prob_logicalFail_le`).
* `SimpleGraph.card_anchoredClustersGE_filter_le`: connected sets of size `s` meeting `Λ`
  number at most `(|Λ| / (e Δ)) (e Δ) ^ s`.
* `Decoder.prob_not_gapAccepts_le`: for a minimum-weight decoder, rejection has probability at
  most `B / √p ^ (g - 1)` (stated as `√p ^ g * Pr(reject) ≤ √p * B`).

With `g = α d` the run is accepted with probability tending to one for
`2 e Δ p ^ ((1 - α) / 2) < 1`, and the error conditioned on acceptance is at most
`B √p ^ g / (1 - B / √p ^ (g - 1))`: an effective distance `(1 + α) d`.
-/

open Finset Matrix

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable (P : DistProblem Con Obs ι)

private theorem eq_of_add_eq_zero_vec {κ : Type*} {a b : κ → F2} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [F2.vec_add_self, add_zero]
    _ = (a + b) + b := (add_assoc _ _ _).symm
    _ = b := by rw [h, zero_add]

/-- The faults that flip some observable. A logical cluster meets it, so the clusters of the
Peierls count can be rooted there: for the observable of one region (a partial gap), the bounds
do not depend on the size of the whole system. -/
noncomputable def anchor : Finset ι := by
  classical
  exact univ.filter fun i => ∃ o, P.L o i ≠ 0

/-- Swapping a correction on a cluster `C` of the residual changes its weight by exactly
`2 |C ∩ supp f| - |C|`. -/
theorem hammingNorm_swap {f x : ι → F2} {C : Finset ι} (hC : C ⊆ F2.support (f + x)) :
    hammingNorm (x + F2.restrict C (f + x)) + #C =
      hammingNorm x + 2 * #(C ∩ F2.support f) := by
  set x' := x + F2.restrict C (f + x)
  have hsplit : ∀ y : ι → F2,
      hammingNorm y =
        (∑ i ∈ C, if y i ≠ 0 then 1 else 0) + (∑ i ∈ Cᶜ, if y i ≠ 0 then 1 else 0) := by
    intro y
    rw [hammingNorm, card_filter, sum_add_sum_compl C]
  have hcompl : (∑ i ∈ Cᶜ, if x' i ≠ 0 then 1 else 0) = ∑ i ∈ Cᶜ, if x i ≠ 0 then 1 else 0 := by
    refine sum_congr rfl fun i hi => ?_
    have hiC : i ∉ C := mem_compl.1 hi
    simp [x', hiC]
  have hon : ∀ i ∈ C, x' i = f i := fun i hi => by
    simp only [x', Pi.add_apply, F2.restrict_apply, hi, ↓reduceIte]
    rw [add_left_comm, F2.add_self, add_zero]
  have hcardf : #(C ∩ F2.support f) = ∑ i ∈ C, if f i ≠ 0 then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext i
    simp
  have hx'C : (∑ i ∈ C, if x' i ≠ 0 then 1 else 0) = #(C ∩ F2.support f) := by
    rw [hcardf]
    exact sum_congr rfl fun i hi => by rw [hon i hi]
  have hxC : (∑ i ∈ C, if x i ≠ 0 then 1 else 0) + #(C ∩ F2.support f) = #C := by
    rw [hcardf, ← sum_add_distrib]
    calc ∑ i ∈ C, ((if x i ≠ 0 then 1 else 0) + if f i ≠ 0 then 1 else 0)
        = ∑ _i ∈ C, 1 := by
          refine sum_congr rfl fun i hi => ?_
          have hei : (f + x) i ≠ 0 := F2.mem_support.1 (hC hi)
          simp only [Pi.add_apply] at hei
          revert hei
          generalize f i = a
          generalize x i = b
          revert a b
          decide
      _ = #C := by simp
  rw [hsplit x', hsplit x, hcompl, hx'C]
  omega

/-- **The swap lemma.** If `x` has the syndrome of `f` but another logical class, the residual
`f + x` has a connected component `C`, of size at least any distance bound of `P`, such that
`x` swapped on `C` has the same syndrome, another logical class than `x`, and weight
`|x| + 2 |C ∩ supp f| - |C|`. -/
theorem exists_swap {f x : ι → F2} (hx : P.H *ᵥ x = P.H *ᵥ f) (hL : P.L *ᵥ x ≠ P.L *ᵥ f) :
    ∃ C : Finset ι, P.adjGraph.IsConnectedFinset C ∧ (∀ d, P.DistGE d → d ≤ #C) ∧
      (∃ i ∈ C, i ∈ P.anchor) ∧
      P.H *ᵥ (x + F2.restrict C (f + x)) = P.H *ᵥ x ∧
      P.L *ᵥ (x + F2.restrict C (f + x)) ≠ P.L *ᵥ x ∧
      hammingNorm (x + F2.restrict C (f + x)) + #C =
        hammingNorm x + 2 * #(C ∩ F2.support f) := by
  have hlog : P.IsLogical (f + x) := by
    refine ⟨by rw [Matrix.mulVec_add, hx, F2.vec_add_self], fun h0 => hL ?_⟩
    rw [Matrix.mulVec_add] at h0
    exact (eq_of_add_eq_zero_vec h0).symm
  obtain ⟨C, hC, hconn, _, hClog⟩ := P.exists_connected_logical_component hlog
  refine ⟨C, hconn, fun d hd => ?_, ?_, ?_, ?_, hammingNorm_swap hC⟩
  · have h := hd _ hClog
    rwa [F2.hammingNorm_restrict_of_subset hC] at h
  · by_contra hno
    push Not at hno
    apply hClog.2
    funext o
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ C
    · have : P.L o i = 0 := by
        by_contra hne
        exact hno i hi (mem_filter.mpr ⟨mem_univ _, o, hne⟩)
      rw [this, zero_mul]
    · simp [hi]
  · rw [Matrix.mulVec_add, hClog.1, add_zero]
  · rw [Matrix.mulVec_add]
    intro h
    exact hClog.2 (by simpa using h)

/-- The decoder output `c` passes the complementary-gap test with margin `g`: every correction
with the same syndrome in another logical class is heavier by at least `g`. -/
def GapAccepts (g : ℕ) (c : ι → F2) : Prop :=
  ∀ c' : ι → F2, P.H *ᵥ c' = P.H *ᵥ c → P.L *ᵥ c' ≠ P.L *ᵥ c → hammingNorm c + g ≤ hammingNorm c'

variable {P}

/-- **An accepted logical failure needs a heavy connected cluster.** If `c` has the syndrome of
`f`, passes the gap test with margin `g`, and is in another logical class than `f`, then some
connected set `C` of size at least `d` satisfies `|C| + g ≤ 2 |C ∩ supp f|`. -/
theorem GapAccepts.exists_heavy_of_fail {g d : ℕ} (hd : P.DistGE d) {f c : ι → F2}
    (hc : P.H *ᵥ c = P.H *ᵥ f) (hfail : P.L *ᵥ c ≠ P.L *ᵥ f) (hacc : P.GapAccepts g c) :
    ∃ C : Finset ι, d ≤ #C ∧ P.adjGraph.IsConnectedFinset C ∧ (∃ i ∈ C, i ∈ P.anchor) ∧
      #C + g ≤ 2 * #(C ∩ F2.support f) := by
  obtain ⟨C, hconn, hdC, hanc, hH, hL, hw⟩ := P.exists_swap hc hfail
  have := hacc _ hH hL
  exact ⟨C, hdC d hd, hconn, hanc, by omega⟩

/-- **A low gap needs a nearly heavy connected cluster.** If `c` is a minimum-weight correction
for the syndrome of `f` and fails the gap test with margin `g`, then some connected set `C` of
size at least `d` satisfies `|C| + 1 ≤ 2 |C ∩ supp f| + g`. -/
theorem exists_heavy_of_not_gapAccepts {g d : ℕ} (hd : P.DistGE d) {f c : ι → F2}
    (hc : P.H *ᵥ c = P.H *ᵥ f)
    (hmin : ∀ e : ι → F2, P.H *ᵥ e = P.H *ᵥ f → hammingNorm c ≤ hammingNorm e)
    (hrej : ¬ P.GapAccepts g c) :
    ∃ C : Finset ι, d ≤ #C ∧ P.adjGraph.IsConnectedFinset C ∧ (∃ i ∈ C, i ∈ P.anchor) ∧
      #C + 1 ≤ 2 * #(C ∩ F2.support f) + g := by
  unfold GapAccepts at hrej
  push Not at hrej
  obtain ⟨c', hH', hL', hlt⟩ := hrej
  have hc'f : P.H *ᵥ c' = P.H *ᵥ f := hH'.trans hc
  have hcc' := hmin c' hc'f
  by_cases hcf : P.L *ᵥ c = P.L *ᵥ f
  · have hL'' : P.L *ᵥ c' ≠ P.L *ᵥ f := hcf ▸ hL'
    obtain ⟨C, hconn, hdC, hanc, hH, -, hw⟩ := P.exists_swap hc'f hL''
    have := hmin _ (hH.trans hc'f)
    exact ⟨C, hdC d hd, hconn, hanc, by omega⟩
  · obtain ⟨C, hconn, hdC, hanc, hH, -, hw⟩ := P.exists_swap hc hcf
    have := hmin _ (hH.trans hc)
    exact ⟨C, hdC d hd, hconn, hanc, by omega⟩

end DistProblem

namespace BadFamily

/-- **Shifted Peierls bound.** If the clusters of size `s' ≥ d` in `𝒞` number at most
`A λ ^ s'` and `2 λ √p < 1`, then under local stochastic noise of rate `p`
`√p ^ s * Pr(∃ C ∈ 𝒞, |C| + t ≤ 2 |C ∩ Φ| + s) ≤ √p ^ t * A (2 λ √p) ^ d / (1 - 2 λ √p)`.
For `t = s = 0` this is `BadFamily.prob_exists_halfFaulty_le`. -/
theorem prob_exists_shiftedHalf_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Finset Ω → ℝ} {p A lam : ℝ} {d t s : ℕ}
    (h : IsLocalStochastic w (fun _ => p)) (𝒞 : Finset (Finset Ω))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hr : 2 * lam * Real.sqrt p < 1)
    (hcount : ∀ s', d ≤ s' → (#(𝒞.filter fun C => C.card = s') : ℝ) ≤ A * lam ^ s')
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    Real.sqrt p ^ s * ∑ Φ with ∃ C ∈ 𝒞, #C + t ≤ 2 * #(C ∩ Φ) + s, w Φ ≤
      Real.sqrt p ^ t * (A * (2 * lam * Real.sqrt p) ^ d / (1 - 2 * lam * Real.sqrt p)) := by
  set r := Real.sqrt p
  have hr0 : 0 ≤ r := Real.sqrt_nonneg p
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hp1
  let k : Finset Ω → ℕ := fun C => (#C + t - s + 1) / 2
  let 𝒮 : Finset (Finset Ω) := 𝒞.biUnion fun C => C.powersetCard (k C)
  have hev := h.sum_le_sum_of_exists_subset
    (fun Φ => ∃ C ∈ 𝒞, #C + t ≤ 2 * #(C ∩ Φ) + s) 𝒮 (fun Φ ⟨C, hC, hle⟩ => by
      obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show k C ≤ #(C ∩ Φ) by
        simp only [k]; omega)
      exact ⟨S, mem_biUnion.mpr ⟨C, hC, mem_powersetCard.mpr ⟨hS.trans inter_subset_left,
        hcard⟩⟩, hS.trans inter_subset_right⟩)
  have hfam : ∑ S ∈ 𝒮, ∏ _l ∈ S, p ≤ ∑ C ∈ 𝒞, ((#C).choose (k C) : ℝ) * p ^ k C := by
    refine (sum_biUnion_le_sum_of_nonneg _ _ _ fun S => prod_nonneg fun _ _ => hp0).trans ?_
    refine sum_le_sum fun C _ => le_of_eq ?_
    calc ∑ S ∈ C.powersetCard (k C), ∏ _l ∈ S, p
        = ∑ _S ∈ C.powersetCard (k C), p ^ k C :=
          sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2]
      _ = ((#C).choose (k C) : ℝ) * p ^ k C := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
  have hper : ∀ C ∈ 𝒞, r ^ s * (((#C).choose (k C) : ℝ) * p ^ k C) ≤ r ^ t * (2 * r) ^ #C := by
    intro C _
    have hch : ((#C).choose (k C) : ℝ) ≤ 2 ^ #C := by exact_mod_cast Nat.choose_le_two_pow _ _
    have hpk : p ^ k C = r ^ (2 * k C) := by
      rw [pow_mul, Real.sq_sqrt hp0]
    have hexp : r ^ s * r ^ (2 * k C) ≤ r ^ t * r ^ #C := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_of_le_one hr0 hr1 (by simp only [k]; omega)
    calc r ^ s * (((#C).choose (k C) : ℝ) * p ^ k C)
        = ((#C).choose (k C) : ℝ) * (r ^ s * r ^ (2 * k C)) := by rw [hpk]; ring
      _ ≤ 2 ^ #C * (r ^ t * r ^ #C) :=
          mul_le_mul hch hexp (by positivity) (by positivity)
      _ = r ^ t * (2 * r) ^ #C := by rw [mul_pow]; ring
  have hgeom : ∑ C ∈ 𝒞, (2 * r) ^ #C ≤ A * (2 * lam * r) ^ d / (1 - 2 * lam * r) := by
    have hmul : lam * (2 * r) = 2 * lam * r := by ring
    have := sum_cluster_le_geom 𝒞 (f := fun C => (2 * r) ^ #C) (by positivity) hA hlam
      (hmul.symm ▸ hr) (fun C _ => le_rfl) hcount hd
    rwa [hmul] at this
  calc r ^ s * ∑ Φ with ∃ C ∈ 𝒞, #C + t ≤ 2 * #(C ∩ Φ) + s, w Φ
      ≤ r ^ s * ∑ C ∈ 𝒞, ((#C).choose (k C) : ℝ) * p ^ k C :=
        mul_le_mul_of_nonneg_left (hev.trans hfam) (pow_nonneg hr0 _)
    _ = ∑ C ∈ 𝒞, r ^ s * (((#C).choose (k C) : ℝ) * p ^ k C) := mul_sum _ _ _
    _ ≤ ∑ C ∈ 𝒞, r ^ t * (2 * r) ^ #C := sum_le_sum hper
    _ = r ^ t * ∑ C ∈ 𝒞, (2 * r) ^ #C := (mul_sum _ _ _).symm
    _ ≤ r ^ t * (A * (2 * lam * r) ^ d / (1 - 2 * lam * r)) :=
        mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr0 _)

end BadFamily

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The connected sets of size at least `d` meeting an anchor set `Λ`. -/
def anchoredClustersGE (G : SimpleGraph V) [DecidablePred G.IsConnectedFinset] (Λ : Finset V)
    (d : ℕ) : Finset (Finset V) :=
  univ.filter fun C => d ≤ #C ∧ G.IsConnectedFinset C ∧ ∃ i ∈ C, i ∈ Λ

/-- **Rooted count.** In a graph of degree at most `Δ ≥ 1`, the connected sets of size `s ≥ 1`
meeting `Λ` number at most `(#Λ / (e Δ)) (e Δ) ^ s`. -/
theorem card_anchoredClustersGE_filter_le (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred G.IsConnectedFinset] {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (Λ : Finset V) {d s : ℕ} (hs : 1 ≤ s) :
    (#((G.anchoredClustersGE Λ d).filter fun C => #C = s) : ℝ) ≤
      (#Λ : ℝ) / (Real.exp 1 * Δ) * (Real.exp 1 * Δ) ^ s := by
  have hsub : (G.anchoredClustersGE Λ d).filter (fun C => #C = s) ⊆
      Λ.biUnion fun v => univ.filter fun S : Finset V => S.card = s ∧ v ∈ S ∧
        G.IsConnectedFinset S := by
    intro C hC
    obtain ⟨hC1, hC2⟩ := mem_filter.mp hC
    obtain ⟨-, hd, hconn, i, hiC, hiΛ⟩ := mem_filter.mp hC1
    exact mem_biUnion.mpr ⟨i, hiΛ, mem_filter.mpr ⟨mem_univ _, hC2, hiC, hconn⟩⟩
  have hlam : 0 < Real.exp 1 * (Δ : ℝ) := by
    have : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
    positivity
  calc (#((G.anchoredClustersGE Λ d).filter fun C => #C = s) : ℝ)
      ≤ ∑ v ∈ Λ, (#(univ.filter fun S : Finset V => S.card = s ∧ v ∈ S ∧
          G.IsConnectedFinset S) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _v ∈ Λ, (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) :=
        sum_le_sum fun v _ => G.card_connectedFinset_mem_le hΔ v s
    _ = (#Λ : ℝ) / (Real.exp 1 * Δ) * (Real.exp 1 * Δ) ^ s := by
        rw [sum_const, nsmul_eq_mul]
        conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ]
        field_simp

end SimpleGraph

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

private theorem ne_of_add_ne_zero {κ : Type*} {a b : κ → F2} (h : a + b ≠ 0) : b ≠ a := by
  intro hab
  rw [hab, F2.vec_add_self] at h
  exact h rfl

open scoped Classical in
/-- **Accepted logical failures of gap postselection are suppressed by `√p ^ g`.** For a
consistent decoder on a distance problem of distance at least `d ≥ 1` whose adjacency graph has
degree at most `Δ ≥ 1`, under local stochastic noise of rate `p` with `2 e Δ √p < 1`, the
probability that the decoder output passes the gap test with margin `g` and is a logical
failure is at most `√p ^ g * (|Λ| / (e Δ)) (2 e Δ √p) ^ d / (1 - 2 e Δ √p)`, `Λ = P.anchor` the
faults that flip an observable (`|Λ| ≤ |ι|`). -/
theorem prob_gapAccepted_fail_le {dec : Decoder P} (hcons : dec.IsConsistent) {Δ d g : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)) ∧
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      Real.sqrt p ^ g * ((#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) := by
  let _ := Classical.decPred P.adjGraph.IsConnectedFinset
  have hp1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr
  have hmul : 2 * (Real.exp 1 * (Δ : ℝ)) * Real.sqrt p =
      2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by ring
  have key := BadFamily.prob_exists_shiftedHalf_le (t := g) (s := 0) h
    (P.adjGraph.anchoredClustersGE P.anchor d) hp0 hp1 (by positivity) (by positivity)
    (hmul.symm ▸ hr)
    (fun s hds => P.adjGraph.card_anchoredClustersGE_filter_le hΔ hΔ1 P.anchor (hd1.trans hds))
    (fun C hC => (mem_filter.mp hC).2.1)
  rw [pow_zero, one_mul, hmul] at key
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ) key
  obtain ⟨hacc, hfail⟩ := (mem_filter.mp hΦ).2
  rw [Matrix.mulVec_add] at hfail
  obtain ⟨C, hdC, hconn, hanc, hheavy⟩ :=
    DistProblem.GapAccepts.exists_heavy_of_fail hd (hcons _) (ne_of_add_ne_zero hfail) hacc
  rw [F2.support_indicator] at hheavy
  exact mem_filter.mpr ⟨mem_univ _, C,
    mem_filter.mpr ⟨mem_univ _, hdC, hconn, hanc⟩, by omega⟩

open scoped Classical in
/-- **Gap postselection rejects rarely.** For a minimum-weight decoder, in the setting of
`Decoder.prob_gapAccepted_fail_le`, the probability that the gap test with margin `g` fails
satisfies `√p ^ g * Pr(reject) ≤ √p * (|Λ| / (e Δ)) (2 e Δ √p) ^ d / (1 - 2 e Δ √p)`, that is
`Pr(reject) ≤ B / √p ^ (g - 1)` for `p > 0`. -/
theorem prob_not_gapAccepts_le {dec : Decoder P} (hmin : dec.IsMinWeight) {Δ d g : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    Real.sqrt p ^ g *
        ∑ Φ with ¬ P.GapAccepts g (dec.decode (P.H *ᵥ F2.indicator Φ)), w Φ ≤
      Real.sqrt p * ((#P.anchor : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) := by
  let _ := Classical.decPred P.adjGraph.IsConnectedFinset
  have hp1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr
  have hmul : 2 * (Real.exp 1 * (Δ : ℝ)) * Real.sqrt p =
      2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by ring
  have key := BadFamily.prob_exists_shiftedHalf_le (t := 1) (s := g) h
    (P.adjGraph.anchoredClustersGE P.anchor d) hp0 hp1 (by positivity) (by positivity)
    (hmul.symm ▸ hr)
    (fun s hds => P.adjGraph.card_anchoredClustersGE_filter_le hΔ hΔ1 P.anchor (hd1.trans hds))
    (fun C hC => (mem_filter.mp hC).2.1)
  rw [pow_one, hmul] at key
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    (pow_nonneg (Real.sqrt_nonneg p) _)) key
  have hrej := (mem_filter.mp hΦ).2
  obtain ⟨C, hdC, hconn, hanc, hheavy⟩ := DistProblem.exists_heavy_of_not_gapAccepts hd
    (hmin.1 _) (fun e he => hmin.2 _ e he) hrej
  rw [F2.support_indicator] at hheavy
  exact mem_filter.mpr ⟨mem_univ _, C,
    mem_filter.mpr ⟨mem_univ _, hdC, hconn, hanc⟩, by omega⟩

end Decoder
