/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ThresholdRandom

/-!
# The cluster bound with the sharp exponent `⌈d/2⌉`

The Peierls bound `A (2 λ √p)^d / (1 - 2 λ √p)` of `BadFamily.enumerator_halfBad_le` has exponent
`d/2` in `p`. A half-faulty cluster of size `s ≥ d` has at least `⌈s/2⌉ ≥ ⌈d/2⌉` faults, so the
exponent is in fact `⌈d/2⌉ = (d + 1)/2`. For odd `d` this is one half more than `d/2`: it matches
the exponent `(d + 1)/2` of the lower bound for every decoder
(`MinWeightConverse.le_tvDist_mixedDecodedOutLaw_exclusive`).

The clusters of size exactly `d` contribute `A (2 λ)^d p^((d+1)/2)`; those of size at least
`d + 1` contribute `A (2 λ √p)^(d+1) / (1 - 2 λ √p) ≤ A (2 λ)^(d+1) p^((d+1)/2) / (1 - 2 λ √p)`.

## Main results

* `BadFamily.enumerator_halfBad_le_ceil`: the abstract bound
  `A (2 λ)^d p^((d+1)/2) (1 + 2 λ) / (1 - 2 λ √p)`.
* `ComposableFT.enumerator_halfBad_connectedClustersGE_le_ceil`: the same for the connected
  clusters of a graph of degree at most `Δ`, with `λ = e Δ`.
* `ComposableFT.qicCircuit_decoded_tv_le_random_ceil`: **the threshold bound for random
  observables with the sharp exponent**.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit

namespace BadFamily

variable {Ω : Type*}

theorem choose_half_mul_pow_le_two_pow (s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) :
    (s.choose ((s + 1) / 2) : ℝ) * p ^ ((s + 1) / 2) ≤ 2 ^ s * p ^ ((s + 1) / 2) := by
  have h : s.choose ((s + 1) / 2) ≤ 2 ^ s := by
    calc s.choose ((s + 1) / 2)
        ≤ ∑ k ∈ range (s + 1), s.choose k :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      _ = 2 ^ s := Nat.sum_range_choose s
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (pow_nonneg hp0 _)

theorem sqrt_pow_le_pow_half (s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.sqrt p ^ s ≤ p ^ (s / 2) := by
  calc Real.sqrt p ^ s ≤ Real.sqrt p ^ (2 * (s / 2)) :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg p) (Real.sqrt_le_one.mpr hp1) (by omega)
    _ = p ^ (s / 2) := by rw [pow_mul, Real.sq_sqrt hp0]

theorem pow_half_le_sqrt_pow (s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ ((s + 1) / 2) ≤ Real.sqrt p ^ s := by
  calc p ^ ((s + 1) / 2) = Real.sqrt p ^ (2 * ((s + 1) / 2)) := by
        rw [pow_mul, Real.sq_sqrt hp0]
    _ ≤ Real.sqrt p ^ s :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg p) (Real.sqrt_le_one.mpr hp1) (by omega)

/-- **The Peierls bound with the sharp exponent `⌈d/2⌉`.** If the clusters of size `s ≥ d` in `𝒞`
number at most `A λ^s` and `2 λ √p < 1`, then the weight enumerator of the half-faulty clusters is
at most `A (2 λ)^d p^((d+1)/2) (1 + 2 λ) / (1 - 2 λ √p)`. -/
theorem enumerator_halfBad_le_ceil [DecidableEq Ω] (𝒞 : Finset (Finset Ω))
    {p A lam : ℝ} {d : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hr : 2 * lam * Real.sqrt p < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    (halfBad 𝒞).enumerator (fun _ => p) ≤
      A * (2 * lam) ^ d * p ^ ((d + 1) / 2) * (1 + 2 * lam) / (1 - 2 * lam * Real.sqrt p) := by
  set r := 2 * lam * Real.sqrt p with hrdef
  have hr0 : 0 ≤ r := by positivity
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  set f : Finset Ω → ℝ := fun C => enumerator (C.powersetCard ((C.card + 1) / 2)) (fun _ => p)
  have hf : ∀ C : Finset Ω, f C = (C.card.choose ((C.card + 1) / 2) : ℝ) *
      p ^ ((C.card + 1) / 2) := by
    intro C
    simp only [f, enumerator]
    calc ∑ S ∈ C.powersetCard ((C.card + 1) / 2), ∏ _i ∈ S, p
        = ∑ _S ∈ C.powersetCard ((C.card + 1) / 2), p ^ ((C.card + 1) / 2) :=
          sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2]
      _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
  have hstep : (halfBad 𝒞).enumerator (fun _ => p) ≤ ∑ C ∈ 𝒞, f C :=
    enumerator_biUnion_le 𝒞 (fun C => C.powersetCard ((C.card + 1) / 2)) fun _ => hp0
  rw [← sum_filter_add_sum_filter_not 𝒞 (fun C => C.card = d)] at hstep
  -- clusters of size exactly `d`
  have h1 : ∑ C ∈ 𝒞.filter (fun C => C.card = d), f C ≤
      A * (2 * lam) ^ d * p ^ ((d + 1) / 2) := by
    calc ∑ C ∈ 𝒞.filter (fun C => C.card = d), f C
        ≤ ∑ _C ∈ 𝒞.filter (fun C => C.card = d), (2 : ℝ) ^ d * p ^ ((d + 1) / 2) := by
          refine sum_le_sum fun C hC => ?_
          rw [hf, (mem_filter.mp hC).2]
          exact choose_half_mul_pow_le_two_pow d hp0
      _ = (#(𝒞.filter fun C => C.card = d) : ℝ) * (2 ^ d * p ^ ((d + 1) / 2)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ A * lam ^ d * (2 ^ d * p ^ ((d + 1) / 2)) :=
          mul_le_mul_of_nonneg_right (hcount d le_rfl) (by positivity)
      _ = A * (2 * lam) ^ d * p ^ ((d + 1) / 2) := by rw [mul_pow]; ring
  -- clusters of size at least `d + 1`
  have h2 : ∑ C ∈ 𝒞.filter (fun C => ¬ C.card = d), f C ≤ A * r ^ (d + 1) / (1 - r) := by
    have hmul : lam * (2 * Real.sqrt p) = r := by rw [hrdef]; ring
    rw [← hmul]
    refine sum_cluster_le_geom _ (mul_nonneg zero_le_two (Real.sqrt_nonneg p)) hA hlam
      (hmul.symm ▸ hr) ?_ ?_ ?_
    · intro C _
      calc f C = (C.card.choose ((C.card + 1) / 2) : ℝ) * p ^ ((C.card + 1) / 2) := hf C
        _ ≤ 2 ^ C.card * p ^ ((C.card + 1) / 2) := choose_half_mul_pow_le_two_pow C.card hp0
        _ ≤ 2 ^ C.card * Real.sqrt p ^ C.card :=
            mul_le_mul_of_nonneg_left (pow_half_le_sqrt_pow C.card hp0 hp1) (by positivity)
        _ = (2 * Real.sqrt p) ^ C.card := (mul_pow _ _ _).symm
    · intro s hs
      refine le_trans ?_ (hcount s (by omega))
      exact_mod_cast card_le_card fun C hC => by
        simp only [mem_filter] at hC ⊢; exact ⟨hC.1.1, hC.2⟩
    · intro C hC
      have := mem_filter.mp hC
      have := hd C this.1
      omega
  set X := A * (2 * lam) ^ d * p ^ ((d + 1) / 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have hY : A * r ^ (d + 1) ≤ X * (2 * lam) := by
    calc A * r ^ (d + 1) = A * ((2 * lam) ^ (d + 1) * Real.sqrt p ^ (d + 1)) := by
          rw [hrdef, mul_pow]
      _ ≤ A * ((2 * lam) ^ (d + 1) * p ^ ((d + 1) / 2)) := by
          gcongr
          exact sqrt_pow_le_pow_half (d + 1) hp0 hp1
      _ = X * (2 * lam) := by rw [hX, pow_succ]; ring
  calc (halfBad 𝒞).enumerator (fun _ => p) ≤ X + A * r ^ (d + 1) / (1 - r) :=
        hstep.trans (add_le_add h1 h2)
    _ ≤ X + X * (2 * lam) / (1 - r) := by gcongr
    _ ≤ X * (1 + 2 * lam) / (1 - r) := by
        rw [le_div_iff₀ h1r, add_mul, div_mul_cancel₀ _ h1r.ne']
        nlinarith

end BadFamily

namespace ComposableFT

/-- **The Peierls bound for connected clusters with the sharp exponent.** On a graph of maximum
degree at most `Δ ≥ 1` (`d ≥ 1`, `0 ≤ p < (2 e Δ)⁻²`), the weight enumerator of the half-faulty
connected clusters of size at least `d` is at most
`|V| / (e Δ) · (2 e Δ)^d p^((d+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem enumerator_halfBad_connectedClustersGE_le_ceil {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset]
    {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    (BadFamily.halfBad (G.connectedClustersGE d)).enumerator (fun _ => p) ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ)) ^ d *
        p ^ ((d + 1) / 2) * (1 + 2 * Real.exp 1 * (Δ : ℝ)) /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  have hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1 :=
    two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ1 hp0 hp
  have hp1 : p ≤ 1 := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    have hcoef : (1 : ℝ) ≤ 2 * Real.exp 1 * (Δ : ℝ) := by nlinarith
    have hsqrt_le : Real.sqrt p ≤ 1 := by nlinarith [Real.sqrt_nonneg p]
    have hsq : (Real.sqrt p) ^ 2 ≤ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg p]
    rwa [Real.sq_sqrt hp0, one_pow] at hsq
  have hlam_pos : 0 < Real.exp 1 * (Δ : ℝ) := by
    have : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcount : ∀ s, d ≤ s →
      (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
        (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
    intro s hds
    have hfilt :
        ((G.connectedClustersGE d).filter fun C => C.card = s) =
          univ.filter fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C := by
      ext C
      simp only [mem_filter, SimpleGraph.mem_connectedClustersGE, mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hconn⟩, hcard⟩ => ⟨hcard, hconn⟩,
        fun ⟨hcard, hconn⟩ => ⟨⟨hcard.symm ▸ hds, hconn⟩, hcard⟩⟩
    rw [hfilt]
    have hs1 : 1 ≤ s := le_trans hd1 hds
    have hpow :
        (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s =
          (Fintype.card V : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
      field_simp [hlam_pos.ne']
    rw [hpow]
    exact G.card_connectedFinset_le hΔ s
  have hmul :
      2 * (Real.exp 1 * (Δ : ℝ)) * Real.sqrt p = 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by
    ring
  have h := BadFamily.enumerator_halfBad_le_ceil (G.connectedClustersGE d) hp0 hp1
    (by positivity) hlam_pos.le (hmul.symm ▸ hr) hcount
    (fun C hC => (G.mem_connectedClustersGE.mp hC).1)
  rw [hmul, show 2 * (Real.exp 1 * (Δ : ℝ)) = 2 * Real.exp 1 * (Δ : ℝ) by ring] at h
  exact h

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- **The threshold bound for random observables with the sharp exponent.** If the clean
detectors are at `d₀` with certainty, then under local stochastic noise below threshold every
cluster-halving decoder outputs the noiseless law of the observables up to
`|faults| / (e Δ) · (2 e Δ)^d p^((d+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem qicCircuit_decoded_tv_le_random_ceil (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : (dem c δ Λ).DistGE d) (hd1 : 1 ≤ d)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ d₀))
    {w : Finset Λ.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (cleanObsLaw c δ ρ d₀)) ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ)) ^ d *
        p ^ ((d + 1) / 2) * (1 + 2 * Real.exp 1 * (Δ : ℝ)) /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  let _ := Classical.decPred (dem c δ Λ).adjGraph.IsConnectedFinset
  have hFT := decodedOutLaw_faultTolerant_random c δ Λ hdec hd ρ d₀ hz
  exact (hFT.tv_le (fun E => isProbDist_decodedOutLaw_random c δ Λ dec ρ d₀ hz hπ
    (F2.indicator E)) hπ hw).trans
    (enumerator_halfBad_connectedClustersGE_le_ceil (dem c δ Λ).adjGraph hΔ hΔ1 hd1 hp0 hp)

end ComposableFT
