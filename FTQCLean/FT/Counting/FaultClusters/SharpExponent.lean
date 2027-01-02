/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.ThresholdTheorem
import FTQCLean.FT.Counting.Peierls

/-!
# The cluster bound with the sharp exponent `⌈d/2⌉`

The Peierls bound `A (2 λ √p)^d / (1 - 2 λ √p)` of `BadFamily.enumerator_halfBad_le` has exponent
`d/2` in `p`. A half-faulty cluster of size `s ≥ d` has at least `⌈s/2⌉ ≥ ⌈d/2⌉` faults, so the
exponent is in fact `⌈d/2⌉ = (d + 1)/2`. For odd `d` this is one half more than `d/2`: it matches
the exponent `(d + 1)/2` of the lower bound for every decoder
(`Decoder.rounds_le_failProb`).

With `L = 2 λ`, the clusters of size `s` contribute at most `A h s` with `h s = L^s p^⌈s/2⌉`. Since
`h (s + 2) = L² p · h s`, the sum over `s ≥ d` is at most `A (h d + h (d + 1)) / (1 - L² p)`.

## Main definitions

* `ComposableFT.clusterBound M Δ D p`: this bound for `M` fault mechanisms and `λ = e Δ`.

## Main results

* `BadFamily.enumerator_halfBad_le_ceil`: the abstract bound.
* `ComposableFT.enumerator_halfBad_connectedClustersGE_le_ceil`: the bound for the connected
  clusters of a graph of degree at most `Δ`.
* `ComposableFT.clusterBound_le_sqrt`: it is at most `M / (e Δ) (2 e Δ √p)^D / (1 - 2 e Δ √p)`.
* `ComposableFT.clusterBound_le_pow`: it is at most
  `M / (e Δ) (1 + 2 e Δ) (2 e Δ)^D p^⌈D/2⌉ / (1 - 2 e Δ √p)`.
* `ComposableFT.growth_error_le`, `ComposableFT.sum_clusterBound_le`: the sum of the bounds for the
  growth of a patch is `O(p)`.
-/

open Finset

namespace BadFamily

theorem pow_half_le_sqrt_pow (s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ ((s + 1) / 2) ≤ Real.sqrt p ^ s := by
  calc p ^ ((s + 1) / 2) = Real.sqrt p ^ (2 * ((s + 1) / 2)) := by
        rw [pow_mul, Real.sq_sqrt hp0]
    _ ≤ Real.sqrt p ^ s :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg p) (Real.sqrt_le_one.mpr hp1) (by omega)

/-- `∑_{s ≥ d} L^s p^⌈s/2⌉ ≤ (L^d p^⌈d/2⌉ + L^(d+1) p^⌈(d+1)/2⌉) / (1 - L² p)`, for the partial
sums. -/
theorem sum_pow_mul_pow_half_le (d n : ℕ) {L p : ℝ} (hL : 0 ≤ L) (hp0 : 0 ≤ p)
    (hr : L ^ 2 * p < 1) :
    ∑ j ∈ range (2 * n), L ^ (d + j) * p ^ ((d + j + 1) / 2) ≤
      (L ^ d * p ^ ((d + 1) / 2) + L ^ (d + 1) * p ^ ((d + 2) / 2)) / (1 - L ^ 2 * p) := by
  have h : ∑ j ∈ range (2 * n), L ^ (d + j) * p ^ ((d + j + 1) / 2) =
      (L ^ d * p ^ ((d + 1) / 2) + L ^ (d + 1) * p ^ ((d + 2) / 2)) *
        ∑ i ∈ range n, (L ^ 2 * p) ^ i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, show (d + 2 * n + 1) / 2 = (d + 1) / 2 + n by omega,
        show (d + (2 * n + 1) + 1) / 2 = (d + 2) / 2 + n by omega]
      ring
  rw [h, le_div_iff₀ (sub_pos.2 hr), mul_assoc, mul_comm (∑ i ∈ range n, _), mul_neg_geom_sum]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

variable {Ω : Type*}

/-- **The Peierls bound with the sharp exponent `⌈d/2⌉`.** If the clusters of size `s ≥ d` in `𝒞`
number at most `A λ^s` and `L² p < 1` for `L = 2 λ`, then the weight enumerator of the half-faulty
clusters is at most `A (L^d p^⌈d/2⌉ + L^(d+1) p^⌈(d+1)/2⌉) / (1 - L² p)`. -/
theorem enumerator_halfBad_le_ceil [DecidableEq Ω] (𝒞 : Finset (Finset Ω))
    {p A lam : ℝ} {d : ℕ} (hp0 : 0 ≤ p) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hr : (2 * lam) ^ 2 * p < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    (halfBad 𝒞).enumerator (fun _ => p) ≤
      A * (((2 * lam) ^ d * p ^ ((d + 1) / 2) + (2 * lam) ^ (d + 1) * p ^ ((d + 2) / 2)) /
        (1 - (2 * lam) ^ 2 * p)) := by
  set n := 𝒞.sup card + 1
  have hsub : 𝒞.image card ⊆ Ico d (d + 2 * n) := fun s hs => by
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hs
    have := le_sup (f := card) hC
    exact mem_Ico.2 ⟨hd C hC, by omega⟩
  calc (halfBad 𝒞).enumerator (fun _ => p)
      ≤ ∑ C ∈ 𝒞, enumerator (C.powersetCard ((C.card + 1) / 2)) (fun _ => p) :=
        enumerator_biUnion_le 𝒞 (fun C => C.powersetCard ((C.card + 1) / 2)) fun _ => hp0
    _ ≤ ∑ C ∈ 𝒞, 2 ^ C.card * p ^ ((C.card + 1) / 2) := by
        refine sum_le_sum fun C _ => ?_
        rw [enumerator, sum_congr rfl fun S hS => by
          rw [prod_const, (mem_powersetCard.mp hS).2], sum_const, card_powersetCard, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _)
          (pow_nonneg hp0 _)
    _ = ∑ s ∈ 𝒞.image card, #(𝒞.filter fun C => C.card = s) • (2 ^ s * p ^ ((s + 1) / 2)) :=
        sum_comp (fun s => (2 : ℝ) ^ s * p ^ ((s + 1) / 2)) card
    _ ≤ ∑ s ∈ 𝒞.image card, A * ((2 * lam) ^ s * p ^ ((s + 1) / 2)) := by
        refine sum_le_sum fun s hs => ?_
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (hcount s (mem_Ico.1 (hsub hs)).1)
          (by positivity)).trans_eq ?_
        rw [mul_pow]
        ring
    _ ≤ ∑ s ∈ Ico d (d + 2 * n), A * ((2 * lam) ^ s * p ^ ((s + 1) / 2)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← mul_sum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (sum_pow_mul_pow_half_le d n (by positivity) hp0 hr) hA

end BadFamily

namespace ComposableFT

/-- **The cluster bound** `M / (e Δ) (L^D p^⌈D/2⌉ + L^(D+1) p^⌈(D+1)/2⌉) / (1 - L² p)`, `L = 2 e Δ`,
on the failure probability of cluster decoding for `M` fault mechanisms, a decoding graph of degree
at most `Δ` and distance at least `D`, under local-stochastic noise of strength `p`. -/
noncomputable def clusterBound (M : ℝ) (Δ D : ℕ) (p : ℝ) : ℝ :=
  M / (Real.exp 1 * Δ) * (((2 * Real.exp 1 * Δ) ^ D * p ^ ((D + 1) / 2) +
    (2 * Real.exp 1 * Δ) ^ (D + 1) * p ^ ((D + 2) / 2)) / (1 - (2 * Real.exp 1 * Δ) ^ 2 * p))

theorem sq_mul_lt_one {Δ : ℕ} (hΔ1 : 1 ≤ Δ) {p : ℝ}
    (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) : (2 * Real.exp 1 * (Δ : ℝ)) ^ 2 * p < 1 := by
  have hΔ : (0 : ℝ) < Δ := Nat.cast_pos.2 hΔ1
  have h := mul_lt_mul_of_pos_left hp (by positivity : 0 < (2 * Real.exp 1 * (Δ : ℝ)) ^ 2)
  rwa [mul_inv_cancel₀ (by positivity)] at h

/-- The converse of `two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq`. -/
theorem lt_inv_sq_of_two_mul_exp_mul_sqrt_lt_one {Δ : ℕ} (hΔ1 : 1 ≤ Δ) {p : ℝ} (hp0 : 0 ≤ p)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹ := by
  have hΔ : (0 : ℝ) < Δ := Nat.cast_pos.2 hΔ1
  rw [← one_div, lt_div_iff₀ (by positivity)]
  calc p * (2 * Real.exp 1 * (Δ : ℝ)) ^ 2 = (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ 2 := by
        rw [mul_pow _ (Real.sqrt p), Real.sq_sqrt hp0, mul_comm]
    _ < 1 := pow_lt_one₀ (by positivity) hr two_ne_zero

theorem clusterBound_mono {M M' : ℝ} (h : M ≤ M') {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (D : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    clusterBound M Δ D p ≤ clusterBound M' Δ D p := by
  have h1 := sub_pos.2 (sq_mul_lt_one hΔ1 hp)
  unfold clusterBound
  gcongr

/-- The cluster bound is linear in the number of mechanisms. -/
theorem mul_clusterBound (c M : ℝ) (Δ D : ℕ) (p : ℝ) :
    c * clusterBound M Δ D p = clusterBound (c * M) Δ D p := by
  unfold clusterBound
  ring

theorem clusterBound_add (M M' : ℝ) (Δ D : ℕ) (p : ℝ) :
    clusterBound M Δ D p + clusterBound M' Δ D p = clusterBound (M + M') Δ D p := by
  unfold clusterBound
  ring

/-- The cluster bound is at most the bound with the exponent `⌈D/2⌉` and the factor
`(1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem clusterBound_le_pow {M : ℝ} (hM : 0 ≤ M) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (D : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    clusterBound M Δ D p ≤ M / (Real.exp 1 * (Δ : ℝ)) *
      ((1 + 2 * Real.exp 1 * (Δ : ℝ)) * ((2 * Real.exp 1 * (Δ : ℝ)) ^ D * p ^ ((D + 1) / 2)) /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)) := by
  have hr := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ1 hp0 hp
  have hp1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr
  unfold clusterBound
  set L := 2 * Real.exp 1 * (Δ : ℝ)
  have hL : 0 ≤ L * Real.sqrt p := by positivity
  refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) ?_ (by linarith) ?_) (by positivity)
  · have : p ^ ((D + 2) / 2) ≤ p ^ ((D + 1) / 2) := pow_le_pow_of_le_one hp0 hp1 (by omega)
    calc L ^ D * p ^ ((D + 1) / 2) + L ^ (D + 1) * p ^ ((D + 2) / 2)
        ≤ L ^ D * p ^ ((D + 1) / 2) + L ^ (D + 1) * p ^ ((D + 1) / 2) := by gcongr
      _ = _ := by ring
  · have : L ^ 2 * p = (L * Real.sqrt p) ^ 2 := by rw [mul_pow _ (Real.sqrt p), Real.sq_sqrt hp0]
    nlinarith

/-- The cluster bound is at most `M / (e Δ) (2 e Δ √p)^D / (1 - 2 e Δ √p)`. -/
theorem clusterBound_le_sqrt {M : ℝ} (hM : 0 ≤ M) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (D : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    clusterBound M Δ D p ≤ M / (Real.exp 1 * (Δ : ℝ)) *
      (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ D / (1 - 2 * Real.exp 1 * (Δ : ℝ) *
        Real.sqrt p) := by
  have hr := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ1 hp0 hp
  have hp1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr
  have h2 := sub_pos.2 (sq_mul_lt_one hΔ1 hp)
  unfold clusterBound
  set L := 2 * Real.exp 1 * (Δ : ℝ)
  have hL : 0 ≤ L := by positivity
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ h2 (by linarith)]
  calc (L ^ D * p ^ ((D + 1) / 2) + L ^ (D + 1) * p ^ ((D + 2) / 2)) * (1 - L * Real.sqrt p)
      ≤ (L ^ D * Real.sqrt p ^ D + L ^ (D + 1) * Real.sqrt p ^ (D + 1)) *
          (1 - L * Real.sqrt p) := by
        gcongr
        · exact BadFamily.pow_half_le_sqrt_pow D hp0 hp1
        · exact BadFamily.pow_half_le_sqrt_pow (D + 1) hp0 hp1
    _ = (L * Real.sqrt p) ^ D * (1 - L ^ 2 * Real.sqrt p ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt hp0]

/-- **Growth accounting.** Suppose the small patch is encoded by a non-fault-tolerant circuit
that fails with probability at most `N₀ p`, and stage `k` of the growth is a merge whose
failure probability has the exponential form of the surface-code merge bound
`vol_k / (e · Δ) · r^{d_k} / (1 - r)`, `r = 2 e · Δ · √p`, with volume `vol_k ≤ V 2^k` and
distance `d_k ≥ k + 2`. Then for `r ≤ 1/4` the total failure probability over any number of
stages is at most `(N₀ + 3 V (2e · Δ)² / (e · Δ)) p`: a constant times `p`, independent of
the final size. -/
theorem growth_error_le (K Δ : ℕ) (hΔ : 1 ≤ Δ) {N₀ V p : ℝ} (q vol : ℕ → ℝ) (d : ℕ → ℕ) (hp : 0 ≤ p)
    (hV0 : 0 ≤ V) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p ≤ 1 / 4)
    (hV : ∀ k < K, vol k ≤ V * 2 ^ k) (hd : ∀ k < K, k + 2 ≤ d k)
    (hq : ∀ k < K, q k ≤ vol k / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d k /
      (1 - 2 * Real.exp 1 * Δ * Real.sqrt p)) :
    N₀ * p + ∑ k ∈ range K, q k ≤
      (N₀ + 3 * V * (2 * Real.exp 1 * Δ) ^ 2 / (Real.exp 1 * Δ)) * p := by
  set r := 2 * Real.exp 1 * Δ * Real.sqrt p with hrdef
  have hr0 : 0 ≤ r := by positivity
  have he : 0 < Real.exp 1 * Δ := by
    have : (0 : ℝ) < Δ := Nat.cast_pos.2 hΔ
    positivity
  have hr2 : r ^ 2 = (2 * Real.exp 1 * Δ) ^ 2 * p := by
    rw [hrdef, mul_pow, Real.sq_sqrt hp]
  have hinv : (1 - r)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hbound (k : ℕ) (hk : k < K) :
      q k ≤ 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * (2 * r) ^ k := by
    have hdk : r ^ d k ≤ r ^ (k + 2) := pow_le_pow_of_le_one hr0 (by linarith) (hd k hk)
    calc q k ≤ vol k / (Real.exp 1 * Δ) * r ^ d k / (1 - r) := hq k hk
      _ ≤ V * 2 ^ k / (Real.exp 1 * Δ) * r ^ (k + 2) / (1 - r) := by
          have h1r : 0 < 1 - r := by linarith
          gcongr
          exact hV k hk
      _ = V * 2 ^ k / (Real.exp 1 * Δ) * r ^ (k + 2) * (1 - r)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ V * 2 ^ k / (Real.exp 1 * Δ) * r ^ (k + 2) * (4 / 3) := by gcongr
      _ = 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * (2 * r) ^ k := by ring_nf
  have hgeom : ∑ k ∈ range K, (2 * r) ^ k ≤ 2 := by
    calc ∑ k ∈ range K, (2 * r) ^ k ≤ ∑ k ∈ range K, (1 / 2 : ℝ) ^ k :=
          sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 := sum_geometric_two_le K
  have hsum : ∑ k ∈ range K, q k ≤ 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * 2 := by
    calc ∑ k ∈ range K, q k
        ≤ ∑ k ∈ range K, 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * (2 * r) ^ k :=
          sum_le_sum fun k hk => hbound k (mem_range.1 hk)
      _ = 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * ∑ k ∈ range K, (2 * r) ^ k := by
          rw [mul_sum]
      _ ≤ _ := by gcongr
  have hfin : 4 / 3 * (V * r ^ 2 / (Real.exp 1 * Δ)) * 2 ≤
      3 * V * (2 * Real.exp 1 * Δ) ^ 2 / (Real.exp 1 * Δ) * p := by
    rw [hr2]
    have : 0 ≤ V * ((2 * Real.exp 1 * Δ) ^ 2 * p) / (Real.exp 1 * Δ) := by positivity
    have e : 3 * V * (2 * Real.exp 1 * Δ) ^ 2 / (Real.exp 1 * Δ) * p =
        3 * (V * ((2 * Real.exp 1 * Δ) ^ 2 * p) / (Real.exp 1 * Δ)) := by ring
    rw [e]
    nlinarith
  nlinarith

/-- `growth_error_le` for stages with cluster bounds. -/
theorem sum_clusterBound_le (K Δ : ℕ) (hΔ : 1 ≤ Δ) {N₀ V p : ℝ} (vol : ℕ → ℝ) (d : ℕ → ℕ)
    (hp : 0 ≤ p) (hV0 : 0 ≤ V) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p ≤ 1 / 4)
    (hvol : ∀ k < K, 0 ≤ vol k) (hV : ∀ k < K, vol k ≤ V * 2 ^ k) (hd : ∀ k < K, k + 2 ≤ d k) :
    N₀ * p + ∑ k ∈ range K, clusterBound (vol k) Δ (d k) p ≤
      (N₀ + 3 * V * (2 * Real.exp 1 * Δ) ^ 2 / (Real.exp 1 * Δ)) * p :=
  growth_error_le K Δ hΔ _ vol d hp hV0 hr hV hd fun k hk =>
    clusterBound_le_sqrt (hvol k hk) hΔ _ hp
      (lt_inv_sq_of_two_mul_exp_mul_sqrt_lt_one hΔ hp (by linarith))

/-- **The Peierls bound for connected clusters with the sharp exponent.** On a graph of maximum
degree at most `Δ ≥ 1` (`d ≥ 1`, `0 ≤ p < (2 e Δ)⁻²`), the weight enumerator of the half-faulty
connected clusters of size at least `d` is at most `clusterBound |V| Δ d p`. -/
theorem enumerator_halfBad_connectedClustersGE_le_ceil {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset]
    {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    (BadFamily.halfBad (G.connectedClustersGE d)).enumerator (fun _ => p) ≤
      clusterBound (Fintype.card V) Δ d p := by
  have hL : 2 * (Real.exp 1 * (Δ : ℝ)) = 2 * Real.exp 1 * Δ := by ring
  have h := BadFamily.enumerator_halfBad_le_ceil (G.connectedClustersGE d) hp0
    (A := (Fintype.card V : ℝ) / (Real.exp 1 * Δ)) (by positivity)
    (by positivity : 0 ≤ Real.exp 1 * (Δ : ℝ)) (by rw [hL]; exact sq_mul_lt_one hΔ1 hp)
    (fun _ hs => G.card_connectedClustersGE_filter_card_le hΔ hΔ1 hd1 hs)
    (fun C hC => (G.mem_connectedClustersGE.mp hC).1)
  rwa [hL] at h

end ComposableFT
