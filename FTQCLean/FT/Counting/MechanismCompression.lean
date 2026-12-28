/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageThreshold
import FTQCLean.FT.Noise.Pushforward

/-!
# Compressing connected witnesses without changing the decoder

An extension of the connected-set argument of Gottesman (arXiv:1310.2984,
Theorem 3) for mechanisms with footprints. The decoder still minimizes the
number of individual mechanisms. Only the *proof* counts connected sets of
blocks. The image of a half-faulty witness need not be half faulty: many
actual faults can lie in a single block. Instead, a cluster of `s` blocks must
contain at least `⌈s/2⌉` individual faults. We bound this event using the sum
of the rates in the cluster, allowing unequal rates and arbitrary correlations.
-/

open Finset

/-- A local-stochastic tail bound using the total rate on `R`. If the total
rate is at most `k q`, the probability of at least `k` faults is at most
`(e q)^k`. This uses a generating function for the products over subsets,
without a product-distribution assumption. -/
theorem IsLocalStochastic.sum_card_inter_le_of_sum {X : Type*} [Fintype X] [DecidableEq X]
    {w : Finset X → ℝ} {p : X → ℝ} (h : IsLocalStochastic w p)
    (R : Finset X) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hs : ∑ x ∈ R, p x ≤ k * q) :
    ∑ Φ with k ≤ (Φ ∩ R).card, w Φ ≤ (Real.exp 1 * q) ^ k := by
  refine (h.sum_le_sum_of_exists_subset _ (R.powersetCard k) ?_).trans ?_
  · intro Φ hΦ
    obtain ⟨S, hS, hk⟩ := exists_subset_card_eq hΦ
    exact ⟨S, mem_powersetCard.mpr ⟨hS.trans inter_subset_right, hk⟩, hS.trans inter_subset_left⟩
  rcases hq.eq_or_lt with rfl | hq
  · have zero (x) (hx : x ∈ R) : p x = 0 :=
      le_antisymm ((single_le_sum (f := p) (fun i _ => h.rate_nonneg i) hx).trans
        (by simpa using hs)) (h.rate_nonneg _)
    cases k with
    | zero => simp
    | succ k =>
      rw [mul_zero, zero_pow (by omega)]
      apply le_of_eq
      apply sum_eq_zero
      intro S hS
      obtain ⟨hSR, hc⟩ := mem_powersetCard.mp hS
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact prod_eq_zero hx (zero x (hSR hx))
  have hp (x : X) := div_nonneg (h.rate_nonneg x) hq.le
  have hexp : ∏ x ∈ R, (p x / q + 1) ≤ Real.exp 1 ^ k := by
    calc
      _ ≤ ∏ x ∈ R, Real.exp (p x / q) :=
        prod_le_prod₀ (fun x _ => add_nonneg (hp x) zero_le_one) fun x _ => Real.add_one_le_exp _
      _ = Real.exp ((∑ x ∈ R, p x) / q) := by rw [← Real.exp_sum, sum_div]
      _ ≤ Real.exp (k * 1) := Real.exp_le_exp.mpr (by rw [mul_one]; exact (div_le_iff₀ hq).mpr hs)
      _ = _ := Real.exp_natCast_mul _ _
  rw [mul_pow, ← div_le_iff₀ (pow_pos hq k), sum_div]
  refine le_trans ?_ hexp
  rw [prod_add_one]
  calc
    _ = ∑ S ∈ R.powersetCard k, ∏ x ∈ S, p x / q := by
      refine sum_congr rfl fun S hS => ?_
      rw [prod_div_distrib, prod_const, (mem_powersetCard.mp hS).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ hS => mem_powerset.mpr (mem_powersetCard.mp hS).1)
      (fun _ _ _ => prod_nonneg fun x _ => hp x)

/-- Connectivity survives identification of vertices. Adjacent vertices
may have identical images, which a graph homomorphism would forbid. -/
theorem SimpleGraph.IsConnectedFinset.image_of_adj_or_eq {X Y : Type*} [DecidableEq Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} {K : Finset X} (conn : G.IsConnectedFinset K)
    (f : X → Y) (adj : ∀ x y, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y) :
    H.IsConnectedFinset (K.image f) := by
  let g : ↥(K : Set X) → ↥(↑(K.image f) : Set Y) :=
    fun x => ⟨f x.val, mem_image_of_mem f x.property⟩
  have onto : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have : Nonempty ↥(↑(K.image f) : Set Y) := conn.nonempty.to_subtype.map g
  refine SimpleGraph.Connected.mk ?_
  intro a b
  obtain ⟨x, rfl⟩ := onto a
  obtain ⟨y, rfl⟩ := onto b
  obtain ⟨path⟩ := conn.preconnected x y
  induction path with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    rcases adj _ _ hxy with h | h
    · have edge : (H.induce (K.image f : Set Y)).Adj (g x) (g y) := h
      exact edge.reachable.trans ih
    · have he : g x = g y := Subtype.ext h
      rwa [he]

namespace Toric.Extraction.Mechanism

variable {L T : ℕ} {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private def sources (f : X → Y) (K : Finset Y) : Finset X :=
  K.biUnion fun y => univ.filter fun x => f x = y

omit [Fintype Y] in
private theorem tail {w : Finset X → ℝ} {p : X → ℝ} (noise : IsLocalStochastic w p)
    (f : X → Y) {Q : ℝ} (hq : 0 ≤ Q)
    (rate : ∀ y, linkRate (fun x => some (f x)) p y ≤ Q)
    (K : Finset Y) :
    ∑ Φ with K.card ≤ 2 * (Φ ∩ sources f K).card, w Φ ≤
      (Real.exp 1 * (2 * Q)) ^ ((K.card + 1) / 2) := by
  let k := (K.card + 1) / 2
  have hk : K.card ≤ 2 * k := by unfold k; omega
  have hs : ∑ x ∈ sources f K, p x ≤ (k : ℝ) * (2 * Q) := by
    calc
      _ ≤ ∑ y ∈ K, ∑ x with f x = y, p x :=
        sum_biUnion_le_sum_of_nonneg _ _ _ noise.rate_nonneg
      _ ≤ ∑ _y ∈ K, Q := sum_le_sum fun y _ => by simpa [linkRate] using rate y
      _ = (K.card : ℝ) * Q := by simp
      _ ≤ (2 * (k : ℝ)) * Q := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hq
      _ = _ := by ring
  calc
    _ ≤ ∑ Φ with k ≤ (Φ ∩ sources f K).card, w Φ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun Φ _ _ => noise.nonneg Φ
      intro Φ hΦ
      have := (mem_filter.mp hΦ).2
      exact mem_filter.mpr ⟨mem_univ _, by unfold k; omega⟩
    _ ≤ _ := noise.sum_card_inter_le_of_sum _ k (by positivity) hs

private theorem projected_bound (hL : 2 ≤ L)
    (fp : X → Finset (ChargedLocation L T)) (bp : Y → Finset (ChargedLocation L T))
    (f : X → Y) (cover : ∀ x, fp x ⊆ bp (f x))
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset X)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Explains fp (A ω) (M ω)) {p : X → ℝ}
    (noise : IsLocalStochastic (mechanismLaw M w) p)
    {q : ℝ} (hq : 0 ≤ q)
    (fixed : ∀ C : Finset Y,
      ∑ Φ with C.card ≤ 2 * (Φ ∩ sources f C).card, mechanismLaw M w Φ ≤
        q ^ ((C.card + 1) / 2))
    {d Δ : ℕ} (hd : 1 ≤ d) (dist : ∀ F K, Explains bp F K →
      records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1 →
      CircuitLogicalFailure hL F (emptyAssignment L T) → d ≤ K.card)
    (hΔ : ∀ y, ((graph (detectorOverlap hL T) bp).neighborFinset y).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hr : (Real.exp 1 * Δ) ^ 2 * q < 1) :
    failureMass hL fp A w ≤
      (Fintype.card Y : ℝ) / d / (Real.exp 1 * Δ) * (1 + 1 / (Real.exp 1 * Δ)) *
        ((Real.exp 1 * Δ) ^ 2 * q) ^ ((d + 1) / 2) / (1 - (Real.exp 1 * Δ) ^ 2 * q) := by
  classical
  let G := graph (detectorOverlap hL T) bp
  let E (C : Finset Y) (Φ : Finset X) := C.card ≤ 2 * (Φ ∩ sources f C).card
  let bad (Φ : Finset X) := ∃ C ∈ G.connectedClustersGE d, E C Φ
  have sub (ω : Ω) (fail : CircuitLogicalFailure hL (A ω)
      (estimate hL fp (records hL (assignedRounds (A ω)) 1))) : bad (M ω) := by
    obtain ⟨MB, hB, fit, minimum⟩ := estimate_spec hL fp (A ω) (M ω) (hexp ω)
    obtain ⟨K, -, conn, half, F, hF, silent, logical⟩ :=
      exists_logical_witness hL fp _ _ (M ω) MB (hexp ω) hB fit.symm
        (fun B S hB eq => minimum B S hB (eq.trans fit)) fail
    have coarse : Explains bp F (K.image f) := by
      intro i hi
      obtain ⟨x, hx, hi⟩ := mem_biUnion.mp (hF hi)
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx, cover x hi⟩
    refine ⟨K.image f, SimpleGraph.mem_connectedClustersGE.mpr
      ⟨dist F _ coarse silent logical, conn.image_of_adj_or_eq f ?_⟩, ?_⟩
    · rintro x y ⟨-, i, hi, j, hj, h⟩
      exact or_iff_not_imp_right.mpr fun ne => ⟨ne, i, cover x hi, j, cover y hj, h⟩
    · refine card_image_le.trans (half.trans (Nat.mul_le_mul_left _ (card_le_card ?_)))
      intro x hx
      obtain ⟨hK, hM⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hM, mem_biUnion.mpr ⟨f x, mem_image_of_mem _ hK, by simp⟩⟩
  calc
    failureMass hL fp A w ≤ ∑ ω with bad (M ω), w ω := by
      unfold failureMass
      refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
      exact fun ω hf => mem_filter.mpr ⟨mem_univ _, sub ω (mem_filter.mp hf).2⟩
    _ = ∑ Φ with bad Φ, mechanismLaw M w Φ := by
      unfold mechanismLaw
      rw [sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ ∑ C ∈ G.connectedClustersGE d, ∑ Φ with E C Φ, mechanismLaw M w Φ :=
      sum_filter_exists_le _ E _ noise.nonneg
    _ ≤ _ := G.sum_connectedClustersGE_le_half hΔ hΔ1 hd hq hr (fun C _ => fixed C)

/-- **Peierls bound by compression of mechanisms**. The minimum-mechanism
decoder still uses the fine footprints `fp`. Each fine footprint is covered
by its assigned coarse footprint `bp`. Only the coarse degree, distance
and total incoming rate per block enter the bound. -/
theorem failureMass_le_of_compression (hL : 2 ≤ L)
    (fp : X → Finset (ChargedLocation L T)) (bp : Y → Finset (ChargedLocation L T))
    (f : X → Y) (cover : ∀ x, fp x ⊆ bp (f x))
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset X)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Explains fp (A ω) (M ω)) {p : X → ℝ}
    (noise : IsLocalStochastic (mechanismLaw M w) p)
    {Q : ℝ} (hq : 0 ≤ Q) (rate : ∀ y, linkRate (fun x => some (f x)) p y ≤ Q)
    {d Δ : ℕ} (hd : 1 ≤ d) (dist : ∀ F K, Explains bp F K →
      records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1 →
      CircuitLogicalFailure hL F (emptyAssignment L T) → d ≤ K.card)
    (hΔ : ∀ y, ((graph (detectorOverlap hL T) bp).neighborFinset y).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hr : (Real.exp 1 * Δ) ^ 2 * (Real.exp 1 * (2 * Q)) < 1) :
    failureMass hL fp A w ≤
      (Fintype.card Y : ℝ) / d / (Real.exp 1 * Δ) * (1 + 1 / (Real.exp 1 * Δ)) *
        ((Real.exp 1 * Δ) ^ 2 * (Real.exp 1 * (2 * Q))) ^ ((d + 1) / 2) /
          (1 - (Real.exp 1 * Δ) ^ 2 * (Real.exp 1 * (2 * Q))) := by
  exact projected_bound hL fp bp f cover A M w hw hexp noise (by positivity)
    (tail noise f hq rate) hd dist hΔ hΔ1 hr

private theorem half_tail {w : Finset X → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (noise : IsLocalStochastic w (fun _ => p)) (C : Finset X) :
    ∑ Φ with C.card ≤ 2 * (Φ ∩ sources id C).card, w Φ ≤ (4 * p) ^ ((C.card + 1) / 2) := by
  have heq : sources id C = C := by ext x; simp [sources]
  rw [heq]
  let k := (C.card + 1) / 2
  have hk : C.card ≤ 2 * k := by unfold k; omega
  refine (noise.sum_le_sum_of_exists_subset _ (C.powersetCard k) ?_).trans ?_
  · intro Φ hΦ
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (show k ≤ (Φ ∩ C).card by unfold k; omega)
    exact ⟨S, mem_powersetCard.mpr ⟨hS.trans inter_subset_right, hc⟩, hS.trans inter_subset_left⟩
  calc
    _ = ∑ _S ∈ C.powersetCard k, p ^ k :=
      sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2]
    _ = (C.card.choose k : ℝ) * p ^ k := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ k * p ^ k := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hk)
    _ = _ := (mul_pow _ _ _).symm

/-- Minimum-mechanism decoding at a uniform rate. Retain the exact integer
power of the noise rate, including at odd distances. -/
theorem failureMass_le_of_distance_ceil (hL : 2 ≤ L)
    (fp : X → Finset (ChargedLocation L T))
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset X)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Explains fp (A ω) (M ω))
    {p : ℝ} (hp : 0 ≤ p) (noise : IsLocalStochastic (mechanismLaw M w) (fun _ => p))
    {d Δ : ℕ} (hd : 1 ≤ d) (dist : ∀ F K, Explains fp F K →
      records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1 →
      CircuitLogicalFailure hL F (emptyAssignment L T) → d ≤ K.card)
    (hΔ : ∀ y, ((graph (detectorOverlap hL T) fp).neighborFinset y).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hr : (Real.exp 1 * Δ) ^ 2 * (4 * p) < 1) :
    failureMass hL fp A w ≤
      (Fintype.card X : ℝ) / d / (Real.exp 1 * Δ) * (1 + 1 / (Real.exp 1 * Δ)) *
        ((Real.exp 1 * Δ) ^ 2 * (4 * p)) ^ ((d + 1) / 2) /
          (1 - (Real.exp 1 * Δ) ^ 2 * (4 * p)) := by
  exact projected_bound hL fp fp id (fun _ => Subset.rfl) A M w hw hexp noise
    (by positivity) (half_tail hp noise) hd dist hΔ hΔ1 hr

end Toric.Extraction.Mechanism
