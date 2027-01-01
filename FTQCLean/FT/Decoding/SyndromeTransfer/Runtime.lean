/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer.MinWeightRecovery

/-!
# Transferring syndrome-only guarantees

For each possible ideal readout `s`, the minimum-weight representative `C s` *is* a Pauli
error with syndrome `s`. Its distribution, under the actual measurement probabilities, is
locally stochastic by the paired-path estimate. This yields a finite, exact transfer for
every property of the syndrome law, including expectations and joint deadline events.
The representative distribution may depend on the encoded state. There is no assertion
that replacing the physical channel by the representative law preserves its logical action.

Application outside this file: Zhao, Yuan and Liu, arXiv:2612.37329, Theorems 1 and 3
and the question in Section V. Their running-time results are for all such Pauli laws.
The IDLS implementation and its cost analysis are external to the transfer proved here.
-/

open Finset ClusterChannels

namespace SyndromeTransfer

variable {V κ : Type} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
  {M : κ → Pauli V} {C : (κ → F2) → Symp V F2} {μ : (κ → F2) → ℝ} {q : ℝ}

/-- A probability law on binary symplectic Pauli labels with a local stochastic support.
There is no restriction on the types of errors or their correlations given the support. -/
structure PauliLaw (ν : Symp V F2 → ℝ) (q : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ ν e
  total : ∑ e, ν e = 1
  stochastic : SmallSetFlip.IsLocalStochasticSet ν Symp.support q

variable {Ω : Type} [Fintype Ω]

/-- The distribution of the chosen representative on a finite sample space. -/
noncomputable def representative (C : Ω → Symp V F2) (μ : Ω → ℝ)
    (e : Symp V F2) : ℝ := ∑ s with C s = e, μ s

/-- Integrate any observable of the representative against its original law. -/
theorem sum_representative_mul (C : Ω → Symp V F2) (μ : Ω → ℝ)
    (f : Symp V F2 → ℝ) :
    ∑ e, representative C μ e * f e = ∑ s, μ s * f (C s) := by
  rw [← sum_fiberwise univ C (fun s => μ s * f (C s))]
  refine sum_congr rfl fun e _ => ?_
  rw [representative, sum_mul]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]

/-- A finite sample space may include randomness auxiliary to the syndrome. -/
theorem PauliLaw.of_sample {F : Ω → Symp V F2} {ρ : Ω → ℝ}
    (hn : ∀ s, 0 ≤ ρ s) (ht : ∑ s, ρ s = 1)
    (hq : SmallSetFlip.IsLocalStochasticSet ρ (fun s => Symp.support (F s)) q) :
    PauliLaw (representative F ρ) q where
  nonneg _ := sum_nonneg fun _ _ => hn _
  total := (sum_fiberwise univ F ρ).trans ht
  stochastic R := by
    have heq := sum_representative_mul F ρ
      (fun e => if R ⊆ Symp.support e then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at heq
    exact heq.trans_le (hq R)

/-- The representative itself has a local stochastic Pauli law. -/
theorem ReadoutLaw.pauli (h : ReadoutLaw M C μ q) : PauliLaw (representative C μ) q :=
  PauliLaw.of_sample h.nonneg h.total h.stochastic

/-- Existence of any locally stochastic synthetic Pauli law for the measured syndromes.
The representative may be randomized and need not have minimum weight. -/
def Models (M : κ → Pauli V) (μ : (κ → F2) → ℝ) (q : ℝ) : Prop :=
  ∃ ν, PauliLaw ν q ∧ μ = fun s => ∑ e with syn M e = s, ν e

omit [DecidableEq κ] in
theorem Models.of_sample {F : Ω → Symp V F2} {ρ : Ω → ℝ}
    (hn : ∀ s, 0 ≤ ρ s) (ht : ∑ s, ρ s = 1)
    (hq : SmallSetFlip.IsLocalStochasticSet ρ (fun s => Symp.support (F s)) q)
    (he : ∀ s, μ s = ∑ i with syn M (F i) = s, ρ i) :
    Models M μ q := by
  refine ⟨_, PauliLaw.of_sample hn ht hq, funext fun s => ?_⟩
  rw [he]
  have h := sum_representative_mul F ρ (fun e => if syn M e = s then (1 : ℝ) else 0)
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using h.symm

omit [DecidableEq κ] in
theorem Models.transfer (h : Models M μ q) {P : ((κ → F2) → ℝ) → Prop}
    (hP : ∀ ν, PauliLaw ν q → P (fun s => ∑ e with syn M e = s, ν e)) : P μ := by
  obtain ⟨ν, hν, rfl⟩ := h
  exact hP ν hν

/-- The syndrome expectations agree for every real-valued function, e.g. the cost or
the conditional probability of missing a deadline on each input. -/
theorem ReadoutLaw.expectation (h : ReadoutLaw M C μ q) (f : (κ → F2) → ℝ) :
    ∑ e, representative C μ e * f (syn M e) = ∑ s, μ s * f s := by
  rw [sum_representative_mul C μ (fun e => f (syn M e))]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : μ s = 0
  · rw [hs, zero_mul, zero_mul]
  · rw [h.consistent s hs]

/-- **Equality of syndrome laws**, including zero mass on every invalid syndrome. -/
theorem ReadoutLaw.eq_pushforward (h : ReadoutLaw M C μ q) :
    μ = fun s => ∑ e with syn M e = s, representative C μ e := by
  funext s
  have heq := h.expectation (fun t => if t = s then (1 : ℝ) else 0)
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_eq', mem_univ, ite_true,
    sum_singleton] using heq.symm

theorem ReadoutLaw.models (h : ReadoutLaw M C μ q) : Models M μ q :=
  ⟨representative C μ, h.pauli, h.eq_pushforward⟩

/-- Every uniform theorem about the syndrome distribution under local stochastic Pauli
errors holds for this readout. The bound and its constants are unchanged at rate `q`. -/
theorem ReadoutLaw.transfer (h : ReadoutLaw M C μ q) {P : ((κ → F2) → ℝ) → Prop}
    (hP : ∀ ν, PauliLaw ν q → P (fun s => ∑ e with syn M e = s, ν e)) : P μ :=
  h.models.transfer hP

theorem ReadoutLaw.mono (h : ReadoutLaw M C μ q) {q' : ℝ} (h0 : 0 ≤ q) (hle : q ≤ q') :
    ReadoutLaw M C μ q' :=
  { h with stochastic := fun R => (h.stochastic R).trans (pow_le_pow_left₀ h0 hle _) }

section Work

open SimpleGraph BadFamily

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {X : Ω → Finset V} {σ p ξ : ℝ}
  {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

omit [Fintype V] in
/-- A fixed set is half occupied with probability at most `(2σ)^|K|`. -/
theorem prob_dense_le (hw : ∀ ω, 0 ≤ w ω) (hX : SmallSetFlip.IsLocalStochasticSet w X q)
    (hq : 0 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hqs : q ≤ σ ^ 2) (K : Finset V) :
    ∑ ω with #K ≤ 2 * #(K ∩ X ω), w ω ≤ (2 * σ) ^ #K := by
  classical
  let A := K.powersetCard (fracShare 2 #K)
  have hs : (univ.filter fun ω => #K ≤ 2 * #(K ∩ X ω)) ⊆
      univ.filter fun ω => ∃ T ∈ A, T ⊆ X ω := by
    intro ω hω
    obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq
      (fracShare_le_of_le_mul (show 1 ≤ 2 by decide) (mem_filter.1 hω).2)
    exact mem_filter.2 ⟨mem_univ _, T, mem_powersetCard.2 ⟨ht.trans inter_subset_left, hcard⟩,
      ht.trans inter_subset_right⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun ω _ _ => hw ω)).trans ?_
  refine (sum_filter_exists_le A (fun T ω => T ⊆ X ω) w hw).trans ?_
  refine le_trans ?_ (enumerator_powersetCard_fracShare_le (by decide : 1 ≤ 2) K hq hσ hσ' hqs)
  exact sum_le_sum fun T _ => by rw [prod_const]; exact hX T

open scoped Classical in
/-- The qubits lying in some connected, half-occupied set of size at least `k`.
For a minimum-weight representative these are the sets `W_k` in Zhao, Yuan and Liu,
arXiv:2612.37329, Appendix B.2. -/
noncomputable def denseRoots (G : SimpleGraph V) (Y : Finset V) (k : ℕ) : Finset V :=
  univ.filter fun v => ∃ K ∈ univ.filter (G.IsClusterCover {v}),
    k ≤ #K ∧ #K ≤ 2 * #(K ∩ Y)

/-- The quantity controlling incremental search and testing in Eq. (B17) of
arXiv:2612.37329. This quantity depends only on the representative. -/
noncomputable def scaleWork (G : SimpleGraph V) (Y : Finset V) (ξ : ℝ) : ℝ :=
  ∑ i ∈ range (Fintype.card V), ξ ^ (i + 1) * #(denseRoots G Y (i + 1))

open scoped Classical in
/-- Sum over all dense clusters containing one root. -/
noncomputable def rootSum (G : SimpleGraph V) (Y : Finset V) (ξ : ℝ) (v : V) : ℝ :=
  ∑ K ∈ univ.filter (G.IsClusterCover {v}), if #K ≤ 2 * #(K ∩ Y) then ξ ^ #K else 0

theorem expected_rootSum_le (hw : ∀ ω, 0 ≤ w ω) (hX : SmallSetFlip.IsLocalStochasticSet w X q)
    (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hqs : q ≤ σ ^ 2) (hξ : 0 ≤ ξ) (hsmall : ξ * (2 * σ) ≤ p * (1 - p) ^ Δ) (v : V) :
    ∑ ω, w ω * rootSum G (X ω) ξ v ≤ p := by
  classical
  simp only [rootSum, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have h := sum_pow_card_clusterCover_le hΔ hp hp' (by positivity) hsmall {v}
  rw [card_singleton, pow_one] at h
  refine le_trans ?_ h
  refine sum_le_sum fun K _ => ?_
  rw [← sum_filter, ← sum_mul, mul_pow, mul_comm (ξ ^ #K)]
  exact mul_le_mul_of_nonneg_right (prob_dense_le hw hX hq hσ hσ' hqs K) (pow_nonneg hξ _)

omit [DecidableRel G.Adj] in
/-- A dense witness pays for all smaller scales at once. No slack between the growth
rate in the cost and the growth rate in the root sum is needed. -/
theorem scaleWork_le (G : SimpleGraph V) (Y : Finset V) (hξ : 1 < ξ) :
    scaleWork G Y ξ ≤ ξ / (ξ - 1) * ∑ v, rootSum G Y ξ v := by
  classical
  have hξ0 := zero_lt_one.trans hξ
  have hξ' := sub_pos.2 hξ
  have hs (k : ℕ) : ξ ^ k * #(denseRoots G Y k) =
      ∑ v, if v ∈ denseRoots G Y k then ξ ^ k else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [scaleWork, hs]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  let A := univ.filter (G.IsClusterCover {v})
  let f := fun (i : ℕ) (K : Finset V) =>
    if i + 1 ≤ #K ∧ #K ≤ 2 * #(K ∩ Y) then ξ ^ (i + 1) else 0
  have hf (i K) : 0 ≤ f i K := ite_nonneg (pow_nonneg hξ0.le _) le_rfl
  calc
    _ ≤ ∑ i ∈ range (Fintype.card V), ∑ K ∈ A, f i K := by
      refine sum_le_sum fun i _ => ?_
      split_ifs with hi
      · simp only [denseRoots, mem_filter, mem_univ, true_and] at hi
        obtain ⟨K, hk, hd⟩ := hi
        have hk' : K ∈ A := mem_filter.2 ⟨mem_univ _, hk⟩
        exact (ite_eq_left hd).ge.trans (single_le_sum (f := f i) (fun K _ => hf i K) hk')
      · exact sum_nonneg fun K _ => hf i K
    _ ≤ _ := by
      rw [sum_comm, rootSum, mul_sum]
      refine sum_le_sum fun K _ => ?_
      by_cases hd : #K ≤ 2 * #(K ∩ Y)
      swap
      · simp [f, hd]
      simp only [f, hd, and_true, ite_true, ← sum_filter]
      have hrange : (range (Fintype.card V)).filter (fun i => i + 1 ≤ #K) = range #K := by
        ext i
        rw [mem_filter, mem_range, mem_range]
        have := card_le_univ K
        omega
      rw [hrange]
      simp_rw [pow_succ]
      rw [← sum_mul, div_mul_eq_mul_div, le_div_iff₀ hξ', mul_right_comm, geom_sum_mul]
      nlinarith [pow_nonneg hξ0.le #K]

/-- **Linear expected scale work, including at the critical growth rate.**
This is an estimate of the entire weighted sum of `|W_k|`. For use with the deterministic
estimates (B17) and (B19) of arXiv:2612.37329, take `X` to be the chosen representative. -/
theorem expected_scaleWork_le (hw : ∀ ω, 0 ≤ w ω)
    (hX : SmallSetFlip.IsLocalStochasticSet w X q)
    (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hqs : q ≤ σ ^ 2) (hξ : 1 < ξ) (hsmall : ξ * (2 * σ) ≤ p * (1 - p) ^ Δ) :
    ∑ ω, w ω * scaleWork G (X ω) ξ ≤ ξ / (ξ - 1) * (Fintype.card V * p) := by
  have hξ0 := (zero_lt_one.trans hξ).le
  have hc := div_nonneg hξ0 (sub_nonneg.2 hξ.le)
  calc
    _ ≤ ∑ ω, w ω * (ξ / (ξ - 1) * ∑ v, rootSum G (X ω) ξ v) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (scaleWork_le G _ hξ) (hw ω)
    _ = ξ / (ξ - 1) * ∑ v, ∑ ω, w ω * rootSum G (X ω) ξ v := by
      rw [sum_comm (s := univ) (t := univ) (f := fun v ω => w ω * rootSum G (X ω) ξ v)]
      simp only [← mul_sum]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ ξ / (ξ - 1) * ∑ _v : V, p := mul_le_mul_of_nonneg_left (sum_le_sum fun v _ =>
      expected_rootSum_le hw hX hΔ hp hp' hq hσ hσ' hqs hξ0 hsmall v) hc
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

omit [DecidableRel G.Adj] in
/-- Integrate an affine bound in scale work on any finite probability space.
The pointwise premise is needed only on the support of the law. -/
theorem expected_cost_le (hn : ∀ ω, 0 ≤ w ω) (ht : ∑ ω, w ω = 1)
    {T : Ω → ℝ} {a b C : ℝ} (hb : 0 ≤ b) (hw : ∑ ω, w ω * scaleWork G (X ω) ξ ≤ C)
    (hcost : ∀ ω, w ω ≠ 0 → T ω ≤ a + b * scaleWork G (X ω) ξ) :
    ∑ ω, w ω * T ω ≤ a + b * C := by
  calc
    _ ≤ ∑ ω, w ω * (a + b * scaleWork G (X ω) ξ) := by
      refine sum_le_sum fun ω _ => ?_
      by_cases hω : w ω = 0
      · rw [hω, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (hcost ω hω) (hn ω)
    _ = a + b * (∑ ω, w ω * scaleWork G (X ω) ξ) := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, ht, one_mul, mul_sum]
      exact congrArg (a + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    _ ≤ _ := by gcongr

/-- **Expected cost under a deterministic scale-work envelope.** The constants are
finite-size. For `n` qubits, Eq. (B17) of Zhao, Yuan and Liu gives `a = C₁ n`, `b = C₂` for
the sequential implementation. Summed Eq. (B19) gives `a = 0`, `b = C₃ / n` for the parallel
fallback. Checking those algorithms' deterministic cost envelopes is outside this theorem. -/
theorem ReadoutLaw.expected_cost_le (h : ReadoutLaw M C μ q)
    (hΔ : ∀ v, #((coCheck M).neighborFinset v) ≤ Δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hqs : q ≤ σ ^ 2) (hξ : 1 < ξ) (hsmall : ξ * (2 * σ) ≤ p * (1 - p) ^ Δ)
    {T : (κ → F2) → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hcost : ∀ s, syn M (C s) = s → T s ≤ a + b * scaleWork (coCheck M) (reported C s) ξ) :
    ∑ s, μ s * T s ≤ a + b * (ξ / (ξ - 1) * (Fintype.card V * p)) := by
  have hw := expected_scaleWork_le h.nonneg h.stochastic hΔ hp hp' hq hσ hσ' hqs hξ hsmall
  exact SyndromeTransfer.expected_cost_le h.nonneg h.total hb hw
    fun s hs => hcost s (h.consistent s hs)

/-- A bound valid for the syndrome of every possible error can use a randomized
representative. This covers deterministic estimates in terms of the actual error
as a premise. For the minimum-weight envelope in (B17) and (B19) of
arXiv:2612.37329 use `ReadoutLaw.expected_cost_le` instead. -/
theorem Models.expected_cost_le (h : Models M μ q)
    (hΔ : ∀ v, #((coCheck M).neighborFinset v) ≤ Δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (hqs : q ≤ σ ^ 2) (hξ : 1 < ξ) (hsmall : ξ * (2 * σ) ≤ p * (1 - p) ^ Δ)
    {T : (κ → F2) → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hcost : ∀ e, T (syn M e) ≤ a + b * scaleWork (coCheck M) (Symp.support e) ξ) :
    ∑ s, μ s * T s ≤ a + b * (ξ / (ξ - 1) * (Fintype.card V * p)) := by
  obtain ⟨ν, hν, rfl⟩ := h
  have hw := expected_scaleWork_le hν.nonneg hν.stochastic hΔ hp hp' hq hσ hσ' hqs hξ hsmall
  have he := SyndromeTransfer.expected_cost_le hν.nonneg hν.total hb hw
    (T := fun e => T (syn M e)) fun e _ => hcost e
  rw [← sum_fiberwise univ (syn M)] at he
  refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) he
  rw [sum_mul]
  exact sum_congr rfl fun e h => by rw [(mem_filter.mp h).2]

end Work

end SyndromeTransfer
