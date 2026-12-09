/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipSingleShot

/-!
# Witnesses for the residual of small-set-flip: a rate independent of the cluster radius

Fawzi, Grospellier and Leverrier show that the residual error left by one noisy round of the
small-set-flip decoder is local stochastic with a parameter controlled by the syndrome noise
alone, `K p_synd ^ {1/c₀}` (arXiv:1808.03821v1, Theorem 6 (`thm:correction`), lines 562–565).
The proof has a deterministic and a probabilistic half. The deterministic half (Corollary 3,
Lemmas 18 and 19, lines 606–926) produces, outside the percolation failure event, a *witness*
for every subset `S` of the residual:

* `𝓜(S)` (Definition 16 (`def:M(S)`), lines 869–872, after Gottesman `1310.2984v3`): the sets
  `W ⊇ S` every connected component of which meets `S`; in this library, the cluster covers
  `SimpleGraph.IsClusterCover S W`;
* a `c`-witness for `(S, D)` (Definition 17 (`def:witness`), lines 878–881): some `W ∈ 𝓜(S)`
  with `|W| ≤ c |D ∩ Γ(W)|`, where `D` is the set of checks with a syndrome error and `Γ(W)`
  the checks acting on `W`.

The probabilistic half (the proof of Theorem 6, lines 950–987) bounds the probability that `S`
has a witness: by the union bound over `W ∈ 𝓜(S)` (at most `e^{|S|-1} (e Δ)^{|W|-|S|}` of
each size, Gottesman's Lemma 2, eq. (`Ineq M gottesman`), line 874) and over the sets `T ⊆ Γ(W)`
of syndrome errors with `|W| ≤ c |T|`. This file proves that half for an arbitrary graph of
degree at most `Δ`, an arbitrary check neighbourhood `Γ` with `|Γ(W)| ≤ b |W|`, and an
arbitrary random set of syndrome errors with a local stochastic law of rate `ps ≤ σ ^ c`: the
probability that `S` has a witness is at most `(e 2^b σ) ^ |S|` once `2 e Δ 2^b σ ≤ 1`. Neither
the rate nor the threshold involves a cluster radius or the size of the code.

**Why this matters (BE-17).** The residual regions of
`SmallSetFlip.residual_rounds_isLocalStochastic` are the radius-`d` cluster neighbourhoods of
the syndrome-error qubits. A single syndrome error places its whole neighbourhood, up to
`V = ⌈d² (e D)^d⌉` qubits, in the region, so when one syndrome-error qubit has probability `ps`
the rate of that region is at least `ps ^ {1/V}`. This is the source of the factor `2 ^ V` and
of the bit rate `s' ^ V'`, `s ≤ … ^ V`, in `CircuitMemory.memBitRate`, and so of the dependence
of the memory threshold on `d`. The Peierls estimate for the non-sparse event
(`IsLocalStochasticSet.sum_not_sparse_le`) already has the threshold `2 e D q < 1`,
`p ≤ q ^ (1 + M Δ)`, independent of `d`. A witnessed region instead has the rate
`e 2^b ps^{1/c}` of `isLocalStochasticSet_of_witness`, independent of `d`.

The two differences from the source are of form only: the source states the rate conditionally
on the success event (which costs it a factor `2`), here the region `witnessedRegion` is cut
to `∅` where the witness property fails, so that its law is local stochastic unconditionally
and agrees with the residual region on the success event; and the binomial sum is bounded by
`2 ^ |Γ(W)|` instead of the entropy bound, which changes only the constant `K`.

## Main definitions

* `SmallSetFlip.IsWitness G Γ c Y S W`: `W` is a `c`-witness for `(S, Y)`.
* `SmallSetFlip.witnessedRegion G Γ c Y R`: `R` when every subset of `R` has a witness, else `∅`.

## Main statements

* `SmallSetFlip.sum_card_le_mul_card_inter_le`: one fixed `W`.
* `SmallSetFlip.sum_exists_isWitness_le`: the probability that `S` has a witness is at most
  `(e 2^b σ) ^ |S|`.
* `SmallSetFlip.isLocalStochasticSet_of_witness`: a random region every subset of which has a
  witness is local stochastic of rate `e 2^b σ`.
* `SmallSetFlip.isLocalStochasticSet_witnessedRegion`: the cut region is local stochastic of
  rate `e 2^b σ` unconditionally (`witnessedRegion_eq_self` on the witnessed event).
* `SmallSetFlip.isLocalStochasticSet_witnessedRegion_checks`: the same with `Γ(W)` the checks
  of a parity-check matrix acting on `W` (`b` the column weight), as in FGL.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- `W` is a **`c`-witness** for `(S, Y)` (FGL, arXiv:1808.03821v1, Definition 17
(`def:witness`), lines 878–881): `W ∈ 𝓜(S)`, that is `S ⊆ W` and every connected component of
`W` meets `S` (Definition 16 (`def:M(S)`), lines 869–872), and `|W| ≤ c |Y ∩ Γ(W)|`, where `Y`
is the set of checks with a syndrome error and `Γ(W)` the checks acting on `W`. -/
def IsWitness (G : SimpleGraph ι) (Γ : Finset ι → Finset κ) (c : ℕ) (Y : Finset κ)
    (S W : Finset ι) : Prop :=
  G.IsClusterCover S W ∧ #W ≤ c * #(Y ∩ Γ W)

variable {Ω : Type*} [Fintype Ω]

omit [Fintype ι] [DecidableEq ι] in
/-- **One fixed set `W`** (FGL, arXiv:1808.03821v1, proof of Theorem 6, lines 954–958). If the
syndrome errors `Y` have a local stochastic law of rate `ps ≤ σ ^ c` with `0 ≤ σ ≤ 1` and
`|Γ(W)| ≤ b |W|`, then `|W| ≤ c |Y ∩ Γ(W)|` with probability at most `(2^b σ) ^ |W|`: some
`T ⊆ Γ(W)` with `|W| ≤ c |T|` lies in `Y`, which has probability at most
`ps ^ |T| ≤ σ ^ (c |T|) ≤ σ ^ |W|`, and there are at most `2 ^ (b |W|)` such `T`. -/
theorem sum_card_le_mul_card_inter_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    {Y : Ω → Finset κ} {ps σ : ℝ} (hY : IsLocalStochasticSet w Y ps) (hps0 : 0 ≤ ps)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {c b : ℕ} (hps : ps ≤ σ ^ c) (Γ : Finset ι → Finset κ)
    (W : Finset ι) (hΓ : #(Γ W) ≤ b * #W) :
    ∑ ω with #W ≤ c * #(Y ω ∩ Γ W), w ω ≤ (2 ^ b * σ) ^ #W := by
  classical
  set 𝒯 := (Γ W).powerset.filter fun T ↦ #W ≤ c * #T with h𝒯
  have hsub : (univ.filter fun ω ↦ #W ≤ c * #(Y ω ∩ Γ W)) ⊆
      𝒯.biUnion fun T ↦ univ.filter fun ω ↦ T ⊆ Y ω := by
    intro ω hω
    refine mem_biUnion.2 ⟨Y ω ∩ Γ W, mem_filter.2 ⟨mem_powerset.2 inter_subset_right,
      (mem_filter.1 hω).2⟩, mem_filter.2 ⟨mem_univ _, inter_subset_left⟩⟩
  have hT : ∀ T ∈ 𝒯, ∑ ω with T ⊆ Y ω, w ω ≤ σ ^ #W := by
    intro T hT
    refine (hY T).trans ?_
    calc ps ^ #T ≤ (σ ^ c) ^ #T := pow_le_pow_left₀ hps0 hps _
      _ = σ ^ (c * #T) := (pow_mul σ c _).symm
      _ ≤ σ ^ #W := pow_le_pow_of_le_one hσ0 hσ1 (mem_filter.1 hT).2
  calc ∑ ω with #W ≤ c * #(Y ω ∩ Γ W), w ω
      ≤ ∑ ω ∈ 𝒯.biUnion (fun T ↦ univ.filter fun ω ↦ T ⊆ Y ω), w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ T ∈ 𝒯, ∑ ω with T ⊆ Y ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ _T ∈ 𝒯, σ ^ #W := sum_le_sum hT
    _ ≤ ∑ _T ∈ (Γ W).powerset, σ ^ #W :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = 2 ^ #(Γ W) * σ ^ #W := by
        rw [sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (2 ^ b) ^ #W * σ ^ #W := by
        gcongr
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) hΓ
    _ = (2 ^ b * σ) ^ #W := (mul_pow _ _ _).symm

omit [DecidableEq ι] in
open Classical in
/-- **The probability that `S` has a witness** (FGL, arXiv:1808.03821v1, proof of Theorem 6,
lines 963–987, in joint form). In a graph of degree at most `Δ ≥ 1`, with `|Γ(W)| ≤ b |W|` and
syndrome errors `Y` of local stochastic rate `ps ≤ σ ^ c`, `σ ≥ 0` and `2 e Δ 2^b σ ≤ 1`, the
probability that some `c`-witness for `(S, Y)` exists is at most `(e 2^b σ) ^ |S|`. The sum over
`W ∈ 𝓜(S)` uses the cluster-cover count `SimpleGraph.card_clusterCover_le` (Gottesman's
Lemma 2, eq. (`Ineq M gottesman`), line 874) and the geometric bound
`BadFamily.sum_cluster_le_geom`. -/
theorem sum_exists_isWitness_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (G : SimpleGraph ι) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {Y : Ω → Finset κ} {ps σ : ℝ} (hY : IsLocalStochasticSet w Y ps)
    (hps0 : 0 ≤ ps) (hσ0 : 0 ≤ σ) {c b : ℕ} (hps : ps ≤ σ ^ c) (Γ : Finset ι → Finset κ)
    (hΓ : ∀ W, #(Γ W) ≤ b * #W) (hr : 2 * Real.exp 1 * Δ * (2 ^ b * σ) ≤ 1)
    (S : Finset ι) :
    ∑ ω with ∃ W, IsWitness G Γ c (Y ω) S W, w ω ≤ (Real.exp 1 * (2 ^ b * σ)) ^ #S := by
  classical
  set lam := (2 : ℝ) ^ b * σ with hlam
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have hlam0 : 0 ≤ lam := by positivity
  have heΔ : 1 ≤ Real.exp 1 * Δ := by nlinarith
  have hlam1 : lam ≤ 1 / 2 := by nlinarith
  have hσ1 : σ ≤ 1 := by
    have : σ ≤ lam := le_mul_of_one_le_left hσ0 (one_le_pow₀ (by norm_num))
    linarith
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [card_empty, pow_zero]
    refine le_trans ?_ ((hY ∅).trans (by rw [card_empty, pow_zero]))
    exact sum_le_sum_of_subset_of_nonneg (fun ω _ ↦ mem_filter.2 ⟨mem_univ _, empty_subset _⟩)
      fun ω _ _ ↦ hw0 ω
  set m := #S with hm
  have hm1 : 1 ≤ m := hS.card_pos
  set 𝒞 := univ.filter fun W : Finset ι ↦ G.IsClusterCover S W with h𝒞
  have hsub : (univ.filter fun ω ↦ ∃ W, IsWitness G Γ c (Y ω) S W) ⊆
      𝒞.biUnion fun W ↦ univ.filter fun ω ↦ #W ≤ c * #(Y ω ∩ Γ W) := by
    intro ω hω
    obtain ⟨W, hcov, hW⟩ := (mem_filter.1 hω).2
    exact mem_biUnion.2 ⟨W, mem_filter.2 ⟨mem_univ _, hcov⟩, mem_filter.2 ⟨mem_univ _, hW⟩⟩
  set A := Real.exp ((m : ℝ) - 1) / (Real.exp 1 * Δ) ^ m with hA
  have hA0 : 0 ≤ A := by positivity
  have hcount : ∀ s, m ≤ s →
      (#(𝒞.filter fun W ↦ W.card = s) : ℝ) ≤ A * (Real.exp 1 * Δ) ^ s := by
    intro s hs
    have hfilt : (𝒞.filter fun W ↦ W.card = s) =
        univ.filter fun W : Finset ι ↦ W.card = s ∧ G.IsClusterCover S W := by
      ext W
      simp only [h𝒞, mem_filter, mem_univ, true_and]
      exact and_comm
    rw [hfilt]
    refine (G.card_clusterCover_le hΔ S hS s).trans (le_of_eq ?_)
    have hne : Real.exp 1 * (Δ : ℝ) ≠ 0 := by positivity
    rw [← hm, hA, pow_sub₀ _ hne hs]
    ring
  have hgeom := BadFamily.sum_cluster_le_geom 𝒞 (f := fun W ↦
      ∑ ω with #W ≤ c * #(Y ω ∩ Γ W), w ω) hlam0 hA0 (by positivity)
    (by nlinarith : Real.exp 1 * Δ * lam < 1)
    (fun W _ ↦ sum_card_le_mul_card_inter_le hw0 hY hps0 hσ0 hσ1 hps Γ W (hΓ W)) hcount
    (fun W hW ↦ card_le_card (mem_filter.1 hW).2.subset)
  have hfin : A * (Real.exp 1 * Δ * lam) ^ m / (1 - Real.exp 1 * Δ * lam) ≤
      (Real.exp 1 * lam) ^ m := by
    have hden : 1 / 2 ≤ 1 - Real.exp 1 * Δ * lam := by nlinarith
    have hnum0 : 0 ≤ A * (Real.exp 1 * Δ * lam) ^ m := by positivity
    have hAe : A * (Real.exp 1 * Δ * lam) ^ m = Real.exp ((m : ℝ) - 1) * lam ^ m := by
      rw [hA, mul_pow, mul_pow]
      field_simp
      ring
    have hexp : Real.exp ((m : ℝ) - 1) * Real.exp 1 = Real.exp 1 ^ m := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, mul_one]
      ring_nf
    calc A * (Real.exp 1 * Δ * lam) ^ m / (1 - Real.exp 1 * Δ * lam)
        ≤ A * (Real.exp 1 * Δ * lam) ^ m / (1 / 2) :=
          div_le_div_of_nonneg_left hnum0 (by norm_num) hden
      _ = 2 * (Real.exp ((m : ℝ) - 1) * lam ^ m) := by rw [hAe]; ring
      _ ≤ Real.exp 1 * (Real.exp ((m : ℝ) - 1) * lam ^ m) := by gcongr
      _ = (Real.exp ((m : ℝ) - 1) * Real.exp 1) * lam ^ m := by ring
      _ = (Real.exp 1 * lam) ^ m := by rw [hexp]; exact (mul_pow _ _ _).symm
  calc ∑ ω with ∃ W, IsWitness G Γ c (Y ω) S W, w ω
      ≤ ∑ ω ∈ 𝒞.biUnion (fun W ↦ univ.filter fun ω ↦ #W ≤ c * #(Y ω ∩ Γ W)), w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ W ∈ 𝒞, ∑ ω with #W ≤ c * #(Y ω ∩ Γ W), w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ _ := hgeom
    _ ≤ _ := hfin

/-- **A witnessed region is local stochastic** (FGL, arXiv:1808.03821v1, proof of Theorem 6,
lines 950–987). If, for every outcome `ω`, every subset of the random region `R ω` has a
`c`-witness for the syndrome errors `Y ω`, then `R` has a local stochastic law of rate
`e 2^b σ`, under the hypotheses of `sum_exists_isWitness_le`. The rate depends only on the
syndrome-error rate, the degree, `b` and `c`. -/
theorem isLocalStochasticSet_of_witness {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (G : SimpleGraph ι) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {Y : Ω → Finset κ} {ps σ : ℝ} (hY : IsLocalStochasticSet w Y ps)
    (hps0 : 0 ≤ ps) (hσ0 : 0 ≤ σ) {c b : ℕ} (hps : ps ≤ σ ^ c) (Γ : Finset ι → Finset κ)
    (hΓ : ∀ W, #(Γ W) ≤ b * #W) (hr : 2 * Real.exp 1 * Δ * (2 ^ b * σ) ≤ 1)
    (R : Ω → Finset ι) (hR : ∀ ω, ∀ S ⊆ R ω, ∃ W, IsWitness G Γ c (Y ω) S W) :
    IsLocalStochasticSet w R (Real.exp 1 * (2 ^ b * σ)) := by
  classical
  intro A
  refine le_trans ?_ (sum_exists_isWitness_le hw0 G hΔ hΔ1 hY hps0 hσ0 hps Γ hΓ hr A)
  exact sum_le_sum_of_subset_of_nonneg
    (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, hR ω A (mem_filter.1 hω).2⟩) fun ω _ _ ↦ hw0 ω

open Classical in
/-- The **witnessed region**: `R` when every subset of `R` has a `c`-witness for `Y`, and `∅`
otherwise. On the event where the deterministic half of FGL's argument applies (their Lemma 19,
arXiv:1808.03821v1, lines 906–926) it is the residual region itself; elsewhere it is cut, so that
its law is local stochastic without conditioning. -/
noncomputable def witnessedRegion (G : SimpleGraph ι) (Γ : Finset ι → Finset κ) (c : ℕ)
    (Y : Finset κ) (R : Finset ι) : Finset ι :=
  if ∀ S ⊆ R, ∃ W, IsWitness G Γ c Y S W then R else ∅

omit [DecidableEq ι] in
theorem witnessedRegion_eq_self {G : SimpleGraph ι} {Γ : Finset ι → Finset κ} {c : ℕ}
    {Y : Finset κ} {R : Finset ι} (h : ∀ S ⊆ R, ∃ W, IsWitness G Γ c Y S W) :
    witnessedRegion G Γ c Y R = R := by
  rw [witnessedRegion]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

omit [DecidableEq ι] in
theorem witnessedRegion_subset (G : SimpleGraph ι) (Γ : Finset ι → Finset κ) (c : ℕ)
    (Y : Finset κ) (R : Finset ι) : witnessedRegion G Γ c Y R ⊆ R := by
  classical
  unfold witnessedRegion
  split_ifs
  · exact Subset.rfl
  · exact empty_subset _

/-- **The witnessed region is local stochastic, unconditionally** (FGL, arXiv:1808.03821v1,
Theorem 6 (`thm:correction`), lines 562–565, in joint form). For any random region `R` (such as
the support of the residual after one round of small-set-flip), the witnessed region has a local
stochastic law of rate `e 2^b σ`, with `ps ≤ σ ^ c` and `2 e Δ 2^b σ ≤ 1`. Neither the rate nor
the threshold depends on a cluster radius or on the size of the code. -/
theorem isLocalStochasticSet_witnessedRegion {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (G : SimpleGraph ι) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {Y : Ω → Finset κ} {ps σ : ℝ} (hY : IsLocalStochasticSet w Y ps)
    (hps0 : 0 ≤ ps) (hσ0 : 0 ≤ σ) {c b : ℕ} (hps : ps ≤ σ ^ c) (Γ : Finset ι → Finset κ)
    (hΓ : ∀ W, #(Γ W) ≤ b * #W) (hr : 2 * Real.exp 1 * Δ * (2 ^ b * σ) ≤ 1)
    (R : Ω → Finset ι) :
    IsLocalStochasticSet w (fun ω ↦ witnessedRegion G Γ c (Y ω) (R ω))
      (Real.exp 1 * (2 ^ b * σ)) := by
  classical
  refine isLocalStochasticSet_of_witness hw0 G hΔ hΔ1 hY hps0 hσ0 hps Γ hΓ hr _ fun ω S hS ↦ ?_
  by_cases h : ∀ S ⊆ R ω, ∃ W, IsWitness G Γ c (Y ω) S W
  · exact h S (hS.trans (witnessedRegion_subset G Γ c (Y ω) (R ω)))
  · have hS0 : S = ∅ := by
      have : witnessedRegion G Γ c (Y ω) (R ω) = ∅ := by
        rw [witnessedRegion]
        exact ite_eq_right_of_eq_false _ _ (eq_false h)
      exact subset_empty.1 (this ▸ hS)
    subst hS0
    exact ⟨∅, ⟨empty_subset _, fun v hv ↦ absurd hv (notMem_empty v)⟩, by simp⟩

/-- The checks of `H` acting on a set `W` of qubits: FGL's `Γ_X(W)`. -/
noncomputable def checksOn {ρ : Type*} [Fintype ρ] (H : Matrix ρ ι F2) (W : Finset ι) :
    Finset ρ :=
  univ.filter fun i ↦ (W.filter fun q ↦ H i q ≠ 0).Nonempty

/-- `isLocalStochasticSet_witnessedRegion` with `Γ(W)` the checks of `H` acting on `W`, for `H`
with columns of weight at most `b` (FGL, arXiv:1808.03821v1, proof of Theorem 6, line 958:
`|Γ_X(W)| ≤ d_B |W|`). -/
theorem isLocalStochasticSet_witnessedRegion_checks {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (H : Matrix ρ ι F2) {b : ℕ} (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ b)
    {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (G : SimpleGraph ι) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) {Y : Ω → Finset ρ} {ps σ : ℝ}
    (hY : IsLocalStochasticSet w Y ps) (hps0 : 0 ≤ ps) (hσ0 : 0 ≤ σ) {c : ℕ}
    (hps : ps ≤ σ ^ c) (hr : 2 * Real.exp 1 * Δ * (2 ^ b * σ) ≤ 1) (R : Ω → Finset ι) :
    IsLocalStochasticSet w (fun ω ↦ witnessedRegion G (checksOn H) c (Y ω) (R ω))
      (Real.exp 1 * (2 ^ b * σ)) :=
  isLocalStochasticSet_witnessedRegion hw0 G hΔ hΔ1 hY hps0 hσ0 hps (checksOn H)
    (fun W ↦ card_exists_ne_zero_le H hcol W) hr R

end SmallSetFlip
