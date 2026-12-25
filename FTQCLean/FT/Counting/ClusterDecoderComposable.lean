/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ClusterDecoderCircuit

/-!
# Constant-overhead fault tolerance with cluster decoders

The constant-overhead theorems of `FTQCLean/FT/ConstantOverhead.lean` compose block-rounds whose
decoders are exact whenever the faults of the block-round avoid the half-faulty connected clusters
of size at least the distance (`GoodLDPCFamily.blockBad`). Minimum-weight decoding has this
property (`Decoder.IsClusterHalving`); the cluster decoder of
`FTQCLean/FT/Counting/ClusterDecoder.lean` does not.

The cluster decoder has instead the following property, proved here deterministically
(`logical_eq_zero_of_avoiding`): every output of every cluster decoder is correct whenever the
faults avoid `clusterBad H w k`, the connected sets of at least `k` faults of which a fraction
`1 / (12 w + 1)` is faulty, where every fault meets at most `w` checks, the fault graph has degree
at most `Δ`, and `(Δ + 1) ^ k < d`. So the bad sets have size `k ≈ log d / log (Δ + 1)` instead
of `d`, and density `1 / (12 w + 1)` instead of `1 / 2`.

## Main results

* `ClusterGrowth.not_avoiding_of_fails`, `ClusterGrowth.logical_eq_zero_of_avoiding`: the
  deterministic property of cluster decoders.
* `GoodLDPCFamily.enumerator_clusterBad_le`: the weight enumerator of the new bad family.
* `GoodLDPCFamily.multiBlock_tv_le_cluster`: the composition of `B × T` block-rounds.
-/

open Finset Matrix

namespace ClusterGrowth

section Deterministic

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]

/-- The bad family of the cluster decoder: the connected sets (in the fault graph) of at least `k`
faults of which a fraction `1 / (12 w + 1)` is faulty. -/
noncomputable def clusterBad (H : Matrix C F F2) (w k : ℕ) : BadFamily F :=
  open Classical in
  BadFamily.fracBad (12 * w + 1) ((faultGraph H).connectedClustersGE k)

omit [DecidableEq C] [DecidableEq F] in
theorem faultGraph_eq_adjGraph {O : Type*} [Fintype O] (P : DistProblem C O F) :
    faultGraph P.H = P.adjGraph := by
  ext f g
  simp [faultGraph, DistProblem.adjGraph, mem_checks]

variable {H : Matrix C F F2}

/-- **A failure of the cluster decoder needs a dense connected set of `k` faults.** If some output
of the cluster decoder for some error inside `Φ` leaves a residual error outside `S`, where `S`
contains every kernel vector of weight less than `d`, then `Φ` does not avoid `clusterBad H w k`,
for every `k ≥ 1` with `(Δ + 1) ^ k < d`. -/
theorem not_avoiding_of_fails [DecidableRel (faultGraph H).Adj] {S : Submodule F2 (F → F2)}
    {d k w Δ : ℕ} (hd : ∀ y, H *ᵥ y = 0 → #(univ.filter (y · ≠ 0)) < d → y ∈ S)
    (hw : ∀ f, #(checks H f) ≤ w) (hΔ : ∀ f, #((faultGraph H).neighborFinset f) ≤ Δ)
    (hk : 1 ≤ k) (hkd : (Δ + 1) ^ k < d) {Φ : Finset F} (hΦ : Fails H S Φ) :
    ¬ (clusterBad H w k).Avoiding Φ := by
  classical
  obtain ⟨z, x, hz, hx, hfail⟩ := hΦ
  have hker : H *ᵥ (z + x) = 0 := by rw [mulVec_add, hx.2, F2.vec_add_self]
  obtain ⟨Y, hconn, hYr, hdY⟩ := exists_component_of_notMem hd hker hfail
  obtain ⟨a, ha⟩ := hconn.nonempty
  have hwide : ∃ b ∈ Y, k < (faultGraph H).dist a b := by
    by_contra hno
    push Not at hno
    have hcard := card_le_of_dist_le hΔ a k Y fun b hb => by
      obtain ⟨q, -⟩ := dist_lt_card hconn ha hb
      obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
      exact ⟨q', hq'.trans_le (hno b hb)⟩
    omega
  obtain ⟨b, hb, hab⟩ := hwide
  obtain ⟨T, hkT, hT, hdense⟩ := exists_wide_witness hw rfl hx hz hconn hYr ha hb hk hab
  unfold clusterBad
  rw [BadFamily.not_avoiding_fracBad_iff (by omega)]
  exact ⟨T, SimpleGraph.mem_connectedClustersGE.2 ⟨hkT, hT⟩, hdense⟩

/-- **Cluster decoders are exact off the cluster bad family.** For a decoding problem whose faults
meet at most `c` checks, whose adjacency graph has degree at most `Δ` and whose distance is at least
`d`, every cluster decoder corrects every error supported inside a fault set `Φ` that avoids
`clusterBad P.H c k`, for every `k ≥ 1` with `(Δ + 1) ^ k < d`. -/
theorem logical_eq_zero_of_avoiding {O : Type*} [Fintype O] (P : DistProblem C O F)
    {dec : Decoder P} (hdec : IsClusterDecoder P dec) {c d k Δ : ℕ}
    (hc : ∀ v, hammingNorm (P.H.col v) ≤ c) (hΔ : ∀ v, #(P.adjGraph.neighborFinset v) ≤ Δ)
    (hd : P.DistGE d) (hk : 1 ≤ k) (hkd : (Δ + 1) ^ k < d) {Φ : Finset F}
    (hΦ : (clusterBad P.H c k).Avoiding Φ) (f : F → F2) (hf : ∀ i, f i ≠ 0 → i ∈ Φ) :
    P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) = 0 := by
  classical
  by_contra hL
  set S : Submodule F2 (F → F2) := LinearMap.ker P.L.mulVecLin with hS
  have hd' : ∀ y, P.H *ᵥ y = 0 → #(univ.filter (y · ≠ 0)) < d → y ∈ S := by
    intro y hy hlt
    by_contra hyS
    have h1 := hd y ⟨hy, fun h0 => hyS (by
      rw [hS, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact h0)⟩
    exact absurd h1 (not_le.2 hlt)
  have hΔ' : ∀ v, #((faultGraph P.H).neighborFinset v) ≤ Δ := by
    intro v
    have : (faultGraph P.H).neighborFinset v = P.adjGraph.neighborFinset v := by
      ext g
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, faultGraph_eq_adjGraph]
    rw [this]
    exact hΔ v
  refine not_avoiding_of_fails hd' (fun v => hc v) hΔ' hk hkd ⟨f, _, hf, hdec f, fun hmem => hL ?_⟩
    hΦ
  rw [hS, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
  exact hmem

end Deterministic

end ClusterGrowth

namespace ConstantOverhead.GoodLDPCFamily

open ClusterGrowth

variable (F : GoodLDPCFamily)

/-- The bad family of the cluster decoder on one block-round of `F`: the connected sets of at least
`k` coordinates of which a fraction `1 / (12 c + 1)` is faulty. -/
noncomputable def clusterBad (m k : ℕ) : BadFamily (F.ι m) :=
  open Classical in
  ClusterGrowth.clusterBad (F.problem m).H F.c k

/-- The failure bound of one block-round decoded by clusters,
`C_v n / (e Δ) · r ^ k / (1 - r)` with `r = 2 e Δ q`. -/
noncomputable def clusterFail (m k : ℕ) (q : ℝ) : ℝ :=
  F.C_v * (F.n m : ℝ) / (Real.exp 1 * (F.Δ : ℝ)) * (2 * Real.exp 1 * (F.Δ : ℝ) * q) ^ k /
    (1 - 2 * Real.exp 1 * (F.Δ : ℝ) * q)

open Classical in
/-- The cluster decoders of `F` are exact off `F.clusterBad m k` when `(Δ + 1) ^ k < d`. -/
theorem logical_eq_zero_of_avoiding_clusterBad (m : ℕ) {dec : Decoder (F.problem m)}
    (hdec : IsClusterDecoder (F.problem m) dec) {k : ℕ} (hk : 1 ≤ k) (hkd : (F.Δ + 1) ^ k < F.d m)
    {Φ : Finset (F.ι m)} (hΦ : (F.clusterBad m k).Avoiding Φ) (f : F.ι m → F2)
    (hf : ∀ i, f i ≠ 0 → i ∈ Φ) :
    (F.problem m).L *ᵥ (f + dec.decode ((F.problem m).H *ᵥ f)) = 0 := by
  classical
  exact logical_eq_zero_of_avoiding (F.problem m) hdec (F.hcol m) (F.degree_le m) (F.dist_ge m) hk
    hkd hΦ f hf

/-- **Weight enumerator of the cluster bad family**: at rate `p ≤ q ^ (12 c + 1)` with
`r = 2 e Δ q < 1`, at most `F.clusterFail m k q`. -/
theorem enumerator_clusterBad_le (m : ℕ) {k : ℕ} (hk : 1 ≤ k) {p q : ℝ} (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ (12 * F.c + 1))
    (hr : 2 * Real.exp 1 * (F.Δ : ℝ) * q < 1) :
    (F.clusterBad m k).enumerator (fun _ => p) ≤ F.clusterFail m k q := by
  classical
  have hΔpos : (0 : ℝ) < F.Δ := by exact_mod_cast F.hΔ_pos
  have hlam : (0 : ℝ) < Real.exp 1 * F.Δ := by positivity
  have hdeg : ∀ v, #((faultGraph (F.problem m).H).neighborFinset v) ≤ F.Δ := by
    intro v
    have : (faultGraph (F.problem m).H).neighborFinset v =
        (F.problem m).adjGraph.neighborFinset v := by
      ext g
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, faultGraph_eq_adjGraph]
    rw [this]
    exact F.degree_le m v
  have hcount : ∀ s, k ≤ s →
      (#(((faultGraph (F.problem m).H).connectedClustersGE k).filter fun C => C.card = s) : ℝ) ≤
        (Fintype.card (F.ι m) : ℝ) / (Real.exp 1 * F.Δ) * (Real.exp 1 * F.Δ) ^ s := by
    intro s hs
    have hfilt : (((faultGraph (F.problem m).H).connectedClustersGE k).filter
        fun C => C.card = s) = univ.filter fun C : Finset (F.ι m) =>
          C.card = s ∧ (faultGraph (F.problem m).H).IsConnectedFinset C := by
      ext C
      simp only [mem_filter, SimpleGraph.mem_connectedClustersGE, mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hconn⟩, hcard⟩
        exact ⟨hcard, hconn⟩
      · rintro ⟨hcard, hconn⟩
        exact ⟨⟨hcard.symm ▸ hs, hconn⟩, hcard⟩
    rw [hfilt]
    have hpow : (Fintype.card (F.ι m) : ℝ) / (Real.exp 1 * F.Δ) * (Real.exp 1 * F.Δ) ^ s =
        (Fintype.card (F.ι m) : ℝ) * (Real.exp 1 * F.Δ) ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hk.trans hs), pow_succ']
      field_simp
    rw [hpow]
    exact (faultGraph (F.problem m).H).card_connectedFinset_le hdeg s
  have hmul : 2 * (Real.exp 1 * (F.Δ : ℝ)) * q = 2 * Real.exp 1 * (F.Δ : ℝ) * q := by ring
  have h := BadFamily.enumerator_fracBad_le (M := 12 * F.c + 1) (by omega)
    ((faultGraph (F.problem m).H).connectedClustersGE k) hp0 hq0 hq1 hpq (by positivity)
    hlam.le (hmul ▸ hr) hcount fun C hC => (SimpleGraph.mem_connectedClustersGE.1 hC).1
  rw [hmul] at h
  unfold clusterBad ClusterGrowth.clusterBad
  refine h.trans ?_
  unfold clusterFail
  have h1r : 0 < 1 - 2 * Real.exp 1 * (F.Δ : ℝ) * q := by linarith
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (F.card_le m) hlam.le) (by positivity)) h1r.le

/-- **Multi-block composition with cluster decoders** (as `multiBlock_faultTolerant_tv_le`, with
the bad family `F.clusterBad m k` of the cluster decoder in place of `F.blockBad m`): any protocol
on `B * T` block-rounds that agrees with the ideal whenever every block-round avoids
`F.clusterBad m k` is within total variation `B · T · F.clusterFail m k q` of the ideal under local
stochastic faults of rate `p ≤ q ^ (12 c + 1)` with `2 e Δ q < 1`. -/
theorem multiBlock_tv_le_cluster (m W T : ℕ) {k : ℕ} (hk : 1 ≤ k) {Out : Type*} [Fintype Out]
    {runComposed : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) →
      ComposableFT.OptionOutLaw Out}
    {ideal : Out → ℝ}
    (hstages : ∀ E,
      (∀ j : Fin (F.numBlocks m W * T),
        (F.clusterBad m k).Avoiding (ComposableFT.restrictStage j E)) →
      runComposed E = ComposableFT.liftIdeal ideal)
    (hrun : ∀ E, IsProbDist (runComposed E)) (hideal : IsProbDist ideal)
    {w : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) → ℝ} {p q : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ (12 * F.c + 1)) (hr : 2 * Real.exp 1 * (F.Δ : ℝ) * q < 1) :
    ComposableFT.FaultTolerant runComposed ideal
        (ComposableFT.unionStageBad (fun _ : Fin (F.numBlocks m W * T) => F.clusterBad m k)) ∧
      ComposableFT.tvDist (ComposableFT.mixedLaw w runComposed) (ComposableFT.liftIdeal ideal) ≤
        (F.numBlocks m W : ℝ) * (T : ℝ) * F.clusterFail m k q := by
  have hcomp := ComposableFT.FaultTolerant.comp_union
    (fun _ : Fin (F.numBlocks m W * T) => F.clusterBad m k) hstages hrun hideal hw
  refine ⟨hcomp.1, hcomp.2.trans ?_⟩
  calc ∑ _j : Fin (F.numBlocks m W * T), (F.clusterBad m k).enumerator (fun _ => p)
      ≤ ∑ _j : Fin (F.numBlocks m W * T), F.clusterFail m k q :=
        Finset.sum_le_sum fun _ _ => F.enumerator_clusterBad_le m hk hp0 hq0 hq1 hpq hr
    _ = (F.numBlocks m W : ℝ) * (T : ℝ) * F.clusterFail m k q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The size of the clusters used for block `m`: the largest `k` with `(Δ + 1) ^ k ≤ d - 1`. -/
def clusterSize (m : ℕ) : ℕ := Nat.log (F.Δ + 1) (F.d m - 1)

theorem clusterSize_spec {m : ℕ} (hd : F.Δ + 2 ≤ F.d m) :
    1 ≤ F.clusterSize m ∧ (F.Δ + 1) ^ F.clusterSize m < F.d m ∧
      F.d m ≤ (F.Δ + 1) ^ (F.clusterSize m + 1) := by
  have hb : 1 < F.Δ + 1 := by have := F.hΔ_pos; omega
  refine ⟨Nat.log_pos hb (by omega), ?_, ?_⟩
  · have := Nat.pow_log_le_self (F.Δ + 1) (x := F.d m - 1) (by omega)
    unfold clusterSize
    omega
  · have := Nat.lt_pow_succ_log_self hb (F.d m - 1)
    rw [Nat.succ_eq_add_one] at this
    unfold clusterSize
    omega

/-- **Polynomial distance makes the cluster bound polynomially small.** If
`c_d n ^ α ≤ d` and `(Δ + 1) ^ ((β + 2) / α) · r ≤ 1` with `r = 2 e Δ q ≥ 0`, then for every block
with `d ≥ Δ + 2`, `n ^ (β + 1) · r ^ k ≤ ((c_d / (Δ + 1)) ^ ((β + 2) / α) · n)⁻¹` for the cluster
size `k` of the block. -/
theorem rpow_mul_pow_clusterSize_le {cd α β r : ℝ} (hcd : 0 < cd) (hα : 0 < α) (hβ : 0 ≤ β)
    (hpoly : ∀ m, cd * (F.n m : ℝ) ^ α ≤ F.d m) (hr0 : 0 ≤ r)
    (hthr : ((F.Δ : ℝ) + 1) ^ ((β + 2) / α) * r ≤ 1) {m : ℕ} (hd : F.Δ + 2 ≤ F.d m) :
    (F.n m : ℝ) ^ (β + 1) * r ^ F.clusterSize m ≤
      ((cd / ((F.Δ : ℝ) + 1)) ^ ((β + 2) / α) * (F.n m : ℝ))⁻¹ := by
  obtain ⟨-, -, hup⟩ := F.clusterSize_spec hd
  set B : ℝ := (F.Δ : ℝ) + 1 with hB
  set k := F.clusterSize m
  set lam : ℝ := (β + 2) / α with hlam
  have hB0 : 0 < B := by positivity
  have hlam0 : 0 ≤ lam := by positivity
  have hn : (0 : ℝ) < F.n m := by exact_mod_cast F.hn_pos m
  have hdB : cd * (F.n m : ℝ) ^ α / B ≤ B ^ k := by
    rw [div_le_iff₀ hB0, ← pow_succ]
    refine (hpoly m).trans ?_
    have : ((F.d m : ℕ) : ℝ) ≤ (((F.Δ + 1) ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hup
    simpa [hB] using this
  have hx : (B ^ lam) ^ k = (B ^ k) ^ lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le, mul_comm, Real.rpow_mul hB0.le,
      Real.rpow_natCast]
  have hlow : (cd / B) ^ lam * (F.n m : ℝ) ^ (β + 2) ≤ (B ^ lam) ^ k := by
    rw [hx]
    have h1 : (cd / B) ^ lam * (F.n m : ℝ) ^ (β + 2) = (cd * (F.n m : ℝ) ^ α / B) ^ lam := by
      rw [show cd * (F.n m : ℝ) ^ α / B = cd / B * (F.n m : ℝ) ^ α by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le]
      congr 2
      rw [hlam]
      field_simp
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hdB hlam0
  have hone : (B ^ lam * r) ^ k ≤ 1 := pow_le_one₀ (by positivity) hthr
  have hK : 0 < (cd / B) ^ lam * (F.n m : ℝ) := by positivity
  rw [← one_div, le_div_iff₀ hK]
  have hsplit : (F.n m : ℝ) ^ (β + 2) = (F.n m : ℝ) ^ (β + 1) * F.n m := by
    rw [show β + 2 = (β + 1) + 1 by ring, Real.rpow_add hn, Real.rpow_one]
  calc (F.n m : ℝ) ^ (β + 1) * r ^ k * ((cd / B) ^ lam * (F.n m : ℝ))
      = r ^ k * ((cd / B) ^ lam * (F.n m : ℝ) ^ (β + 2)) := by rw [hsplit]; ring
    _ ≤ r ^ k * (B ^ lam) ^ k := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = (B ^ lam * r) ^ k := by rw [mul_pow, mul_comm]
    _ ≤ 1 := hone

/-- **Constant-overhead fault tolerance with cluster decoders, for polynomial distance** (the
analogue of `gottesman_constant_overhead_composable_tv`, Gottesman arXiv:1310.2984v3, Main Theorem,
with the cluster decoder in place of minimum-weight decoding). Let the distance of `F` grow
polynomially, `c_d n ^ α ≤ d`, let `β ≥ 0` be the exponent of the depth, and let the faults have
rate `p ≤ q ^ (12 c + 1)` with `(Δ + 1) ^ ((β + 2) / α) · 2 e Δ q ≤ 1`. Then for every `ε > 0` all
sufficiently wide circuits of depth `T ≤ A W ^ β` have a block size `m` with spatial overhead at
most `2 κ / R`, and a cluster size `k ≥ 1` with `(Δ + 1) ^ k < d`, such that every `(B × T)`-stage
protocol that is exact whenever every block-round avoids `F.clusterBad m k` (which holds for
cluster decoders by `logical_eq_zero_of_avoiding_clusterBad`) is within total variation `ε` of the
ideal.

Unlike Gottesman's theorem, the threshold depends on the depth exponent `β` and on the distance
exponent `α`, and superlogarithmic distance does not suffice. -/
theorem cluster_constant_overhead_composable_tv {κ : ℕ} {cd α p q A β ε : ℝ} (hcd : 0 < cd)
    (hα : 0 < α) (hpoly : ∀ m, cd * (F.n m : ℝ) ^ α ≤ F.d m) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ (12 * F.c + 1))
    (hthr : ((F.Δ : ℝ) + 1) ^ ((β + 2) / α) * (2 * Real.exp 1 * (F.Δ : ℝ) * q) ≤ 1)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧ 1 ≤ F.clusterSize m ∧ (F.Δ + 1) ^ F.clusterSize m < F.d m ∧
        (F.physQubits κ m W : ℝ) ≤ (2 * (κ : ℝ) / F.R) * (W : ℝ) ∧
        (F.numBlocks m W : ℝ) * (T : ℝ) * F.clusterFail m (F.clusterSize m) q ≤ ε ∧
        ∀ {Out : Type} [Fintype Out]
          (runComposed : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) →
            ComposableFT.OptionOutLaw Out) (ideal : Out → ℝ),
          (∀ E, (∀ j : Fin (F.numBlocks m W * T),
              (F.clusterBad m (F.clusterSize m)).Avoiding (ComposableFT.restrictStage j E)) →
            runComposed E = ComposableFT.liftIdeal ideal) →
          (∀ E, IsProbDist (runComposed E)) → IsProbDist ideal →
          ∀ {w : Finset (Sigma (fun _ : Fin (F.numBlocks m W * T) => F.ι m)) → ℝ},
            IsLocalStochastic w (fun _ => p) →
            ComposableFT.tvDist (ComposableFT.mixedLaw w runComposed)
              (ComposableFT.liftIdeal ideal) ≤ ε := by
  set r : ℝ := 2 * Real.exp 1 * (F.Δ : ℝ) * q with hr
  have hΔ' : (0 : ℝ) < F.Δ := by exact_mod_cast F.hΔ_pos
  have hΔ1 : (1 : ℝ) ≤ F.Δ := by exact_mod_cast F.hΔ_pos
  have hr0 : 0 ≤ r := by positivity
  have hBl : 1 < ((F.Δ : ℝ) + 1) ^ ((β + 2) / α) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hr1 : r < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hq1 : q ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (1 : ℝ) ≤ 2 * Real.exp 1 * (F.Δ : ℝ) := by nlinarith
    nlinarith
  have h1r : 0 < 1 - r := by linarith
  have hR := F.hR_pos
  have hCv := F.hCv_pos
  have hγ0 : 0 < F.γ := lt_of_lt_of_le one_pos F.hγ_ge
  set C_tot : ℝ := 2 * A * F.C_v / (F.R * Real.exp 1 * (F.Δ : ℝ) * (1 - r)) * F.γ ^ (β + 1)
    with hC_tot_def
  have hC_tot : 0 ≤ C_tot := by positivity
  set K : ℝ := (cd / ((F.Δ : ℝ) + 1)) ^ ((β + 2) / α) with hK_def
  have hK : 0 < K := by positivity
  have hnt : Filter.Tendsto (fun m => (F.n m : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp F.n_tendsto
  have hev1 : ∀ᶠ m in Filter.atTop, F.Δ + 2 ≤ F.d m := by
    have h : Filter.Tendsto (fun m => cd * (F.n m : ℝ) ^ α) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hα).comp hnt).const_mul_atTop hcd
    filter_upwards [h.eventually_ge_atTop ((F.Δ : ℝ) + 2)] with m hm
    have : ((F.Δ + 2 : ℕ) : ℝ) ≤ F.d m := by push_cast; linarith [hpoly m]
    exact_mod_cast this
  have hev2 : ∀ᶠ m in Filter.atTop, C_tot * (K * (F.n m : ℝ))⁻¹ ≤ ε := by
    have h : Filter.Tendsto (fun m => C_tot * (K * (F.n m : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      simpa using ((hnt.const_mul_atTop hK).inv_tendsto_atTop).const_mul C_tot
    exact h (Iic_mem_nhds hε)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨max 1 (F.k M₀), le_max_left _ _, fun W T hW hT => ?_⟩
  have hW1 : 1 ≤ W := le_trans (le_max_left _ _) hW
  have hW_pos : (0 : ℝ) < W := Nat.cast_pos.mpr (by omega)
  have hWM0 : (F.k M₀ : ℝ) ≤ 1 * (W : ℝ) := by
    rw [one_mul]
    exact_mod_cast le_trans (le_max_right _ _) hW
  obtain ⟨m, hmM0, hkm1, hlt⟩ := F.exists_max_index_le M₀ hWM0
  rw [one_mul] at hkm1 hlt
  have hkm_W : F.k m ≤ W := by exact_mod_cast hkm1
  obtain ⟨hd2, hev⟩ := hM₀ m hmM0
  obtain ⟨hk1, hkd, -⟩ := F.clusterSize_spec hd2
  have hk_pos : (0 : ℝ) < F.k m := Nat.cast_pos.mpr (F.hk_pos m)
  have hn_pos : (0 : ℝ) < F.n m := Nat.cast_pos.mpr (F.hn_pos m)
  have hW_le_nm : (W : ℝ) ≤ F.γ * F.n m := by
    have hk1_le : (F.k (m + 1) : ℝ) ≤ F.n (m + 1) := by exact_mod_cast F.hk_le_n (m + 1)
    linarith [F.jump_le m]
  set kk := F.clusterSize m
  have hfail : (F.numBlocks m W : ℝ) * (T : ℝ) * F.clusterFail m kk q ≤ ε := by
    have hB_le : (F.numBlocks m W : ℝ) ≤ 2 * (W : ℝ) / (F.k m : ℝ) :=
      F.numBlocks_le_two_mul_div hkm_W
    have hcf : 0 ≤ F.clusterFail m kk q := by unfold clusterFail; positivity
    have hW_pow : (W : ℝ) * (W : ℝ) ^ β = (W : ℝ) ^ (β + 1) := by
      rw [Real.rpow_add hW_pos, Real.rpow_one, mul_comm]
    have hWpow_le : (W : ℝ) ^ (β + 1) ≤ F.γ ^ (β + 1) * (F.n m : ℝ) ^ (β + 1) := by
      rw [← Real.mul_rpow hγ0.le hn_pos.le]
      exact Real.rpow_le_rpow hW_pos.le hW_le_nm (by linarith)
    have hcoef : 0 ≤ 2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r)) := by positivity
    have hkey := F.rpow_mul_pow_clusterSize_le hcd hα hβ hpoly hr0 hthr hd2
    calc (F.numBlocks m W : ℝ) * (T : ℝ) * F.clusterFail m kk q
        ≤ (2 * (W : ℝ) / (F.k m : ℝ)) * (A * (W : ℝ) ^ β) * F.clusterFail m kk q :=
          mul_le_mul_of_nonneg_right (mul_le_mul hB_le hT (Nat.cast_nonneg T) (by positivity))
            hcf
      _ = (2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))) *
            ((F.n m : ℝ) / (F.k m : ℝ)) * ((W : ℝ) * (W : ℝ) ^ β) * r ^ kk := by
          unfold clusterFail
          rw [← hr]
          field_simp
      _ ≤ (2 * A * F.C_v / (Real.exp 1 * (F.Δ : ℝ) * (1 - r))) * (1 / F.R) *
            (F.γ ^ (β + 1) * (F.n m : ℝ) ^ (β + 1)) * r ^ kk := by
          rw [hW_pow]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
          refine mul_le_mul ?_ hWpow_le (Real.rpow_nonneg hW_pos.le _) (by positivity)
          exact mul_le_mul_of_nonneg_left (F.div_k_le_inv_rate m) hcoef
      _ = C_tot * ((F.n m : ℝ) ^ (β + 1) * r ^ kk) := by
          rw [hC_tot_def]
          field_simp
      _ ≤ C_tot * (K * (F.n m : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hkey hC_tot
      _ ≤ ε := hev
  refine ⟨m, hkm_W, hk1, hkd, F.physQubits_le κ hkm_W, hfail,
    fun runComposed ideal hstages hrun hideal w hw => ?_⟩
  exact (F.multiBlock_tv_le_cluster m W T hk1 hstages hrun hideal hw hp0 hq0 hq1 hpq
    (hr ▸ hr1)).2.trans hfail

end ConstantOverhead.GoodLDPCFamily

namespace ConstantOverhead.GallagerHGP

open GoodLDPCFamily

/-- **Constant overhead with an efficient decoder for the hypergraph products of Gallager codes**
(Gottesman, arXiv:1310.2984v3, Main Theorem, for the code family of `ConstantOverheadGallager`,
decoded by clusters). For local stochastic faults of rate `p ≤ q ^ 145` on the qubits with
`133 ^ (14 (β + 2)) · 2 e · 132 · q ≤ 1`, every sufficiently wide circuit of depth `T ≤ A W ^ β`
has a block index `m` with at most `10 κ W` physical qubits and a cluster size `k ≥ 1` with
`133 ^ k < m + 2`, for which the composed failure bound of the cluster decoders of both sectors is
at most `ε`, and every `(B × T)`-stage protocol that is exact whenever every block-round avoids
the cluster bad family of the `X` sector is within total variation `ε` of the ideal. -/
theorem gallager_cluster_constant_overhead {κ : ℕ} {p q A β ε : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ 145)
    (hthr : (133 : ℝ) ^ (14 * (β + 2)) * (2 * Real.exp 1 * (132 : ℝ) * q) ≤ 1)
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, (code m).toStabCode.numLogical ≤ W ∧
        1 ≤ gallagerFamilyX.clusterSize m ∧ 133 ^ gallagerFamilyX.clusterSize m < m + 2 ∧
        (gallagerFamilyX.physQubits κ m W : ℝ) ≤ 10 * (κ : ℝ) * (W : ℝ) ∧
        (gallagerFamilyX.numBlocks m W : ℝ) * (T : ℝ) *
            gallagerFamilyX.clusterFail m (gallagerFamilyX.clusterSize m) q +
          (gallagerFamilyZ.numBlocks m W : ℝ) * (T : ℝ) *
            gallagerFamilyZ.clusterFail m (gallagerFamilyZ.clusterSize m) q ≤ ε ∧
        ∀ {Out : Type} [Fintype Out]
          (runComposed : Finset (Sigma (fun _ : Fin (gallagerFamilyX.numBlocks m W * T) =>
            gallagerFamilyX.ι m)) → ComposableFT.OptionOutLaw Out) (ideal : Out → ℝ),
          (∀ E, (∀ j : Fin (gallagerFamilyX.numBlocks m W * T),
              (gallagerFamilyX.clusterBad m (gallagerFamilyX.clusterSize m)).Avoiding
                (ComposableFT.restrictStage j E)) →
            runComposed E = ComposableFT.liftIdeal ideal) →
          (∀ E, IsProbDist (runComposed E)) → IsProbDist ideal →
          ∀ {w : Finset (Sigma (fun _ : Fin (gallagerFamilyX.numBlocks m W * T) =>
              gallagerFamilyX.ι m)) → ℝ},
            IsLocalStochastic w (fun _ => p) →
            ComposableFT.tvDist (ComposableFT.mixedLaw w runComposed)
              (ComposableFT.liftIdeal ideal) ≤ ε := by
  have hpoly : ∀ m, ((80 * 8192 ^ 2 : ℝ) ^ ((14 : ℕ) : ℝ)⁻¹)⁻¹ *
      (gallagerFamilyX.n m : ℝ) ^ ((14 : ℕ) : ℝ)⁻¹ ≤ gallagerFamilyX.d m := by
    intro m
    have hn : gallagerFamilyX.n m = N m := by
      simp only [gallagerFamilyX, GoodLDPCFamily.ofPolyDist]
    have hd : gallagerFamilyX.d m = m + 2 := by
      simp only [gallagerFamilyX, GoodLDPCFamily.ofPolyDist]
    rw [hn, hd]
    exact hd_poly m
  have hthr' : ((gallagerFamilyX.Δ : ℝ) + 1) ^ ((β + 2) / ((14 : ℕ) : ℝ)⁻¹) *
      (2 * Real.exp 1 * (gallagerFamilyX.Δ : ℝ) * q) ≤ 1 := by
    have h1 : (β + 2) / ((14 : ℕ) : ℝ)⁻¹ = 14 * (β + 2) := by push_cast; field_simp
    have hΔ : gallagerFamilyX.Δ = 132 := by
      simp only [gallagerFamilyX, GoodLDPCFamily.ofPolyDist]
    rw [hΔ, h1]
    norm_num
    exact hthr
  obtain ⟨W₀, hW₀, hmain⟩ := gallagerFamilyX.cluster_constant_overhead_composable_tv (κ := κ)
    (inv_pos.2 (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num) hpoly hp0 hq0 hpq hthr' hA
    hβ (half_pos hε)
  refine ⟨W₀, hW₀, fun W T hW hT => ?_⟩
  obtain ⟨m, hkm, hk1, hkd, hphys, hfail, htv⟩ := hmain W T hW hT
  have hR : 2 * (κ : ℝ) / gallagerFamilyX.R = 10 * (κ : ℝ) := by
    change 2 * (κ : ℝ) / (1 / 5) = 10 * (κ : ℝ)
    ring
  rw [hR] at hphys
  refine ⟨m, hkm, hk1, hkd, hphys, ?_, fun runComposed ideal hstages hrun hideal w hw =>
    (htv runComposed ideal hstages hrun hideal hw).trans (by linarith)⟩
  change _ + (gallagerFamilyX.numBlocks m W : ℝ) * (T : ℝ) *
    gallagerFamilyX.clusterFail m (gallagerFamilyX.clusterSize m) q ≤ ε
  linarith

end ConstantOverhead.GallagerHGP
