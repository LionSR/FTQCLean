/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SharpExponent

/-!
# The failure probability of a decoder

A decoder for the distance problem `P = (H, L)` answers the fault path `f` with a correction and
leaves the residual `f + dec (H f)`. It fails if the residual triggers a check or flips an
observable. This file bounds the probability `dec.failProb w` of failure under a distribution `w`
of the fault path. There is no quantum circuit here: `FT/DecoderLaw.lean` proves that the output
law of a decoded circuit is at distance at most `failProb` from its noiseless law, with equality if
the noiseless output is deterministic.

Upper bounds: a cluster-halving decoder fails only on a half-faulty connected cluster, a
minimum-weight decoder only on at least half the distance many faults. Lower bounds: if `g` is a
logical operator, then `f` and `f + g` have the same syndrome and every decoder fails on one of
them.

## Main definitions

* `Decoder.residual`, `Decoder.Fails`, `Decoder.failProb`.

## Main results

* `Decoder.IsClusterHalving.failProb_le_clusterBound`, `Decoder.IsClusterHalving.failProb_le`: the
  cluster bounds of order `(2 e Δ)^d p^⌈d/2⌉` and `(2 e Δ √p)^d`.
* `Decoder.IsMinWeight.failProb_le_choose`: the union bound `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`.
* `Decoder.fails_or_fails_add`: every decoder fails on `f` or on `f + g`.
* `Decoder.sum_min_le_failProb`: the lower bound for every decoder and every distribution from the
  two parts of a logical operator.
* `Decoder.IsMinWeight.fails_of_half`: a minimum-weight decoder fails on more than half of a
  logical operator of least weight.
-/

open Finset Matrix

theorem F2.indicator_add_indicator {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (h : Disjoint A B) : F2.indicator A + F2.indicator B = F2.indicator (A ∪ B) := by
  funext i
  simp only [Pi.add_apply, F2.indicator_apply, mem_union]
  by_cases hA : i ∈ A
  · have hB : i ∉ B := Finset.disjoint_left.1 h hA
    simp [hA, hB]
  · simp [hA]

theorem F2.indicator_symmDiff {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    F2.indicator (symmDiff A B) = F2.indicator A + F2.indicator B := by
  funext i
  simp only [Pi.add_apply, F2.indicator_apply, mem_symmDiff]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB, CharTwo.add_self_eq_zero]

namespace Decoder

variable {D O ι : Type*} [Fintype D] [Fintype O] [Fintype ι] {P : DistProblem D O ι}

/-- What is left of the fault path `f` after the correction. -/
def residual (dec : Decoder P) (f : ι → F2) : ι → F2 := f + dec.decode (P.H *ᵥ f)

/-- The decoder fails on the fault path `f`: the residual triggers a check or flips an
observable. -/
def Fails (dec : Decoder P) (f : ι → F2) : Prop :=
  ¬ (P.H *ᵥ dec.residual f = 0 ∧ P.L *ᵥ dec.residual f = 0)

instance (dec : Decoder P) : DecidablePred dec.Fails := fun f =>
  inferInstanceAs (Decidable (¬ (P.H *ᵥ dec.residual f = 0 ∧ P.L *ᵥ dec.residual f = 0)))

/-- The probability that the decoder fails, for the distribution `w` of the fault path. -/
noncomputable def failProb [DecidableEq ι] (dec : Decoder P) (w : Finset ι → ℝ) : ℝ :=
  ∑ E with dec.Fails (F2.indicator E), w E

/-- A fault without syndrome is not seen by the decoder: it adds to the residual. -/
theorem residual_add (dec : Decoder P) (f : ι → F2) {g : ι → F2} (hg : P.H *ᵥ g = 0) :
    dec.residual (f + g) = dec.residual f + g := by
  rw [residual, mulVec_add, hg, add_zero, residual, add_right_comm]

theorem H_residual_eq_zero_iff (dec : Decoder P) (f : ι → F2) :
    P.H *ᵥ dec.residual f = 0 ↔ P.H *ᵥ dec.decode (P.H *ᵥ f) = P.H *ᵥ f := by
  rw [residual, mulVec_add, F2.vec_add_eq_zero_iff, eq_comm]

/-- A consistent decoder fails exactly if the residual flips an observable. -/
theorem IsConsistent.fails_iff {dec : Decoder P} (h : dec.IsConsistent) {f : ι → F2} :
    dec.Fails f ↔ P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0 := by
  rw [Fails, and_iff_right ((dec.H_residual_eq_zero_iff f).2 (h f)), residual]

variable [DecidableEq ι] {dec : Decoder P} {w : Finset ι → ℝ}

theorem IsConsistent.failProb_eq (h : dec.IsConsistent) :
    dec.failProb w =
      ∑ E with P.L *ᵥ (F2.indicator E + dec.decode (P.H *ᵥ F2.indicator E)) ≠ 0, w E :=
  sum_congr (filter_congr fun _ _ => h.fails_iff) fun _ _ => rfl

/-! ### Upper bounds -/

/-- If the decoder fails only on fault paths that contain a set of `F`, the weight enumerator of `F`
bounds its failure probability. -/
theorem failProb_le_enumerator {p : ι → ℝ} (hw : IsLocalStochastic w p) (F : BadFamily ι)
    (hF : ∀ E, dec.Fails (F2.indicator E) → ¬ F.Avoiding E) : dec.failProb w ≤ F.enumerator p :=
  (sum_le_sum_of_subset_of_nonneg
    (fun E hE => mem_filter.2 ⟨mem_univ E, hF E (mem_filter.1 hE).2⟩)
    fun E _ _ => hw.nonneg E).trans (BadFamily.prob_not_avoiding_le hw F)

/-- **The cluster bound** for the failure probability, with the sharp exponent `⌈d/2⌉`. -/
theorem IsClusterHalving.failProb_le_clusterBound (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : P.DistGE d)
    (hd1 : 1 ≤ d) {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    dec.failProb w ≤ ComposableFT.clusterBound (Fintype.card ι) Δ d p := by
  classical
  refine (failProb_le_enumerator hw (BadFamily.halfBad (P.adjGraph.connectedClustersGE d))
    fun E hE => ?_).trans
    (ComposableFT.enumerator_halfBad_connectedClustersGE_le_ceil P.adjGraph hΔ hΔ1 hd1 hp0 hp)
  obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd (hdec.1.fails_iff.1 hE)
  rw [F2.support_indicator] at hhalf
  exact (BadFamily.not_avoiding_halfBad_iff ..).2
    ⟨C, P.adjGraph.mem_connectedClustersGE.mpr ⟨hdC, hconn⟩, hhalf⟩

/-- **The cluster bound** of Gottesman `1310.2984v3`, Theorem 3, for the failure probability. -/
theorem IsClusterHalving.failProb_le (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : P.DistGE d)
    (hd1 : 1 ≤ d) {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    dec.failProb w ≤ (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
      (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
      (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
  (hdec.failProb_le_clusterBound hΔ hΔ1 hd hd1 hw hp0 hp).trans
    (ComposableFT.clusterBound_le_sqrt (Nat.cast_nonneg _) hΔ1 d hp0 hp)

/-- **The union bound for minimum-weight decoding**: on a problem of distance at least `N ≥ 1` the
decoder fails only on `⌈N/2⌉` or more faults. There is no threshold condition on `p`. -/
theorem IsMinWeight.failProb_le_choose (hmin : dec.IsMinWeight) {N : ℕ} (hd : P.DistGE N)
    (hN : 1 ≤ N) {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) :
    dec.failProb w ≤ ((Fintype.card ι).choose ((N + 1) / 2) : ℝ) * p ^ ((N + 1) / 2) := by
  have h := (failProb_le_enumerator (dec := dec) hw (ConcatThreshold.exRecBad univ ((N - 1) / 2))
    fun E hE => (ConcatThreshold.not_avoiding_exRecBad_iff univ _ E).2 ?_).trans
    (ConcatThreshold.enumerator_exRecBad_le (univ : Finset ι) (t := (N - 1) / 2)
      (A := Fintype.card ι) (q := fun _ => p) le_rfl (fun _ _ => hp0) (fun _ _ => le_rfl) hp0)
  · rwa [show (N - 1) / 2 + 1 = (N + 1) / 2 by omega] at h
  · have h1 := hd _ ⟨(dec.H_residual_eq_zero_iff _).2 (hmin.1 _), hmin.1.fails_iff.1 hE⟩
    have h2 := hammingNorm_add_le (F2.indicator E) (dec.decode (P.H *ᵥ F2.indicator E))
    have h3 := hmin.2 (F2.indicator E) _ rfl
    have h4 : hammingNorm (F2.indicator E : ι → F2) = E.card := F2.hammingNorm_indicator E
    rw [residual] at h1
    rw [inter_univ]
    omega

/-! ### Lower bounds -/

omit [DecidableEq ι] in
/-- **Every decoder fails on `f` or on `f + g`** if `g` is a logical operator. -/
theorem fails_or_fails_add (dec : Decoder P) (f : ι → F2) {g : ι → F2} (hg : P.IsLogical g) :
    dec.Fails f ∨ dec.Fails (f + g) := by
  by_contra h
  simp only [Fails, not_or, not_not] at h
  rw [dec.residual_add f hg.1, mulVec_add, mulVec_add, h.1.2, zero_add] at h
  exact hg.2 h.2.2

/-- The faults on which the decoder fails carry at most the failure probability. -/
theorem sum_le_failProb (hw0 : ∀ E, 0 ≤ w E) (B : Finset (Finset ι))
    (hB : ∀ E ∈ B, dec.Fails (F2.indicator E)) : ∑ E ∈ B, w E ≤ dec.failProb w :=
  sum_le_sum_of_subset_of_nonneg (fun E hE => mem_filter.2 ⟨mem_univ E, hB E hE⟩)
    fun E _ _ => hw0 E

/-- **The lower bound for every decoder and every noise.** If the faults `G` are together a logical
operator and `|G| < 2k`, every decoder confuses the faults on a `k`-subset `Y` of `G` with those on
`G \ Y`. -/
theorem sum_min_le_failProb (dec : Decoder P) (hw0 : ∀ E, 0 ≤ w E) {G : Finset ι}
    (hG : P.IsLogical (F2.indicator G)) {k : ℕ} (hk : G.card < 2 * k) :
    ∑ Y ∈ G.powersetCard k, min (w Y) (w (G \ Y)) ≤ dec.failProb w := by
  set g : Finset ι → ℝ := fun E => if dec.Fails (F2.indicator E) then w E else 0
  have hg0 : ∀ E, 0 ≤ g E := fun E => by simp only [g]; split_ifs <;> simp [hw0]
  have hY : ∀ Y ∈ G.powersetCard k, G \ (G \ Y) = Y := fun Y h =>
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 h).1
  have hdisj : Disjoint (G.powersetCard k) ((G.powersetCard k).image (G \ ·)) := by
    refine disjoint_left.2 fun Y h h' => ?_
    obtain ⟨Z, hZ, rfl⟩ := mem_image.1 h'
    have h1 := (mem_powersetCard.1 h).2
    have h2 := mem_powersetCard.1 hZ
    rw [card_sdiff_of_subset h2.1, h2.2] at h1
    omega
  calc ∑ Y ∈ G.powersetCard k, min (w Y) (w (G \ Y))
      ≤ ∑ Y ∈ G.powersetCard k, (g Y + g (G \ Y)) := by
        refine sum_le_sum fun Y h => ?_
        have hsum : (F2.indicator Y + F2.indicator G : ι → F2) = F2.indicator (G \ Y) := by
          rw [← F2.indicator_symmDiff, symmDiff_of_le (mem_powersetCard.1 h).1]
        rcases dec.fails_or_fails_add (F2.indicator Y) hG with hf | hf
        · have : g Y = w Y := ite_eq_left hf
          linarith [min_le_left (w Y) (w (G \ Y)), hg0 (G \ Y)]
        · rw [hsum] at hf
          have : g (G \ Y) = w (G \ Y) := ite_eq_left hf
          linarith [min_le_right (w Y) (w (G \ Y)), hg0 Y]
    _ = ∑ E ∈ G.powersetCard k ∪ (G.powersetCard k).image (G \ ·), g E := by
        rw [sum_union hdisj, sum_add_distrib, sum_image fun a ha b hb h => by
          rw [← hY a ha, h, hY b hb]]
    _ ≤ ∑ E, g E := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun E _ _ => hg0 E
    _ = dec.failProb w := (sum_filter ..).symm

omit [DecidableEq ι] in
/-- **Minimum-weight decoding fails on half a logical operator**: if fewer than half the distance
many faults `c` complete the fault path `f` to a logical operator, the decoder fails on `f`. -/
theorem IsMinWeight.fails_of_half (hmin : dec.IsMinWeight) {N : ℕ} (hd : P.DistGE N) {f c : ι → F2}
    (hlog : P.IsLogical (f + c)) (hc : 2 * hammingNorm c < N) : dec.Fails f := by
  refine hmin.1.fails_iff.2 fun hL => ?_
  set g := dec.decode (P.H *ᵥ f)
  have hsum : f + c + (f + g) = c + g := by
    rw [add_add_add_comm, F2.vec_add_self, zero_add]
  have hHc : P.H *ᵥ c = P.H *ᵥ f := by
    have h := hlog.1
    rwa [mulVec_add, F2.vec_add_eq_zero_iff, eq_comm] at h
  have h1 := hd (c + g) ⟨by rw [mulVec_add, hHc, hmin.1 f, F2.vec_add_self], by
    rw [← hsum, mulVec_add, hL, add_zero]; exact hlog.2⟩
  have h2 := hammingNorm_add_le c g
  have h3 : hammingNorm g ≤ hammingNorm c := hmin.2 f c hHc
  omega

end Decoder
