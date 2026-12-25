/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExclusiveDecoderLower

/-!
# Decoder-independent lower bounds at a tie

`ExclusivePairs.le_tvDist_mixedLaw_exclusive` pairs the choices with `k` mechanisms of `G`
switched on with those with `|G| - k`, for `|G| < 2k`. At a tie `|G| = 2k` the flip maps the
choices with `k` mechanisms of `G` to themselves; every decoder still fails on one choice of each
pair, so it fails with at least half the weight: the decoded law is at least
`C(2k, k) r^k (1 - p)^k / 2` away from the ideal outcome. For an even distance `d = 2k` this
gives the exponent `d/2`, which the sharp cluster bound matches.

## Main results

* `ExclusivePairs.le_tvDist_mixedLaw_exclusive_tie`: the lower bound for outcome maps at a tie.
* `MinWeightConverse.le_tvDist_mixedDecodedOutLaw_exclusive_tie`: the lower bound for every
  decoder at a tie.
-/

open Finset Matrix ComposableFT MinWeightConverse

namespace ExclusivePairs

variable {Loc Site : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Site] [DecidableEq Site]
variable {σ : Loc → Site}

/-- **Decoder-independent lower bound under exclusive noise at a tie.** Let `G` be a set of
`2k` mechanisms at distinct sites such that, for every fault path `E`, the outcome `y` is wrong on
`E` or on `E ∆ G`. Under exclusive noise with rate `r ≤ 1` per mechanism and total rate at most
`p ≤ 1` per site, the law of the outcome is at least `C(2k, k) r^k (1 - p)^k / 2` away from the
point mass at the ideal outcome `x₀`. -/
theorem le_tvDist_mixedLaw_exclusive_tie {Out : Type*} [Fintype Out] [DecidableEq Out]
    (y : Finset Loc → Option Out) (x₀ : Option Out) {G : Finset Loc} (hG : Set.InjOn σ G)
    (hy : ∀ E, y E ≠ x₀ ∨ y (symmDiff E G) ≠ x₀) {k : ℕ} (hk : G.card = 2 * k) {r p : ℝ}
    (hr0 : 0 ≤ r) (hp1 : p ≤ 1) (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) / 2 ≤
      statDist (mixedLaw (exclusiveWeight σ fun _ => r) fun E => PostSelect.dirac (y E))
      (PostSelect.dirac x₀) := by
  have hq1 : ∀ s, ∑ l with σ l = s, r ≤ 1 := fun s => (hq s).trans hp1
  have hls := isLocalStochastic_exclusiveWeight (σ := σ) (q := fun _ => r) (fun _ => hr0) hq1
  refine le_trans ?_ (le_tvDist_mixedLaw_delta hls.nonneg hls.sum_eq_one y x₀
    (univ.filter fun E => y E ≠ x₀) fun E hE => (mem_filter.1 hE).2)
  rw [sum_exclusiveWeight (fun E => y E ≠ x₀)]
  set P : (Site → Option Loc) → ℝ := fun c => ∏ s, siteProb σ (fun _ => r) s (c s) with hPdef
  set f : (Site → Option Loc) → ℝ := fun c => if y (choicePath σ c) ≠ x₀ then P c else 0
  set A := univ.filter (fun c : Site → Option Loc =>
    (∀ g ∈ G, c (σ g) = none ∨ c (σ g) = some g) ∧ (onSet σ G c).card = k)
  have hP0 : ∀ c, 0 ≤ P c := fun c => prod_nonneg fun s _ => siteProb_nonneg (fun _ => hr0) hq1 s _
  have hf0 : ∀ c, 0 ≤ f c := fun c => by
    simp only [f]
    split_ifs
    · exact hP0 c
    · exact le_rfl
  have hlowP : ∀ c ∈ A, r ^ k * (1 - p) ^ k * offProd σ r G c ≤ P c ∧
      r ^ k * (1 - p) ^ k * offProd σ r G c ≤ P (toggle σ G c) := by
    intro c hc
    obtain ⟨hcol, hcard⟩ := (mem_filter.1 hc).2
    have hoff := offProd_nonneg hr0 hq1 G c
    refine ⟨?_, ?_⟩
    · simp only [P]
      rw [prod_siteProb_eq hG]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_prod_col hr0 hp1 hq hcol)) hoff
      rw [hcard, show G.card - k = k by omega]
    · simp only [P]
      rw [prod_siteProb_eq hG, offProd_toggle]
      refine mul_le_mul_of_nonneg_right
        (le_trans ?_ (le_prod_col hr0 hp1 hq (isCol_toggle hG c))) hoff
      rw [onSet_toggle hG hcol, card_sdiff_of_subset (onSet_subset G c), hcard,
        show G.card - (G.card - k) = k by omega, show G.card - k = k by omega]
  have hmaps : ∀ c ∈ A, toggle σ G c ∈ A := by
    intro c hc
    obtain ⟨hcol, hcard⟩ := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨mem_univ _, isCol_toggle hG c, ?_⟩
    rw [onSet_toggle hG hcol, card_sdiff_of_subset (onSet_subset G c), hcard]
    omega
  have hswap : ∑ c ∈ A, f (toggle σ G c) = ∑ c ∈ A, f c :=
    sum_nbij' (toggle σ G) (toggle σ G) hmaps hmaps
      (fun c hc => toggle_toggle (mem_filter.1 hc).2.1)
      (fun c hc => toggle_toggle (mem_filter.1 hc).2.1) fun _ _ => rfl
  have hmain : (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) ≤ 2 * ∑ c ∈ A, f c :=
    calc (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k)
        = ∑ c ∈ A, r ^ k * (1 - p) ^ k * offProd σ r G c := by
          rw [← mul_sum, sum_offProd_eq_choose hG k]; ring
      _ ≤ ∑ c ∈ A, (f c + f (toggle σ G c)) := by
          refine sum_le_sum fun c hc => ?_
          obtain ⟨hl1, hl2⟩ := hlowP c hc
          have hcol := (mem_filter.1 hc).2.1
          rcases hy (choicePath σ c) with h | h
          · have : f c = P c := by simp only [f, h, ne_eq, not_false_eq_true, ↓reduceIte]
            linarith [hf0 (toggle σ G c)]
          · rw [← choicePath_toggle hG hcol] at h
            have : f (toggle σ G c) = P (toggle σ G c) := by
              simp only [f, h, ne_eq, not_false_eq_true, ↓reduceIte]
            linarith [hf0 c]
      _ = 2 * ∑ c ∈ A, f c := by rw [sum_add_distrib, hswap]; ring
  calc (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) / 2 ≤ ∑ c ∈ A, f c := by linarith
    _ ≤ ∑ c, f c := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hf0 c
    _ = _ := by
        refine sum_congr rfl fun c _ => ?_
        simp only [f, ne_eq, ite_not]

end ExclusivePairs

namespace MinWeightConverse

/-- **The lower bound for every decoder at a tie.** Let `G` be a nontrivial logical of the
detector error model with `2k` mechanisms at distinct sites, and let the clean detectors and
observables be deterministic. Under exclusive noise with rate `r` per mechanism and total rate at
most `p ≤ 1` per site, every decoder is at least `C(2k, k) r^k (1 - p)^k / 2` away from the ideal
outcome. -/
theorem le_tvDist_mixedDecodedOutLaw_exclusive_tie {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {Site : Type*} [Fintype Site] [DecidableEq Site] {σ : Λ.Mech → Site} {G : Finset Λ.Mech}
    (hG : Set.InjOn σ G) (hlog : (dem c δ Λ).IsLogical (F2.indicator G)) {k : ℕ}
    (hk : G.card = 2 * k) {r p : ℝ} (hr0 : 0 ≤ r) (hp1 : p ≤ 1)
    (hq : ∀ s, ∑ l with σ l = s, r ≤ p) :
    (G.card.choose k : ℝ) * (r ^ k * (1 - p) ^ k) / 2 ≤
      statDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ (exclusiveWeight σ fun _ => r))
        (liftIdeal (PostSelect.dirac o₀)) := by
  rw [liftIdeal_delta]
  have hfun : (fun E : Finset Λ.Mech => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E)) =
      fun E => PostSelect.dirac (decodeDetObs (dem c δ Λ) dec d₀
        (d₀ + (dem c δ Λ).H *ᵥ F2.indicator E, o₀ + (dem c δ Λ).L *ᵥ F2.indicator E)) :=
    funext fun E => decodedOutLaw_eq_delta_of_det c δ Λ dec ρ d₀ o₀ hdet _
  unfold mixedDecodedOutLaw
  rw [hfun]
  refine ExclusivePairs.le_tvDist_mixedLaw_exclusive_tie _ _ hG (fun E => ?_) hk hr0 hp1 hq
  refine decodeDetObs_ne_or_ne _ dec d₀ o₀ ?_
  have key : F2.indicator E + F2.indicator (symmDiff E G) = F2.indicator G := by
    rw [F2.indicator_symmDiff]
    funext x
    simp only [Pi.add_apply]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [key]
  exact hlog

end MinWeightConverse
