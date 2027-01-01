/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Protection
import FTQCLean.FT.Erasure.Line.Capacity

/-!
# Sparse-check strong converse for sliding erasures

For 2 ≤ w and 0 < 2wp ≤ 1 the unrestricted capacity is 2(1−p)^w−1.
Checks of weight s outside a sublinear exceptional region incur a
strict rate penalty p²(1−p)^w (1−(1−p)^w)^(s−1). This persists at
the sharp disjoint-pairing threshold.
-/

open Finset PatternLoss Real

namespace HazardLoss.Line

variable {n w s : ℕ} {p : ℝ} {S : StabCode (Fin n)} {κ : Type*}
  {M : κ → Pauli (Fin n)} {B : Finset (Fin n)}

/-- The gap holds for every fixed check weight, even at 2wp = 1. -/
theorem guardGain_pos (hw : 0 < w) (hp : 0 < p) (h : 2 * w * p ≤ 1) (s : ℕ) :
    0 < guardGain p 2 w w s := by
  have hq := sub_pos.2 (rates hw hp.le h).lt
  have hρ := sub_pos.2 (pow_lt_one₀ hq.le (sub_lt_self _ hp) hw.ne')
  unfold guardGain
  positivity

/-- The finite-size cost includes both the inhomogeneous loss
probabilities near the ends and the rank cost of ignoring those sites. -/
noncomputable def correction (p : ℝ) (w s e : ℕ) : ℝ :=
  2 * w * ((w : ℝ) - 1) * p + (2 * w + (e : ℝ)) * (2 + guardGain p 2 w w s)

/-- A finite leakage inequality for an arbitrary list of checks,
each acting on at most s sites outside B. -/
theorem meanLogical_ge (hM : S.IsGeneratedBy M)
    (hs : ∀ j, (Symp.support (M j).toSymp \ B).card ≤ s)
    (hw : 2 ≤ w) (hp : 0 < p) (h : 2 * w * p ≤ 1) :
    S.numLogical - (2 * (1 - p) ^ w - 1 - guardGain p 2 w w s) * n -
      correction p w s B.card ≤
        (1 + guardGain p 2 w w s / (2 * (1 - (1 - p) ^ w))) *
          meanLogical (lost (window n w)) S (faultWeight (fun _ => p)) := by
  let E := (interior n w)ᶜ ∪ B
  have hE : (interior n w)ᶜ ⊆ E := subset_union_left
  have hB : B ⊆ E := subset_union_right
  have hw' : 0 < w := by omega
  have hp' := (rates hw' hp.le h).lt
  obtain ⟨Q, _⟩ := paired n hw' hp.le h
  have hW (i) (hi : i ∈ Eᶜ) : i ∉ E ∧ (incident (window n w) i).card = w ∧
      ∃ G, G.card ≤ 2 ∧ Guards (window n w) E i G w := by
    have hi' : i ∈ interior n w :=
      Classical.byContradiction fun hh => (mem_compl.1 hi) (hE (mem_compl.2 hh))
    exact ⟨mem_compl.1 hi, card_incident_eq hi', guards hw hE hi'⟩
  have hs' (j) : (Symp.support (M j).toSymp \ E).card ≤ s :=
    (card_le_card (sdiff_subset_sdiff Subset.rfl hB)).trans (hs j)
  have ht := meanLogical_ge_guards hM hs' hp hp' hw' Q Eᶜ hW
  rw [Fintype.card_fin] at ht
  have he : (E.card : ℝ) ≤ 2 * w + B.card := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_ends_le n w) B.card)
  have hc : ((Eᶜ).card : ℝ) + E.card = n := by
    exact_mod_cast (card_compl_add_card E).trans (Fintype.card_fin n)
  have hd := guardGain_pos hw' hp h s
  unfold correction
  linarith only [ht, (boundary n w hp.le hp'.le).1, he,
    mul_le_mul_of_nonneg_right he hd.le, congrArg (· * guardGain p 2 w w s) hc]

/-- **Exponential loss of fidelity above the sparse-check ceiling.**
Any leakage density ε certified by the displayed finite inequality
works simultaneously for every trace-preserving decoder. -/
theorem fidelity_le (hM : S.IsGeneratedBy M)
    (hs : ∀ j, (Symp.support (M j).toSymp \ B).card ≤ s)
    (hw : 2 ≤ w) (hp : 0 < p) (h : 2 * w * p ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (2 * (1 - p) ^ w - 1 - guardGain p 2 w w s +
        (1 + guardGain p 2 w w s / (2 * (1 - (1 - p) ^ w))) * ε) * n +
          correction p w s B.card ≤ S.numLogical)
    {k : Type} [Fintype k] [DecidableEq k] (U : Encoder S.codeSpace k)
    {D : KrausFamily (Fin n → Option F2) k} (hD : D.IsTP) :
    fidelity (lost (window n w)) (faultWeight (fun _ => p))
      (KrausFamily.single U.toMatrix) D ≤ exp (-(n * ε ^ 2) / (8 * (p * w * w))) := by
  have hw' : 0 < w := by omega
  have hp' := (rates hw' hp.le h).lt
  have hq := sub_pos.2 hp'
  have hρ := sub_pos.2 (pow_lt_one₀ hq.le (sub_lt_self _ hp) hw'.ne')
  have hd := guardGain_pos hw' hp h s
  have hl : ε * Fintype.card (Fin n) ≤
      meanLogical (lost (window n w)) S (faultWeight (fun _ => p)) := by
    rw [Fintype.card_fin]
    refine le_of_mul_le_mul_left ?_
      (by positivity : 0 < 1 + guardGain p 2 w w s / (2 * (1 - (1 - p) ^ w)))
    linarith only [hgap, meanLogical_ge hM hs hw hp h]
  simpa only [Fintype.card_fin] using
    (bounded (window n w)).fidelity_le_of_density (fun _ => hp.le) (fun _ => hp'.le) U hD
      (cost_le _ hp.le (fun j => (card_window j).le) card_incident) hε hl

end HazardLoss.Line
