/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.ProtectedVariation

/-!
# Two volume criteria for a protected gap

The ordinary Hamming criterion charges active input sites. The
weighted criterion charges their total load. At symmetric spread
the latter counts only the data sites, with arbitrary workspace.
-/

open Matrix Finset Real

namespace QCode

/-- A sufficient volume condition for an input gap of `g`. The
weighted case uses the inverse of normalized influence counts. -/
inductive VolumeGap (ι η X : Type*) [Fintype ι] [Fintype η] [Fintype X]
    (s t K : ℕ) : ℝ → Prop where
  | ball {ℓ : ℕ} (hk : hammingBallCard (Fintype.card X) (activeWidth ι η t) ℓ < K) :
      VolumeGap ι η X s t K (ℓ + 1 : ℝ)
  | weighted {g μ : ℝ} (hg : 0 < g) (hμ : 1 ≤ μ)
      (hk : exp (μ * g + (Fintype.card X - 1 : ℝ) * exp (-μ) * (t * Fintype.card ι / (s : ℝ)))
        ≤ K) : VolumeGap ι η X s t K g

variable {ι η X : Type*} [Fintype ι] [Fintype η] [Fintype X] {g : ℝ} {s t δ K : ℕ}

theorem VolumeGap.pos (hg : VolumeGap ι η X s t K g) : 0 < g := by
  cases hg with
  | ball => positivity
  | weighted hg => exact hg

private theorem normalized_sum_le {A : Type*} [Fintype A] {l : ℕ} {d : A → ℕ}
    (h : ∑ i, d i ≤ t * (l * δ)) :
    ∑ i, ((d i : ℝ) / ↑(s * δ)) ≤ t * l / (s : ℝ) := by
  rw [← sum_div, ← Nat.cast_sum]
  by_cases he : s * δ = 0
  · rw [he, Nat.cast_zero, div_zero]
    positivity
  have hs : 0 < s := Nat.pos_of_ne_zero fun hz => he (by simp [hz])
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero he) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right s h).trans_eq (by ring :
    t * (l * δ) * s = t * l * (s * δ))

variable [DecidableEq ι] [DecidableEq η] [DecidableEq X] [Nonempty X]
    {Q : QCode (ι → X)} {U : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}

/-- **The load budget pays for the volume.** Choose a cost for
each input disagreement so that the gap holds and multiplying
the cost by the number of affected checks still costs at most `sδ`. -/
theorem Protects.exists_input_gap (hp : Q.Protects s K) (h : Spread U s t)
    (hg : VolumeGap ι η X s t K g) (d : ι ⊕ η → ℕ)
    (hd : ∀ i, d i ≤ s * δ) (hsum : ∑ i, d i ≤ t * (Fintype.card ι * δ)) :
    ∃ c : ι ⊕ η → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i * d i ≤ ↑(s * δ)) ∧
      (Q.withWorkspace η).InputGap U g c := by
  cases hg with
  | ball hk =>
    exact ⟨fun _ => 1, fun _ => zero_le_one, fun i => (one_mul _).le.trans (Nat.cast_le.2 (hd i)),
      hp.workspace_gap h hk⟩
  | @weighted g μ hg hμ hk =>
    let p (i) := (d i : ℝ) / ↑(s * δ)
    have hn (i) : 0 ≤ p i := by unfold p; positivity
    have hl (i) : p i ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (hd i)) (by positivity)
    obtain ⟨c, hc, ht, hb⟩ := weightedHammingDist.exists_cost X hn hl hg hμ
    refine ⟨c, hc, fun i => ?_, ?_⟩
    · by_cases he : s * δ = 0
      · have hi := (hd i).trans_eq he
        simp [Nat.eq_zero_of_le_zero hi, he]
      have hh := ht i
      rw [show p i = _ from rfl, ← mul_div_assoc,
        div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero he), one_mul] at hh
      exact hh
    refine hp.withWorkspace.weighted_energy h
      (commute_dataOp_compress (fun E he _ hB => hB E he)) fun x => ?_
    have hq : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
    have hv : exp (μ * g + (Fintype.card X - 1 : ℝ) * exp (-μ) * ∑ i, p i) ≤ K := by
      refine le_trans (exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left
        (normalized_sum_le hsum) (mul_nonneg (sub_nonneg.2 hq) (exp_pos _).le)) _)) hk
    exact_mod_cast (hb x).trans_le hv

end QCode
