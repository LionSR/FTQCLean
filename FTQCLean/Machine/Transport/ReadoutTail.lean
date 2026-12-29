/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.ReadoutCost
import FTQCLean.Machine.Transport.MaskedTransfer

/-!
# An exponential readout converse for persistent storage

A complete syndrome run can succeed only if enough noncommuting pairs
survive every window. Each recorded bit buys at most one dimension of
the observable space. All hidden phase draws are integrated out.
-/

open Finset FlatCircuit Real Symp Module AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l σ r : List (Op A)} {ν : PhaseNoise A}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ η b : ℝ} {τ : Op A → ℕ}
  {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

local notation "Layers" => List (MaskedLayer A)
local notation "Space" => Submodule F2 (Symp A F2)

private theorem cut_score (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (d : ℕ)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) (L U R : Layers) :
    mix (L ++ U ++ R) (wordScore M g f a s F) ≤ 2 ^ d / 2 ^ C.numLogical +
      (b ^ (2 * (d + 1)))⁻¹ *
        pairWeight b (d + 1) (back U (back R (liftLabels f (dual C.hat)))) := by
  let V := liftLabels f (dual C.hat)
  let W := back U (back R V)
  have hb' := zero_lt_one.trans_le hb
  rcases le_or_gt (d + 1) (pairCount W) with h | h
  · refine (score_le_one (L ++ U ++ R) M g f a s F).trans
      (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [pairWeight, ite_eq_left h, ← div_eq_inv_mul, one_le_div (by positivity)]
    exact pow_le_pow_right₀ hb ((Nat.mul_le_mul_left 2 h).trans (twice_pairs_le W))
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (pairWeight_nonneg hb _ _))
  rw [le_div_iff₀' (by positivity)]
  refine (surviving_pairs _ hM g f a s F).trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [back_append, back_append]
  exact (back_pairs L W).trans (Nat.le_of_lt_succ h)

omit [DecidableEq δ] in
private theorem suffix_size (R : Layers) (f : δ ↪ A) (C : StabCode δ) :
    finrank F2 (back R (liftLabels f (dual C.hat))) ≤ Fintype.card A + C.numLogical := by
  refine (finrank_le_card_add_pairs _).trans (Nat.add_le_add_left ?_ _)
  exact (back_pairs _ _).trans ((pairs_lift _ _).trans_eq (pairCount_normalizer C))

/-- **Measurement count strong converse.** Choose a threshold `d + 1`
for the number of surviving logical pairs. The first term bounds the
score below threshold. The second bounds the probability of staying
above it, using only times and recorded bits inside the window `σ`. -/
theorem DephasesFor.readout_tail (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (d : ℕ)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) (params : Params) (c : Conf A)
    (l σ r : List (Op A)) :
    ν.average params c (l ++ σ ++ r) (wordScore M g f a s F) ≤
      2 ^ d / 2 ^ C.numLogical +
        b ^ (Fintype.card A + C.numLogical + readouts params c σ) / b ^ (2 * (d + 1)) *
          exp (-(1 - 1 / b) * ((σ.map τ).sum / T₂) * (d + 1 : ℕ)) := by
  have hb' := zero_lt_one.trans_le hb
  let c₀ := (2 : ℝ) ^ d / 2 ^ C.numLogical
  let β := (b ^ (2 * (d + 1)))⁻¹
  have hβ : 0 ≤ β := by unfold β; positivity
  rw [hν.disintegrate, sample_append]
  refine (ν.sample_le params c r hT _ (fun _ => _) ?_).trans_eq (ν.sample_const params c T₂ τ r _)
  intro R
  let V := back R (liftLabels f (dual C.hat))
  let G := fun L => pairWeight b (d + 1) (back L V)
  have hv : pairWeight b (d + 1) V ≤ b ^ (Fintype.card A + C.numLogical) := by
    rw [pairWeight]
    split
    · exact pow_le_pow_right₀ hb (suffix_size R f C)
    positivity
  rw [sample_append]
  refine (ν.sample_le params c σ hT _ (fun L => c₀ + β * G L) ?_).trans ?_
  · intro U
    refine (ν.sample_le params c l hT _ (fun _ => c₀ + β * G U) ?_).trans_eq
      (ν.sample_const params c T₂ τ l _)
    exact fun L => cut_score hM hb d g f a s F L U R
  rw [sample_affine]
  have ht := (ν.sample_weight hT hb (d + 1) params c τ σ V).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hβ)).trans_eq ?_
  rw [pow_add _ (Fintype.card A + C.numLogical)]
  unfold c₀ β
  ring

end AtomArray.Transport.PhaseNoise
