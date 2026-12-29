/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.WireLaw
import FTQCLean.Machine.Transport.MaskedTransfer

/-!
# An interaction-sensitive bound at every temporal cut

For each atom, add its charged time since the previous interaction
to the time remaining before its next interaction. The probability
generating function of uninterrupted atoms bounds the reference score,
even with arbitrary local operations from the machine instruction set,
an unlimited number of classical bits, and a free terminal Pauli frame.
-/

open Finset Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l r : List (Op A)} {ν : PhaseNoise A}
  {M : B → Pauli δ} {C : StabCode δ} {T₂ η b : ℝ} {τ : Op A → ℕ}

private theorem change_base {ℓ k : ℕ} {x : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2)
    (hx : x ≤ 1) (h : 2 ^ k * x ≤ 2 ^ ℓ) : b ^ k * x ≤ b ^ ℓ := by
  have hp := zero_lt_one.trans_le hb
  rcases le_total k ℓ with hle | hle
  · exact (mul_le_of_le_one_right (by positivity) hx).trans (pow_le_pow_right₀ hb hle)
  rcases le_total x 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_assoc] at h ⊢
  apply mul_le_of_le_one_right (by positivity)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hb' _) hn).trans
    (le_of_mul_le_mul_left (by rwa [mul_one]) (by positivity : (0 : ℝ) < 2 ^ ℓ))

private theorem sample_scale (ν : PhaseNoise A) (params : Params) (c : Conf A)
    (T₂ : ℝ) (τ : Op A → ℕ) (σ : List (Op A)) (a : ℝ) (G : List (MaskedLayer A) → ℝ) :
    a * ν.sample params c T₂ τ σ G = ν.sample params c T₂ τ σ (fun L => a * G L) := by
  simpa only [zero_add] using (ν.sample_affine params c T₂ τ σ 0 a G).symm

/-- **Coherence between interactions.** This cut bound applies at
arbitrary points of a fixed schedule. Neither the count of local gates
nor their commutation with the phase noise enters the bound. -/
theorem DephasesFor.wire_score (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (hb' : b ≤ 2)
    (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (params : Params) (c : Conf A) (l r : List (Op A)) :
    b ^ C.numLogical * ν.average params c (l ++ r) (wordScore M g f a s F) ≤
      ∏ i, (1 + (b - 1) * exp (-((elapsed coupled τ l i + remaining coupled τ r i : ℕ) /
        T₂))) := by
  rw [← ν.wire_moment params c T₂ τ l r b, hν.disintegrate, sample_append, sample_scale]
  refine ν.sample_le params c r hT _ _ fun R => ?_
  rw [sample_scale]
  refine ν.sample_le params c l hT _ _ fun L => ?_
  refine change_base hb hb' (score_le_one _ M g f a s F) ?_
  exact (surviving_pairs _ hM g f a s F).trans
    (pow_le_pow_right₀ (by norm_num) (pairs_le_intact L R _))

/-- Additive form of the interaction cut test. -/
theorem DephasesFor.wire_log (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M) (hb : 1 ≤ b) (hb' : b ≤ 2) (hη : 0 < η)
    {g f : δ ↪ A} {a : A → F2}
    {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}
    (hs : η ≤ ν.average params c (l ++ r) (wordScore M g f a s F)) :
    C.numLogical * log b + log η ≤ ∑ i,
      log (1 + (b - 1) * exp (-((elapsed coupled τ l i + remaining coupled τ r i : ℕ) /
        T₂))) := by
  have hp := zero_lt_one.trans_le hb
  have h₀ := sub_nonneg.mpr hb
  have h := (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ b ^ C.numLogical)).trans
    (hν.wire_score hT hM hb hb' g f a s F params c l r)
  have ht := log_le_log (by positivity) h
  rw [log_mul (by positivity) hη.ne', log_pow, log_prod (fun _ _ => by positivity)] at ht
  exact ht

end AtomArray.Transport.PhaseNoise
