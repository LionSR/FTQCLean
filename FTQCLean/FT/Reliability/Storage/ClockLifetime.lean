/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.MeasuredClock

/-!
# Sharpness of the finite test for exact storage

For the channel of `MeasuredClock`, the total dimension is 2(d+1).
A qubit with input gauge dimension g survives exactly d+1−g rounds
with unitary controls, whenever 1 ≤ g ≤ d+1. In particular failure
can first occur at the last round of the finite test.

There is no assumption that the initial code respects the given
decomposition into a qubit and a clock, or that successive controls
coincide. A putative protocol through one more round would give a
noiseless qubit. The measurements at the last position and invariance
under the shift rule this out.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability.ExactMemory.MeasuredClock

variable {d g n : ℕ}

theorem shift_row {J : Type} (W : Matrix (Space d) J ℂ)
    (q : Bool) (t : Fin d) (x : J) :
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ shift d) * W) (q, t.succ) x = W (q, t.castSucc) x := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Fin.sum_univ_castSucc,
    shift_apply, shift_last, Finset.sum_ite_irrel]

/-- At every possible input size, correction must strictly increase
the gauge or fail. -/
theorem no_return (d g : ℕ) : ¬ Step Bool g (round d) g := by
  rintro ⟨hg, _, _, W, hw, hc, hr⟩
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  change Correctable (noise d) W at hc
  have hle : outputRank W (noise d) ≤ Fintype.card (Bool × Fin g) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hr.trans (Nat.mul_one _).le
  have ha (i : Option (Option Bool)) : GaugeAction W (raw d i) :=
    hc.gaugeAction hw (tp d) hle (raw_mem d none) (raw_mem d i)
  obtain ⟨B, hb⟩ := ha (some none)
  rw [raw] at hb
  have hz (q : Bool) (t : Time d) (x : Bool × Fin g) : W (q, t) x = 0 := by
    induction t using Fin.reverseInduction generalizing x with
    | last => exact GaugeAction.single_zero (ha (some (some q))) hw x
    | cast t ih =>
      rw [← shift_row W q t x, hb, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ih, zero_mul]
  have hzero : W = 0 := by
    ext ⟨q, t⟩ x
    exact hz q t x
  rw [hzero, Matrix.mul_zero] at hw
  exact zero_ne_one hw

/-- One step is optimal even among entangled encodings of the clock. -/
theorem advance_eq_succ (hg : 0 < g) (h : g ≤ d) :
    advance Bool g (round d) = g + 1 := by
  have s := step hg h
  refine le_antisymm s.advance_le (Nat.succ_le_of_lt ?_)
  by_contra! hle
  exact no_return d _ (s.minimum.restrict s.minimum.2.1.1 hle)

theorem capacity (d : ℕ) : Fintype.card (Space d) / Fintype.card Bool = d + 1 := by
  simp [Space, Time]

/-- The first failing time may be exactly the test horizon. -/
theorem lifetime (hg : 0 < g) :
    Protects Bool g (List.replicate n (round d)) ↔ g + n ≤ d + 1 := by
  rw [protects_iff, capacity]
  constructor
  · intro hs
    by_contra! hn
    have hf := hs.fits.le_capacity
    rw [capacity] at hf
    rw [← periods_singleton] at hs
    obtain ⟨m, _, _, hm⟩ := hs.returns hf hn
    exact no_return d m (returns_singleton_iff.mp hm)
  · intro h
    induction n generalizing g with
    | zero =>
      simp only [List.replicate_zero]
      exact stores_nil.mpr ⟨fits_of_embedding hg (enc_iso h), h⟩
    | succ n ih =>
      rw [List.replicate_succ, stores_cons]
      exact ⟨g + 1, step hg (by omega), ih (by omega) (by omega)⟩

end Reliability.ExactMemory.MeasuredClock
