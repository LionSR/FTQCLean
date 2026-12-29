/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ErrorProbability
import FTQCLean.Machine.Transport.HiddenChecks
import FTQCLean.Stabilizer.SyndromeVolume

/-!
# Coherent Pauli balls under hidden dephasings

An output may be accepted anywhere in the span of code states with up to
`r` arbitrary errors. For a fixed mask pattern, restrict all such errors
to the support of the jointly fair checks. The ambient number of atoms
and the number of redundant checks disappear from the volume bound.
-/

open Finset Module Pauli KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {C : StabCode δ} {G : B → Pauli δ} {w : ℕ}

/-- Probability of passing the coherent `r`-filter after correction. -/
noncomputable def errorTest (C : StabCode δ) (r : ℕ) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (m : FlatCircuit A) : ℝ :=
  (corrected m g f a F).errorProbability C r x

namespace MaskedLayer

/-- **Finite ball bound.** An independent bit missing at the output costs a
factor two. Every allowed error can act anywhere on the data register. -/
theorem error_ball (L : List (MaskedLayer A)) (hG : C.IsGeneratedBy G)
    (hw : ∀ i, (G i).support.card ≤ w)
    (r : ℕ) (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2) :
    let t := C.rank - finrank F2 (checks L f C)
    2 ^ t * mix L (errorTest C r g f a F x) ≤
      hammingBallCard 4 (min (Fintype.card δ) (w * t)) r := by
  classical
  obtain ⟨I, hI⟩ := hG.exists_basis_subset
  let H : I → Pauli δ := fun i => G i
  have hH : C.IsGeneratedBy H := hI.isGeneratedBy
  intro t
  obtain ⟨J, hc, hf⟩ := fair_subset L f hH
  have ht : t = J.card := by unfold t; omega
  let M (j : J) := H j
  let S := errorSyndromes M r
  let P (s : S) (m : FlatCircuit A) := (corrected m g f a F).syndromeLaw M x s.val
  have hp : mix L (errorTest C r g f a F x) ≤ mix L (fun m => ∑ s, P s m) := by
    refine mix_le _ _ _ fun m _ => ?_
    have h := (corrected m g f a F).errorProbability_le hH r x J
    rw [← sum_attach S] at h
    exact h
  rw [ht]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 ^ #J)).trans ?_
  rw [mix_sum, mul_sum]
  calc
    _ = ∑ _s : S, (1 : ℝ) := sum_congr rfl fun s _ => hf g a F x s.val
    _ = S.card := by simp
    _ ≤ _ := by
      have hl := card_errorSyndromes_le_of_weight (G := M) (w := w) (fun j => hw j.val) r
      rw [Fintype.card_coe] at hl
      exact_mod_cast hl

end MaskedLayer

end AtomArray.Transport
