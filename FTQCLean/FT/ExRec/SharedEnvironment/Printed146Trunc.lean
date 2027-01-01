/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Env146Order

/-!
# Theorem 14.6 with the rates of truncated extended rectangles and one shared environment

When the rate of a location `L` of `C` is the sum over the minimal sets malignant for the
extended rectangle of `L` as truncated by Procedure 14.1, a set with more than `t` faults in a
trailing error correction does not count (the next extended rectangle is bad and the error
correction is cut; `SegLevel.EMalAt.card_filter_ec_le`). For the run of `Env146Order` taken as
a noise with rate `1` on its five faults and `0` elsewhere, the locations `u` and `x` then have
rate `0`, so the noise on `C` is a mixture of realizations with faults at `w` (step `s`, on
`c`) and `v` (step `s + 1`, on `b`) only. Each of them leaves `c` and `d` independent
(`Env146.sum_readout_local`), hence so does the mixture, and the run is not reproduced:
`Env146.mixture_readout_ne_ftState`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Procedure 14.1, Theorem 14.6.
-/

open Finset

namespace Env146

/-- **A mixture of realizations with block-local faults in the order of `C` does not reproduce
the run of `FT(C)`** (Theorem 14.6 with the rates of truncated extended rectangles and one
shared environment). The hypothesis on each state `ρ j`, with its own environment, is the
conclusion of `Env146.sum_readout_local`. -/
theorem mixture_readout_ne_ftState {J : Type} [Fintype J] (q : J → ℝ) {R : J → Type}
    [∀ j, Fintype (R j)] (ρ : ∀ j, Matrix (Reg (R j)) (Reg (R j)) ℂ)
    (h : ∀ j c, ∑ b, readout (ρ j) (b, c, 0) = ∑ b, readout (ρ j) (b, c, 1)) :
    (fun o => ∑ j, q j * readout (ρ j) o) ≠ readout ftState := by
  intro hr
  have h0 : ∑ b, ∑ j, q j * readout (ρ j) (b, 0, 0) =
      ∑ b, ∑ j, q j * readout (ρ j) (b, 0, 1) := by
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin 2)))]
    simp_rw [← mul_sum, h]
  have h1 := fun o => congrFun hr o
  simp only [h1] at h0
  norm_num [readout_ftState, Fin.sum_univ_two] at h0

end Env146
