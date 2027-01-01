/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Distillation.Teleport

/-!
# The 7-to-1 round for `|Y⟩` as a lattice-surgery program

Protocol 17.7 distills `|Y⟩ = (|0⟩ + i |1⟩) / √2` with the 7-qubit code, which is CSS, so that
only CNOTs, resets to `|0⟩` and `|+⟩` and measurements of `X` and `Z` are needed. The program is
the `RoundLayout` with `n = 3`: the seven code qubits are the parities `c + x · a` of a register
`(c, a)` prepared in `|+⟩`, for the seven nonzero `x ∈ F₂³`; the transversal `S†` is applied by
teleporting the seven input states `|Y⟩` onto these parities (`teleport_diag`; the correction
`S² = Z` goes to the Pauli frame); measuring `a` in the `X` basis leaves `S |+⟩ = |Y⟩` on `c`,
and the round accepts when the measured `X` checks vanish after the frame. A bad input acts as
a diagonal operator, a combination of `I` and `Z`, on its code qubit, and `Z` errors of weight
at most two are detected by the distance-3 code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7).
-/

namespace SurfaceComputation

open LogicalCompile

/-- The correction of a teleported `S†`: `R_{π/4}` read at `d + y` is `R_{-π/4}` up to
`Z^{d + 1}` and a phase. -/
theorem rf_y_corr (y d : F2) :
    MagicRealize.rf (Real.pi / 4) (d + y) =
      (if d = 1 then 1 else Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) *
        (F2.sign ℂ ((d + 1) * y) * MagicRealize.rf (-(Real.pi / 4)) y) := by
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp only [rf_eq, F2.sign_eq_ite, show (1 : F2) + 1 = 0 from rfl, add_zero, zero_add, mul_zero,
      mul_one,
      one_mul, ↓reduceIte, one_ne_zero, zero_ne_one, neg_mul, neg_exp',
      MagicRealize.exp_mul_exp] <;>
    congr 2 <;> push_cast <;> ring

/-- The seven nonzero vectors of `F₂³`, the positions of the 7-qubit code. -/
noncomputable def pos7 : Fin 7 ≃ {x : Fin 3 → F2 // x ≠ 0} :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm

/-- The layout of the 7-to-1 round: the input `j` is teleported onto the position `pos7 j` of
the 7-qubit code, in the order of `Fin 7`. -/
noncomputable def layout7 : RoundLayout (Fin 7) := ⟨3, 7, Equiv.refl _, pos7⟩

/-- **The 7-to-1 round is a lattice-surgery program**: a logical round with seven `|Y⟩` inputs
delivering `|Y⟩`. The proof defines the program explicitly. -/
theorem nonempty_round7 :
    Nonempty (LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  refine layout7.nonempty_logicalRound (fun _ _ => true) (fun _ _ _ _ => rfl) (θ := Real.pi / 4)
    (by change Real.pi / 4 * 2 ^ 3 = 2 * Real.pi; ring) ((Real.sqrt 2 : ℝ) : ℂ) (fun y => ?_)
    (fun x r => layout7.delta (pos7.symm x) r + 1) fun x r w hw => ?_
  · rw [stateY_vec_apply]
    field_simp
  · obtain ⟨c, hc⟩ := hw (pos7.symm x) (pos7.apply_symm_apply x)
    have hfil : Finset.univ.filter (fun j => layout7.pos j = x) = {pos7.symm x} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact pos7.eq_symm_apply.symm
    set d := layout7.delta (pos7.symm x) r
    set E := if d = 1 then 1 else Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
    refine ⟨c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * E, fun y => ?_⟩
    simp only [RoundLayout.posFactor, hfil, Finset.prod_singleton, ↓reduceIte, hc,
      Pi.smul_apply, smul_eq_mul, stateY_vec_apply, rf_y_corr y]
    linear_combination (c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * E * MagicRealize.rf (-(Real.pi / 4)) y) *
      F2.sign_mul_self (R := ℂ) ((d + 1) * y)

end SurfaceComputation
