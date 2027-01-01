/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Distillation.Teleport
import FTQCLean.Codes.Quantum.Distillation.Hilbert

/-!
# The 15-to-1 round as a lattice-surgery program

Protocol 13.2 in the form used by Protocol 17.7. The program is the `RoundLayout` with `n = 4`:
the fifteen qubits of the punctured Reed–Muller code are the parities `c + x · a` of a register
`(c, a)` prepared in `|+⟩`, for the fifteen nonzero `x ∈ F₂⁴`. The transversal `T†` is applied
by teleporting fifteen input states `|T⟩` onto these parities (`teleport_diag`); when the
teleportation of `|T⟩` onto `x` calls for the correction `S`, a state `|Y⟩` is teleported onto
`x` as well, its own correction `S² = Z` going to the Pauli frame. Measuring `a` in the `X`
basis leaves `T |+⟩ = |T⟩` on `c`, and the round accepts when the measured `X` checks vanish
after the frame. The inputs are fifteen `|T⟩` and fifteen `|Y⟩`: an input that is bad acts as an
arbitrary diagonal operator on its code qubit, so two bad inputs are errors on at most two code
qubits, which the `X` checks detect.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 13.3 (Protocol 13.2) and Section 17.3.5 (Protocol 17.7).
-/

namespace SurfaceComputation

/-- The inputs of the 15-to-1 round: fifteen states `|T⟩` and fifteen states `|Y⟩`. -/
abbrev In15 : Type := Fin 15 ⊕ Fin 15

/-- The targets of the inputs of the 15-to-1 round. -/
noncomputable def vin15 : In15 → F2 → ℂ :=
  Sum.elim (fun _ => PrepState.magicT.vec) fun _ => PrepState.stateY.vec

open LogicalCompile

/-- The amplitudes of `|T⟩`: `|T⟩ = R_{π/8} |+⟩`. -/
theorem magicT_vec_apply (z : F2) :
    PrepState.magicT.vec z = MagicRealize.rf (Real.pi / 8) z * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
  GateTeleportation.magicStateT_apply z

/-- The fifteen nonzero vectors of `F₂⁴`, the positions of the 15-qubit code. -/
noncomputable def pos15 : Fin 15 ≃ {x : Fin 4 → F2 // x ≠ 0} :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm

/-- The layout of the 15-to-1 round: the fifteen `|T⟩` first, then the fifteen `|Y⟩`, the
`i`-th of each teleported onto the position `pos15 i`. -/
noncomputable def layout15 : RoundLayout In15 where
  n := 4
  K := 15 + 15
  e := finSumFinEquiv.symm
  pos := Sum.elim pos15 pos15

/-- The guards of the 15-to-1 round: every `|T⟩` is teleported, and the `i`-th `|Y⟩` exactly
when the correction bit of the `i`-th `|T⟩` vanishes. -/
noncomputable def guard15 : In15 → (ℕ → F2) → Bool :=
  Sum.elim (fun _ _ => true) fun i r => decide (layout15.delta (.inl i) r = 0)

/-- **The 15-to-1 round is a lattice-surgery program**: a logical round with fifteen `|T⟩` and
fifteen `|Y⟩` inputs delivering `|T⟩`. The proof defines the program explicitly. -/
theorem nonempty_round15 : Nonempty (LogicalRound In15 vin15 PrepState.magicT.vec) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  refine layout15.nonempty_logicalRound guard15 (fun k r r' hr => ?_) (θ := Real.pi / 8)
    (by change Real.pi / 8 * 2 ^ 4 = 2 * Real.pi; ring) ((Real.sqrt 2 : ℝ) : ℂ) (fun y => ?_)
    (fun x r => (layout15.delta (.inl (pos15.symm x)) r + 1) *
      (layout15.delta (.inr (pos15.symm x)) r + 1)) fun x r w hw => ?_
  · induction k using Fin.addCases with
    | left i =>
      rw [show layout15.e (Fin.castAdd 15 i) = .inl i from finSumFinEquiv_symm_apply_castAdd i]
      rfl
    | right i =>
      have he : layout15.e (Fin.natAdd 15 i) = .inr i := finSumFinEquiv_symm_apply_natAdd i
      have hs : (layout15.e.symm (.inl i) : ℕ) = i := rfl
      rw [he]
      simp only [guard15, Sum.elim_inr]
      rw [layout15.delta_congr (.inl i) fun s hs' => hr s (lt_of_lt_of_le hs' ?_)]
      simp only [RoundLayout.off, hs, Fin.val_natAdd]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rw [magicT_vec_apply]
    field_simp
  · set i := pos15.symm x
    obtain ⟨cT, hT⟩ := hw (.inl i) (pos15.apply_symm_apply x)
    obtain ⟨cY, hY⟩ := hw (.inr i) (pos15.apply_symm_apply x)
    have hfil : Finset.univ.filter (fun j => layout15.pos j = x) = {.inl i, .inr i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases j with
      | inl a =>
        simp only [Sum.inl.injEq, reduceCtorEq, or_false]
        exact pos15.eq_symm_apply.symm
      | inr a =>
        simp only [Sum.inr.injEq, reduceCtorEq, false_or]
        exact pos15.eq_symm_apply.symm
    simp only [RoundLayout.posFactor, hfil,
      Finset.prod_pair (Sum.inl_ne_inr : (Sum.inl i : In15) ≠ .inr i)]
    simp only [guard15, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, hT, hY, Pi.smul_apply,
      smul_eq_mul, vin15, magicT_vec_apply, stateY_vec_apply]
    set s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    rcases F2.eq_zero_or_eq_one (layout15.delta (.inl i) r) with h0 | h1
    · set dY := layout15.delta (.inr i) r
      set E := if dY = 1 then 1 else Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
      refine ⟨cT * s * cY * s * E, fun y => ?_⟩
      have hc := rf_tdg_corr y dY
      rw [add_comm y dY] at hc
      simp only [h0, decide_true, ↓reduceIte, zero_add, one_mul]
      linear_combination (F2.sign ℂ ((dY + 1) * y) * cT * cY * s * s) * hc +
        (cT * cY * s * s * E * MagicRealize.rf (-(Real.pi / 8)) y) *
          F2.sign_mul_self (R := ℂ) ((dY + 1) * y)
    · refine ⟨cT * s, fun y => ?_⟩
      simp only [h1, show (1 : F2) + 1 = 0 from rfl, zero_mul, F2.sign_zero, one_mul,
        show ((1 : F2) = 0) ↔ False from by decide, decide_false, Bool.false_eq_true,
        ↓reduceIte, mul_one, add_comm (1 : F2) y, rf_add_one]
      ring

end SurfaceComputation
