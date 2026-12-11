/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.IdealTail
import FTQCSkel.FT.Universal.ResetState
import FTQCSkel.FT.Universal.Translate

/-!
# The logical level: noise with two rates on the program of a distilled circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.4 and 13.5
(distillation of magic states prepared by noisy injections) and eq. (14.59).

On the program of a consumer circuit fed by distillation factories, noise of rate `q` at the
preparations of the raw magic states and of rate `δ` at every other location gives an outcome
distribution within `N δ + √X + X / 2` of the ideal law of the consumer on perfect magic states,
`N` the number of locations and `X = |R| 105 ^ (2 ^ r - 1) q ^ (2 ^ r)` the bound of `r` rounds
of distillation. The faults outside the injections are removed by a union bound; the faulty
injections leave raw magic states entangled with the environment, which the distillation
analysis `QEnt.comp_statDist_le_mix` covers.

## Main statements

* `FProg.injKind_prog_iff`: the injections of the program are the resets of its magic qubits.
* `FProg.exists_out_eq_adaptLaw`: a realization with faults at injections only.
* `FProg.wgt_eq_zero_of_facT`: a leaf in `|T⟩` has no weight out of `|T⟩`.
* `FProg.statDist_prog_comp_le`: the bound.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower

variable {Out : Type}

-- SKEL unit=g10.cp_logical_bridge size=M route=kindOfList on resetKs ++ body; idxOf in toList
/-- **The injections of the program** are the resets of the qubits of `J`. -/
theorem injKind_prog_iff (B : FCircuit Out) (J : Finset B.C.Q)
    (j : Fin ((progKs B J).length + 2)) :
    (prog B J).injKind j = true ↔ ∃ q ∈ J, (j : ℕ) = resetLoc (Sum.inl q : UQ B) := by
  sorry

-- SKEL unit=g10.cp_logical_bridge size=M route=out_ofList_of_tail, exists_resetState, body law
/-- **A realization of the program whose faults are all at injections** has the outcome
distribution of the circuit on a mixture of vectors of total weight `1`, with every qubit
outside `J` in `|0⟩` and every qubit of `J` whose injection is not faulty in the magic state. -/
theorem exists_out_eq_adaptLaw [DecidableEq Out] (B : FCircuit Out) (hB : Plain B)
    (J : Finset B.C.Q) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin ((progKs B J).length + 2))}
    (r : (prog B J).circuit.ViewLocalRealization (prog B J).layout.blk Eb F)
    (hF : ∀ j ∈ F, (prog B J).injKind j = true) :
    ∃ (n : ℕ) (ψ : Fin n → (B.C.Q → F2) → ℂ),
      r.toViewRealization.out = B.adaptLaw (∑ k, vecMulVec (ψ k) (star (ψ k))) ∧
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 ∧
      (∀ q ∉ J, ∀ k, ZeroAt (ψ k) q) ∧
      ∀ q ∈ J, (∀ j ∈ F, (j : ℕ) ≠ resetLoc (Sum.inl q : UQ B)) → ∀ k, FacT (ψ k) q := by
  sorry

-- SKEL unit=g10.cp_logical_bridge size=M route=v = t(τ (ℓ y)) u; tBasis_orth_apply true false
/-- **A leaf in `|T⟩` has no weight out of `|T⟩`.** -/
theorem wgt_eq_zero_of_facT {Q Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Y]
    [DecidableEq Y] {ℓ : Y → Q} (hℓ : Function.Injective ℓ) {v : (Q → F2) → ℂ} {y : Y}
    (h : FacT v (ℓ y)) {β : Y → Bool} (hβ : β y = true) : QDistill.wgt ℓ v β = 0 := by
  sorry

variable {Rm : Type} [Fintype Rm] [DecidableEq Rm] [Fintype Out] [DecidableEq Out]

-- SKEL unit=g10.cp_logical_bridge size=L route=exists_confined on injections, then mix bound
/-- **The logical bridge** (Gottesman, Sections 13.4, 13.5 and eq. (14.59)): on the program of
the consumer `A` with a factory `F` on every magic qubit, adversarial noise of rate at most `q`
at the preparations of the raw magic states and at most `δ` at the other locations gives an
outcome distribution within `N δ + √X + X / 2` of the law of `A` on perfect magic states, `N`
the number of locations and `X = |R| 105 ^ (2 ^ r - 1) q ^ (2 ^ r)`, `r = F.dep`. -/
theorem statDist_prog_comp_le (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)
    (hP : Plain (comp A M F)) {I : Type} [Fintype I] {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (ν : AdvNoise ((prog (comp A M F) (leafSet A M F)).circuit.noisyViewAny
      (prog (comp A M F) (leafSet A M F)).layout.blk) I)
    (hν : ∀ L, ν.rate L ≤
      if (prog (comp A M F) (leafSet A M F)).injKind L = true then q else δ) :
    statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤
      (((progKs (comp A M F) (leafSet A M F)).length + 2 : ℕ) : ℝ) * δ +
        (√(Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep)) +
          Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ 2 ^ F.dep) / 2) := by
  sorry

end FProg

end MemTower

end HilbertMB
