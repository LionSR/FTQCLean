/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneMB

/-!
# The transversal phase gate of the Steane code as a multi-block gate gadget

A transversal gate gadget on one block applies a physical operator `V` to the block, followed by
a fault location on each qubit. If conjugation by `V` sends every Pauli operator to a Pauli
operator of no larger weight, up to a scalar, with the ideal encoded gate `Ubar` on the code
space, and `Ubar` implements the logical gate `U`, the gadget satisfies the GPP and GCP for `U`
under arbitrary faults. This holds for every stabilizer code. On the Steane code the transversal
`S† = diag(1, -i)` implements the logical phase gate `R_{π/4}` up to a global phase (Gottesman,
Section 11.3): transversal `R_{π/4}` is the logical `R_{-π/4}`, and transversal `R_{-π/4}`, which
is transversal `S†` up to a global phase, is the logical `R_{π/4}`.

## Main definitions

* `HilbertMB.Stab.transCircuit V`: the transversal gadget of the physical operator `V` on one
  block, with one fault location after it on each qubit.
* `HilbertMB.Stab.steaneSbar`: the encoded phase gate of the Steane code, the diagonal operator
  with the phase of `R_{π/4}` at the parity of each word.

## Main statements

* `HilbertMB.Stab.transCircuit_isGaMB` (**a transversal gadget whose Pauli conjugation realizes
  the encoded gate is a multi-block gate gadget**, Definitions 10.10, 10.11 with Corollary 10.2,
  for every stabilizer code).
* `HilbertMB.Stab.steaneSbar_mul_encoderMatrix`: `steaneSbar` is the logical `R_{π/4}`
  (`Clifford.phaseGate`) for every frame with `X̄ = X^⊗7`, `Z̄ = Z^⊗7`.
* `HilbertMB.Stab.sdagMat_mulVec_eq`: on the code space the transversal `S†` is `e^{iπ/4}`
  times `steaneSbar`.
* `HilbertMB.Stab.steaneS_isGaMB` (**GPP and GCP of the transversal `S†` gadget of the Steane
  code on a block** for the logical `R_{π/4}`, `t = 1`, arbitrary CP faults).

## Explicit hypotheses and restrictions

* The physical gate is the library's transversal `S†` (`PauliFrame.TInjection.sdagMat`), which
  is `e^{iπ/4} R_{-π/4}^{⊗7}`; the logical gate is `R_{π/4} = e^{-iπ/4} S`. The global phases
  are absorbed in the syndrome operator of the GCP.
* No persistent environment: the faults are arbitrary CP maps at the faulty locations, as for the
  other Steane gadgets of `FTQCLean.FT.ExRec.HilbertSteaneMB`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 11.3, eqs. (11.20)–(11.22) (transversal `R_{-π/4}` is the logical
`R_{π/4}` on the 7-qubit code), Proposition 11.1, Definitions 10.10, 10.11, Corollary 10.2.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace Stab

open PauliFrame PauliFrame.TInjection PauliFrame.ECCircuit HilbertStrip.CodeSim BlockCode

/-! ### Transversal gadgets on one block -/

section Transversal

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **The transversal gadget of a physical operator** `V` on one block: `V` followed by a fault
location on each qubit (Gottesman, Section 11.2, with the locations of Definition 10.2). -/
noncomputable def transCircuit (V : Matrix (ι → F2) (ι → F2) ℂ) :
    LocGadget ι ι (Matrix (ι → F2) (ι → F2) ℂ) where
  supp i := {i}
  eval := (LinearMap.mulRight ℂ V).compMultilinearMap (prodML ι _)

theorem transCircuit_pauliBranch (V : Matrix (ι → F2) (ι → F2) ℂ) (Pf : ι → Pauli ι) :
    (transCircuit V).pauliBranch Pf = Pauli.toMatrix (lprod Pf) * V := by
  change prodML ι _ (fun i => Pauli.toMatrix (Pf i)) * V = _
  rw [prodML_toMatrix_lprod]

/-- **The Pauli branches of a transversal gadget realize the encoded gate up to Pauli errors**:
if conjugation by `V` sends every Pauli operator `P` to a Pauli operator `conj P` of no larger
weight, up to a scalar, with the encoded gate `Ubar` on the code space, the Pauli faults after
`V` add at most `#Ψ` to the weight of the error. -/
theorem transCircuit_realizesGatePauli {S : StabCode ι}
    {V Ubar : Matrix (ι → F2) (ι → F2) ℂ} {conj : Pauli ι → Pauli ι}
    (hw : ∀ P, (conj P).weight ≤ P.weight)
    (hV : ∀ P : Pauli ι, ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
      V *ᵥ (Pauli.toMatrix P *ᵥ χ) = c • (Pauli.toMatrix (conj P) *ᵥ (Ubar *ᵥ χ)))
    {Ψ : Finset ι} {Pf : ι → Pauli ι} (hPf : (transCircuit V).IsPauliFault Ψ Pf) (t : ℕ) :
    RealizesGatePauli S Ubar t Ψ.card ((transCircuit V).pauliBranch Pf) := by
  intro E _
  have hsupp : (lprod Pf).support ⊆ Ψ := by
    intro q hq
    obtain ⟨l, hl, hql⟩ := mem_support_lprod (supp := fun q => {q}) hPf.1 hPf.2 hq
    rw [Finset.mem_singleton.1 hql]
    exact hl
  obtain ⟨c, hc⟩ := hV E
  refine ⟨lprod Pf * conj E, ?_, c, fun χ hχ => ?_⟩
  · calc (lprod Pf * conj E).weight ≤ (lprod Pf).weight + (conj E).weight :=
          GenPauli.weight_mul_le _ _
      _ ≤ Ψ.card + E.weight := by
          rw [GenPauli.weight_eq_card_support (lprod Pf)]
          exact Nat.add_le_add (Finset.card_le_card hsupp) (hw E)
      _ = E.weight + Ψ.card := by ring
  · rw [transCircuit_pauliBranch, ← Matrix.mulVec_mulVec, hc χ hχ, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← map_mul]

/-- **A transversal gadget whose Pauli conjugation realizes the encoded gate is a multi-block
gate gadget** (Gottesman, Definitions 10.10, 10.11 with Corollary 10.2 and Proposition 11.1, in
decoded coordinates of all blocks): for a stabilizer code of distance at least `2 t + 1`, a frame
of least weight, an encoded gate `Ubar` implementing the logical gate `U`, and a physical `V`
conjugating every Pauli operator to one of no larger weight with `Ubar` on the code space, the
transversal gadget of `V` on the block `b` with arbitrary fault operators on `Ψ` satisfies the
multi-block GPP and GCP on `{b}` for `U` on `b`. -/
theorem transCircuit_isGaMB {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} {t : ℕ} (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    {V Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Ubar * F.encoderMatrix z = F.encoderMatrix z * U) {conj : Pauli ι → Pauli ι}
    (hw : ∀ P, (conj P).weight ≤ P.weight)
    (hV : ∀ P : Pauli ι, ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
      V *ᵥ (Pauli.toMatrix P *ᵥ χ) = c • (Pauli.toMatrix (conj P) *ᵥ (Ubar *ᵥ χ)))
    {B : Type} [Fintype B] [DecidableEq B] (b : B) {Ψ : Finset ι}
    {N : ι → Matrix (ι → F2) (ι → F2) ℂ} (hN : (transCircuit V).IsFaultFamily Ψ N) :
    (blockCode F z).IsGaMB t {b} (place1 b U) (place1 b ((transCircuit V).eval N)) Ψ.card :=
  (isGab_of_isGa (isGa_of_realizesGatePauli (transCircuit V) F z hMin hd hU
    (fun _ hP => transCircuit_realizesGatePauli hw hV hP t) hN)).isGaMB_place1 b

end Transversal

/-! ### The transversal `S†` of the Steane code -/

section SteaneS

open Steane713 Hamming743

/-- **The encoded phase gate of the Steane code**: the diagonal operator with the phase of
`R_{π/4} = diag(e^{-iπ/4}, e^{iπ/4})` at the parity of each word. It is the logical `R_{π/4}`
for every frame with `X̄ = X^⊗7`, `Z̄ = Z^⊗7` (`steaneSbar_mul_encoderMatrix`). -/
noncomputable def steaneSbar : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.diagonal fun d => Qubit.rot (Real.pi / 4) (parity d) (parity d)

/-- **`steaneSbar` is the logical phase gate `R_{π/4}`** of the Steane code (Gottesman,
Section 11.3, eqs. (11.20)–(11.22)). -/
theorem steaneSbar_mul_encoderMatrix {κ : Type} (F : Steane713.code.Frame (Fin 1) κ)
    (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX) (z : F.toLogicalFrame.ZeroState) :
    steaneSbar * F.encoderMatrix z = F.encoderMatrix z * Clifford.phaseGate (0 : Fin 1) := by
  ext c l
  rw [steaneSbar, diagonal_mul, Clifford.phaseGate, Clifford.rot_eq_diagonal, mul_diagonal,
    encoderMatrix_apply F hZ hX z]
  by_cases h : checkMatrix *ᵥ c = 0 ∧ parity c = l 0
  · rw [ite_eq_left h, h.2, Qubit.rot, diagonal_apply_eq]
    ring
  · rw [ite_eq_right h]
    ring

/-- **On the code space the transversal `S†` is `e^{iπ/4}` times the logical `R_{π/4}`**
(Gottesman, Section 11.3, eq. (11.22)): the Hamming codewords of even parity have weight `0`
or `4` and those of odd parity weight `3` or `7`. -/
theorem sdagMat_mulVec_eq {χ : (Fin 7 → F2) → ℂ} (hχ : χ ∈ Steane713.code.codeSpace) :
    sdagMat *ᵥ χ = omega8 • (steaneSbar *ᵥ χ) := by
  funext d
  simp only [sdagMat, steaneSbar, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hd : checkMatrix *ᵥ d = 0
  · have hI4 : (-Complex.I) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      simp
    rw [prod_sdagPhase, Qubit.rot, diagonal_apply_eq, omega8, ← mul_assoc, ← Complex.exp_add]
    rcases hamming_weight_mod_four d hd with ⟨hp, hw⟩ | ⟨hp, hw⟩
    · rw [hp, ← Nat.div_add_mod (hammingNorm d) 4, hw, add_zero, pow_mul, hI4, one_pow]
      have h0 : ((-1 : ℂ) ^ ((0 : F2).val + 1)) = -1 := by simp
      rw [h0, show (Real.pi / 4 : ℂ) * Complex.I + -1 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        0 by push_cast; ring, Complex.exp_zero]
    · rw [hp, ← Nat.div_add_mod (hammingNorm d) 4, hw, pow_add, pow_mul, hI4, one_pow, one_mul]
      have h1 : ((-1 : ℂ) ^ ((1 : F2).val + 1)) = 1 := by
        rw [show (1 : F2).val = 1 from rfl]
        norm_num
      rw [h1, show (Real.pi / 4 : ℂ) * Complex.I + 1 * ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, Complex.I_sq]
      ring
  · rw [codeword_eq_zero hχ hd]
    ring

/-- **The Pauli frame action of the transversal `S†` on the Steane code**: up to a scalar,
`S†^⊗7 (P χ) = (sConj P) (R̄_{π/4} χ)` for every codeword `χ`, with `sConj P` of the same
support as `P` (Gottesman, Section 11.3, eqs. (11.20), (11.21)). -/
theorem sdagMat_mulVec_toMatrix_of_mem (P : Pauli (Fin 7)) :
    ∃ c : ℂ, ∀ χ ∈ Steane713.code.codeSpace,
      sdagMat *ᵥ (Pauli.toMatrix P *ᵥ χ) =
        c • (Pauli.toMatrix (sConj P) *ᵥ (steaneSbar *ᵥ χ)) :=
  ⟨(∏ i, sdagPhase (P.x i)) * omega8, fun χ hχ => by
    rw [sdagMat_mulVec_toMatrix, sdagMat_mulVec_eq hχ, Matrix.mulVec_smul, smul_smul]⟩

variable {B : Type} [Fintype B] [DecidableEq B] {κ : Type} [Fintype κ] [DecidableEq κ]
  {F : Steane713.code.Frame (Fin 1) κ} {z : F.toLogicalFrame.ZeroState}

/-- **The transversal `S†` gadget on the block `b`** (`t = 1`, arbitrary CP faults) satisfies
the multi-block properties on `{b}` for the logical phase gate `R_{π/4}` of `b` (Gottesman,
Section 11.3, eqs. (11.20)–(11.22): transversal `R_{-π/4}`, equal to transversal `S†` up to a
global phase, is the logical `R_{π/4}`; Definitions 10.10, 10.11 with Corollary 10.2). -/
theorem steaneS_isGaMB (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) (b : B) {Ψ : Finset (Fin 7)}
    {N : Fin 7 → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hN : (transCircuit (ι := Fin 7) sdagMat).IsFaultFamily Ψ N) :
    (blockCode F z).IsGaMB 1 {b} (place1 b (Clifford.phaseGate (0 : Fin 1)))
      (place1 b ((transCircuit (ι := Fin 7) sdagMat).eval N)) Ψ.card :=
  transCircuit_isGaMB hMin distGE_code (steaneSbar_mul_encoderMatrix F hZ hX z)
    (fun P => le_of_eq (by rw [GenPauli.weight_eq_card_support,
      GenPauli.weight_eq_card_support, support_sConj])) sdagMat_mulVec_toMatrix_of_mem b hN

end SteaneS

end Stab

end HilbertMB
