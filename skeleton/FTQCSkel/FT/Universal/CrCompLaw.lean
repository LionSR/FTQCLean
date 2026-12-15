/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.CrModel

/-!
# The compiled word computes the ideal adaptive circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5:
classical computation on earlier outcomes chooses later gates) and Theorem 10.4 (L8775), with
Section 15.1.1 (approximating a finite gate set by Clifford + `T` words).

A gate `k` on the qubits `e` controlled by `f` becomes in the compiled word the load `X` of the
control qubit of `f ρ`, the word `w k`, and the unload. On the branches of the records these
letters are one unitary (`CRec.cWordB`); with the exact controlled unitary
`∑_a V k a ⊗ |e_a⟩⟨e_a|` in place of the word (`CRec.cIdealB`) the control qubits return to `0`
after every instruction, and the outcome law is that of the ideal adaptive circuit. A word within
`δ` of the controlled unitary up to a phase moves the outcome law by at most `δ` per instruction.

## Main definitions

* `CRec.loadMat`: `X` on the control qubit of a parameter.
* `CRec.cWordB`, `CRec.cIdealB`: an instruction of the compiled word as one step, with the word
  and with the exact controlled unitary.

## Main statements

* `CRec.brRun_cword`: the compiled word runs as its instructions, one step each.
* `CRec.brLaw_cIdealB`: the exact controlled unitaries give the outcome law of the circuit.
* `CRec.statDist_cword_le`: words within `δ` give an outcome law within `N δ`.
-/

open Finset Matrix

namespace CRec

open HilbertMB.MemTower.FProg MagicRealize

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
  {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **The load of a parameter**: `X` on its control qubit, `|x⟩ ↦ |x + e_a⟩`. -/
noncomputable def loadMat (k : K) (a : A k) : Matrix (κ k ⊕ A k → F2) (κ k ⊕ A k → F2) ℂ :=
  Matrix.of fun x y => if x = y + Pi.single (Sum.inr a) 1 then 1 else 0

/-- **An instruction of the compiled word as one step**: the loads, the word of the controlled
unitary and the unloads multiplied out, on the qubits and control qubits of the gate. -/
noncomputable def cWordB (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    AInstr κ A ι R → BStep (CQ A ι) R
  | .gate k e f => .unit fun ρ => CompilingEmbedded.embMat (ce k e)
      (loadMat k (f ρ) * ((w k).reverse.map RGate.mat).prod * loadMat k (f ρ))
  | .meas q s => .meas (.inl q) s

/-- **An instruction with its exact controlled unitary**: the load, `∑_a V k a ⊗ |e_a⟩⟨e_a|`, the
unload. -/
noncomputable def cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    AInstr κ A ι R → BStep (CQ A ι) R
  | .gate k e f => .unit fun ρ => CompilingEmbedded.embMat (ce k e)
      (loadMat k (f ρ) * ctrlMat (Wsel V k) * loadMat k (f ρ))
  | .meas q s => .meas (.inl q) s

-- SKEL unit=g10.cr_claw size=M route=every letter of loads is a unit (ALetter.toB of a gate or
--   of sc); brRun_append_units; the four letters of loadL q b multiply to H S^b S^b H = X^b on
--   q (STower.sgate false squared is Z, H Z H = X, as single-qubit matrices through
--   CompilingEmbedded.embMat_onSite); q = ce k e (.inr a); the X on distinct control qubits
--   commute and b is true for a = f ρ only, so the product is embMat (ce k e) (loadMat k (f ρ))
/-- **The loads of an instruction are one step**: `X` on the control qubit of `f ρ`. -/
theorem brRun_loads (k : K) (e : κ k ↪ ι) (f : (R → F2) → A k) (c c' : List (BStep (CQ A ι) R)) :
    brRun (c ++ (loads k e f).map ALetter.toB ++ c') =
      brRun (c ++ [.unit fun ρ => CompilingEmbedded.embMat (ce k e) (loadMat k (f ρ))] ++ c') := by
  sorry

-- SKEL unit=g10.cr_claw size=S route=ALetter.toB of a gate is the constant unit of its matrix;
--   brRun_append_units; LinWord.mat_rmap and CompilingEmbedded.embMat_list_prod
/-- **The word of a controlled unitary is one step.** -/
theorem brRun_wordGates (k : K) (e : κ k ↪ ι) (w : ∀ k, List (RGate (κ k ⊕ A k)))
    (c c' : List (BStep (CQ A ι) R)) :
    brRun (c ++ ((w k).map fun a => ALetter.gate (rmap (ce k e) a)).map ALetter.toB ++ c') =
      brRun (c ++ [.unit fun _ => CompilingEmbedded.embMat (ce k e)
        ((w k).reverse.map RGate.mat).prod] ++ c') := by
  sorry

-- SKEL unit=g10.cr_claw size=M route=wordB l.get = l.map ALetter.toB (List.finRange_map_get);
--   cword is a flatMap, so induct on the instructions with brRun_append; for a gate,
--   brRun_loads twice and brRun_wordGates, then brRun_append_units on the three units and
--   CompilingEmbedded.embMat_mul (ce k e).injective
/-- **The compiled word runs as its instructions, one step each.** -/
theorem brRun_cword (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    brRun (wordB (cword c w).get) = brRun (c.layers.flatten.map (cWordB w)) := by
  sorry

-- SKEL unit=g10.cr_claw size=M route=induction on l with brRun_append_singleton; a measurement
--   of .inl q is the measurement of q, the control qubits untouched; for a gate, embMat_mul
--   splits embMat (ce k e) (L C L); L sends the zero control state of the anchor to e_(f ρ),
--   ParMeasure.embMat_ctrlMat_mulVec (ce k e is a sumMap) applies Wsel V k (Pi.single (f ρ) 1)
--   = V k (f ρ) (the choice is forced: Pi.single is injective), and L returns the controls to 0
/-- **The exact controlled unitaries keep the control qubits at `0`**: the branches of the
instructions with their exact controlled unitaries are the branches of the circuit, the control
qubits at `0`. -/
theorem brRun_cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (l : List (AInstr κ A ι R)) (ρ : R → F2) (x : CQ A ι → F2) :
    brRun (l.map (cIdealB V)) ρ x =
      if ∀ p, x (.inr p) = 0 then brRun (l.map (AInstr.toB V)) ρ (fun q => x (.inl q))
      else 0 := by
  sorry

-- SKEL unit=g10.cr_claw size=S route=brRun_cIdealB; the sum over x splits along
--   Equiv.sumArrowEquivProdArrow into the qubits and the control qubits, and only the zero
--   control state contributes; cRd reads the qubits
/-- **The exact controlled unitaries give the outcome law of the circuit.** -/
theorem brLaw_cIdealB (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (c : ACircuit κ A ι R) :
    brLaw cRd (c.layers.flatten.map (cIdealB V)) = aLaw V c := by
  sorry

open scoped Matrix.Norms.L2Operator in
-- SKEL unit=g10.cr_claw size=M route=brRun_cword turns awLaw into brLaw of the steps cWordB;
--   statDist_brLaw_le against the steps cIdealB with Forall₂ BClose δ (the phase μ⁻¹; the
--   conjugation by the unitary L and embMat keep the norm: CompilingEmbedded.norm_embMat_le
--   and the unitary invariance of the operator norm); BUnitary from RGate.mat_mem_unitaryGroup,
--   ctrlMat_mem_unitaryGroup, loadMat a permutation, CompilingEmbedded.embMat_mem_unitary;
--   then brLaw_cIdealB
/-- **Words within `δ` give the outcome law of the circuit within `N δ`**: when the word of every
kind is within `δ` of its controlled unitary up to a phase, the compiled word has outcome law
within `N δ` of the ideal adaptive circuit, `N` the number of its instructions. -/
theorem statDist_cword_le (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ k, ∃ μ : ℂ, ‖μ‖ = 1 ∧
      ‖μ • ((w k).reverse.map RGate.mat).prod - ctrlMat (Wsel V k)‖ ≤ δ) :
    statDist (awLaw (cword c w).get cRd) (aLaw V c) ≤ c.layers.flatten.length * δ := by
  sorry

end CRec
