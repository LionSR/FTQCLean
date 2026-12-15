/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcNode

/-!
# A distillation round as a program run by gadgets

Section 17.3.5 runs the distillation circuit of Protocol 13.2 with lattice surgery: the circuit
only needs resets to `|0⟩` and `|+⟩`, measurements of `Z Z`, `X X`, `Z`, `X`, and the input
states. This file states the round as a logical program and runs it by gadgets.

* `LogicalRound J vin vout`: a program of Clifford instructions (`LInstr.IsCliff`) on logical
  qubits `A`, the input qubits `inp : J ↪ A`, the output qubit `out`, an acceptance rule and a
  Pauli frame of the output, both functions of the records, such that for every word of records
  * (accept) if it accepts and at most two inputs are not multiples of their targets, the
    frame-corrected output is the target on `out` times a state of the other qubits;
  * (reject) if it rejects while every input is a multiple of its target, the output vanishes.
  The two instances are `SrcProg15` (`|T⟩`, Protocol 13.2) and `SrcProg7` (`|Y⟩`).
* `LogicalRound.toRoundMap`: the run of such a program by gadgets on the register of patches
  (`Realization.ofGadgets`, `Run.A`), the inputs placed on their patches and every other patch
  in its encoded `|0̄⟩` (or the spare states), the Pauli frame applied to the output patch, the
  other patches read out completely. It is a `RoundMap` with weight `|prog| β`.

**Restrictions:** the Pauli frame of the output is applied as a noiseless Pauli operator on the
patch (in the phenomenological model only measurements and data are faulty); fresh patches start
in code states; the gadgets must preserve the code space of the register (`hG`), which the
gadgets of the library do because each ends with a perfect readout and consistent corrections.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7) and Section 13.3 (Protocol 13.2).
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery

section Logical

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The instructions that the library runs without sources: all but the Hadamard and the resets
to `|T⟩` and `|Y⟩`. -/
def LInstr.IsCliff : LInstr A → Prop
  | .had _ => False
  | .prep _ .magicT => False
  | .prep _ .stateY => False
  | _ => True

/-- The product of the step operators of a program for a word of records, the first step
applied first. -/
noncomputable def progProd (P : List (GInstr A)) (l : Fin P.length → F2) :
    Matrix (A → F2) (A → F2) ℂ :=
  (List.ofFn fun t => progOp P t l).reverse.prod

/-- The input state of a round: the states `w j` on the input qubits `inp j`, `|0⟩` on the
others. -/
noncomputable def inState {J : Type} [Fintype J] (inp : J ↪ A) (w : J → F2 → ℂ) :
    (A → F2) → ℂ :=
  fun u => (∏ j, w j (u (inp j))) * if ∀ a, (∀ j, inp j ≠ a) → u a = 0 then 1 else 0

/-- The Pauli operator `X^a Z^b` on the qubit `o` (the `Z` part applied first). -/
noncomputable def pauliAt (o : A) (a b : F2) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.of fun u u' => if u = u' + Pi.single o a then (-1 : ℂ) ^ (b.val * (u' o).val) else 0

/-- A state of the logical qubits is the state `v` on the qubit `o` times a state of the other
qubits. -/
def IsProductAt (o : A) (v : F2 → ℂ) (Φ : (A → F2) → ℂ) : Prop :=
  ∃ w : (A → F2) → ℂ, ∀ u, Φ u = v (u o) * w (Function.update u o 0)

end Logical

open Classical in
/-- **A logical distillation round** with inputs `J` of targets `vin` and output target `vout`:
a program of Clifford instructions, its input and output qubits, an acceptance rule and the
Pauli frame of the output, with the two properties of Protocol 13.2: an accepting run with at
most two bad inputs delivers the target, and a run with good inputs never rejects. -/
structure LogicalRound (J : Type) [Fintype J] (vin : J → F2 → ℂ) (vout : F2 → ℂ) where
  /-- The logical qubits of the round. -/
  A : Type
  /-- The logical qubits are finitely many. -/
  [fintypeA : Fintype A]
  /-- Equality of logical qubits is decidable. -/
  [decEqA : DecidableEq A]
  /-- The program. -/
  prog : List (GInstr A)
  /-- The program uses Clifford instructions only. -/
  cliff : ∀ t : Fin prog.length, (prog.get t).instr.IsCliff
  /-- The input qubits. -/
  inp : J ↪ A
  /-- The output qubit. -/
  out : A
  /-- The output qubit is not an input qubit. -/
  out_ne : ∀ j, inp j ≠ out
  /-- The acceptance rule. -/
  accept : (Fin prog.length → F2) → Bool
  /-- The Pauli frame `X^a Z^b` of the output. -/
  frame : (Fin prog.length → F2) → F2 × F2
  /-- An accepting run with at most two bad inputs delivers the target on the output. -/
  good : ∀ (l : Fin prog.length → F2) (w : J → F2 → ℂ), accept l = true →
    #{j | ¬ ∃ c : ℂ, w j = c • vin j} ≤ 2 →
    IsProductAt out vout
      (pauliAt out (frame l).1 (frame l).2 *ᵥ (progProd prog l *ᵥ inState inp w))
  /-- A run with inputs that are all multiples of their targets does not reject. -/
  reject : ∀ (l : Fin prog.length → F2) (w : J → F2 → ℂ), accept l = false →
    (∀ j, ∃ c : ℂ, w j = c • vin j) → progProd prog l *ᵥ inState inp w = 0

attribute [instance] LogicalRound.fintypeA LogicalRound.decEqA

namespace LogicalRound

variable {J : Type} [Fintype J] {vin : J → F2 → ℂ} {vout : F2 → ℂ}
  {m : ℕ} {p β : ℝ} (L : LogicalRound J vin vout)
  (G : ∀ t : Fin L.prog.length, Gadget (regEnc m) (L.prog.get t).instr.kraus p β)

/-- The physical state of a patch before the round: the input `χ j` on the patch of `inp j`, the
encoded `|0̄⟩` (and the spare states) on the other patches. -/
noncomputable def initPatch (χ : J → (SurfaceQubit m → F2) → ℂ) (k : Fin (nPatch L.A)) :
    (SurfaceQubit m → F2) → ℂ :=
  open Classical in
  if h : ∃ j, dataPatch (L.inp j) = k then χ h.choose else patchKet m 0 k

/-- The physical state of the register before the round. -/
noncomputable def initPhys (χ : J → (SurfaceQubit m → F2) → ℂ) : SurfReg (nPatch L.A) m → ℂ :=
  fun X => ∏ k, L.initPatch χ k (getP k X)

/-- The records of the physical round: a coordinate of every step (a record of some gadget or
the mark of a skipped step) and the readout word of the other patches. -/
noncomputable abbrev PhysRec : Type :=
  (Fin L.prog.length → Option (Σ t : Fin L.prog.length, (G t).Rec)) ×
    {z : SurfReg (nPatch L.A) m // getP (dataPatch L.out) z = 0}

/-- The coordinates of the run for the faulty locations `F` and a record. -/
def coords (F : Finset (RunLoc G)) (r : PhysRec L G) : Fin L.prog.length → RunCoord G :=
  fun t => (F, r.1 t)

/-- The word of recorded bits of the run. -/
noncomputable def bits (F : Finset (RunLoc G)) (r : PhysRec L G) : Fin L.prog.length → F2 :=
  fun t => Run.bit G (coords L G F r t)

/-- The logical `X̄^a Z̄^b` on one patch, applied as a Pauli operator on its qubits. -/
noncomputable def patchPauli (m : ℕ) (a b : F2) :
    Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ :=
  Pauli.toMatrix (Pauli.ofX (a • surfaceXLog m)) *
    Pauli.toMatrix (Pauli.ofZ (b • surfaceZLogRight m))

/-- **The output of the physical round**: run the gadgets on the initial register, cut the
patch of the output qubit at the readout word of the other patches, apply the Pauli frame. -/
noncomputable def physOut (F : Finset (RunLoc G)) (r : PhysRec L G)
    (χ : J → (SurfaceQubit m → F2) → ℂ) : (SurfaceQubit m → F2) → ℂ :=
  patchPauli m (L.frame (L.bits G F r)).1 (L.frame (L.bits G F r)).2 *ᵥ fun y =>
    (runProd L.prog.length (Run.A G) (L.coords G F r) *ᵥ L.initPhys χ)
      (setP (dataPatch L.out) r.2.val y)

/-- The failure event of the physical round: some executed step fails. -/
def physFails (θ : Finset (RunLoc G) × PhysRec L G) : Prop :=
  ∃ t, ¬ Run.Good G t (L.coords G θ.1 θ.2)

-- SKEL unit=g17.src_run_round size=M route=sum_vecNormSq_runProd_eq, then sum over cut words
/-- **The physical round is complete**: its outputs have the total squared norm of the
inputs. -/
theorem physOut_complete (F : Finset (RunLoc G)) (χ : J → (SurfaceQubit m → F2) → ℂ) :
    ∑ r, vecNormSq (L.physOut G F r χ) = ∏ j, vecNormSq (χ j) := by
  sorry

-- SKEL unit=g17.src_run_round size=M route=hG along the run; cut of a register code state; Pauli
/-- **The outputs are code states** when the gadgets preserve the code space and the inputs are
code states. -/
theorem physOut_mem
    (hG : ∀ t F r (Ψ : SurfReg (nPatch L.A) m → ℂ), Ψ ∈ surfRegCode (nPatch L.A) m →
      (G t).op F r *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m)
    (F : Finset (RunLoc G)) (r : PhysRec L G) (χ : J → (SurfaceQubit m → F2) → ℂ)
    (hχ : ∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) :
    L.physOut G F r χ ∈ (surfaceCode m).toStabCode.codeSpace := by
  sorry

-- SKEL unit=g17.src_run_round size=S route=Witnessed.biUnion of Run.witnessed_not_good over t
/-- **The failure of the physical round is witnessed** with weight `|prog| β`. -/
theorem physFails_witnessed (hβ : 0 ≤ β) :
    Witnessed (fun θ : Finset (RunLoc G) × PhysRec L G => θ.1) (fun _ => p) Finset.univ
      (L.physFails G) (L.prog.length * β) := by
  sorry

-- SKEL unit=g17.src_run_round size=L route=initPhys = regEnc inState; Run.A_law per step; L.good
open Classical in
/-- **An accepting good run with at most two bad inputs delivers the target.** -/
theorem physOut_good (F : Finset (RunLoc G)) (r : PhysRec L G)
    (χ : J → (SurfaceQubit m → F2) → ℂ) (hf : ¬ L.physFails G (F, r))
    (ha : L.accept (L.bits G F r) = true)
    (hχ : ∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace)
    (hbad : #{j | ¬ ∃ c : ℂ, χ j = c • patchState m (vin j)} ≤ 2) :
    ∃ c : ℂ, L.physOut G F r χ = c • patchState m vout := by
  sorry

-- SKEL unit=g17.src_run_round size=M route=as physOut_good, with L.reject
/-- **A good run with good inputs does not reject.** -/
theorem physOut_reject (F : Finset (RunLoc G)) (r : PhysRec L G)
    (χ : J → (SurfaceQubit m → F2) → ℂ) (hf : ¬ L.physFails G (F, r))
    (ha : L.accept (L.bits G F r) = false)
    (hχ : ∀ j, ∃ c : ℂ, χ j = c • patchState m (vin j)) : L.physOut G F r χ = 0 := by
  sorry

end LogicalRound

/-- **The physical round of a logical round**, run by gadgets that preserve the code space:
a `RoundMap` with weight `|prog| β`. -/
noncomputable def LogicalRound.toRoundMap {J : Type} [Fintype J]
    {vin : J → F2 → ℂ} {vout : F2 → ℂ} {m : ℕ} {p β : ℝ} (L : LogicalRound J vin vout)
    (G : ∀ t : Fin L.prog.length, Gadget (regEnc m) (L.prog.get t).instr.kraus p β)
    (hG : ∀ t F r (Ψ : SurfReg (nPatch L.A) m → ℂ), Ψ ∈ surfRegCode (nPatch L.A) m →
      (G t).op F r *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m)
    (hβ : 0 ≤ β) : RoundMap m J vin vout p (L.prog.length * β) where
  Slot := RunLoc G
  Rec := L.PhysRec G
  decEqRec := Classical.decEq _
  out := L.physOut G
  accept r := L.accept fun t => Run.bit G (∅, r.1 t)
  complete F χ _ := L.physOut_complete G F χ
  mem F r χ hχ := L.physOut_mem G hG F r χ hχ
  fails := L.physFails G
  witnessed := L.physFails_witnessed G hβ
  good F r χ hf ha hχ hbad := L.physOut_good G F r χ hf ha hχ hbad
  reject F r χ hf ha hχ := L.physOut_reject G F r χ hf ha hχ

end SurfaceComputation
