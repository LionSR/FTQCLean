/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Distill134.Round

/-!
# Protocol 13.4 for every CSS code with one logical qubit, and every `t`

Gottesman, Protocol 13.4 (p. 239), with `Q` an arbitrary CSS code with one logical qubit and
distance at least `2 t + 1`. Every step after the first is a concrete noisy circuit:

* error correction is Knill's gadget;
* the logical `|0⟩` is prepared and the logical `Z` is measured by repeated cat-state measurements
  (Lemma 13.5);
* the networks of logical `CNOT`s on the 15 blocks and the `CNOT` of a teleportation slot are
  transversal, with arbitrary faults on a set of qubit positions;
* the logical Hadamard and the inverse of the logical phase gate are teleported through an
  encoded Clifford ancilla (Theorem 13.2).

## Results

* `CliffBranch`, `CliffBranch.isFTGate`: the teleported gadget of an arbitrary Clifford gate of
  the logical qubit.
* `sdgCliff`: the inverse phase gate as an element of the Clifford group.
* `Branch`, `Branch.toRound`: a Kraus branch of one round and its gadgets as a round of
  `FTQCSkel.FT.Distill134.Round`.
* `Branch.isFTPrep`: Protocol 13.4 for every CSS code with one logical qubit and every `t`.
* `nonempty_branch`, `exists_branch`: the statement is not vacuous: a branch without faults
  that is accepted exists for every CSS code with one logical qubit.
-/

open Finset Matrix

namespace Distill134

namespace CSS

open QCode DistillGadget DistillSteps CSSProtocol SteaneMagicT CliffordCat
open PauliFrame PauliFrame.ECCircuit HilbertMB.Stab

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : CSSCode ι}
  {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### Teleported Clifford gates of the logical qubit -/

/-- The Clifford-teleportation circuit of a Clifford gate of the logical qubit (Theorem 13.2). -/
noncomputable abbrev cliffCircuit (F : C.toStabCode.Frame (Fin 1) κ)
    (z : F.toLogicalFrame.ZeroState) (Cl : _root_.Clifford (Fin 1)) (mx mz : ι → F2) :=
  teleCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction F.toLogicalFrame Cl) (idealPrep (cliffordAncState C.toStabCode
      (encodedGate F z ((Cl : Matrix.unitaryGroup (Fin 1 → F2) ℂ) :
        Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ)))) mx mz

/-- A Kraus branch of the teleported gadget of a Clifford gate. -/
structure CliffBranch (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (Cl : _root_.Clifford (Fin 1)) where
  /-- The records. -/
  mx : ι → F2
  /-- The records. -/
  mz : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (cliffCircuit F z Cl mx mz).IsFaultFamily Φ N

/-- The Kraus operator of a branch of a teleported Clifford gate. -/
noncomputable def CliffBranch.op {F : C.toStabCode.Frame (Fin 1) κ}
    {z : F.toLogicalFrame.ZeroState} {Cl : _root_.Clifford (Fin 1)} (b : CliffBranch F z Cl) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  (cliffCircuit F z Cl b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

/-- **The teleported gadget of every Clifford gate of the logical qubit of a CSS code is
fault-tolerant** (Theorem 13.2). -/
theorem CliffBranch.isFTGate (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
    {Cl : _root_.Clifford (Fin 1)} (b : CliffBranch F z Cl) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((Cl : Matrix.unitaryGroup (Fin 1 → F2) ℂ) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) b.op
      b.Φ.card :=
  teleCircuit_clifford_isFTGate C.toStabCode hd F z hMin Cl b.mx b.mz
    (A := fun _ => Unit) (fun _ => b.isFault) _

-- SKEL unit=g13.distill134_css size=S route=phL is diagonal with entries of modulus one
/-- The inverse of the logical phase gate is unitary. -/
theorem phL_sdg_mem_unitaryGroup :
    phL (Complex.I ^ 3) ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ := by
  sorry

-- SKEL unit=g13.distill134_css size=S route=cube of Clifford.phaseGate, or conjugate X and Z
/-- The inverse of the logical phase gate is in the Clifford group. -/
theorem phL_sdg_mem_clifford :
    (⟨phL (Complex.I ^ 3), phL_sdg_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Fin 1 → F2) ℂ) ∈
      _root_.Clifford (Fin 1) := by
  sorry

/-- The inverse of the phase gate as an element of the Clifford group of one logical qubit: the
correction of a teleportation slot after the outcome `0`. -/
noncomputable def sdgCliff : _root_.Clifford (Fin 1) :=
  ⟨⟨phL (Complex.I ^ 3), phL_sdg_mem_unitaryGroup⟩, phL_sdg_mem_clifford⟩

/-! ### Transversal networks -/

/-- A Kraus branch of a transversal network of `CNOT`s on the 15 blocks: arbitrary operators on the
15 qubits of the positions of the fault path `Φ` after the gates. -/
structure NetBranch (ι : Type) [Fintype ι] where
  /-- The fault path. -/
  Φ : Finset ι
  /-- The fault operators. -/
  Fo : ι → Matrix (Q15 → F2) (Q15 → F2) ℂ
  hF : ∀ i ∉ Φ, Fo i = 1

/-- The Kraus operator of a branch of the transversal network of the matrix `M`. -/
noncomputable def NetBranch.op (M : Matrix Q15 Q15 F2) (b : NetBranch ι) :
    Matrix (Q15 → ι → F2) (Q15 → ι → F2) ℂ :=
  QCode.transversalOp (X := fun _ : ι => F2) fun i => b.Fo i * permMat M F2

/-! ### A branch of one round -/

/-- **A Kraus branch of one round of Protocol 13.4 over a CSS code** (steps 2–7): the branches of
all its gadgets. The Hadamard branches are used on the blocks of the information set (step 3) and
on the four blocks of the `X`-type generators (step 6); the phase branch of a slot is used after
the outcome `0`. -/
structure Branch (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (t : ℕ) where
  /-- Step 3: the preparations of the logical `|0⟩`. -/
  zero : Q15 → PrepBranch C t
  /-- Step 3: the Hadamards. -/
  hadP : Q15 → HBranch F z
  /-- Step 3: the encoding network. -/
  netP : NetBranch ι
  /-- Step 2: error correction of the magic states. -/
  ec : Q15 → KnillBranch C
  /-- Step 4: the transversal `CNOT`s. -/
  cx : Q15 → CXBranch ι
  /-- Step 4: the measurements of the magic blocks. -/
  meas : Q15 → MeasBranch C
  /-- Step 4: the kept rows of the residuals of the measurements. -/
  ρ : Q15 → ι → F2
  /-- Steps 4–5: the phase corrections. -/
  sdg : Q15 → CliffBranch F z sdgCliff
  /-- Step 6: error correction. -/
  ecD : Q15 → KnillBranch C
  /-- Steps 6–7: the unencoding network. -/
  netD : NetBranch ι
  /-- Step 6: the Hadamards. -/
  hadD : Q15 → HBranch F z
  /-- Step 6: the measurements. -/
  measD : Q15 → MeasBranch C
  /-- Step 6: the kept rows of the residuals of the measurements. -/
  ρD : Q15 → ι → F2

variable {F : C.toStabCode.Frame (Fin 1) κ} {z : F.toLogicalFrame.ZeroState}
  (hMin : F.IsMinWeight) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
  {u v : ι → F2} (hu : F.xbar 0 = Pauli.ofX u) (hv : F.zbar 0 = Pauli.ofZ v)

/-- The correction branch of slot `j`: the teleported inverse phase gate after the outcome `0`,
nothing after the outcome `1`. -/
noncomputable def Branch.corrOp (b : Branch F z t) (j : Q15) : Matrix (ι → F2) (ι → F2) ℂ :=
  if (b.meas j).outcome t = 0 then (b.sdg j).op else 1

/-- The faults of the correction of slot `j`. -/
noncomputable def Branch.corrFaults (b : Branch F z t) (j : Q15) : ℕ :=
  if (b.meas j).outcome t = 0 then (b.sdg j).Φ.card else 0

-- SKEL unit=g13.distill134_css size=S route=cases on the outcome; CliffBranch.isFTGate, phL_one
/-- The correction of a slot is a fault-tolerant gadget of the phase correction. -/
theorem Branch.isFT_corr (b : Branch F z t) (j : Q15) :
    (F.toIdealDecoder z hMin hd).IsFTGate (phL (corrS ((b.meas j).outcome t) ^ 3))
      (b.corrOp j) (b.corrFaults j) := by
  sorry

include hu hv in
/-- The measurement of the logical `Z` as a measurement of a basis projector. -/
theorem measBranch_isFTMeas (m : MeasBranch C) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (Matrix.single (fun _ => m.outcome t) (fun _ => m.outcome t) 1) (m.op t v) (m.faults t) := by
  rw [← logProj_zL]
  exact m.isFTMeas F z hMin hd hu hv

/-- The teleportation slot `j` of a branch. -/
noncomputable def Branch.slot (b : Branch F z t) (j : Q15) :
    (F.toIdealDecoder z hMin hd).TeleSlot (ι → F2) where
  U₂ := blkCX (0 : Fin 2) 1 L1
  gate := (b.cx j).op
  sG := (b.cx j).s
  isFT_gate := transversalCX_isFTBlockGate F z hMin hd (hu_all F hu) (hv_all F hv)
    (by decide : (0 : Fin 2) ≠ 1) (b.cx j).hΦ (b.cx j).hF
  l := fun _ => (b.meas j).outcome t
  meas := (b.meas j).op t v
  sM := (b.meas j).faults t
  isFT_meas := measBranch_isFTMeas hMin hd hu hv (b.meas j)
  ρ := b.ρ j
  Uc := phL (corrS ((b.meas j).outcome t) ^ 3)
  corr := b.corrOp j
  sC := b.corrFaults j
  isFT_corr := b.isFT_corr hMin hd j

/-- A Hadamard branch on the blocks of a set, nothing elsewhere. -/
theorem hBranch_isFTGate (S : Finset Q15) (h : Q15 → HBranch F z) (a : Q15) :
    (F.toIdealDecoder z hMin hd).IsFTGate (if a ∈ S then hL else 1)
      (if a ∈ S then (h a).op else 1) (if a ∈ S then (h a).Φ.card else 0) := by
  split_ifs
  · exact (h a).isFTGate F z hMin hd
  · exact QCode.IdealDecoder.isFTGate_one _

/-- Step 3 of a branch. -/
noncomputable def Branch.plusPrep (b : Branch F z t) : PlusPrep (F.toIdealDecoder z hMin hd) where
  zero := fun a => (b.zero a).meas.op t v *ᵥ ((b.zero a).ec₀.op *ᵥ (b.zero a).ψ)
  sZero := fun a => (b.zero a).ec₀.Φ.card + (b.zero a).meas.faults t
  isFT_zero := fun a => (b.zero a).isFTPrep F z hMin hd hu hv
  had := fun a => if a ∈ infoSet then (b.hadP a).op else 1
  sHad := fun a => if a ∈ infoSet then (b.hadP a).Φ.card else 0
  isFT_had := hBranch_isFTGate hMin hd infoSet b.hadP
  net := b.netP.op Amat
  sNet := b.netP.Φ.card
  isFT_net := transversalPerm_isFTBlockGate F z hMin hd (hu_all F hu) (hv_all F hv)
    Amat_mul_self Amat_mul_self le_rfl b.netP.hF

/-- Steps 6–7 of a branch. -/
noncomputable def Branch.decode (b : Branch F z t) :
    Decode (F.toIdealDecoder z hMin hd) (ι → F2) where
  ec := fun a => (b.ecD a).op
  sEC := fun a => (b.ecD a).Φ.card
  isFT_ec := fun a => (b.ecD a).isFTEC F z hMin hd
  net := b.netD.op Dmat
  sNet := b.netD.Φ.card
  isFT_net := transversalPerm_isFTBlockGate F z hMin hd (hu_all F hu) (hv_all F hv)
    Dinv_mul_Dmat Dmat_mul_Dinv le_rfl b.netD.hF
  had := fun a => if a ∈ hSet then (b.hadD a).op else 1
  sHad := fun a => if a ∈ hSet then (b.hadD a).Φ.card else 0
  isFT_had := hBranch_isFTGate hMin hd hSet b.hadD
  out := fun a _ => (b.measD a).outcome t
  meas := fun a => (b.measD a).op t v
  sMeas := fun a => (b.measD a).faults t
  isFT_meas := fun a _ => measBranch_isFTMeas hMin hd hu hv (b.measD a)
  ρ := b.ρD

/-- **A branch of one round over a CSS code as a round of fault-tolerant gadgets.** -/
noncomputable def Branch.toRound (b : Branch F z t) :
    Round (F.toIdealDecoder z hMin hd) (ι → F2) where
  prep := b.plusPrep hMin hd hu hv
  ec := fun j => (b.ec j).op
  sEC := fun j => (b.ec j).Φ.card
  isFT_ec := fun j => (b.ec j).isFTEC F z hMin hd
  slot := b.slot hMin hd hu hv
  b := fun j => (b.meas j).outcome t
  slot_logical := fun _ => rfl
  dec := b.decode hMin hd hu hv

/-- **Protocol 13.4 for every CSS code with one logical qubit and every `t`.** For a CSS frame of
least weight and distance at least `2 t + 1`, every Kraus branch of steps 2–7 with at most `t`
faults in total, in which the four `X`-type generators of the 15-qubit code are measured with
trivial outcome, applied to magic states of which at most two are bad after step 2, outputs a
state that satisfies the Preparation Propagation and Correctness Properties for `|T⟩`. -/
theorem Branch.isFTPrep (b : Branch F z t) (Ψin : (Q15 → ι → F2) → ℂ) {E : Finset Q15}
    (hE : E.card ≤ 2)
    (hV : ∀ k, ((F.toIdealDecoder z hMin hd).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (b.ec j).op) *ᵥ Ψin) ∈ localMagic E)
    (hacc : ∀ a ∈ hSet, (b.measD a).outcome t = 0)
    (htot : (b.toRound hMin hd hu hv).totalFaults ≤ t) :
    (F.toIdealDecoder z hMin hd).IsFTPrep magicL ((b.toRound hMin hd hu hv).op *ᵥ Ψin)
      (b.toRound hMin hd hu hv).outFaults :=
  (b.toRound hMin hd hu hv).isFTPrep_of_total Ψin hE hV
    (fun a ha => funext fun _ => hacc a ha) htot

omit [Fintype κ] [DecidableEq κ] in
-- SKEL unit=g13.distill134_css size=S route=fault-free branches as in CSSProtocol.nonempty_branches
/-- **Every round has a branch**: the fault-free branches of all its gadgets. -/
theorem nonempty_branch (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (t : ℕ) : Nonempty (Branch F z t) := by
  sorry

-- SKEL unit=g13.distill134_css size=M route=exists_cssFrame; fault-free branches, all records 0
/-- **Protocol 13.4 is defined for every CSS code with one logical qubit**: for distance at least
`2 t + 1` there are a CSS frame of least weight, an encoded zero state and a branch of the round
without faults that is accepted, so `Branch.isFTPrep` is not vacuous. -/
theorem exists_branch (C : CSSCode ι) (hk : C.toStabCode.numLogical = 1) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) :
    ∃ (F : C.toStabCode.Frame (Fin 1) (Fin C.toStabCode.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (u v : ι → F2) (hu : F.xbar 0 = Pauli.ofX u)
      (hv : F.zbar 0 = Pauli.ofZ v) (b : Branch F z t),
        (b.toRound hMin hd hu hv).totalFaults = 0 ∧ (b.toRound hMin hd hu hv).Accepted := by
  sorry

end CSS

end Distill134
