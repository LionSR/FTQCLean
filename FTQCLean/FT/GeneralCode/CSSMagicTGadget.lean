/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.CSSProtocol
import FTQCLean.FT.Lemma135General

/-!
# The `T` gadget of every CSS code from a fault-tolerantly prepared magic state

`FTQCLean.FT.GeneralCode.CSSProtocol` assembles Theorem 13.3 for every CSS code with one logical
qubit. Its `T` gadget is `magicCircuit`, whose ancilla is an ideal encoded state followed by one
fault location per qubit. `FTQCLean.FT.SteaneMagicTGadget` replaces that ancilla by a
Lemma 13.5 magic state for the Steane code only, and corrects by the transversal `(S†)^⊗7`. This
file builds the `T` gadget of **every CSS code** from **any fault-tolerant source of `T`-type
magic states**. It also builds such a source by the deterministic Lemma 13.5 with verified cat
states, for every CSS code with a transversal `T̄ X̄ T̄†`.

## The gadget (`CSSMagicT.MagicTBranch`)

1. A branch of a magic source (`CSSMagicT.MagicSource`): a fault-tolerant preparation (PPP and
   PCP) of a logical state `m` with `m(1) = e^{iπ/4} m(0)`.
2. The transversal `CNOT` from the data block to the ancilla block, with arbitrary faults on the
   pairs.
3. The measurement of `Z̄` on the ancilla block by Lemma 13.5 (`CSSProtocol.MeasBranch`).
4. The correction. After the outcome `0`, the transversal identity followed by an error. After
   the outcome `1`, the logical phase gate `S̄`, teleported by Theorem 13.2 (`SBranch`), since
   `S̄` need not be transversal for a CSS code.

The pieces are assembled with `QCode.IdealDecoder.oneBitTeleport_isFTGate`.

## Main results

* `CSSMagicT.corrL_teleport_eq`: for every `T`-type magic state and both outcomes, the corrected
  logical one-bit teleportation is a multiple of the logical `T`.
* `CSSMagicT.SBranch.isFTGate`: the teleported phase gate of a CSS code is fault-tolerant.
* `CSSMagicT.MagicTBranch.isFTGate`: **the `T` gadget of every CSS code with a fault-tolerant
  magic source satisfies GPP and GCP.**
* `CSSMagicT.protocolMagic`: **Theorem 13.3 for every CSS code with one logical qubit and a
  fault-tolerant magic source**, the protocol `CSSProtocol.protocol` with this `T` gadget.
* `CSSMagicT.L135Branch.isFTPrep`, `CSSMagicT.lemma135Source`: **a deterministic Lemma 13.5
  magic source with verified cat states** for every CSS code with a transversal involution
  `⨂ W` implementing `T̄ X̄ T̄†`. It measures `⨂ W` in `2 t + 1` rounds and corrects by `Z^{v}`
  after the majority `1`, with no post-selection.
* `CSSMagicT.steaneSource`, `CSSMagicT.nonempty_ftProtocol_lemma135_steane`: the Steane code
  (`W = e^{iπ/4} S† X`) is an instance. Its protocol has a `T` gadget with branches, and every
  ancilla of that gadget comes from the deterministic Lemma 13.5 preparation with verified cats.

## Restrictions

* **No transversal source exists for a general CSS code.** The transversal gates that every CSS
  code has are the `CNOT` between blocks and the Paulis. The one-qubit logical operators they
  give are Paulis, and the eigenvectors of a Pauli are stabilizer states, so measuring them
  cannot produce `T|+⟩`. The source is therefore a hypothesis (`MagicSource`). It is discharged by
  Lemma 13.5 only for codes with a transversal `T̄ X̄ T̄†`, e.g. codes with transversal `S†` and
  `X` such as the Steane code. Other codes need a non-transversal Lemma 13.5 or distillation.
* The Bell pairs of the Knill EC gadgets and the ancillas of the teleported `H̄` and `S̄` are
  ideal encoded states followed by a fault location on each qubit, as in `CSSProtocol`.
* One logical qubit per block.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 and its proof,
  Lemma 13.5, Section 13.3 (Figure 13.6), Theorem 13.2, Section 12.1.3, Section 11.3.
-/

open Finset Matrix QCode CliffordCat
open PauliFrame (majority)
open PauliFrame.CatMeasCircuit (repProd)

namespace CSSMagicT

open PauliFrame PauliFrame.ECCircuit HilbertMB.Stab SteaneMagicT CSSProtocol VerifiedCatChain
open PauliFrame.TInjection (tau_one_eq tau_zero)
open SteaneMagicDet (tPlus tBar phL_logProj_tBar)

/-! ### The logical one-bit teleportation of `T` with an `S̄` correction -/

/-- The phases of `S = R_{π/4}` (Gottesman, eq. (6.8)): `e^{-iπ/4}` on `|0⟩`, `e^{iπ/4}` on
`|1⟩`. -/
noncomputable def sig (b : F2) : ℂ := Qubit.rot (Real.pi / 4) b b

/-- `e^{iπ/4} = i e^{-iπ/4}`. -/
theorem sig_one_eq : sig 1 = Complex.I * sig 0 := by
  have h0 : sig 0 = Complex.exp (-(Real.pi / 4 * Complex.I)) := by simp [sig, Qubit.rot]
  have h1 : sig 1 = Complex.exp (Real.pi / 4 * Complex.I) := by
    simp [sig, Qubit.rot, show (1 : F2).val = 1 from rfl]
  rw [h0, h1]
  calc Complex.exp (Real.pi / 4 * Complex.I)
      = Complex.exp (Real.pi / 2 * Complex.I + -(Real.pi / 4 * Complex.I)) := by congr 1; ring
    _ = Complex.I * Complex.exp (-(Real.pi / 4 * Complex.I)) := by
        rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I]

/-- The logical phase gate of one encoded qubit is diagonal. -/
theorem phaseGate_fin1 :
    Clifford.phaseGate (0 : Fin 1) = Matrix.diagonal fun x => sig (x 0) := by
  ext x y
  simp only [Clifford.phaseGate, Clifford.rot, Qubit.onSite, Matrix.piKron_apply,
    Fin.prod_univ_one, Function.update_self, Qubit.rot, Matrix.diagonal_apply, sig]
  by_cases h : x = y
  · subst h
    simp
  · have h0 : ¬ x 0 = y 0 := fun h0 => h (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h0)
    simp [h, h0]

/-- The logical correction of the one-bit teleportation of `T`: nothing after the outcome `0`,
the phase gate `S̄` after the outcome `1`. -/
noncomputable def corrL (o : F2) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  if o = 0 then 1 else Clifford.phaseGate (0 : Fin 1)

/-- **The one-bit teleportation of `T` with any `T`-type magic state** (Figure 13.6): for an
ancilla `m` with `m(1) = e^{iπ/4} m(0)` (a multiple of `T|+⟩`) and both outcomes `o`, the logical
correction `S̄^o` after the logical circuit is a multiple of the logical `T`. -/
theorem corrL_teleport_eq {m : (Fin 1 → F2) → ℂ}
    (hm : m (fun _ => 1) = RotatedCSS.omega8 * m (fun _ => 0)) (o : F2) :
    ∃ c : ℂ, corrL o * contractTwo (Pi.single (fun _ : Fin 1 => o) (1 : ℂ)) *
      HilbertMB.Stab.blkCX (0 : Fin 2) 1 (Fin 1 → F2) * injectTwo m =
        c • Clifford.tGate (0 : Fin 1) := by
  have hτ := tau_one_eq
  have hτ0 := tau_zero_ne
  have hσ := sig_one_eq
  have hω := omega8_sq
  have h01 : (fun _ : Fin 1 => (0 : F2)) + (fun _ => 1) = fun _ => 1 := by funext i; simp
  have h11 : (fun _ : Fin 1 => (1 : F2)) + (fun _ => 1) = fun _ => 0 := by
    funext i
    exact f2_add_self (1 : F2)
  have h00 : (fun _ : Fin 1 => (0 : F2)) + (fun _ => 0) = fun _ => 0 := by funext i; simp
  have h10 : (fun _ : Fin 1 => (1 : F2)) + (fun _ => 0) = fun _ => 1 := by funext i; simp
  have hx : ∀ x : Fin 1 → F2, x = (fun _ => 0) ∨ x = fun _ => 1 := fun x =>
    (F2.eq_zero_or_eq_one (x 0)).imp fin1_ext.2 fin1_ext.2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (contractTwo _),
    contractTwo_blkCX_injectTwo, tGate_fin1]
  rcases F2.eq_zero_or_eq_one o with rfl | rfl
  · refine ⟨m (fun _ => 0) / DistillCorrect.gT 0, ?_⟩
    rw [corrL, ite_eq_left rfl, Matrix.one_mul]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      rcases hx x with rfl | rfl
      · rw [h00]
        simp only [↓reduceIte]
        field_simp
      · rw [h01, hm]
        simp only [↓reduceIte]
        rw [hτ]
        field_simp
    · simp [hxy]
  · refine ⟨sig 0 * RotatedCSS.omega8 * m (fun _ => 0) / DistillCorrect.gT 0, ?_⟩
    rw [corrL, ite_eq_right (by decide), phaseGate_fin1, Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      rcases hx x with rfl | rfl
      · rw [h10, hm]
        simp only [↓reduceIte]
        field_simp
      · rw [h11, hτ]
        simp only [↓reduceIte]
        rw [hσ]
        field_simp
        linear_combination (-(sig 0 * m fun _ => 0)) * hω
    · simp [hxy]

/-! ### The gadget -/

section Gadget

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : CSSCode ι} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- The phase gate as an element of the Clifford group of one logical qubit. -/
noncomputable def sCliff : _root_.Clifford (Fin 1) :=
  ⟨⟨Clifford.phaseGate 0, Clifford.rot_mem_unitaryGroup (Real.pi / 4) 0⟩,
    Clifford.phaseGate_mem_clifford 0⟩

/-- The Clifford-teleportation circuit of the logical phase gate `S̄` (Theorem 13.2). -/
noncomputable abbrev sCircuit (F : C.toStabCode.Frame (Fin 1) κ)
    (z : F.toLogicalFrame.ZeroState) (mx mz : ι → F2) :=
  teleCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction F.toLogicalFrame sCliff) (idealPrep (cliffordAncState C.toStabCode
      (encodedGate F z ((sCliff : Matrix.unitaryGroup (Fin 1 → F2) ℂ) :
        Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ)))) mx mz

/-- A Kraus branch of the teleported `S̄` gadget. -/
structure SBranch (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState) where
  /-- The records. -/
  mx : ι → F2
  /-- The records. -/
  mz : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (sCircuit F z mx mz).IsFaultFamily Φ N

/-- The Kraus operator of an `S̄` branch. -/
noncomputable def SBranch.op {F : C.toStabCode.Frame (Fin 1) κ} {z : F.toLogicalFrame.ZeroState}
    (b : SBranch F z) : Matrix (ι → F2) (ι → F2) ℂ :=
  (sCircuit F z b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

variable (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
  (hMin : F.IsMinWeight) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))

/-- **The teleported phase gate of a CSS code is fault-tolerant** (Theorem 13.2). -/
theorem SBranch.isFTGate (b : SBranch F z) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.phaseGate (0 : Fin 1)) b.op b.Φ.card :=
  teleCircuit_clifford_isFTGate C.toStabCode hd F z hMin sCliff b.mx b.mz
    (A := fun _ => Unit) (fun _ => b.isFault) _

/-- **A fault-tolerant source of `T`-type magic states** for the ideal decoder of a CSS code: a
family of Kraus branches, each a fault-tolerant preparation (PPP and PCP) of a fixed logical state
`m` with `m(1) = e^{iπ/4} m(0)` (a multiple of `T|+⟩`). -/
structure MagicSource where
  /-- The prepared logical state. -/
  m : (Fin 1 → F2) → ℂ
  hm : m (fun _ => 1) = RotatedCSS.omega8 * m (fun _ => 0)
  /-- The branches of the preparation. -/
  Branch : Type
  /-- The noisy output of a branch. -/
  state : Branch → (ι → F2) → ℂ
  /-- The number of faults of a branch. -/
  faults : Branch → ℕ
  isFTPrep : ∀ b, (F.toIdealDecoder z hMin hd).IsFTPrep m (state b) (faults b)

variable {F z hMin hd}

/-- **A Kraus branch of the `T` gadget of a CSS code** (Figure 13.6): a branch of the magic
source, the transversal `CNOT` from the data block to the ancilla block, the Lemma 13.5
measurement of `Z̄` on the ancilla block (discarding its residual state with the label `ρ`), and
the correction: the transversal identity followed by an error after the outcome `0`, the
teleported `S̄` after the outcome `1`. -/
structure MagicTBranch (src : MagicSource F z hMin hd) where
  /-- The magic-state branch. -/
  anc : src.Branch
  /-- The transversal `CNOT`. -/
  cx : CXBranch ι
  /-- The measurement of `Z̄` on the ancilla block. -/
  meas : MeasBranch C
  /-- The Kraus label of the discarded ancilla block. -/
  ρ : ι → F2
  /-- The correction branch after the outcome `1`. -/
  sb : SBranch F z
  /-- The correction branch after the outcome `0`. -/
  eb : ErrBranch ι

namespace MagicTBranch

variable {src : MagicSource F z hMin hd}

/-- The noisy correction. -/
noncomputable def corrOp (b : MagicTBranch src) : Matrix (ι → F2) (ι → F2) ℂ :=
  if b.meas.outcome t = 0 then b.eb.E * FT.transversal1 (fun _ => 1) else b.sb.op

/-- The faults of the correction. -/
noncomputable def corrFaults (b : MagicTBranch src) : ℕ :=
  if b.meas.outcome t = 0 then b.eb.s else b.sb.Φ.card

/-- The Kraus operator of a `T` branch, measuring `Z^{v}` on the ancilla block. -/
noncomputable def op (v : ι → F2) (b : MagicTBranch src) : Matrix (ι → F2) (ι → F2) ℂ :=
  b.corrOp * contractTwo (b.meas.op t v b.ρ) * b.cx.op * injectTwo (src.state b.anc)

/-- The number of faults of a `T` branch. -/
noncomputable def faults (b : MagicTBranch src) : ℕ :=
  src.faults b.anc + b.cx.s + b.meas.faults t + b.corrFaults

/-- The correction branch is a fault-tolerant gate for `S̄^o`. -/
theorem corr_isFTGate (b : MagicTBranch src) :
    (F.toIdealDecoder z hMin hd).IsFTGate (corrL (b.meas.outcome t)) b.corrOp b.corrFaults := by
  unfold corrL corrOp corrFaults
  by_cases h : b.meas.outcome t = 0
  · simp only [h, ↓reduceIte]
    exact F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
      (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.eb.hE
  · simp only [h, ↓reduceIte]
    exact b.sb.isFTGate F z hMin hd

variable {u v : ι → F2} (hu : F.xbar 0 = Pauli.ofX u) (hv : F.zbar 0 = Pauli.ofZ v)

include hu hv in
/-- **The `T` gadget of a CSS code with a fault-tolerant magic source satisfies GPP and GCP**
(Theorem 13.3, step 1, and Figure 13.6): every Kraus operator, with arbitrary faults in the magic
preparation, the transversal `CNOT`, the Lemma 13.5 measurement of `Z̄` and the correction, is a
fault-tolerant gadget for the logical `T`. -/
theorem isFTGate (b : MagicTBranch src) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate (0 : Fin 1)) (b.op v) b.faults := by
  obtain ⟨c, hc⟩ := corrL_teleport_eq src.hm (b.meas.outcome t)
  have hG := transversalCX_isFTBlockGate F z hMin hd (hu_all F hu) (hv_all F hv)
    (by decide : (0 : Fin 2) ≠ 1) b.cx.hΦ b.cx.hF
  have hK := b.meas.isFTMeas F z hMin hd hu hv
  rw [logProj_zL] at hK
  exact (F.toIdealDecoder z hMin hd).oneBitTeleport_isFTGate (src.isFTPrep b.anc) hG hK b.ρ
    b.corr_isFTGate hc

end MagicTBranch

variable (F z hMin hd)

/-- **Theorem 13.3 for a CSS code with a fault-tolerant magic source**: the protocol
`CSSProtocol.protocol` with the `T` gadget `MagicTBranch`, whose magic state comes from the source
`src` instead of an ideal ancilla. -/
noncomputable def protocolMagic {u v : ι → F2} (hu : F.xbar 0 = Pauli.ofX u)
    (hv : F.zbar 0 = Pauli.ofZ v) (src : MagicSource F z hMin hd) :
    FTProtocol C.toStabCode.codeSpace t (Fin 1 → F2) :=
  { protocol F z hMin hd hu hv with
    gate₁ := fun g => match g with
      | false => ⟨HBranch F z, HBranch.op, fun b => b.Φ.card⟩
      | true => ⟨MagicTBranch src, MagicTBranch.op v, MagicTBranch.faults⟩
    gate₁_ft := fun g b => match g, b with
      | false, b => b.isFTGate F z hMin hd
      | true, b => b.isFTGate hu hv }

end Gadget

/-! ### A Lemma 13.5 magic source for CSS codes with a transversal `T̄ X̄ T̄†` -/

section Source

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : CSSCode ι} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- **One round of a cat-state measurement with a verified cat state**: a Kraus branch of the
verified preparation (`VerifiedCatChain.VerCat`), fault operators on the controlled gates of the
sites `T` and on the cat qubits of the sites `T'`, and the readout record `mm`. -/
structure VerRound (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  /-- The branch of the verified cat preparation. -/
  cat : VerCat m
  /-- The faulty controlled gates. -/
  T : Finset ι
  /-- The faults of the controlled gates. -/
  G : ι → Matrix (F2 × F2) (F2 × F2) ℂ
  hG : ∀ j ∉ T, G j = 1
  /-- The faulty readouts. -/
  T' : Finset ι
  /-- The faults of the readouts. -/
  M : ι → Matrix F2 F2 ℂ
  hM : ∀ j ∉ T', M j = 1
  /-- The readout record. -/
  mm : ι → F2

/-- **A Kraus branch of the deterministic Lemma 13.5 preparation of `T|+⟩`**: Knill EC on an
arbitrary input, `2 t + 1` rounds measuring a transversal involution with verified cat states,
interleaved with Knill EC, and the transversal correction (`Z^{v}` after the majority `1`, the
identity after `0`) followed by an error. -/
structure L135Branch (C : CSSCode ι) (m : ℕ) where
  /-- The input. -/
  ψ : (ι → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : KnillBranch C
  /-- The rounds. -/
  rounds : ℕ → VerRound ι m
  /-- The EC branches between the rounds. -/
  ecs : ℕ → KnillBranch C
  /-- The error after the correction. -/
  eb : ErrBranch ι

namespace L135Branch

variable {m : ℕ}

/-- The majority of the reported bits. -/
noncomputable def outcome (t : ℕ) (b : L135Branch C m) : F2 :=
  majority (2 * t + 1) fun i => ∑ j, (b.rounds i).mm j

/-- The noisy correction. -/
noncomputable def corrOp (t : ℕ) (v : ι → F2) (b : L135Branch C m) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  if b.outcome t = 0 then b.eb.E * FT.transversal1 (fun _ => 1)
  else b.eb.E * FT.transversal1 (fun i => zPow (v i))

/-- The noisy output, measuring `⨂ W` with the verified cats read through `e`. -/
noncomputable def state (t : ℕ) (v : ι → F2) (W : ι → Matrix F2 F2 ℂ) (e : Fin (m + 1) ≃ ι)
    (b : L135Branch C m) : (ι → F2) → ℂ :=
  b.corrOp t v *ᵥ (IdealDecoder.measBlocks (fun _ i => round W
    (reindexVec e ((b.rounds i).cat.state t)) (b.rounds i).G (b.rounds i).M (b.rounds i).mm)
    (fun _ j => (b.ecs j).op) t 1 *ᵥ (b.ec₀.op *ᵥ b.ψ))

/-- The number of faults. -/
def faults (t : ℕ) (b : L135Branch C m) : ℕ :=
  b.ec₀.Φ.card + (IdealDecoder.blockFaults (fun _ i => (b.rounds i).cat.faults t +
    (b.rounds i).T.card + (b.rounds i).T'.card) (fun _ j => (b.ecs j).Φ.card) t 1 + b.eb.s)

variable (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
  (hMin : F.IsMinWeight) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
  {u v : ι → F2} (hu : F.xbar 0 = Pauli.ofX u) (hv : F.zbar 0 = Pauli.ofZ v)

/-- The signs `±1` are unimodular. -/
theorem sgn_star_mul (a : F2) : star (sgn a) * sgn a = 1 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp [sgn_one]

include hu hv in
/-- The correction branch is a fault-tolerant gate for `Z̄^b`, `b` the majority. -/
theorem corr_isFTGate (b : L135Branch C m) :
    (F.toIdealDecoder z hMin hd).IsFTGate (phL (sgn (b.outcome t) ^ 3)) (b.corrOp t v)
      b.eb.s := by
  unfold corrOp
  by_cases h : b.outcome t = 0
  · simp only [h, ↓reduceIte, sgn_zero, one_pow, phL_one]
    exact F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
      (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.eb.hE
  · have h1 : b.outcome t = 1 := F2.eq_one_of_ne_zero h
    simp only [h1, sgn_one]
    rw [show ((-1 : ℂ)) ^ 3 = -1 by norm_num]
    exact F.transversal1_isFTGate z hMin hd (fun i => phOne_unitary (sgn_star_mul (v i)))
      (by rw [FT.transversal1]; exact hU_zPow F z hu hv) b.eb.hE

include hu hv in
/-- **Lemma 13.5, deterministic, for a CSS code with a transversal `T̄ X̄ T̄†`, with verified cat
states**: if `⨂ W` (`W_i² = 1`) is the logical `T̄ X̄ T̄† = e^{-iπ/4} S̄ X̄`, every branch is a
fault-tolerant preparation of `T|+⟩` (PPP and PCP), whatever the outcomes. -/
theorem isFTPrep {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tBar) (e : Fin (m + 1) ≃ ι)
    (b : L135Branch C m) :
    (F.toIdealDecoder z hMin hd).IsFTPrep tPlus (b.state t v W e) (b.faults t) := by
  refine F.catBlocks_correct_isFTPrep z hMin hd (k := 1) (W := fun _ => W) (fun _ => hW)
    (Ubar := fun _ => tBar) (fun _ => hU)
    (γ := fun _ i => reindexVec e ((b.rounds i).cat.state t))
    (sc := fun _ i => (b.rounds i).cat.faults t)
    (fun _ i => reindexVec_mem_filterSpace e ((b.rounds i).cat.mem_filterSpace t))
    (T := fun _ i => (b.rounds i).T) (T' := fun _ i => (b.rounds i).T')
    (G := fun _ i => (b.rounds i).G) (fun _ i => (b.rounds i).hG)
    (M := fun _ i => (b.rounds i).M) (fun _ i => (b.rounds i).hM)
    (fun _ i => (b.rounds i).mm) (B := fun _ j => (b.ecs j).op)
    (sB := fun _ j => (b.ecs j).Φ.card) (fun _ j _ => (b.ecs j).isFTEC F z hMin hd)
    (Uc := phL (sgn (b.outcome t) ^ 3)) (b.corr_isFTGate F z hMin hd hu hv)
    (b.ec₀.isFTEC F z hMin hd) (fun y => ?_) b.ψ
  simp only [IdealDecoder.blockProj, descProd, Matrix.mul_one]
  exact phL_logProj_tBar _ y

end L135Branch

variable (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
  (hMin : F.IsMinWeight) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))
  {u v : ι → F2} (hu : F.xbar 0 = Pauli.ofX u) (hv : F.zbar 0 = Pauli.ofZ v)

/-- **The Lemma 13.5 magic source of a CSS code with a transversal `T̄ X̄ T̄†`**: the branches
`L135Branch` (verified cat states of `m + 1` qubits relabelled by `e`). -/
noncomputable def lemma135Source {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tBar) {m : ℕ}
    (e : Fin (m + 1) ≃ ι) : MagicSource F z hMin hd where
  m := tPlus
  hm := by simp [tPlus]
  Branch := L135Branch C m
  state b := b.state t v W e
  faults b := b.faults t
  isFTPrep b := b.isFTPrep F z hMin hd hu hv hW hU e

end Source

/-! ### The Steane code -/

section Steane

open SteaneMagicDet (wOne wOne_mul_self hU_wOne)

/-- **The Lemma 13.5 magic source of the Steane code**: `W = e^{iπ/4} S† X` on every qubit, with
verified seven-qubit cat states. -/
noncomputable def steaneSource (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX) :
    MagicSource (C := Steane713.css) F z hMin steane_distGE :=
  lemma135Source (C := Steane713.css) F z hMin steane_distGE (u := 1) (v := 1) hX hZ
    (fun _ => wOne_mul_self) (hU_wOne hZ hX) (Equiv.refl (Fin 7))

/-- **Theorem 13.3 for the Steane code with a deterministic Lemma 13.5 magic state and verified
cat states**: a universal fault-tolerant protocol (Definition 10.5, `t = 1`) whose `T` gadget
uses the magic state `T|+⟩` prepared by measuring `T̄ X̄ T̄†` with verified cat states and
correcting by `Z̄` (no post-selection), with a teleported `S̄` correction; the `T` gadget has
branches. -/
theorem nonempty_ftProtocol_lemma135_steane :
    ∃ P : FTProtocol Steane713.code.codeSpace 1 (Fin 1 → F2), ∃ g : P.Gate₁,
      P.gate₁Logical g = Clifford.tGate (0 : Fin 1) ∧ Nonempty (P.gate₁ g).Branch := by
  obtain ⟨F, hZ, hX, hMin⟩ := HilbertStrip.CodeSim.exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨-, ⟨mb⟩, ⟨kb⟩, -, -, ⟨cb⟩, ⟨eb⟩⟩ :=
    CSSProtocol.nonempty_branches Steane713.css F z 1
  let vr : VerRound (Fin 7) 6 :=
    ⟨VerCat.none 6, ∅, fun _ => 1, fun _ _ => rfl, ∅, fun _ => 1, fun _ _ => rfl, 0⟩
  let lb : L135Branch Steane713.css 6 := ⟨0, kb, fun _ => vr, fun _ => kb, eb⟩
  let sb : SBranch (C := Steane713.css) F z :=
    ⟨0, 0, ∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩
  refine ⟨protocolMagic (C := Steane713.css) F z hMin steane_distGE (u := 1) (v := 1) hX hZ
    (steaneSource F z hMin hZ hX), true, rfl, ⟨?_⟩⟩
  exact (⟨lb, cb, mb, 0, sb, eb⟩ : MagicTBranch (steaneSource F z hMin hZ hX))

end Steane

end CSSMagicT
