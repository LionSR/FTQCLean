import FTQCLean.FT.Magic133.MagicProtocol
import FTQCSkel.FT.Magic133Det.CtrlRound

/-!
# Theorem 13.3 with the magic ancilla prepared by the deterministic Lemma 13.5 (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3) with
the deterministic clause of Lemma 13.5. The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the `T_j` gadget
is the encoded `T|+⟩` of the code of the magic ancilla (`Magic133.exists_magicFrame`). It is
prepared from any input by measuring the logical Clifford involution `T X T†` of that code
`2 t + 1` times, each round by the teleported gadget of `FTQCSkel.FT.Magic133Det.CtrlRound`,
interleaved with Knill error correction, and by applying a transversal logical Pauli correction
when the majority of the reported values is `1`. No branch is discarded and no distillation is
used. The other gadgets are those of `StabProtocol.Multi.Magic133.protocol`.

**Scope restriction:** the ancilla pairs of the rounds are given by their distance to the ideal
ancillas (see `FTQCSkel.FT.Magic133Det.CtrlRound`); the error correction between the rounds is
that of the code of the magic ancilla; storage is one layer of single-qubit faults.

Unit `g13.td_magic`.
-/

open Finset Matrix QCode CliffordCat

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep Magic133Det DistillGadget
open CliffordMeasurement (eigProj)

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F : S.Frame (Fin k) κ}
  {z : F.toLogicalFrame.ZeroState} {j : Fin k} {t : ℕ}

/-- **The data of the deterministic preparation of the magic ancilla of `T_j`**: the data of
the teleported measurement of a logical Clifford involution `C` of the code of the magic
ancilla whose frame encodes `T|+⟩` as a nonzero multiple of the magic ancilla; `T|+⟩` spans the
eigenspace `+1` of `C`, and a transversal operator `⨂ Wc` implements a logical operator `Lc`
mapping the eigenspace `-1` into it. -/
structure DetData (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    (t : ℕ) where
  /-- The data of the teleported measurement over the code of the magic ancilla. -/
  td : TeleData (magicCode F z j) (Fin 1) (Fin (magicCode F z j).rank) t
  /-- The factor of the encoded `T|+⟩`. -/
  c : ℂ
  /-- The factor is nonzero. -/
  hc0 : c ≠ 0
  /-- The frame encodes `T|+⟩` as `c` times the magic ancilla. -/
  hc : td.F.encoderMatrix td.z *ᵥ magicL = c • magicAnc F z j
  /-- The eigenspace `+1` of the measured operator is spanned by `T|+⟩`. -/
  hfix : ∀ y, ∃ a : ℂ, eigProj td.UL (0 : ZMod 2) *ᵥ y = a • magicL
  /-- The factors of the transversal correction. -/
  Wc : Fin 2 × ι → Matrix F2 F2 ℂ
  /-- The factors of the correction are unitary. -/
  hWc : ∀ p, Wc p ∈ Matrix.unitaryGroup F2 ℂ
  /-- The logical operator of the correction. -/
  Lc : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ
  /-- The transversal correction implements `Lc`. -/
  hWL : Matrix.piKron Wc * td.F.encoderMatrix td.z = td.F.encoderMatrix td.z * Lc
  /-- The correction maps the eigenspace `-1` of the measured operator into `ℂ T|+⟩`. -/
  hcorr : ∀ y, ∃ a : ℂ, Lc *ᵥ (eigProj td.UL (1 : ZMod 2) *ᵥ y) = a • magicL

omit [Fintype κ] [DecidableEq κ] in
-- SKEL unit=g13.td_magic size=L route=exists_magicFrame; C = T X T†; Wc from zbar; resetGate
/-- **The data of the deterministic preparation exist for every stabilizer code** of distance
at least `2 t + 1` and every logical qubit `j`. -/
theorem nonempty_detData (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) : Nonempty (DetData F z j t) := by
  sorry

/-- **A branch of the deterministic preparation of the magic ancilla**: an EC branch on any
input, `2 t + 1` rounds of the teleported measurement interleaved with EC branches, and the
error after the transversal correction. -/
structure DetPrepBranch (dd : DetData F z j t) (n : ℕ) where
  /-- The input. -/
  ψ : (Fin 2 × ι → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : VerKnillBranch (magicCode F z j) t
  /-- The rounds. -/
  rounds : ℕ → TeleRound dd.td n
  /-- The EC branches between the rounds. -/
  ecs : ℕ → VerKnillBranch (magicCode F z j) t
  /-- The error after the correction. -/
  eb : CSSProtocol.ErrBranch (Fin 2 × ι)

namespace DetPrepBranch

variable {dd : DetData F z j t} {n : ℕ}

/-- The reported value: the majority of the values reported by the rounds. -/
noncomputable def outcome (b : DetPrepBranch dd n) : ZMod 2 :=
  qmaj t fun i => (b.rounds i).outcome

/-- The output of the branch: the first EC, the rounds interleaved with EC, the transversal
correction when the reported value is `1`, and the error. -/
noncomputable def state (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)
    (b : DetPrepBranch dd n) : (Fin 2 × ι → F2) → ℂ :=
  (b.eb.E * FT.transversal1 (if b.outcome = 0 then fun _ => 1 else dd.Wc)) *ᵥ
    (IdealDecoder.measBlocks (fun _ i => (b.rounds i).op e tv) (fun _ i => (b.ecs i).2.op) t 1 *ᵥ
      (b.ec₀.2.op *ᵥ b.ψ))

/-- The faults of the branch. -/
noncomputable def faults (tv : ℕ) (b : DetPrepBranch dd n) : ℕ :=
  b.ec₀.faults + (IdealDecoder.blockFaults (fun _ i => (b.rounds i).faults tv)
    (fun _ i => (b.ecs i).faults) t 1 + b.eb.s)

omit [Fintype κ] [DecidableEq κ] in
-- SKEL unit=g13.td_magic size=M route=measBlocks_correct_isFTPrep_of_isMeasRound, k = 1
/-- **Lemma 13.5, deterministic form, for the magic ancilla of `T_j` of any stabilizer code**:
every branch of the preparation is a fault-tolerant preparation, in the code of the magic
ancilla, of `T|+⟩`, whatever the outcomes. -/
theorem isFTPrep (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)
    (b : DetPrepBranch dd n) : dd.td.dec.IsFTPrep magicL (b.state e tv) (b.faults tv) := by
  sorry

omit [Fintype κ] [DecidableEq κ] in
/-- **The deterministic preparation prepares the magic ancilla**: a branch with at most `t`
faults outputs a state within as many Pauli errors of `(I ⊗ T̄_j)|Φ̄⟩` as it has faults. -/
theorem state_mem_nearSpace (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι))
    (tv : ℕ) (b : DetPrepBranch dd n) (hb : b.faults tv ≤ t) :
    b.state e tv ∈ nearSpace (magicAnc F z j) (b.faults tv) := by
  have h := b.isFTPrep e tv
  unfold TeleData.dec at h
  exact mem_nearSpace_magicAnc_of_isFTPrep (F₁ := dd.td.F) (z₁ := dd.td.z) dd.td.hMin dd.td.hd
    dd.hc h hb

end DetPrepBranch

/-- The data of a branch of the `T_j` gadget: the branch of the deterministic preparation of
the magic ancilla, the Bell record of the teleportation through it, and the data of the
teleported Clifford correction. -/
structure DetMagicRec (dd : DetData F z j t) (n : ℕ) where
  /-- The branch of the preparation of the magic ancilla. -/
  prep : DetPrepBranch dd n
  /-- The record of the first Bell measurement. -/
  mx : ι → F2
  /-- The record of the first Bell measurement. -/
  mz : ι → F2
  /-- The data of the teleported Clifford correction. -/
  corr : VerTeleRec ι

variable {n : ℕ} (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)

/-- **A Kraus branch of the `T_j` gadget with the magic ancilla prepared by the deterministic
Lemma 13.5** (Protocol 13.1): the preparation, the teleportation through the magic ancilla, and
the teleported Clifford correction with an ancilla prepared from verified cat states. -/
abbrev DetTBranch (dd : DetData F z j t) :=
  Σ r : DetMagicRec dd n, KBranch (verMagic F z (Clifford.tGate_mem_hierarchy_three j)
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (r.prep.state e tv) t r.corr.r r.mx r.mz r.corr.mx r.corr.mz)

/-- The faults of a branch of the `T_j` gadget: those of the preparation of the magic ancilla,
those of the teleportations, and those of the cat verifications of the correction ancilla. -/
noncomputable def DetTBranch.faults {dd : DetData F z j t} (b : DetTBranch e tv dd) : ℕ :=
  b.1.prep.faults tv + b.2.Φ.card + b.1.corr.r.catFaults
    (stateStab (corrAnc F z (Clifford.tGate_mem_hierarchy_three j)
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) b.1.mx b.1.mz)) t

variable (F z) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))

-- SKEL unit=g13.td_magic size=S route=as VerTBranch.isFTGate with state_mem_nearSpace
/-- **The `T_j` gadget with a deterministically prepared magic ancilla is fault-tolerant**
(Protocol 13.1, Definitions 10.10 and 10.11), with no post-selection. -/
theorem DetTBranch.isFTGate (dd : DetData F z j t) (b : DetTBranch e tv dd) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.2.op (DetTBranch.faults e tv b) := by
  sorry

end Gadgets

/-! ### Existence -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- SKEL unit=g13.td_magic size=M route=Magic133.protocol with gate₁ of T_j by DetTBranch
/-- **Theorem 13.3 (Gottesman) for every stabilizer code with `k ≥ 1` logical qubits, with the
magic ancilla prepared by the deterministic Lemma 13.5**: for a code of distance at least
`2 t + 1` there is a universal fault-tolerant protocol whose preparation, error correction,
measurement, Clifford gates and storage are those of `StabProtocol.Multi.Magic133.protocol`, and
whose `T_j` gadget, for every `j`, is the gadget `DetTBranch` for some data of the
deterministic preparation: no branch is discarded and no distillation is used. -/
theorem exists_protocol_det (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : Fin k → P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.prep = ⟨VerZeroBranch F z t, fun b => b.2.op, VerZeroBranch.faults⟩ ∧
        P.ec = ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩ ∧
        ∀ j : Fin k, P.gate₁Logical (g j) = Clifford.tGate j ∧
          ∃ (n : ℕ) (e : Fin (n + 1) ≃ SelLoc (Fin 2 × ι) ⊕ CorrLoc (Fin 2 × ι)) (tv : ℕ)
            (dd : DetData F z j t),
            P.gate₁ (g j) = ⟨DetTBranch e tv dd, fun b => b.2.op, DetTBranch.faults e tv⟩ := by
  sorry

end Existence

end StabProtocol.Multi.Magic133.Det
