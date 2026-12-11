/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NoisyDeformation

/-!
# The patch rotation with repeated rounds of syndrome measurement

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.4 (Figure 17.24) and
§17.3.5.

`FTQCLean.FT.PatchRotationAllL` certifies the rotation as a protocol of thirteen rounds, each
measured once. A fault-tolerant rotation measures the checks of each of its eight codes (four
merged, four split) `T + 1` times, and its decoders correct after each transition. This file
gives that protocol as an operator and the law of a run whose residual after each transition is
a stabilizer of the code reached there.

## Main definitions

* `CodeDeformation.Stage.IsCSS`: generators of different types commute, and each logical
  representative commutes with the generators of the other type.
* `CodeDeformation.withChecks ks P`: the rounds of `P`, the `i`-th followed by `ks[i]` rounds
  of measurement of all generators (`X` then `Z`) of the stage it reaches.
* `CodeDeformation.Seg`: a segment of a noisy run (rounds with Pauli errors before each, and a
  Pauli correction at its end); `segsOK`: the residual of every segment is a product of
  generators of the stage reached; `segsOp`, `segsIdeal`.
* `PatchRotation.rotRoundsT L T`, `rotProtoT L T`: the rotation with `T + 1` rounds of
  syndrome measurement after each of its four merges and four splits.

## Main statements

* `CodeDeformation.isCSS_of_spanOK`: certified rounds keep the CSS type.
* `CodeDeformation.spanOK_withChecks`: inserting syndrome rounds keeps a protocol certified.
* `CodeDeformation.segs_law`: a run whose segments are `segsOK` is a scalar multiple of the
  ideal branch for the shifted outcomes.
* `PatchRotation.rotationT_allL`: every branch of `rotProtoT L T` rotates the patch, up to
  signs and a logical frame.
* `PatchRotation.rotation_segs_frame`: a segmented noisy run of `rotProtoT L T` followed by a
  Pauli operator that fixes the signs and the frame takes the initial code to the rotated code
  with trivial signs, and `X̄`, `Z̄` of the data patch to those of the rotated patch exactly.

## Restrictions

Phenomenological model of `FTQCLean.FT.NoisyDeformation`: Pauli errors between ideal projective
rounds; a wrong report is classical data of the decoder and does not enter the operator. The
four ancilla patches are in their stabilizer states at the start (`stageD`).
-/

open Finset Matrix

namespace CodeDeformation

variable {n : ℕ}

/-- A stage is of CSS type: `X` and `Z` generators commute, and each logical representative
commutes with the generators of the other type. -/
def Stage.IsCSS (s : Stage n) : Prop :=
  (∀ g ∈ s.gens true, ∀ h ∈ s.gens false, g ⬝ᵥ h = 0) ∧
    ∀ τ, ∀ g ∈ s.gens (!τ), s.logical τ ⬝ᵥ g = 0

/-- The round measuring every generator of type `τ` of a stage. -/
def Stage.checkRound (s : Stage n) (τ : Bool) : Round n := ⟨τ, s.gens τ⟩

/-- `k` rounds of syndrome measurement at the stage `s`: all `X` generators, then all `Z`
generators, `k` times. -/
def Stage.syndromeRounds (s : Stage n) (k : ℕ) : List (Round n × Stage n) :=
  (List.replicate k [(s.checkRound true, s), (s.checkRound false, s)]).flatten

/-- The rounds of `P`, the `i`-th followed by `ks[i]` rounds of syndrome measurement at the
stage it reaches (none when `ks` is too short). -/
def withChecks : List ℕ → List (Round n × Stage n) → List (Round n × Stage n)
  | _, [] => []
  | ks, (r, s) :: rest => (r, s) :: (s.syndromeRounds (ks.headD 0) ++ withChecks ks.tail rest)

/-- **Measuring the generators of a CSS stage again is a certified round** that stays at the
stage. -/
theorem spanStep_checkRound {s : Stage n} (hs : s.IsCSS) (τ : Bool) :
    SpanStep (s.checkRound τ) s s := by
  -- SKEL unit=g17.rotation_rounds size=S route=subset_combSpan_gens; x + x = 0; hs both parts
  sorry

/-- **Inserting syndrome rounds keeps a protocol certified.** -/
theorem spanOK_withChecks : ∀ (s : Stage n) (P : List (Round n × Stage n)) (ks : List ℕ),
    SpanOK s P → (∀ rs ∈ P, rs.2.IsCSS) → SpanOK s (withChecks ks P) := by
  -- SKEL unit=g17.rotation_rounds size=M route=induction on P; inner induction on replicate
  sorry

/-- Inserting syndrome rounds does not change the last stage. -/
theorem lastStage_withChecks : ∀ (s : Stage n) (P : List (Round n × Stage n)) (ks : List ℕ),
    lastStage s (withChecks ks P) = lastStage s P := by
  -- SKEL unit=g17.rotation_rounds size=S route=induction on P; lastStage of syndromeRounds is s
  sorry

/-- **A stage of CSS type has a nonzero state**, for suitable signs: measure all `X`
generators and then all `Z` generators on any nonzero state; some branch survives. -/
theorem Stage.exists_ne_zero_of_isCSS {s : Stage n} (hs : s.IsCSS) :
    ∃ (σ : Bool → ℕ → F2) (ψ : (Fin n → F2) → ℂ), ψ ≠ 0 ∧ InStage s σ ψ := by
  -- SKEL unit=g17.rotation_rounds size=M route=two check rounds from the stage without generators
  sorry

/-- **Certified rounds keep the CSS type**: every stage of a span-certified list of rounds
started at a stage of CSS type is of CSS type. -/
theorem isCSS_of_spanOK : ∀ (s : Stage n) (P : List (Round n × Stage n)), SpanOK s P →
    s.IsCSS → ∀ rs ∈ P, rs.2.IsCSS := by
  -- SKEL unit=g17.rotation_rounds size=M route=carry a nonzero state; protocol_sound; see unit
  sorry

/-- **A segment of a noisy run**: the rounds `P` with true outcomes `o` and the Pauli error
`X^{x i} Z^{z i}` before round `i`, followed by the Pauli operator `X^{xf} Z^{zf}` (the
correction applied at the end of the segment, together with the last error). -/
structure Seg (n : ℕ) where
  /-- The rounds of the segment. -/
  P : Protocol n
  /-- The true outcomes of the rounds. -/
  o : ℕ → ℕ → F2
  /-- The `X` part of the error before each round. -/
  x : ℕ → Fin n → F2
  /-- The `Z` part of the error before each round. -/
  z : ℕ → Fin n → F2
  /-- The `X` part of the final Pauli operator. -/
  xf : Fin n → F2
  /-- The `Z` part of the final Pauli operator. -/
  zf : Fin n → F2

/-- The operator applied by a segment. -/
noncomputable def Seg.op (g : Seg n) : Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  pauliErr g.xf g.zf * noisyBranch g.P g.o g.x g.z

/-- The ideal branch of a segment: its rounds with the outcomes shifted by the errors. -/
noncomputable def Seg.ideal (g : Seg n) : Matrix (Fin n → F2) (Fin n → F2) ℂ :=
  protoBranch g.P (shiftOuts g.P g.o g.x g.z 0 0)

/-- A segment started at the stage `s` is certified and its total residual is a product of
generators of the stage it reaches. -/
def Seg.OK (s : Stage n) (g : Seg n) : Prop :=
  ProtocolOK s g.P ∧
    (∃ cx, g.xf + accErr g.P g.x 0 = selVec ((finalStage s g.P).gens true) cx) ∧
    ∃ cz, g.zf + accErr g.P g.z 0 = selVec ((finalStage s g.P).gens false) cz

/-- Every segment of a run started at `s` is `Seg.OK` at the stage where it starts. -/
def segsOK : Stage n → List (Seg n) → Prop
  | _, [] => True
  | s, g :: l => g.OK s ∧ segsOK (finalStage s g.P) l

/-- The operator applied by a list of segments, the head first. -/
noncomputable def segsOp : List (Seg n) → Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [] => 1
  | g :: l => segsOp l * g.op

/-- The ideal branch of a list of segments, the head first. -/
noncomputable def segsIdeal : List (Seg n) → Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [] => 1
  | g :: l => segsIdeal l * g.ideal

/-- **The law of a segmented noisy run.** If the residual of every segment is a product of
generators of the stage reached at its end, the run acts on the states of the initial stage
(with signs `σ`) as a scalar multiple of its ideal branch. -/
theorem segs_law : ∀ (s : Stage n) (l : List (Seg n)), segsOK s l → ∀ σ : Bool → ℕ → F2,
    ∃ κ : ℂ, ∀ ψ : (Fin n → F2) → ℂ, InStage s σ ψ →
      segsOp l *ᵥ ψ = κ • (segsIdeal l *ᵥ ψ) := by
  -- SKEL unit=g17.rotation_rounds size=M route=induction on l; noisy_law, then protocol_sound
  sorry

/-- The ideal branch of a list of segments is a branch of the concatenated protocol. -/
theorem segsIdeal_eq_protoBranch (l : List (Seg n)) :
    ∃ o' : ℕ → ℕ → F2, segsIdeal l = protoBranch (l.flatMap Seg.P) o' := by
  -- SKEL unit=g17.rotation_rounds size=M route=protoBranch of an append; glue the outcome words
  sorry

end CodeDeformation

namespace PatchRotation

open CodeDeformation

/-- The numbers of syndrome rounds after the thirteen rounds of the rotation: `T + 1` after
each of the four merges and the four splits, none after a seam preparation or the relabelling. -/
def rotReps (T : ℕ) : List ℕ :=
  [0, T + 1, 0, T + 1, 0, T + 1, 0, T + 1, T + 1, T + 1, T + 1, T + 1, 0]

/-- **The rounds of the fault-tolerant rotation**: those of `rotRounds L`, with `T + 1` rounds
of syndrome measurement of the current code after each merge and each split. -/
def rotRoundsT (L T : ℕ) : List (Round (N L) × Stage (N L)) :=
  withChecks (rotReps T) (rotRounds L)

/-- The rotation with repeated rounds as a protocol. -/
noncomputable def rotProtoT (L T : ℕ) : Protocol (N L) :=
  spanProtocol (stageD L) (rotRoundsT L T)

variable {L : ℕ}

/-- **The initial stage of the rotation is of CSS type**: the checks of the data patch and of
the four ancilla patches commute, and `X̄_D`, `Z̄_D` commute with the checks of the other type. -/
theorem isCSS_stageD (hL : 2 ≤ L) : (stageD L).IsCSS := by
  -- SKEL unit=g17.rotation_rounds size=M route=checkSupp_dot_checkSupp, O empty; boxes separated
  sorry

/-- **Every stage of the rotation is of CSS type**, and so is its initial stage. -/
theorem isCSS_rotRounds (hL : 2 ≤ L) :
    (stageD L).IsCSS ∧ ∀ rs ∈ rotRounds L, rs.2.IsCSS :=
  ⟨isCSS_stageD hL, isCSS_of_spanOK _ _ (spanOK_rotRounds hL) (isCSS_stageD hL)⟩

/-- **The rotation with repeated rounds is certified**, for every `L ≥ 2` and every `T`. -/
theorem spanOK_rotRoundsT (hL : 2 ≤ L) (T : ℕ) : SpanOK (stageD L) (rotRoundsT L T) :=
  spanOK_withChecks _ _ _ (spanOK_rotRounds hL) (isCSS_rotRounds hL).2

/-- The rotation with repeated rounds ends at the rotated stage. -/
theorem lastStage_rotRoundsT (L T : ℕ) : lastStage (stageD L) (rotRoundsT L T) = stageRot L := by
  rw [rotRoundsT, lastStage_withChecks, lastStage_rotRounds]

/-- **Every branch of the rotation with repeated rounds rotates the patch** (Fig. 17.24): for
all signs `σ` of the initial stage and all outcomes `o` there are signs `σ'` and frame bits `ε`
such that the output lies in the final code with signs `σ'`, `X̄_rot` acts on it as `±X̄_D` on
the input and `Z̄_rot` as `±Z̄_D`. -/
theorem rotationT_allL (hL : 2 ≤ L) (T : ℕ) (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (N L) → F2) → ℂ,
      InStage (stageD L) σ ψ →
        InStage (stageRot L) σ' (protoBranch (rotProtoT L T) o *ᵥ ψ) ∧
        op true (Xr L) *ᵥ (protoBranch (rotProtoT L T) o *ᵥ ψ) =
          sgn (ε true) • (protoBranch (rotProtoT L T) o *ᵥ (op true (X0 L) *ᵥ ψ)) ∧
        op false (Zr L) *ᵥ (protoBranch (rotProtoT L T) o *ᵥ ψ) =
          sgn (ε false) • (protoBranch (rotProtoT L T) o *ᵥ (op false (Z0 L) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _
    (protocolOK_spanProtocol _ _ (spanOK_rotRoundsT hL T)) σ o
  rw [finalStage_spanProtocol, lastStage_rotRoundsT] at h
  exact ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, (h ψ hψ).2 true, (h ψ hψ).2 false⟩⟩

/-- **A segmented noisy rotation with its frame fixed.** Let a noisy run of the rotation with
repeated rounds be cut into segments whose residuals are stabilizers of the codes reached
(`segsOK`). There are signs `σ'` of the final generators and frame bits `ε`, determined by the
run, such that for every Pauli operator `X^{fx} Z^{fz}` that anticommutes with exactly the
generators of sign `1` and with the logical representatives of frame bit `1`, the run followed
by `X^{fx} Z^{fz}` takes every state of the initial stage with trivial signs to a state of the
rotated stage with trivial signs, and takes `X̄_D`, `Z̄_D` to `X̄_rot`, `Z̄_rot` exactly. -/
theorem rotation_segs_frame (hL : 2 ≤ L) (T : ℕ) {l : List (Seg (N L))}
    (hl : l.flatMap Seg.P = rotProtoT L T) (hok : segsOK (stageD L) l) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ fx fz : Fin (N L) → F2,
      (∀ j (h : j < ((stageRot L).gens true).length),
        fz ⬝ᵥ ((stageRot L).gens true)[j] = σ' true j) →
      (∀ j (h : j < ((stageRot L).gens false).length),
        fx ⬝ᵥ ((stageRot L).gens false)[j] = σ' false j) →
      fz ⬝ᵥ Xr L = ε true → fx ⬝ᵥ Zr L = ε false →
      ∀ ψ : (Fin (N L) → F2) → ℂ, InStage (stageD L) 0 ψ →
        InStage (stageRot L) 0 ((pauliErr fx fz * segsOp l) *ᵥ ψ) ∧
        op true (Xr L) *ᵥ ((pauliErr fx fz * segsOp l) *ᵥ ψ) =
          (pauliErr fx fz * segsOp l) *ᵥ (op true (X0 L) *ᵥ ψ) ∧
        op false (Zr L) *ᵥ ((pauliErr fx fz * segsOp l) *ᵥ ψ) =
          (pauliErr fx fz * segsOp l) *ᵥ (op false (Z0 L) *ᵥ ψ) := by
  -- SKEL unit=g17.rotation_rounds size=L route=segs_law at σ = 0, then rotationT_allL; see unit
  sorry

end PatchRotation
