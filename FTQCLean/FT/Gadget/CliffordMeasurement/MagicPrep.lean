/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.StabilizerCode.CSSMagicTGadget
import FTQCLean.FT.Gadget.CliffordMeasurement.MagicCode

/-!
# The magic ancilla of the `T` gate prepared by the gadget of Lemma 13.5

For a stabilizer code on which the logical Clifford operators `T̄_j X̄_j T̄_j†` have transversal
implementations `⨂ W j`, the magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the gate `T_j` is prepared by the
deterministic gadget of Lemma 13.5 on the two ancilla blocks, and the gadget of `T_j` of
Protocol 13.1 is run on the prepared state.

* `MagicPrep.Branch`: a Kraus branch of the preparation: error correction of the code of the
  magic ancilla (`magicCode`, Knill error correction with a Shor-prepared Bell pair) on an
  arbitrary input, `2 t + 1` rounds of the cat-state measurement of the transversal operator
  `⨂ magicW` with verified cat states, interleaved with error correction, and the transversal
  correction `I ⊗ Z̄_j` when the reported sign is not that of the magic ancilla.
* `Branch.isFTPrep`: every branch is a fault-tolerant preparation, in the code of the magic
  ancilla, of the logical state of the magic ancilla (Lemma 13.5, deterministic form).
* `Branch.state_mem_nearSpace`: with `s ≤ t` faults the prepared state is within `s` Pauli errors
  of the magic ancilla.
* `PrepTBranch`, `PrepTBranch.isFTGate`: the gadget of `T_j` with the prepared ancilla is a
  fault-tolerant gate gadget, the faults of the preparation being counted with the others.
* `protocol`, `tGadget_protocol_idealShorCat_of_transversal`: Theorem 13.3 with this gadget of
  `T_j`. The Pauli error of unknown origin on the magic ancilla of
  `StabProtocol.Multi.ShorPrepared.protocol` is gone. `nonempty_prepTBranch`: the gadget has a
  branch.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 13.3, Proposition 13.4, Lemma 13.5, Protocol 13.1, Section 12.1.3.
-/

open Finset Matrix QCode CliffordCat

namespace StabProtocol.Multi

namespace MagicPrep

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared
open VerifiedCatChain (reindexVec)
open PauliFrame.CatMeasCircuit (repProd)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ} {κ : Type}

/-- **A Kraus branch of the preparation of the magic ancilla of `T_j` by the gadget of
Lemma 13.5**: an arbitrary input of the two ancilla blocks, a first error correction of the code
of the magic ancilla, the rounds of the cat-state measurement with verified cat states of
`m + 1` qubits, the error corrections between the rounds, and the error after the correction. -/
structure Branch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    (t m : ℕ) where
  /-- The input. -/
  ψ : (Fin 2 × ι → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : ShorKnillBranch (magicCode F z j) t
  /-- The rounds. -/
  rounds : ℕ → CSSMagicT.VerRound (Fin 2 × ι) m
  /-- The EC branches between the rounds. -/
  ecs : ℕ → ShorKnillBranch (magicCode F z j) t
  /-- The error after the correction. -/
  eb : StabProtocol.ErrBranch (Fin 2 × ι)

namespace Branch

variable {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState} {j : Fin k} {t m : ℕ}

/-- The reported sign: the majority of the bits reported by the rounds. -/
noncomputable def outcome (b : Branch F z j t m) : F2 :=
  majority (2 * t + 1) fun i => ∑ p, (b.rounds i).mm p

/-- The noisy correction: the transversal `I ⊗ Z̄_j` when the reported sign is not the sign of
the magic ancilla, the identity otherwise, followed by the error. -/
noncomputable def corrOp (W : ι → Matrix F2 F2 ℂ) (b : Branch F z j t m) :
    Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ :=
  if b.outcome = magicSign F z j W then b.eb.E * FT.transversal1 (fun _ => 1)
  else b.eb.E * FT.transversal1 (corrW F j)

/-- The prepared state, measuring `⨂ magicW` with the verified cats read through `e`: the
correction, after `2 t + 1` rounds interleaved with `2 t` error corrections (one block of
`QCode.IdealDecoder.measBlocks`), after the first error correction of the input. -/
noncomputable def state (W : ι → Matrix F2 F2 ℂ) (e : Fin (m + 1) ≃ Fin 2 × ι)
    (b : Branch F z j t m) : (Fin 2 × ι → F2) → ℂ :=
  b.corrOp W *ᵥ (IdealDecoder.measBlocks (fun _ i => round (magicW F W j)
    (reindexVec e ((b.rounds i).cat.state t)) (b.rounds i).G (b.rounds i).M (b.rounds i).mm)
    (fun _ i => (b.ecs i).2.op) t 1 *ᵥ (b.ec₀.2.op *ᵥ b.ψ))

/-- The number of faults of the preparation: the faulty locations of the first error correction,
of the `2 t + 1` rounds (verified cat state, controlled gates, readouts) and of the `2 t` error
corrections between them, and the number of qubits of the error after the correction. -/
def faults (b : Branch F z j t m) : ℕ :=
  b.ec₀.2.Φ.card + (IdealDecoder.blockFaults (fun _ i => (b.rounds i).cat.faults t +
    (b.rounds i).T.card + (b.rounds i).T'.card) (fun _ i => (b.ecs i).2.Φ.card) t 1 + b.eb.s)

end Branch

/-! ### The logical qubit of the code of the magic ancilla -/

section Logical

variable {κ₁ : Type} {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState} {j : Fin k}
  (F₁ : (magicCode F z j).Frame (Fin 1) κ₁) (z₁ : F₁.toLogicalFrame.ZeroState)

/-- The operator induced on the logical qubit of the code of the magic ancilla by an operator of
the two blocks. -/
noncomputable def logicalOf (A : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) :
    Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  (F₁.encoderMatrix z₁)ᴴ * A * F₁.encoderMatrix z₁

/-- The logical state of the magic ancilla in its code. -/
noncomputable def magicLog : (Fin 1 → F2) → ℂ := (F₁.encoderMatrix z₁)ᴴ *ᵥ magicAnc F z j

/-- The magic ancilla is the encoded state of its logical state. -/
theorem encoderMatrix_mulVec_magicLog :
    F₁.encoderMatrix z₁ *ᵥ magicLog F₁ z₁ = magicAnc F z j := by
  rw [magicLog, Matrix.mulVec_mulVec]
  exact F₁.toLogicalFrame.encoderMatrix_mul_conjTranspose_mulVec z₁ (magicAnc_mem_codeSpace F z j)

/-- **An operator preserving the code of the magic ancilla is a logical operator of it**: if `A`
maps the two states spanning the code space into the code space, then `A enc = enc Ā` with
`Ā = enc† A enc`. -/
theorem mul_encoderMatrix_of_mem {A : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ}
    (h₀ : A *ᵥ magicAnc F z j ∈ (magicCode F z j).codeSpace)
    (h₁ : A *ᵥ magicAnc₁ F z j ∈ (magicCode F z j).codeSpace) :
    A * F₁.encoderMatrix z₁ = F₁.encoderMatrix z₁ * logicalOf F₁ z₁ A := by
  refine Matrix.mulVec_injective <| funext <| fun x => ?_
  have hx : F₁.encoderMatrix z₁ *ᵥ x ∈ Submodule.span ℂ {magicAnc F z j, magicAnc₁ F z j} := by
    rw [← codeSpace_magicCode, ← F₁.toLogicalFrame.range_encoderMatrix z₁]
    exact LinearMap.mem_range_self _ x
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
  have hA : A *ᵥ (F₁.encoderMatrix z₁ *ᵥ x) ∈ (magicCode F z j).codeSpace := by
    rw [← hab, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact add_mem (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₁)
  simpa only [logicalOf, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
    (F₁.toLogicalFrame.encoderMatrix_mul_conjTranspose_mulVec z₁ hA).symm

/-- The measured operator is a logical operator of the code of the magic ancilla. -/
theorem piKron_magicW_mul_encoderMatrix {W : ι → Matrix F2 F2 ℂ}
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j) :
    Matrix.piKron (magicW F W j) * F₁.encoderMatrix z₁ =
      F₁.encoderMatrix z₁ * logicalOf F₁ z₁ (Matrix.piKron (magicW F W j)) := by
  refine mul_encoderMatrix_of_mem F₁ z₁ ?_ ?_
  · rw [piKron_magicW_mulVec_magicAnc hWU]
    exact Submodule.smul_mem _ _ (magicAnc_mem_codeSpace F z j)
  · rw [piKron_magicW_mulVec_magicAnc₁ hWU]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (magicAnc₁_mem_codeSpace F z j))

/-- The correction `I ⊗ Z̄_j` is a logical operator of the code of the magic ancilla. -/
theorem piKron_corrW_mul_encoderMatrix :
    Matrix.piKron (corrW F j) * F₁.encoderMatrix z₁ =
      F₁.encoderMatrix z₁ * logicalOf F₁ z₁ (Matrix.piKron (corrW F j)) := by
  refine mul_encoderMatrix_of_mem F₁ z₁ (magicAnc₁_mem_codeSpace F z j) ?_
  rw [piKron_corrW_mulVec_magicAnc₁]
  exact magicAnc_mem_codeSpace F z j

/-- The logical correction after the reported sign `o`: the identity when `o` is the sign of the
magic ancilla, the logical operator of `I ⊗ Z̄_j` otherwise. -/
noncomputable def corrLog (W : ι → Matrix F2 F2 ℂ) (o : F2) :
    Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  if o = magicSign F z j W then 1 else logicalOf F₁ z₁ (Matrix.piKron (corrW F j))

/-- **The projector of the reported sign followed by the correction lands on the magic ancilla**
(Lemma 13.5, deterministic form): the logical qubit of the code of the magic ancilla is spanned
by the logical states of `(I ⊗ T̄_j)|Φ̄⟩` and `(I ⊗ Z̄_j T̄_j)|Φ̄⟩`, eigenvectors of the measured
operator with opposite signs, and the correction exchanges them. -/
theorem corrLog_mulVec_logProj {W : ι → Matrix F2 F2 ℂ}
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j) (o : F2)
    (y : (Fin 1 → F2) → ℂ) :
    ∃ c : ℂ, corrLog F₁ z₁ W o *ᵥ
      (logProj (logicalOf F₁ z₁ (Matrix.piKron (magicW F W j))) o *ᵥ y) = c • magicLog F₁ z₁ := by
  have hlog : ∀ (A : Matrix (Fin 2 × ι → F2) (Fin 2 × ι → F2) ℂ) (ψ : (Fin 2 × ι → F2) → ℂ),
      ψ ∈ (magicCode F z j).codeSpace →
        logicalOf F₁ z₁ A *ᵥ ((F₁.encoderMatrix z₁)ᴴ *ᵥ ψ) =
          (F₁.encoderMatrix z₁)ᴴ *ᵥ (A *ᵥ ψ) := fun A ψ hψ => by
    simpa only [logicalOf, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
      congrArg (fun w => (F₁.encoderMatrix z₁)ᴴ *ᵥ (A *ᵥ w))
        (F₁.toLogicalFrame.encoderMatrix_mul_conjTranspose_mulVec z₁ hψ)
  set σ := sgn (magicSign F z j W) with hσ
  set v₁ := (F₁.encoderMatrix z₁)ᴴ *ᵥ magicAnc₁ F z j with hv₁
  have hy : ∃ a b : ℂ, y = a • magicLog F₁ z₁ + b • v₁ := by
    have hx : F₁.encoderMatrix z₁ *ᵥ y ∈
        Submodule.span ℂ {magicAnc F z j, magicAnc₁ F z j} := by
      rw [← codeSpace_magicCode, ← F₁.toLogicalFrame.range_encoderMatrix z₁]
      exact LinearMap.mem_range_self _ y
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    refine ⟨a, b, ?_⟩
    have h := congrArg ((F₁.encoderMatrix z₁)ᴴ *ᵥ ·) hab
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      F₁.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z₁, Matrix.one_mulVec] at h
    rw [← h, magicLog, hv₁]
  obtain ⟨a, b, rfl⟩ := hy
  have hU₀ : logicalOf F₁ z₁ (Matrix.piKron (magicW F W j)) *ᵥ magicLog F₁ z₁ =
      σ • magicLog F₁ z₁ := by
    rw [magicLog, hlog _ _ (magicAnc_mem_codeSpace F z j), piKron_magicW_mulVec_magicAnc hWU,
      Matrix.mulVec_smul]
  have hU₁ : logicalOf F₁ z₁ (Matrix.piKron (magicW F W j)) *ᵥ v₁ = -(σ • v₁) := by
    rw [hv₁, hlog _ _ (magicAnc₁_mem_codeSpace F z j), piKron_magicW_mulVec_magicAnc₁ hWU,
      Matrix.mulVec_neg, Matrix.mulVec_smul]
  have hP : logProj (logicalOf F₁ z₁ (Matrix.piKron (magicW F W j))) o *ᵥ
      (a • magicLog F₁ z₁ + b • v₁) =
        ((1 + sgn o * σ) / 2 * a) • magicLog F₁ z₁ + ((1 - sgn o * σ) / 2 * b) • v₁ := by
    rw [logProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hU₀, hU₁]
    module
  rw [hP, corrLog]
  by_cases ho : o = magicSign F z j W
  · have h1 : sgn o * σ = 1 := by rw [ho, hσ, sgn_mul_self]
    refine ⟨a, ?_⟩
    rw [ite_eq_left ho, Matrix.one_mulVec, h1]
    module
  · have ho' : o = magicSign F z j W + 1 := by
      rcases F2.eq_zero_or_eq_one o with h | h <;>
        rcases F2.eq_zero_or_eq_one (magicSign F z j W) with h' | h' <;>
        simp_all [F2.add_self]
    have h1 : sgn o * σ = -1 := by
      rw [ho', sgn_add, sgn_one, hσ, mul_right_comm, sgn_mul_self, one_mul]
    have hC : logicalOf F₁ z₁ (Matrix.piKron (corrW F j)) *ᵥ v₁ = magicLog F₁ z₁ := by
      rw [hv₁, hlog _ _ (magicAnc₁_mem_codeSpace F z j), piKron_corrW_mulVec_magicAnc₁, magicLog]
    refine ⟨b, ?_⟩
    rw [ite_eq_right ho, h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hC]
    module

/-- The one-qubit Hermitian Pauli matrices are unitary. -/
theorem siteHerm_mem_unitaryGroup (a b : F2) : siteHerm a b ∈ Matrix.unitaryGroup F2 ℂ := by
  have h : star (siteHerm a b) = siteHerm a b := by
    ext t s
    rw [Matrix.star_apply]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp [siteHerm, F2.add_self]
  rw [Matrix.mem_unitaryGroup_iff, h, siteHerm_mul_self]

omit [DecidableEq ι] in
theorem corrW_mem_unitaryGroup (p : Fin 2 × ι) : corrW F j p ∈ Matrix.unitaryGroup F2 ℂ := by
  unfold corrW
  split_ifs
  · exact Submonoid.one_mem _
  · exact siteHerm_mem_unitaryGroup _ _

variable [Fintype κ₁] [DecidableEq κ₁] {t m : ℕ} (hMin₁ : F₁.IsMinWeight)
  (hd₁ : (magicCode F z j).DistGE (2 * t + 1))

/-- The correction branch is a fault-tolerant gate gadget of the code of the magic ancilla for
the logical correction. -/
theorem Branch.corr_isFTGate (W : ι → Matrix F2 F2 ℂ) (b : Branch F z j t m) :
    (F₁.toIdealDecoder z₁ hMin₁ hd₁).IsFTGate (corrLog F₁ z₁ W b.outcome) (b.corrOp W)
      b.eb.s := by
  unfold Branch.corrOp corrLog
  by_cases h : b.outcome = magicSign F z j W
  · rw [ite_eq_left h, ite_eq_left h]
    exact F₁.transversal1_isFTGate z₁ hMin₁ hd₁ (fun _ => SteaneFTProtocol.one_unitary)
      (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.eb.hE
  · rw [ite_eq_right h, ite_eq_right h]
    exact F₁.transversal1_isFTGate z₁ hMin₁ hd₁ corrW_mem_unitaryGroup
      (by rw [FT.transversal1]; exact piKron_corrW_mul_encoderMatrix F₁ z₁) b.eb.hE

/-- **Lemma 13.5, deterministic form, for the magic ancilla of `T_j`, with verified cat states**
(transversal `T̄_j X̄_j T̄_j†`): every branch of the preparation is a fault-tolerant preparation,
in the code of the magic ancilla, of the logical state of `(I ⊗ T̄_j)|Φ̄⟩`, whatever the
outcomes. -/
theorem Branch.isFTPrep {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j)
    (e : Fin (m + 1) ≃ Fin 2 × ι) (b : Branch F z j t m) :
    (F₁.toIdealDecoder z₁ hMin₁ hd₁).IsFTPrep (magicLog F₁ z₁) (b.state W e) b.faults := by
  refine F₁.catBlocks_correct_isFTPrep z₁ hMin₁ hd₁ (k := 1) (W := fun _ => magicW F W j)
    (fun _ => magicW_mul_self F hW j)
    (Ubar := fun _ => logicalOf F₁ z₁ (Matrix.piKron (magicW F W j)))
    (fun _ => piKron_magicW_mul_encoderMatrix F₁ z₁ hWU)
    (γ := fun _ i => reindexVec e ((b.rounds i).cat.state t))
    (sc := fun _ i => (b.rounds i).cat.faults t)
    (fun _ i => VerifiedCatChain.reindexVec_mem_filterSpace e
      ((b.rounds i).cat.mem_filterSpace t))
    (T := fun _ i => (b.rounds i).T) (T' := fun _ i => (b.rounds i).T')
    (G := fun _ i => (b.rounds i).G) (fun _ i => (b.rounds i).hG)
    (M := fun _ i => (b.rounds i).M) (fun _ i => (b.rounds i).hM)
    (fun _ i => (b.rounds i).mm) (B := fun _ i => (b.ecs i).2.op)
    (sB := fun _ i => (b.ecs i).2.Φ.card)
    (fun _ i _ => ShorKnillBranch.isFTEC F₁ z₁ hMin₁ hd₁ (b.ecs i))
    (Uc := corrLog F₁ z₁ W b.outcome) (b.corr_isFTGate F₁ z₁ hMin₁ hd₁ W)
    (ShorKnillBranch.isFTEC F₁ z₁ hMin₁ hd₁ b.ec₀) (fun y => ?_) b.ψ
  simp only [IdealDecoder.blockProj, VerifiedCatChain.descProd, Matrix.mul_one]
  exact corrLog_mulVec_logProj F₁ z₁ hWU _ y

end Logical

namespace Branch

variable {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState} {j : Fin k} {t m : ℕ}

/-- **The magic ancilla prepared by the gadget of Lemma 13.5 is close to the ideal one**
(Lemma 13.5, deterministic form, for the state `(I ⊗ T̄_j)|Φ̄⟩`). Let the code have distance at
least `2 t + 1` and let `⨂ W` (`W_i² = 1`) implement the logical `T_j X_j T_j†`. A branch of the
preparation with `s ≤ t` faults outputs a state within `s` Pauli errors of the magic ancilla. -/
theorem state_mem_nearSpace (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ}
    (hW : ∀ i, W i * W i = 1)
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j)
    (e : Fin (m + 1) ≃ Fin 2 × ι) (b : Branch F z j t m) (hb : b.faults ≤ t) :
    b.state W e ∈ nearSpace (magicAnc F z j) b.faults := by
  obtain ⟨F₁, hMin₁⟩ := exists_frame_fin (magicCode F z j) (numLogical_magicCode F z j)
  obtain ⟨z₁⟩ := StabCode.LogicalFrame.nonempty_zeroState F₁.toLogicalFrame
  have hd₁ := distGE_magicCode F z j hd
  have h := Gadget.IsPrep.mem_nearSpace hMin₁
    ((Gadget.isPrep_iff_isFTPrep F₁ z₁ hMin₁ hd₁).mpr (b.isFTPrep F₁ z₁ hMin₁ hd₁ hW hWU e)) hb
  rwa [encoderMatrix_mulVec_magicLog] at h

end Branch

/-! ### The gadget of `T_j` with the prepared ancilla -/

/-- The classical data of the gadget of `T_j` after the preparation of its ancilla: the Bell
record of the teleportation through the magic ancilla and the data of the teleported Clifford
correction. -/
structure TRec (ι : Type) where
  /-- The record of the first Bell measurement. -/
  mx : ι → F2
  /-- The record of the first Bell measurement. -/
  mz : ι → F2
  /-- The data of the teleported Clifford correction. -/
  corr : TeleRec ι

variable [Fintype κ] [DecidableEq κ]

/-- **A Kraus branch of the gadget of `T_j` with the magic ancilla prepared by the gadget of
Lemma 13.5** (Protocol 13.1): a branch of the preparation, the teleportation through the
prepared state, and the teleported Clifford correction with a Shor-prepared ancilla. -/
abbrev PrepTBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    (t m : ℕ) (W : ι → Matrix F2 F2 ℂ) (e : Fin (m + 1) ≃ Fin 2 × ι) :=
  Σ r : Branch F z j t m × TRec ι, KBranch (shorMagic F z (Clifford.tGate_mem_hierarchy_three j)
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) (r.1.state W e) t
    r.2.corr.ρ r.2.corr.ψ₀ r.2.mx r.2.mz r.2.corr.mx r.2.corr.mz)

variable (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
  {t : ℕ} (hd : S.DistGE (2 * t + 1))

/-- **The gadget of `T_j` with the magic ancilla prepared by the gadget of Lemma 13.5 is
fault-tolerant** (Theorem 13.3, Protocol 13.1): its faults are the faults of the preparation and
the faulty locations of the teleportations. -/
theorem PrepTBranch.isFTGate {j : Fin k} {m : ℕ} {W : ι → Matrix F2 F2 ℂ}
    (hW : ∀ i, W i * W i = 1)
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j)
    {e : Fin (m + 1) ≃ Fin 2 × ι} (b : PrepTBranch F z j t m W e) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.2.op
      (b.1.1.faults + b.2.Φ.card) := by
  by_cases h : b.1.1.faults ≤ t
  · exact (Gadget.isGa_iff_isFTGate F z hMin hd).mp
      (shorMagic_hilbert_isGa S hd F z hMin (Clifford.tGate_mem_hierarchy_three j)
        (b.1.1.state_mem_nearSpace hd hW hWU e h) b.1.2.corr.ρ b.1.2.corr.ψ₀ b.1.2.mx b.1.2.mz
        b.1.2.corr.mx b.1.2.corr.mz (A := fun _ => Unit) (fun _ => b.2.isFault) _)
  · exact ⟨fun r hr => absurd hr (by omega), fun r hr => absurd hr (by omega)⟩

/-! ### The protocol -/

variable {κ' : Type} [NeZero k]

/-- **Theorem 13.3 for a stabilizer code with `k ≥ 1` logical qubits per block on which the
logical operators `T_j X_j T_j†` are transversal, with the magic ancilla prepared by the gadget
of Lemma 13.5** (Definition 10.5). The gadgets are those of
`StabProtocol.Multi.ShorPrepared.protocol`, except the gadget of `T_j`: its magic ancilla
`(I ⊗ T̄_j)|Φ̄⟩` is prepared on the two ancilla blocks by the deterministic gadget of Lemma 13.5
(`MagicPrep.Branch`), measuring the transversal operator `⨂ magicW` with verified cat states
(`m + 1 = 2 n` qubits, relabelled by `e`), and every fault of the preparation is counted.

What remains idealised or restricted: the code must have transversal implementations `⨂ W j`
of the logical Clifford operators `T_j X_j T_j†` (hypotheses `hW`, `hWU`; the proof of
Lemma 13.5 for gadgets that are not transversal is not applied to the two ancilla blocks); the
error correction inside the preparation of the magic ancilla is that of the two-block code
`magicCode` of the ancilla, not of the two blocks separately, and its correction step is the
transversal `I ⊗ Z̄_j` followed by an arbitrary error on `s` qubits counted as `s` faults; the
cat states of the Shor preparations are ideal cat states followed by a fault location on each
cat qubit; the cat states of the measurement gadget are arbitrary states passing the cat
filter. -/
noncomputable def protocol [Finite κ'] (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (hMin₂ : F₂.IsMinWeight) (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
    {W : Fin k → ι → Matrix F2 F2 ℂ} (hW : ∀ j i, W j i * W j i = 1)
    (hWU : ∀ j, Matrix.piKron (W j) * F.encoderMatrix z = F.encoderMatrix z * tConjX j)
    {m : ℕ} (e : Fin (m + 1) ≃ Fin 2 × ι) :
    FTProtocol S.codeSpace t (Fin k → F2) where
  dec := F.toIdealDecoder z hMin hd
  prepState := Pi.single 0 1
  prepState_ne_zero h := by
    have h0 := congrFun h 0
    simp at h0
  prep := ⟨ShorZeroBranch F z t, fun b => b.2.op, fun b => b.2.Φ.card⟩
  prep_ft b := b.isFTPrep F z hMin hd
  Outcome := Fin k → F2
  measProj o := Matrix.single o o 1
  measProj_isHermitian o := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
  measProj_mul_self o := by rw [Matrix.single_mul_single_same, mul_one]
  sum_measProj := Matrix.sum_single_one
  Residual := ι → F2
  meas := ⟨SeqBranch S, SeqBranch.outcome t f, SeqBranch.op k t (zWs F),
    SeqBranch.faults k t⟩
  meas_ft b := SeqBranch.isFTMeas F z hMin hd hf b
  Gate₁ := Fin k ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 ≠ p.2}
  gate₁Logical := blockGate₁
  gate₁ g := match g with
    | Sum.inl j => ⟨ShorCliffBranch F z (hadC j) t, fun b => b.2.op, fun b => b.2.Φ.card⟩
    | Sum.inr (Sum.inl j) => ⟨PrepTBranch F z j t m (W j) e, fun b => b.2.op,
        fun b => b.1.1.faults + b.2.Φ.card⟩
    | Sum.inr (Sum.inr p) => ⟨ShorCliffBranch F z (cnotC p) t, fun b => b.2.op,
        fun b => b.2.Φ.card⟩
  gate₁_ft g b := match g, b with
    | Sum.inl _, b => ShorCliffBranch.isFTGate F z hMin hd b
    | Sum.inr (Sum.inl j), b => PrepTBranch.isFTGate F z hMin hd (hW j) (hWU j) b
    | Sum.inr (Sum.inr _), b => ShorCliffBranch.isFTGate F z hMin hd b
  Gate := Fin k × Fin k
  arity _ := 2
  gateLogical g := crossCNOTBlocks g.1 g.2
  gate g := ⟨ShorCXBranch F₂ z₂ g.1 g.2 t,
    fun b => b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm,
    fun b => b.2.Φ.card⟩
  gate_ft _ b := ShorCXBranch.isFTBlockGate F z hMin hd F₂ z₂ hMin₂ hF₂ b
  universal := isUniversal_blocks
  storage := ⟨StabProtocol.ErrBranch ι, fun b => b.E * FT.transversal1 (fun _ => 1),
    StabProtocol.ErrBranch.s⟩
  storage_ft b := F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
    (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.hE
  ec := ⟨ShorKnillBranch S t, fun b => b.2.op, fun b => b.2.Φ.card⟩
  ec_ft b := ShorKnillBranch.isFTEC F z hMin hd b
  switch := none

/-- **The gadget of `T_j` of Theorem 13.3 with its magic ancilla prepared by the gadget of
Lemma 13.5, for a stabilizer code with transversal `T_j X_j T_j†`; the cat states of the Shor
preparations and of the measurement gadget remain idealised.** In the protocol
`MagicPrep.protocol` the branches of the gadget of `T_j` are the branches `PrepTBranch`, whose
faults are the faults of the preparation of the magic ancilla (all its locations: the verified
cat states, the controlled gates, the readouts, the error corrections, the correction) and the
faulty locations of the two teleportations; every such branch is a fault-tolerant gate gadget
for `T_j`. -/
theorem tGadget_protocol_idealShorCat_of_transversal [Finite κ'] (F : S.Frame (Fin k) κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (hMin₂ : F₂.IsMinWeight) (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
    {W : Fin k → ι → Matrix F2 F2 ℂ} (hW : ∀ j i, W j i * W j i = 1)
    (hWU : ∀ j, Matrix.piKron (W j) * F.encoderMatrix z = F.encoderMatrix z * tConjX j)
    {m : ℕ} (e : Fin (m + 1) ≃ Fin 2 × ι) (j : Fin k) :
    (protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂ hW hWU e).gate₁ (Sum.inr (Sum.inl j)) =
        ⟨PrepTBranch F z j t m (W j) e, fun b => b.2.op, fun b => b.1.1.faults + b.2.Φ.card⟩ ∧
      ∀ b : PrepTBranch F z j t m (W j) e,
        (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.2.op
          (b.1.1.faults + b.2.Φ.card) :=
  ⟨rfl, fun b => PrepTBranch.isFTGate F z hMin hd (hW j) (hWU j) b⟩

omit [Fintype κ] [DecidableEq κ] [NeZero k] in
/-- **The gadget of `T_j` with a prepared magic ancilla has a branch**: the fault-free branch
with zero records. -/
theorem nonempty_prepTBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (j : Fin k) (t m : ℕ) (W : ι → Matrix F2 F2 ℂ) (e : Fin (m + 1) ≃ Fin 2 × ι) :
    Nonempty (PrepTBranch F z j t m W e) := by
  have hc : Nonempty (VerifiedCatChain.VerCat m) :=
    ⟨⟨∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩, fun _ _ => ∅, fun _ _ _ => 1,
      fun _ _ => ⟨fun l hl => absurd hl (Finset.notMem_empty l),
        fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩
  obtain ⟨c⟩ := hc
  exact ⟨⟨(⟨0, ⟨⟨0, 0, 0, 0⟩, Classical.arbitrary _⟩,
    fun _ => ⟨c, ∅, fun _ => 1, fun _ _ => rfl, ∅, fun _ => 1, fun _ _ => rfl, 0⟩,
    fun _ => ⟨⟨0, 0, 0, 0⟩, Classical.arbitrary _⟩, ⟨1, 0, one_mem_siteErrors 0⟩⟩,
    ⟨0, 0, ⟨0, 0, 0, 0⟩⟩), Classical.arbitrary _⟩⟩

end MagicPrep

end StabProtocol.Multi
