/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135Gadgets
import FTQCLean.FT.Lemma135General
import FTQCLean.FT.GeneralCode.Protocol

/-!
# Lemma 13.5, deterministic clause, for transversal implementations: the correction constructed

`StabCode.Frame.catBlocks_correct_isFTPrep` takes the logical correction `U_c` and the fact that
it maps the measured state into the line of the target as hypotheses. Here both are derived, as
in the proof of Lemma 13.5: the measured operators are `U_a = V P_a V†` for generators `P_a` of
the stabilizer of a stabilizer state `|ξ⟩`, the reported values form the syndrome of a Pauli
operator `Q`, and the correction is `V Q V†`, a Clifford gate when `V` is in the third level of
the Clifford hierarchy.

* `StabCode.Frame.catBlocks_derived_isFTPrep`: the cat-state measurements of the transversal
  operators `⨂ W a` implementing `V P_a V†`, followed by a fault-tolerant gate branch for
  `V Q V†`, prepare `V |ξ⟩` whatever the outcomes.
* `StabCode.Frame.lemma135_deterministic_of_involutions`: for a code with a transversal
  implementation of every logical Clifford gate and `V ∈ C₃`, with cat states prepared and
  verified by the gadget of Section 12.1.3: for every outcome there is a Pauli `Q` with the
  reported syndrome, and the transversal implementation of the Clifford gate `V Q V†` completes a
  fault-tolerant preparation of `V |ξ⟩`. No hypothesis on the cat states, the correction or the
  measured state remains.

**Scope restriction (transversal implementations by one-qubit involutions):** the proof of
Lemma 13.5 is carried out here for its first case, transversal implementations, and the
one-qubit factors of the implementations of the measured operators `V P_a V†` are assumed to
square to the identity (the qubit cat-state measurement). Factors of higher order are treated,
with a supplied correction, in `FTQCLean.FT.EncodedQuditCat`, and gadgets of unitary gates in
`FTQCLean.FT.Lemma135.ControlledGadget` (`Lemma135Derived.lemma135_deterministic_of_isMeasRound`
constructs the correction for them).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 13.5 and its proof, Proposition 13.4, Section 12.1.3.
-/

open Finset Matrix QCode HierarchyTeleportation Lemma135Derived
open PauliFrame.CatMeasCircuit (repProd)

section Stabilizer

open CliffordCat

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **Lemma 13.5, deterministic form, transversal involutions, any stabilizer code, with the
correction derived.** Let `P_0, …, P_{k-1}` generate the stabilizer `S'` of a stabilizer state
`|ξ⟩` of the logical qubits, `V` be unitary, and `⨂ W a` (`W a i² = 1`) implement
`U_a = V P_a V†` on the code. Measure the `U_a` by cat-state rounds as in
`StabCode.Frame.catBlocks_correct_isFTPrep`, let `Q` be a Pauli operator whose syndrome is the
reported majorities, and apply a fault-tolerant gate branch for `V Q V†`. The output is a
fault-tolerant preparation of `V |ξ⟩`, whatever the outcomes. -/
theorem StabCode.Frame.catBlocks_derived_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t k : ℕ}
    (hd : S.DistGE (2 * t + 1)) {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {S' : StabCode lam} {P : ℕ → Pauli lam}
    (hP : S'.IsGeneratedBy fun i : Fin k => P i) (hS' : S'.numLogical = 0)
    {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S'.codeSpace) (hξ0 : ξ ≠ 0)
    {W : ℕ → ι → Matrix F2 F2 ℂ} (hW : ∀ a < k, ∀ i, W a i * W a i = 1)
    (hU : ∀ a < k, Matrix.piKron (W a) * F.encoderMatrix z = F.encoderMatrix z * conjOps V P a)
    {γ : ℕ → ℕ → (ι → F2) → ℂ} {sc : ℕ → ℕ → ℕ}
    (hγ : ∀ a i, γ a i ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) (sc a i))
    {T T' : ℕ → ℕ → Finset ι} {G : ℕ → ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ a i, ∀ j ∉ T a i, G a i j = 1) {M : ℕ → ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ a i, ∀ j ∉ T' a i, M a i j = 1) (mm : ℕ → ℕ → ι → F2)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a < k, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {Q : Pauli lam}
    (hQ : Pauli.syndrome (fun i : Fin k => P i) Q =
      fun i : Fin k => qmaj t (roundSums mm i))
    {Cop : Matrix (ι → F2) (ι → F2) ℂ} {sC : ℕ}
    (hC : (F.toIdealDecoder z hMin hd).IsFTGate (V * Pauli.toMatrix Q * Vᴴ) Cop sC)
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep (V *ᵥ ξ)
      (Cop *ᵥ (IdealDecoder.measBlocks (fun a i => round (W a) (γ a i) (G a i) (M a i) (mm a i))
        B t k *ᵥ (B₀ *ᵥ ψ)))
      (f₀ + (IdealDecoder.blockFaults (fun a i => sc a i + (T a i).card + (T' a i).card) sB t k +
        sC)) :=
  measBlocksQ_derived_isFTPrep (X := fun _ : ι => F2) (D := F.toIdealDecoder z hMin hd) hV hP hS'
    hξ hξ0 (U := fun a => Matrix.piKron (W a))
    (A := fun a i => round (W a) (γ a i) (G a i) (M a i) (mm a i))
    (sA := fun a i => sc a i + (T a i).card + (T' a i).card) (oA := roundSums mm)
    (fun a ha => IdealDecoder.isLogicalOrder_piKron
      (fun i => by rw [pow_two, hW a ha i]) (hU a ha))
    (fun a ha i _ => (round_isCliffRound (hW a ha) (mm a i) (hγ a i) (hG a i)
      (hM a i)).isQuditRound)
    hB hQ hC hB₀ ψ

/-- **Lemma 13.5 (Gottesman), deterministic clause, for a stabilizer code with a transversal
implementation of the Clifford group, with verified cat states.** Let the code have distance at
least `2 t + 1` and a transversal implementation `⨂ w U` of every logical Clifford gate `U`. Let
`V ∈ C₃` and let `P_0, …, P_{k-1}` be a basis of the stabilizer of a stabilizer state `|ξ⟩`.
Starting from an EC branch on any input, measure the Clifford operators `U_a = V P_a V†` in
sequence, each by `2 t + 1` cat-state rounds interleaved with EC branches, the cat state of round
`i` of block `a` being the accepted output of the branch `cb a i` of the verified preparation
(read on the qubits of the block through `e`), with arbitrary gate and readout faults. Then
there is a Pauli operator `Q` whose syndrome is the reported one, `V Q V†` is a Clifford gate,
and its transversal implementation (followed by any error `E` on `s` qubits) completes a
fault-tolerant preparation of `V |ξ⟩`, whatever the outcomes.

**Scope restriction (one-qubit involutions):** the factors of the implementations of the
measured operators are assumed to square to the identity (`hinv`). -/
theorem StabCode.Frame.lemma135_deterministic_of_involutions {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t k n : ℕ}
    (hd : S.DistGE (2 * t + 1))
    (w : Matrix.unitaryGroup (lam → F2) ℂ → ι → Matrix F2 F2 ℂ)
    (hwu : ∀ U ∈ Clifford lam, ∀ i, w U i ∈ Matrix.unitaryGroup F2 ℂ)
    (hw : ∀ U ∈ Clifford lam, Matrix.piKron (w U) * F.encoderMatrix z =
      F.encoderMatrix z * (U : Matrix (lam → F2) (lam → F2) ℂ))
    {V : Matrix.unitaryGroup (lam → F2) ℂ} (hV3 : V ∈ Clifford.hierarchy lam 3)
    {S' : StabCode lam} {P : ℕ → Pauli lam} (hP : S'.IsBasis fun i : Fin k => P i)
    (hS' : S'.numLogical = 0) {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S'.codeSpace) (hξ0 : ξ ≠ 0)
    (hinv : ∀ a < k, ∀ i, w (teleportCorr V (P a)) i * w (teleportCorr V (P a)) i = 1)
    (e : Fin (n + 1) ≃ ι) (cb : ℕ → ℕ → VerifiedCatChain.VerCat n) (tv : ℕ)
    {T T' : ℕ → ℕ → Finset ι} {G : ℕ → ℕ → ι → Matrix (F2 × F2) (F2 × F2) ℂ}
    (hG : ∀ a i, ∀ j ∉ T a i, G a i j = 1) {M : ℕ → ℕ → ι → Matrix F2 F2 ℂ}
    (hM : ∀ a i, ∀ j ∉ T' a i, M a i j = 1) (mm : ℕ → ℕ → ι → F2)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a < k, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {E : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ} (hE : E ∈ siteErrors (fun _ : ι => F2) s)
    (ψ : (ι → F2) → ℂ) :
    (∀ a, teleportCorr V (P a) ∈ Clifford lam) ∧
      ∃ Q : Pauli lam,
        Pauli.syndrome (fun i : Fin k => P i) Q = (fun i : Fin k => qmaj t (roundSums mm i)) ∧
        teleportCorr V Q ∈ Clifford lam ∧
        (F.toIdealDecoder z hMin hd).IsFTPrep ((V : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ ξ)
          ((E * FT.transversal1 (w (teleportCorr V Q))) *ᵥ
            (IdealDecoder.measBlocks (fun a i => round (w (teleportCorr V (P a)))
              (VerifiedCatChain.reindexVec e ((cb a i).state tv)) (G a i) (M a i) (mm a i))
              B t k *ᵥ (B₀ *ᵥ ψ)))
          (f₀ + (IdealDecoder.blockFaults
            (fun a i => (cb a i).faults tv + (T a i).card + (T' a i).card) sB t k + s)) := by
  refine ⟨fun a => teleportCorr_mem_clifford hV3 (P a), ?_⟩
  obtain ⟨Q, hQ⟩ := hP.exists_syndrome_eq fun i : Fin k => qmaj t (roundSums mm i)
  have hcl := teleportCorr_mem_clifford hV3 Q
  refine ⟨Q, hQ, hcl, ?_⟩
  have hC := F.transversal1_isFTGate z hMin hd (hwu _ hcl) (hw _ hcl) hE
  rw [coe_teleportCorr] at hC
  refine F.catBlocks_derived_isFTPrep z hMin hd V.property hP.isGeneratedBy hS' hξ hξ0
    (W := fun a => w (teleportCorr V (P a))) hinv (fun a _ => ?_)
    (fun a i => VerifiedCatChain.reindexVec_mem_filterSpace e ((cb a i).mem_filterSpace tv))
    hG hM mm hB hQ hC hB₀ ψ
  have h := hw _ (teleportCorr_mem_clifford hV3 (P a))
  rwa [coe_teleportCorr] at h

end Stabilizer
