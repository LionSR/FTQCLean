/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryPairWeylBank
import FTQCLean.Circuit.CoherentRecordedTail

/-!
# One native initializer disturbance in a pair of recovery targets

A fault in one source and the scheduled zero initializer in the other
are not modeled as two independently supplied one-site errors. The
clean source has exactly the ideal word in each fixed native alternative.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactorySingleTargetBudget

open FTQCLean.RecordedKraus
open FactoryInitialization FactoryInstrumentBoundary FactoryMarkedTarget
open FactoryTargetPair PreparedFactory RecoveryPairWeylBank RecoveryTargetPartition
open RecoveryMultiTargetWeyl JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryResourceBoundary RecoveryCoherentMarkedTarget RecoveryFaultSets
open RecoveryFaultLocations (Schedule idealSpectator)
open FactoryScratchInstrument (fourierWithReference fourierWithReference_column)
open ManyBody
open CompiledRecoveryAttachment FactoryOutputRecovery FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "P" => QuditPauli p I
local notation "Small" => {U : P // GenPauli.weight U ≤ 1}
local notation "J" j:arg k:arg => ({j, k} : Finset I)
local notation "Raw" => JointExtractionFault.Raw I p

variable [Fintype R] [DecidableEq R]

/-- All seven clean initializer branches prepare the actual rotated
target up to a single complex amplitude, separately for each choice
of true flags, traced workspace, and reference row and column. -/
theorem native_clean_column (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (e : Fin (2 * d) ↪ I) (l : Initializer p e)
    (i : (nativeSource (R := R) α ha h₀ e l (KrausFamily.prepare 0)).Index) (a r : R) :
    ∃ b : ℂ, (fun w => (nativeSource α ha h₀ e l (KrausFamily.prepare 0)).op i (w, r) a) =
      b • syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup := by
  classical
  rcases i with ⟨⟨t, f⟩, j⟩
  let Q : KrausFamily R (TailOutput R I p) :=
    FactoryInitializerInstrument.initializerPrefix p α ha h₀ e l (KrausFamily.prepare 0)
  let T := terminal p Q
  change ∃ b : ℂ, (fun w => ((fourierWithReference p α ha h₀ *
    T.op ⟨⟨t, f⟩, j⟩ : Matrix (W × R) R ℂ) (w, r) a)) = _
  rw [fourierWithReference_column]
  have h : (fun w => T.op ⟨⟨t, f⟩, j⟩ (w, r) a) =
      branchSlice p (RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e)
        (Pi.single a 1) (sliceRecord p f r j) := by
    funext w
    rw [terminal_entry, FactoryInitializerInstrument.prefix_clean p α ha h₀ e l t]
    simp only [branchSlice, Matrix.mulVec_single_one]
    rfl
  obtain ⟨b, hb⟩ := RecoveryComplementaryFactory.clean_selectedScalar p α ha h₀ e (by omega)
    (Pi.single a 1) (sliceRecord p f r j)
  rw [h, hb, Matrix.mulVec_smul, ← labelZero_eq,
    polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm]
  exact ⟨b, rfl⟩

/-- The same shared-reference contraction is valid when the clean
second column is extracted before expanding the first in Weyls.
The result is a *single* one-site expansion for each matrix entry. -/
theorem one_native_column (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index) :
    let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
    let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    let M := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
    ∃ B : R → R → Small → ℂ, ∀ (a r : R) (x y : W) (w : {u : I // u ∈ J j k} → W),
      M.op ⟨i, l⟩ ((r, y), w) (a, x) =
        (1 : Matrix W W ℂ) y x *
          ∑ U : Small, B a r U *
            pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S w := by
  classical
  intro V T S M
  choose b hb using fun (t r : R) => native_clean_column α ha h₀ hm e₂ l₂ l t r
  choose c hc using fun (a t : R) => selected_weyl_sum S (fun u => V.op i (u, t) a)
    (FactoryInitializerInstrument.dit_slice_support p α ha h₀ hm hd e₁ l₁ K i a t)
  refine ⟨fun a r U => ∑ t : R, b t r * c a t U, ?_⟩
  intro a r x y w
  obtain ⟨⟨u, v⟩, rfl⟩ := (pairWords j k hjk).surjective w
  change (prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)).op
    ⟨i, l⟩ ((r, y), pairWords j k hjk (u, v)) (a, x) = _
  rw [prepare_op_apply]
  simp only [pairKet, pairWords_first, pairWords_second, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hb' : T.op l (v, r) t = b t r * S v := congrFun (hb t r) v
  have hc' := congrFun (hc a t) u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc'
  change T.op l (v, r) t * (V.op i (u, t) a * (1 : Matrix W W ℂ) y x) = _
  rw [hb', ← hc', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  ring

private theorem pauli_one_matrix : QuditPauli.toMatrix (1 : P) = (1 : Matrix W W ℂ) := by
  ext u v
  by_cases h : u = v <;> simp [QuditPauli.toMatrix_apply, Matrix.one_apply, h]

/-- A combined marked-then-phase runner that takes an arbitrary
joint state of the native targets, existing data and reference. -/
noncomputable def runBoth (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I) :=
  (RecoveryCoherentMarkedTarget.finish (R := R) p sZ C₂ qZ c bZ).comp
    (RecoveryTargetPartition.run sX C₁ qX bX (J j k))

omit [Fintype R] [DecidableEq R] in
/-- A separated Weyl term is not a separate physical history. It
satisfies both decoder bounds since the second source contributes
neither a shift nor a phase. Retain the complete two-round amplitude. -/
theorem runBoth_oneTerm (sX sZ : Schedule I) (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W) {j k : I} (hjk : j ≠ k)
    (U : Small) (hqX : 1 ≤ qX) (hqZ : 1 ≤ qZ)
    (hdX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hdZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (v : R × W → ℂ) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C₁)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂) :
    let S := syndromeTarget C₁.toAddSubgroup
    let a := profile j k U.val.x 0
    let t := profile j k U.val.z 0
    let f := weightedFourierPhaseShift p c (phaseKick t)
    runBoth (R := R) sX sZ C₁ C₂ qX qZ c bX bZ j k
        (fun y => v y.1 * pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S y.2) =
      (QuditPauli.phaseChar p U.val.phase *
        QuditPauli.phaseChar p (forwardPhase c (diagonalResidue a) ⬝ᵥ f)) •
        bothSpectators (dataWeyl (diagonalResidue a) 0 v)
          (fun u => outputBank C₁ qX bX 0 a t u.1 * idealSpectator C₂ qZ f bZ u.2) := by
  intro S a t f
  change RecoveryCoherentMarkedTarget.finish p sZ C₂ qZ c bZ
    (RecoveryTargetPartition.run sX C₁ qX bX (J j k)
      (fun y => v y.1 * pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S y.2)) = _
  rw [run_product]
  change runBank sX sZ C₁ C₂ qX qZ c bX bZ v
    (completeBank C₁ (J j k) (pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S)) = _
  have hx : hammingNorm (0 : W) + max U.val.weight (1 : P).weight ≤ qX := by
    simpa using U.property.trans hqX
  have hz : hammingNorm (0 : W) + U.val.weight + (1 : P).weight ≤ qZ := by
    simpa using U.property.trans hqZ
  have H := twoHalves_pairPauli sX sZ C₁ C₂ qX qZ c bX bZ 0 0 hjk U.val 1
    hx hz hdX hdZ v hv hF
  simpa only [GenPauli.one_x, GenPauli.one_z, GenPauli.one_phase, pauli_one_matrix,
    Matrix.one_mulVec, dataWeyl_zero, add_zero, AddChar.map_zero_eq_one, mul_one, S, a, t, f]
      using H

omit [Fintype I] in
/-- The selected residual in the first half can occur only at its
marked copy's diagonal, even if its physical initializer was elsewhere.
This is a statement about the addressed recovery, not the site of the
native fault. -/
theorem oneTerm_diagonal (j k : I) (hjk : j ≠ k) (U : P) :
    diagonalResidue (profile j k U.x 0) = Pi.single j (-(U.x j)) := by
  funext i
  by_cases h : i = j
  · subst i
    rw [diagonalResidue, profile_first hjk, Pi.single_eq_same]
  · rw [diagonalResidue, Pi.single_eq_of_ne h]
    by_cases h' : i = k
    · subst i
      rw [profile_second hjk, Pi.zero_apply, neg_zero]
    · rw [profile_other h h', Pi.zero_apply, neg_zero]

/-- Reference transfer acts only on the live reference, and so must
be performed before applying the Weyl term. Its coefficients can
depend on both native fine outcomes. -/
noncomputable def transfer (B : R → R → Small → ℂ) (U : Small) (ψ : R × W → ℂ) :
    R × W → ℂ :=
  fun y => ∑ a : R, B a y.1 U * ψ (a, y.2)

omit [DecidableEq I] [DecidableEq R] in
theorem transfer_supported (B : R → R → Small → ℂ) (U : Small) (ψ : R × W → ℂ)
    (C : Set W) (h : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    ∀ y, transfer B U ψ y ≠ 0 → y.2 ∈ C := by
  intro y hy
  by_contra hn
  apply hy
  unfold transfer
  apply Finset.sum_eq_zero
  intro a _
  rw [show ψ (a, y.2) = 0 from not_not.mp (fun he => hn (h (a, y.2) he)), mul_zero]

omit [DecidableEq R] in
theorem transfer_fourier (B : R → R → Small → ℂ) (U : Small) (ψ : R × W → ℂ)
    (c : I → (ZMod p)ˣ) :
    wordAction (weightedFourierCircuit p c).op (transfer B U ψ) =
      transfer B U (wordAction (weightedFourierCircuit p c).op ψ) := by
  funext ⟨r, w⟩
  change (∑ x : W, (weightedFourierCircuit p c).op w x * ∑ a : R, B a r U * ψ (a, x)) =
    ∑ a : R, B a r U * ∑ x : W, (weightedFourierCircuit p c).op w x * ψ (a, x)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring

omit [DecidableEq R] in
/-- Turn the exact matrix-entry expansion into a vector expansion
without taking marginals or assuming a product reference input. -/
theorem apply_expansion {j k : I} (M : Matrix ((R × W) × ({i : I // i ∈ J j k} → W)) (R × W) ℂ)
    (B : R → R → Small → ℂ) (S : W → ℂ)
    (h : ∀ (a r : R) (x y : W) (w : {i : I // i ∈ J j k} → W),
      M ((r, y), w) (a, x) = (1 : Matrix W W ℂ) y x *
        ∑ U : Small, B a r U * pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S w)
    (ψ : R × W → ℂ) :
    M *ᵥ ψ = ∑ U : Small, fun y =>
      transfer B U ψ y.1 * pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S y.2 := by
  classical
  funext ⟨⟨r, y⟩, w⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, h, Finset.sum_apply]
  have rowTerm (a : R) : (∑ x : W, (1 : Matrix W W ℂ) y x *
        (∑ U : Small, B a r U * pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S w) * ψ (a, x)) =
      (∑ U : Small, B a r U * pairKet j k (QuditPauli.toMatrix U.val *ᵥ S) S w) * ψ (a, y) := by
    rw [Finset.sum_eq_single y]
    · rw [Matrix.one_apply_eq, one_mul]
    · intro x _ hx
      rw [Matrix.one_apply_ne hx.symm, zero_mul, zero_mul]
    · simp
  simp only [rowTerm, transfer, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun a _ => by ring

/-- A single coherent Weyl component with its physical raw-bank amplitudes. -/
noncomputable def nativeTerm (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I)
    (B : R → R → Small → ℂ) (ψ : R × W → ℂ) (U : Small) :
    (R × OtherPorts I p) × JointExtractionFault.Output I p → ℂ :=
  let a := profile j k U.val.x 0
  let t := profile j k U.val.z 0
  let f := weightedFourierPhaseShift p c (phaseKick t)
  let x := Pi.single j (-(U.val.x j))
  (QuditPauli.phaseChar p U.val.phase *
    QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ f)) •
      bothSpectators (dataWeyl x 0 (transfer B U ψ))
        (fun u => outputBank C₁ qX bX 0 a t u.1 * idealSpectator C₂ qZ f bZ u.2)

omit [DecidableEq R] in
/-- The two fixed bank configurations contribute a scalar independent
of both the data basis word and the live reference index. -/
theorem nativeTerm_dataSlice (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I)
    (B : R → R → Small → ℂ) (ψ : R × W → ℂ) (U : Small)
    (r : R) (u : OtherPorts I p × OtherPorts I p) :
    let a := profile j k U.val.x 0
    let t := profile j k U.val.z 0
    let f := weightedFourierPhaseShift p c (phaseKick t)
    let x := Pi.single j (-(U.val.x j))
    let η := (QuditPauli.phaseChar p U.val.phase *
      QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ f)) *
      (outputBank C₁ qX bX 0 a t u.1 * idealSpectator C₂ qZ f bZ u.2)
    FactoryCompiledRecovery.dataSlice p (nativeTerm C₁ C₂ qX qZ c bX bZ j k B ψ U) r u =
      η • fun y => dataWeyl x 0 (transfer B U ψ) (r, y) := by
  intro a t f x η
  funext y
  have hd : readData (outputSplit.symm (y, u.2)) = y :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (y, u.2))
  simp only [FactoryCompiledRecovery.dataSlice, nativeTerm, bothSpectators, Pi.smul_apply,
    smul_eq_mul, Equiv.apply_symm_apply, hd]
  dsimp only [η, a, t, f, x]
  ring

/-- The transported data is a coherent sum of reference-linear translations
at the marked diagonal, with both raw-bank amplitudes retained. -/
noncomputable def nativeExpansion (C₁ C₂ : LinearCode (ZMod p) I)
    (qX qZ : ℕ) (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I)
    (B : R → R → Small → ℂ) (ψ : R × W → ℂ) :
    (R × OtherPorts I p) × JointExtractionFault.Output I p → ℂ :=
  ∑ U : Small, nativeTerm C₁ C₂ qX qZ c bX bZ j k B ψ U

/-- Exact residual of a native initializer plus a clean second
source. This equality is for the original pure branch matrices
and an arbitrary encoded input entangled with the live reference.
The source coefficients are fixed before choosing the encoded input. -/
theorem one_native_both_uniform (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (C₂ : LinearCode (ZMod p) I) (qZ : ℕ) (hqZ : 1 ≤ qZ) (bX bZ : W)
    (c : I → (ZMod p)ˣ)
    (hX : ((2 * d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W)) :
    let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
    let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
    let M := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
    let C₁ := reedSolomon α (d + 1)
    ∃ B : R → R → Small → ℂ, ∀ (ψ : R × W → ℂ),
      (∀ y, ψ y ≠ 0 → y.2 ∈ C₁) →
      (∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C₂) →
      runBoth (R := R) sX sZ C₁ C₂ d qZ c bX bZ j k (M.op ⟨i, l⟩ *ᵥ ψ) =
        nativeExpansion C₁ C₂ d qZ c bX bZ j k B ψ := by
  intro V T M C₁
  obtain ⟨B, hB⟩ := one_native_column α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k hjk i l
  refine ⟨B, fun ψ hv hF => ?_⟩
  rw [apply_expansion _ B _ hB, map_sum, nativeExpansion]
  apply Finset.sum_congr rfl
  intro U _
  have hV := transfer_supported B U ψ (C₁ : Set W) hv
  have hF' : ∀ y, wordAction (weightedFourierCircuit p c).op (transfer B U ψ) y ≠ 0 →
      y.2 ∈ C₂ := by
    rw [transfer_fourier]
    exact transfer_supported B U _ (C₂ : Set W) hF
  simpa only [nativeTerm, oneTerm_diagonal j k hjk] using
    runBoth_oneTerm sX sZ C₁ C₂ d qZ c bX bZ hjk U hd hqZ hX hZ (transfer B U ψ) hV hF'

/-- Exact residual of a native initializer plus a clean second
source. This equality is for the original pure branch matrices
and an arbitrary encoded input entangled with the live reference.
The operators in the sum are amplitudes, not a sampled error ensemble. -/
theorem one_native_both (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (C₂ : LinearCode (ZMod p) I) (qZ : ℕ) (hqZ : 1 ≤ qZ) (bX bZ : W)
    (c : I → (ZMod p)ˣ)
    (hX : ((2 * d + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (ψ : R × W → ℂ) (hv : ∀ y, ψ y ≠ 0 → y.2 ∈ reedSolomon α (d + 1))
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C₂) :
    let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
    let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
    let M := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
    let C₁ := reedSolomon α (d + 1)
    ∃ B : R → R → Small → ℂ,
      runBoth (R := R) sX sZ C₁ C₂ d qZ c bX bZ j k (M.op ⟨i, l⟩ *ᵥ ψ) =
        nativeExpansion C₁ C₂ d qZ c bX bZ j k B ψ := by
  obtain ⟨B, hB⟩ := one_native_both_uniform sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂
    K j k hjk i l C₂ qZ hqZ bX bZ c hX hZ
  exact ⟨B, hB ψ hv hF⟩

/-- The paper's polynomial code supplies both distance and support
hypotheses. Only the physical source and circuit alternatives remain
as explicit parameters. A single expansion works for every entangled input. -/
theorem one_native_polynomial_uniform (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ : W) :
    let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
    let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
    let M := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
    let C₁ := reedSolomon α (d + 1)
    let C₂ := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ B : R → R → Small → ℂ, ∀ ψ : R × ZMod p → ℂ,
      let v := polynomialJointKet α h₀ d ψ
      runBoth (R := R) sX sZ C₁ C₂ d (d / 2) c bX bZ j k (M.op ⟨i, l⟩ *ᵥ v) =
        nativeExpansion C₁ C₂ d (d / 2) c bX bZ j k B v := by
  intro V T M C₁ C₂ c
  have hX := radius_le_minDist p α ha (k := d + 1) (q := d) (by omega) (by omega)
  have hZ := radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  obtain ⟨B, hB⟩ := one_native_both_uniform sX sZ α ha h₀ hm (by omega)
    e₁ e₂ l₁ l₂ K j k hjk i l C₂ (d / 2) (by omega) bX bZ c hX hZ
  refine ⟨B, fun ψ => ?_⟩
  let v := polynomialJointKet α h₀ d ψ
  have hC₁ : ∀ y, v y ≠ 0 → y.2 ∈ C₁ := polynomialJointKet_support α h₀ d ψ
  have hC₂ : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C₂ := by
    simpa only [c, v, C₂, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  exact hB v hC₁ hC₂

/-- The paper's polynomial code supplies both distance and support
hypotheses. Only the physical source and circuit alternatives remain
as explicit parameters. -/
theorem one_native_polynomial (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (i : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (l : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ : W) (ψ : R × ZMod p → ℂ) :
    let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
    let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
    let M := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
    let C₁ := reedSolomon α (d + 1)
    let C₂ := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let v := polynomialJointKet α h₀ d ψ
    ∃ B : R → R → Small → ℂ,
      runBoth (R := R) sX sZ C₁ C₂ d (d / 2) c bX bZ j k (M.op ⟨i, l⟩ *ᵥ v) =
        nativeExpansion C₁ C₂ d (d / 2) c bX bZ j k B v := by
  obtain ⟨B, hB⟩ := one_native_polynomial_uniform sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂
    K j k hjk i l bX bZ
  exact ⟨B, hB ψ⟩

/-- Physical prefix vectors retain both native rank-one source alternatives.
Each prefix finishes at a fixed pair of actual raw recovery reports; the
continuation can read both the source record and those reports. -/
noncomputable def polynomialPrefix (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (bX bZ : W) (ψ : R × ZMod p → ℂ) :
    let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
    let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
    V.Index × T.Index → (R × OtherPorts I p) × JointExtractionFault.Output I p → ℂ :=
  fun i =>
    let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
    let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
    let M := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
    runBoth sX sZ (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1)) d (d / 2)
      (polynomialFourierWeights p α ha h₀) bX bZ j k
      (M.op ⟨i.1, i.2⟩ *ᵥ polynomialJointKet α h₀ d ψ)

/-- Consume the actual prefix in a report-dependent correction tail.
The certified result is a sum of unnormalized fine-branch densities,
each built from a coherent one-site sum. The tail may be noisy; the
identity does not assert that a noisy tail preserves the logical state. -/
theorem polynomialPrefix_tail {C F S G : Type} [Fintype F] [Fintype S] [DecidableEq G]
    (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k : I) (hjk : j ≠ k)
    (bX bZ : W) (ψ : R × ZMod p → ℂ) :
    let E := (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index ×
      (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index
    let A := (R × OtherPorts I p) × JointExtractionFault.Output I p
    ∃ B : E → R → R → Small → ℂ,
      ∀ (T : E → F → Matrix (C × S) A ℂ) (report : E → F → G) (f : G),
      CoherentRecordedTail.output report
        (CoherentRecordedTail.branch T
          (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ ψ)) f =
        CoherentRecordedTail.output report
          (fun e l b => ∑ U : Small,
            (T e l *ᵥ nativeTerm (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1))
              d (d / 2) (polynomialFourierWeights p α ha h₀) bX bZ j k (B e)
              (polynomialJointKet α h₀ d ψ) U) b) f := by
  classical
  intro E A
  choose B hB using fun e : E =>
    one_native_polynomial sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k hjk e.1 e.2 bX bZ ψ
  refine ⟨B, fun T report f => CoherentRecordedTail.output_congr report _ _ f ?_⟩
  intro e l _
  funext b
  let v : E → A → ℂ := polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ ψ
  let w : E → Small → A → ℂ := fun t =>
    nativeTerm (reedSolomon α (d + 1)) (reedSolomon α (2 * d + 1)) d (d / 2)
      (polynomialFourierWeights p α ha h₀) bX bZ j k (B t) (polynomialJointKet α h₀ d ψ)
  have he (a : A) : v e a = ∑ U : Small, (1 : ℂ) * w e U a := by
    simp only [one_mul, ← Finset.sum_apply]
    exact congrFun (hB e) a
  simpa only [one_mul] using
    CoherentRecordedTail.branch_apply_expansion T v (fun _ _ => 1) w e l he b

local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance

/-- A selected terminal idle really acts on the retained word, not
on the flag bank. The same matrix may be moved from before to after
flag projection. This is an exact local placement, not a two-fault
decoder correctness theorem. -/
theorem selectedIdle_afterReport (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : Fin (ElementaryReplacement.coordinates I).length)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) :
    RecoveryComplementaryFactory.terminalBranch (R := R) p α ha h₀ e (.selectedIdle j) K f =
      FactoryTerminalClock.portOp (R := R) p
        ((ElementaryReplacement.coordinates I)[j.val], some .data) K *
      RecoveryComplementaryFactory.cleanBranch (R := R) p α ha h₀ e f := by
  rw [RecoveryComplementaryFactory.terminalBranch, FactoryNativeRecovery.selected_columns,
    RecoveryComplementaryFactory.cleanBranch, Matrix.mul_assoc]

end FTQCLean.AharonovBenOr.FactorySingleTargetBudget
