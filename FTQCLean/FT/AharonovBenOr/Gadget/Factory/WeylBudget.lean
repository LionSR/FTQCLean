/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WeylPropagation
import FTQCLean.Circuit.CoherentRecordedTail

/-!
# Budgets for the faults of a recovery round

One initializer fault for a pair of recovery targets, and separate dit and phase budgets for a
terminal data fault.
-/

/-!
## One native initializer disturbance in a pair of recovery targets

A fault in one source and the scheduled zero initializer in the other
are not modeled as two independently supplied one-site errors. The
clean source has exactly the ideal word in each fixed native alternative.
-/

section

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

end

/-!
## Separate dit and phase budgets for a terminal data Weyl

After a native one-source fault and clean complementary source, a fixed
component of the exact prefix has a data translation on the marked
diagonal and no data phase label. A following one-site data Weyl can
therefore occupy two dit coordinates, but only one phase coordinate.
-/

section

open Finset Matrix

namespace FTQCLean.AharonovBenOr.FactoryTerminalWeylBudget

open FactorySingleTargetBudget FactoryCompiledRecovery CompiledRecoveryAttachment
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultSets
open RecoveryLaneFault RecoveryFaultLocations RecoveryMultiTargetWeyl FactoryTargetPair
open RecoveryPairWeylBank (profile)
open ManyBody

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "P" => QuditPauli p I
local notation "Small" => {U : P // GenPauli.weight U ≤ 1}
local notation "Banks" => OtherPorts I p × OtherPorts I p
local notation "Joint" => R × W → ℂ
local notation "Out" => (R × OtherPorts I p) × JointExtractionFault.Output I p → ℂ

/-- Fixing both raw banks does not measure or normalize the retained state. -/
def bankKet (η : Out) (u : Banks) : Joint :=
  fun y => dataSlice p η y.1 u y.2

/-- The final dit label includes the prefix shift and the later Weyl shift. -/
def ditLabel (j k : I) (a b : ZMod p) : W :=
  Pi.single k a + Pi.single j b

/-- A one-dit phase profile costs at most one phase error. -/
theorem phaseLabel_weight (k : I) (z : ZMod p) :
    hammingNorm (Pi.single k z : W) ≤ 1 := by
  by_cases h : z = 0 <;> simp [h, hammingNorm_single]

/-- The two shifts may collide, but the cost never exceeds two. -/
theorem ditLabel_weight (j k : I) (a b : ZMod p) :
    hammingNorm (ditLabel j k a b) ≤ 2 := by
  unfold ditLabel
  exact (hammingNorm_add_le _ _).trans
    (Nat.add_le_add (phaseLabel_weight k a) (phaseLabel_weight j b))

variable [Fintype R]

/-- This is the complex coefficient of a fixed prefix component, not its probability. -/
noncomputable def bankAmplitude (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I) (U : Small) (u : Banks) : ℂ :=
  let a := profile j k U.val.x 0
  let t := profile j k U.val.z 0
  let f := weightedFourierPhaseShift p c (phaseKick t)
  let x := Pi.single j (-(U.val.x j))
  (QuditPauli.phaseChar p U.val.phase * QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ f)) *
    (outputBank C qX bX 0 a t u.1 * idealSpectator D qZ f bZ u.2)

theorem bankKet_nativeTerm (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (j k : I)
    (B : R → R → Small → ℂ) (v : Joint) (U : Small) (u : Banks) :
    bankKet (nativeTerm C D qX qZ c bX bZ j k B v U) u =
      bankAmplitude C D qX qZ c bX bZ j k U u •
        dataWeyl (Pi.single j (-(U.val.x j))) 0 (transfer B U v) := by
  funext ⟨r, y⟩
  exact congrFun (nativeTerm_dataSlice C D qX qZ c bX bZ j k B v U r u) y

omit [Fintype R] in
/-- A data-only Weyl leaves the fixed reports alone. Its phase convention
agrees with the physical word matrix, including the overall phase label. -/
theorem wordAction_pauli (Q : P) (v : Joint) :
    wordAction (QuditPauli.toMatrix Q) v =
      QuditPauli.phaseChar p Q.phase • dataWeyl Q.x Q.z v := by
  funext ⟨r, y⟩
  change (QuditPauli.toMatrix Q *ᵥ (fun x => v (r,x))) y = _
  rw [pauli_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, dataWeyl, mul_assoc]

omit [DecidableEq I] [Fintype R] in
theorem dataWeyl_smul (a z : W) (b : ℂ) (v : Joint) :
    dataWeyl a z (b • v) = b • dataWeyl a z v := by
  funext ⟨r, y⟩
  simp only [dataWeyl, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact terminal Weyl product, before the trailing recovery. The
phase from commuting the old translation past the new phase is retained. -/
theorem terminal_component (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (j k l : I)
    (B : R → R → Small → ℂ) (v : Joint) (U : Small) (u : Banks)
    (a z h : ZMod p) :
    let Q : P := ⟨Pi.single l a, Pi.single l z, h⟩
    let x := Pi.single j (-(U.val.x j))
    let ω := QuditPauli.phaseChar p h
    let γ := QuditPauli.phaseChar p (Q.z ⬝ᵥ x)
    wordAction (QuditPauli.toMatrix Q)
      (bankKet (nativeTerm C D qX qZ c bX bZ j k B v U) u) =
        (ω * bankAmplitude C D qX qZ c bX bZ j k U u * γ) •
          dataWeyl (ditLabel j l a (-(U.val.x j))) Q.z (transfer B U v) := by
  dsimp only
  rw [wordAction_pauli, bankKet_nativeTerm, dataWeyl_smul, dataWeyl_mul, add_zero]
  simp only [smul_smul, mul_assoc, ditLabel]

omit [DecidableEq I] in
/-- The reference transfer may be performed before polynomial encoding.
This is stronger than a support statement and does not suppose the
reference is separable from the logical input. -/
theorem transfer_polynomial (B : R → R → Small → ℂ) (U : Small) (α : W)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × ZMod p → ℂ) :
    transfer B U (polynomialJointKet α h₀ d ψ) =
      polynomialJointKet α h₀ d (fun y => ∑ r : R, B r y.1 U * ψ (r, y.2)) := by
  funext ⟨r, x⟩
  simp only [transfer, polynomialJointKet, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- The two asymmetric radii for the polynomial block. The dit proof
does not require the two locations to be distinct. -/
theorem polynomial_radii (α : W) (ha : Function.Injective α) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (j l : I) (a b z : ZMod p) :
    ((2 * hammingNorm (ditLabel j l a b) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (d + 1) : Set W) ∧
    ((2 * hammingNorm (Pi.single l z : W) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W) := by
  have he := ditLabel_weight j l a b
  have hz := phaseLabel_weight l z
  exact ⟨radius_le_minDist p α ha (k := d + 1) (q := hammingNorm (ditLabel j l a b))
      (by omega) (by omega),
    radius_le_minDist p α ha (k := 2 * d + 1) (q := hammingNorm (Pi.single l z : W))
      (by omega) (by omega)⟩

/-- All coefficients of a component after the final data Weyl and two
ideal raw correction branches. In particular it retains the Weyl
commutator phase and both freshly extracted syndrome amplitudes. -/
noncomputable def recoveredAmplitude (C D : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (c : I → (ZMod p)ˣ) (bX bZ rX rZ : W) (j k l : I)
    (U : Small) (u : Banks) (a z h : ZMod p) : ℂ :=
  let x := Pi.single j (-(U.val.x j))
  let e := ditLabel j l a (-(U.val.x j))
  let f := weightedFourierPhaseShift p c (Pi.single l z)
  (QuditPauli.phaseChar p h * bankAmplitude C D qX qZ c bX bZ j k U u *
    QuditPauli.phaseChar p ((Pi.single l z : W) ⬝ᵥ x)) *
    syndromeTarget C.toAddSubgroup (rX - e) * syndromeTarget D.toAddSubgroup (rZ - f)

omit [DecidableEq I] in
/-- Two nonzero raw coefficients in the correctable radius have the
same error label. This uses the code distance, not agreement of copies. -/
theorem same_label_of_raw (C : LinearCode (ZMod p) I) (raw e e' : W)
    (he : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (he' : ((2 * hammingNorm e' + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hn : syndromeTarget C.toAddSubgroup (raw - e) ≠ 0)
    (hn' : syndromeTarget C.toAddSubgroup (raw - e') ≠ 0) : e = e' := by
  have hmem (v : W) (h : syndromeTarget C.toAddSubgroup (raw - v) ≠ 0) :
      raw - v ∈ C := by
    by_contra hh
    apply h
    exact ite_eq_right (show raw - v ∉ C.toAddSubgroup from hh)
  exact (correctionLeader_eq_error C raw e (hmem e hn) he).symm.trans
    (correctionLeader_eq_error C raw e' (hmem e' hn') he')

/-- Even when the full amplitude contains many source and final-operator
terms, the fresh raw record distinguishes the combined shift and
rotated phase labels of all nonzero terms. It need not identify how
a common label was assembled. -/
theorem recoveredAmplitude_same_labels (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (u : Banks)
    (U V : Small) (a z h a' z' h' : ZMod p) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h ≠ 0 →
    recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l V u a' z' h' ≠ 0 →
    ditLabel j l a (-(U.val.x j)) = ditLabel j l a' (-(V.val.x j)) ∧
      weightedFourierPhaseShift p c (Pi.single l z) =
        weightedFourierPhaseShift p c (Pi.single l z') := by
  intro C D c hn hn'
  obtain ⟨he, hz⟩ := polynomial_radii α ha hm hd j l a (-(U.val.x j)) z
  obtain ⟨he', hz'⟩ := polynomial_radii α ha hm hd j l a' (-(V.val.x j)) z'
  have hcoeff (T : Small) (a₀ z₀ h₀' : ZMod p)
      (ht : recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l T u a₀ z₀ h₀' ≠ 0) :
      syndromeTarget C.toAddSubgroup (rX - ditLabel j l a₀ (-(T.val.x j))) ≠ 0 ∧
      syndromeTarget D.toAddSubgroup
        (rZ - weightedFourierPhaseShift p c (Pi.single l z₀)) ≠ 0 := by
    constructor
    · intro H
      exact ht (by simp only [recoveredAmplitude, H, mul_zero, zero_mul])
    · intro H
      exact ht (by simp only [recoveredAmplitude, H, mul_zero])
  obtain ⟨hX, hZ⟩ := hcoeff U a z h hn
  obtain ⟨hX', hZ'⟩ := hcoeff V a' z' h' hn'
  exact ⟨same_label_of_raw C rX _ _ he he' hX hX',
    same_label_of_raw D rZ _ _
      (by rwa [hammingNorm_weightedFourierPhaseShift])
      (by rwa [hammingNorm_weightedFourierPhaseShift]) hZ hZ'⟩

/-- At length `3*d+1`, ideal trailing correction removes both errors
on every raw branch of the codified component. The logical input is
unchanged; the reference transfer is kept as a linear map. -/
theorem terminal_component_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (B : R → R → Small → ℂ)
    (ψ : R × ZMod p → ℂ) (U : Small) (u : Banks) (a z h : ZMod p) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let v := polynomialJointKet α h₀ d ψ
    let Q : P := ⟨Pi.single l a, Pi.single l z, h⟩
    idealPhaseBranch c D rZ (idealDitBranch C rX
      (wordAction (QuditPauli.toMatrix Q)
        (bankKet (nativeTerm C D d (d / 2) c bX bZ j k B v U) u))) =
      recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h • transfer B U v := by
  intro C D c v Q
  let e := ditLabel j l a (-(U.val.x j))
  let q : W := Pi.single l z
  have hC : ∀ y, transfer B U v y ≠ 0 → y.2 ∈ C :=
    transfer_supported B U v (C : Set W) (polynomialJointKet_support α h₀ d ψ)
  have hD : ∀ y, wordAction (weightedFourierCircuit p c).op (transfer B U v) y ≠ 0 →
      y.2 ∈ D := by
    rw [transfer_fourier]
    have hr : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D := by
      simpa only [v, c, D, show Fintype.card I - d = 2 * d + 1 by omega] using
        polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
    exact transfer_supported B U _ (D : Set W) hr
  obtain ⟨he, hz⟩ := polynomial_radii α ha hm hd j l a (-(U.val.x j)) z
  have hterm := terminal_component C D d (d / 2) c bX bZ j k l B v U u a z h
  change wordAction (QuditPauli.toMatrix Q) (bankKet
      (nativeTerm C D d (d / 2) c bX bZ j k B v U) u) = _ at hterm
  rw [hterm, map_smul, map_smul]
  change _ = recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h • _
  dsimp only [Q]
  rw [idealDitBranch_dataWeyl C rX e q _ hC he, map_smul,
    idealPhaseBranch_dataWeyl c D rZ 0 q _ hD hz,
    dataWeyl_zero]
  have h0 : forwardPhase c (0 : W) = 0 := by
    funext i
    simp [forwardPhase]
  simp only [recoveredAmplitude, h0, zero_dotProduct, AddChar.map_zero_eq_one,
    one_mul, smul_smul, mul_assoc, e, q]

omit [Fintype R] in
/-- Taking fixed-bank slices preserves finite coherent sums. -/
theorem bankKet_sum {T : Type} (s : Finset T) (v : T → Out) (u : Banks) :
    bankKet (∑ i ∈ s, v i) u = ∑ i ∈ s, bankKet (v i) u := by
  funext y
  simp only [bankKet, dataSlice, Finset.sum_apply]

omit [Fintype I] [DecidableEq I] [Fintype R] in
/-- Encoding is linear in the joint logical/reference amplitudes.
Keeping the summation outside the encoder avoids expanding either
polynomial basis or syndrome amplitudes in downstream proofs. -/
theorem polynomialJointKet_weightedSum {T : Type} [Fintype T]
    (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (c : T → ℂ) (ψ : T → R × ZMod p → ℂ) :
    (∑ i, c i • polynomialJointKet α h₀ d (ψ i)) =
      polynomialJointKet α h₀ d (fun y => ∑ i, c i * ψ i y) := by
  funext ⟨r, x⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polynomialJointKet,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

set_option maxHeartbeats 700000 in
-- The raw-record and word indices are nested dependent types.
/-- The actual fine-branch input has a coherent recovered logical
state with a single combined linear update on the reference. No
fine source, terminal-Weyl or raw record is resampled. -/
theorem terminal_expansion_recovered (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (B : R → R → Small → ℂ)
    (ψ : R × ZMod p → ℂ) (u : Banks) (a z h : ZMod p) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    let v := polynomialJointKet α h₀ d ψ
    let Q : P := ⟨Pi.single l a, Pi.single l z, h⟩
    idealPhaseBranch c D rZ (idealDitBranch C rX
      (wordAction (QuditPauli.toMatrix Q)
        (bankKet (nativeExpansion C D d (d / 2) c bX bZ j k B v) u))) =
      polynomialJointKet α h₀ d (fun y => ∑ U : Small,
        recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h *
          ∑ r : R, B r y.1 U * ψ (r, y.2)) := by
  intro C D c v Q
  rw [nativeExpansion, bankKet_sum, map_sum, map_sum, map_sum]
  simp_rw [show ∀ U : Small, idealPhaseBranch c D rZ (idealDitBranch C rX
      (wordAction (QuditPauli.toMatrix Q)
        (bankKet (nativeTerm C D d (d / 2) c bX bZ j k B v U) u))) =
      recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u a z h • transfer B U v
    from fun U => terminal_component_recovered α ha h₀ hm hd bX bZ rX rZ j k l B ψ U u a z h]
  rw [← polynomialJointKet_weightedSum]
  apply Finset.sum_congr rfl
  intro U _
  change _ • transfer B U (polynomialJointKet α h₀ d ψ) = _
  rw [transfer_polynomial]

/-- The matrix of a labeled terminal Weyl on a single data coordinate. -/
noncomputable def terminalMatrix (l : I) (a z h : ZMod p) : Matrix W W ℂ :=
  QuditPauli.toMatrix (⟨Pi.single l a, Pi.single l z, h⟩ : P)

/-- Any matrix supported on this single data coordinate admits a
coherent sum of terminal Weyls. In particular the matrix may be a
single nonunitary Kraus operator. -/
theorem terminalMatrix_span (l : I) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {l}) :
    ∃ β : (ZMod p × ZMod p × ZMod p) → ℂ,
      M = ∑ t, β t • terminalMatrix l t.1 t.2.1 t.2.2 := by
  let T := fun t : ZMod p × ZMod p × ZMod p => terminalMatrix l t.1 t.2.1 t.2.2
  have hs := GenPauli.span_toMatrix_support_subset (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) ({l} : Finset I)
  have h' : M ∈ Submodule.span ℂ ((fun Q : P => QuditPauli.toMatrix Q) ''
      {Q | Q.support ⊆ {l}}) := by
    rw [hs]
    exact hM
  have hsub : (fun Q : P => QuditPauli.toMatrix Q) '' {Q | Q.support ⊆ {l}} ⊆
      Set.range T := by
    rintro _ ⟨Q, hQ, rfl⟩
    refine ⟨(Q.x l, Q.z l, Q.phase), ?_⟩
    have hx : Pi.single l (Q.x l) = Q.x := by
      funext i
      by_cases hi : i = l
      · subst i
        simp
      · rw [Pi.single_eq_of_ne hi]
        apply Eq.symm
        by_contra hn
        exact hi (Finset.mem_singleton.mp (hQ (GenPauli.mem_support.mpr (Or.inl hn))))
    have hz : Pi.single l (Q.z l) = Q.z := by
      funext i
      by_cases hi : i = l
      · subst i
        simp
      · rw [Pi.single_eq_of_ne hi]
        apply Eq.symm
        by_contra hn
        exact hi (Finset.mem_singleton.mp (hQ (GenPauli.mem_support.mpr (Or.inr hn))))
    change QuditPauli.toMatrix (⟨Pi.single l (Q.x l), Pi.single l (Q.z l), Q.phase⟩ : P) = _
    rw [hx, hz]
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (Submodule.span_mono hsub h')
  exact ⟨β, hβ.symm⟩

/-- Linearity in the data-only operator is distinct from coherence
of the vector already present in the prefix. -/
def terminalAction (v : Joint) : Matrix W W ℂ →ₗ[ℂ] (R × W → ℂ) where
  toFun M := wordAction M v
  map_add' M N := by
    funext ⟨r, x⟩
    exact congrFun (Matrix.add_mulVec M N (fun y => v (r, y))) x
  map_smul' a M := by
    funext ⟨r, x⟩
    exact congrFun (Matrix.smul_mulVec a M (fun y => v (r, y))) x

/-- A complex matrix on the reference acts the same way on every
logical basis amplitude. It need not be normalized branchwise. -/
noncomputable def referenceAction (T : Matrix R R ℂ) (ψ : R × ZMod p → ℂ) :
    R × ZMod p → ℂ := fun y => ∑ r : R, T y.1 r * ψ (r, y.2)

/-- The order of the sums can be reorganized into a single reference
matrix; no logical basis label enters any matrix entry. -/
theorem referenceAction_coeff {S T L : Type} [Fintype S] [Fintype T]
    (a : S → T → ℂ) (B : R → R → T → ℂ) (ψ : R × L → ℂ) (r : R) (x : L) :
    (∑ i : S × T, a i.1 i.2 * ∑ r₀, B r₀ r i.2 * ψ (r₀, x)) =
      ∑ r₀, (∑ i : S × T, a i.1 i.2 * B r₀ r i.2) * ψ (r₀, x) := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

set_option maxHeartbeats 700000 in
-- The raw-record and word indices are nested dependent types.
/-- Uniform in the logical input: for fixed prefix coefficients and
a fixed fine terminal operator and record, one reference matrix
accounts for the whole branch. It would be weaker to choose such a
matrix anew for each logical vector. -/
theorem terminal_matrix_referenceOnly (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (bX bZ rX rZ : W) (j k l : I) (B : R → R → Small → ℂ)
    (u : Banks) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {l}) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∀ ψ : R × ZMod p → ℂ,
      idealPhaseBranch c D rZ (idealDitBranch C rX (wordAction M
        (bankKet (nativeExpansion C D d (d / 2) c bX bZ j k B
          (polynomialJointKet α h₀ d ψ)) u))) =
        polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  obtain ⟨β, hβ⟩ := terminalMatrix_span l M hM
  let r (t : ZMod p × ZMod p × ZMod p) (U : Small) :=
    recoveredAmplitude C D d (d / 2) c bX bZ rX rZ j k l U u t.1 t.2.1 t.2.2
  refine ⟨fun b a => ∑ i : (ZMod p × ZMod p × ZMod p) × Small,
    (β i.1 * r i.1 i.2) * B a b i.2, fun ψ => ?_⟩
  let w := bankKet (nativeExpansion C D d (d / 2) c bX bZ j k B
    (polynomialJointKet α h₀ d ψ)) u
  change idealPhaseBranch c D rZ (idealDitBranch C rX (terminalAction w M)) = _
  rw [hβ, map_sum]
  simp only [map_smul, map_sum]
  have ht (t : ZMod p × ZMod p × ZMod p) :
      idealPhaseBranch c D rZ (idealDitBranch C rX
        (terminalAction w (terminalMatrix l t.1 t.2.1 t.2.2))) =
        polynomialJointKet α h₀ d (fun y => ∑ U : Small,
          r t U * ∑ a : R, B a y.1 U * ψ (a, y.2)) :=
    terminal_expansion_recovered α ha h₀ hm hd bX bZ rX rZ j k l B ψ u t.1 t.2.1 t.2.2
  simp only [ht]
  have hsum (y : R × ZMod p) :
      (∑ t, β t * ∑ U : Small, r t U * ∑ a : R, B a y.1 U * ψ (a, y.2)) =
        referenceAction (fun b a => ∑ i : (ZMod p × ZMod p × ZMod p) × Small,
          (β i.1 * r i.1 i.2) * B a b i.2) ψ y := by
    calc
      _ = ∑ t, ∑ U : Small, (β t * r t U) * ∑ a : R, B a y.1 U * ψ (a, y.2) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ i : (ZMod p × ZMod p × ZMod p) × Small,
          (β i.1 * r i.1 i.2) * ∑ a : R, B a y.1 i.2 * ψ (a, y.2) :=
        (Fintype.sum_prod_type (fun i : (ZMod p × ZMod p × ZMod p) × Small =>
          (β i.1 * r i.1 i.2) * ∑ a : R, B a y.1 i.2 * ψ (a, y.2))).symm
      _ = _ := referenceAction_coeff (fun t U => β t * r t U) B ψ y.1 y.2
  rw [polynomialJointKet_weightedSum,
    show (fun y : R × ZMod p => ∑ t, β t * ∑ U : Small,
      r t U * ∑ a : R, B a y.1 U * ψ (a, y.2)) = _ from funext hsum]

variable [DecidableEq R]

open FactoryInitialization FactoryTargetPair RecoveryFaultLocations

set_option maxHeartbeats 700000 in
-- The raw-record and word indices are nested dependent types.
/-- The uniform statement for the two *actual* source alternatives,
with the second initialized cleanly, and an arbitrary supported final
data matrix. The extra recovery is ideal and both new raw records are
fixed. This does not include faults in the original correction tail. -/
theorem native_terminal_referenceOnly (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit (ZMod p)) (j k l : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ rX rZ : W) (u : Banks) (M : Matrix W W ℂ)
    (hM : M ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {l}) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∀ ψ : R × ZMod p → ℂ,
      idealPhaseBranch c D rZ (idealDitBranch C rX (wordAction M
        (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
          j k hjk bX bZ ψ (i₁, i₂)) u))) =
        polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  obtain ⟨B, hB⟩ := one_native_polynomial_uniform sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂
    K j k hjk i₁ i₂ bX bZ
  obtain ⟨A, hA⟩ := terminal_matrix_referenceOnly α ha h₀ hm hd bX bZ rX rZ j k l B u M hM
  refine ⟨A, fun ψ => ?_⟩
  have h : polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ ψ (i₁, i₂) =
      nativeExpansion C D d (d / 2) c bX bZ j k B (polynomialJointKet α h₀ d ψ) := hB ψ
  rw [h]
  exact hA ψ

end FTQCLean.AharonovBenOr.FactoryTerminalWeylBudget

end
