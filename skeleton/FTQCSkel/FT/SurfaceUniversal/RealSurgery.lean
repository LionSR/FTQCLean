/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.RealRegister

/-!
# The lattice-surgery measurements as gadgets

The noisy merge-and-split of two patches of the library (`mergeSplitStep` along the smooth
boundaries, `roughMergeSplitStep` along the rough ones, with minimum-weight decoders) is put on
an explicit sample space: the faulty slots are those of the two decoding problems of the merge,
and the records are enumerated by a `MergeRecords`. `MergeRecords.exists_isComplete` states
that the records can be enumerated so that, for every set of faulty slots, the operators of the
step are complete up to a constant factor; with such an enumeration the step is a
`PatchGadget`, and on the register of patches it gives the gadgets of the four measurements of
a lattice-surgery program: `Z_x Z_y` and `X_x X_y` on two logical qubits, and `Z_x`, `X_x` by a
merge with the spare patch in `|0̄⟩`, respectively in `|+̄⟩`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.3 and 17.3.4 (Protocol 17.7).
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector PatchRegister

/-- **An enumeration of the records of a merge-and-split at distance `d`**: the syndrome tape
of the merged rounds, the `X` checks of the rounds, the readout of the seam, and the final
perfect syndromes, as functions of a record. -/
structure MergeRecords (d : ℕ) where
  /-- The records. -/
  Rec : Type
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The tape of the merged `Z` checks. -/
  o : Rec → Tape (d - 1) (d - 1)
  /-- The outcomes of the `X` checks of the rounds. -/
  xo : Rec → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2
  /-- The readout of the seam at the split. -/
  t : Rec → Fin (d - 1) → F2
  /-- The word of the final `Z` syndrome. -/
  w : Rec → Early.OldWord (d - 1)
  /-- The final `X` syndrome. -/
  wx : Rec → SurfaceMergeXCheck (d - 1) → F2

attribute [instance] MergeRecords.fintypeRec MergeRecords.decEqRec

/-- The fault slots of a merge-and-split at distance `d`: those of its `X` history and those of
its `Z` history. -/
abbrev MergeSlot (d : ℕ) : Type := Slot (d - 1) (d - 1) ⊕ SplitSlot (d - 1) (d - 1)

namespace MergeRecords

variable {d : ℕ} (R : MergeRecords d)

open scoped Classical in
/-- **The merge-and-split of the library on the explicit sample space** of fault sets and
records: smooth (`rough = false`, measuring `Z̄ Z̄`) or rough (`rough = true`, measuring
`X̄ X̄`), with minimum-weight decoders; the faults of the two histories are the two parts of
the fault set. -/
noncomputable def step (rough : Bool) (alg : Selection) :
    Step (Finset (MergeSlot d) × R.Rec) (Early.Word (d - 1)) (incoming (d - 1)).codeSpace :=
  if rough then
    roughMergeSplitStep alg (outProblem _ _).minWeightDecoder
      (splitProblem _ _).minWeightDecoder (splitProblem_minWeight_consistent _ _)
      (fun θ => θ.1.preimage Sum.inl Sum.inl_injective.injOn)
      (fun θ => θ.1.preimage Sum.inr Sum.inr_injective.injOn)
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.t θ.2) (fun θ => R.w θ.2)
      (fun θ => R.wx θ.2)
  else
    mergeSplitStep alg (outProblem _ _).minWeightDecoder
      (splitProblem _ _).minWeightDecoder (splitProblem_minWeight_consistent _ _)
      (fun θ => θ.1.preimage Sum.inl Sum.inl_injective.injOn)
      (fun θ => θ.1.preimage Sum.inr Sum.inr_injective.injOn)
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.t θ.2) (fun θ => R.w θ.2)
      (fun θ => R.wx θ.2)

/-- The enumeration is complete with mass `mass`: for every set of faulty slots the operators
of the merge-and-split over the records, smooth or rough, have total mass `mass`. -/
def IsComplete (mass : ℝ) : Prop :=
  ∀ (rough : Bool) (alg : Selection) (F : Finset (MergeSlot d)) (ψ : Early.Word (d - 1) → ℂ),
    ∑ r, vecNormSq ((R.step rough alg).op (F, r) *ᵥ ψ) = mass * vecNormSq ψ

-- SKEL unit=g17.su4_merge size=L route=one record per outcome; factor by factor, see unit file
/-- **The merge-and-split is a complete instrument**: its records can be enumerated so that,
for every set of faulty slots, its operators are complete up to a positive constant. -/
theorem exists_isComplete (d : ℕ) :
    ∃ (R : MergeRecords d) (mass : ℝ), 0 < mass ∧ R.IsComplete mass := by
  sorry

/-- The merge-and-split has no requirement. -/
theorem needs_step (rough : Bool) (alg : Selection) (θ : Finset (MergeSlot d) × R.Rec) :
    (R.step rough alg).needs θ := by
  unfold step
  cases rough <;> trivial

/-- **The failure of the merge-and-split is witnessed** by sets of its faulty slots, with the
uniform bound at distance `d`. -/
theorem witnessed_step (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (rough : Bool) (alg : Selection) :
    Witnessed (fun θ : Finset (MergeSlot d) × R.Rec => θ.1) (fun _ => p) Finset.univ
      (R.step rough alg).fails (uniformBound c Δ p d) := by
  classical
  have hX := (DistProblem.isMinWeight_minWeightDecoder (outProblem (d - 1) (d - 1)))
    |>.isClusterHalving
  have hZ := (DistProblem.isMinWeight_minWeightDecoder (splitProblem (d - 1) (d - 1)))
    |>.isClusterHalving
  have hl : ∀ θ : Finset (MergeSlot d) × R.Rec,
      (θ.1.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl ⊆ θ.1 :=
    fun θ x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp ha
  have hr' : ∀ θ : Finset (MergeSlot d) × R.Rec,
      (θ.1.preimage Sum.inr Sum.inr_injective.injOn).map Function.Embedding.inr ⊆ θ.1 :=
    fun θ x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_preimage.mp ha
  unfold step
  cases rough
  · exact (witnessed_mergeSplitStep_uniform alg hd _ hX _ hZ Function.Embedding.inl
      Function.Embedding.inr hΔ hc hp hr _ hl _ hr' _ _ _ _ _).mono (subset_univ _)
      (fun _ h => h) le_rfl
  · exact (witnessed_roughMergeSplitStep_uniform alg hd _ hX _ hZ Function.Embedding.inl
      Function.Embedding.inr hΔ hc hp hr _ hl _ hr' _ _ _ _ _).mono (subset_univ _)
      (fun _ h => h) le_rfl

variable {κ : Type} [Fintype κ] [DecidableEq κ]

-- SKEL unit=g17.su4_merge size=M route=lift_parityProj_mulVec, measProj_logZ_mulVec_ket on regBasis
/-- The smooth merge of the patches of two logical qubits acts on encoded states as the
measurement of `Z_x Z_y` with the decoded outcome. -/
theorem act_zz (alg : Selection) (x y : κ) (hxy : x ≠ y)
    (θ : Finset (MergeSlot d) × R.Rec) (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, dataPatch y, dataPatch_ne hxy, R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mzz x y).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  sorry

-- SKEL unit=g17.su4_merge size=M route=as act_zz; the spare patch is |0̄⟩, of Z̄ eigenvalue one
/-- The smooth merge of the patch of a logical qubit with the spare `|0̄⟩` acts on encoded
states as the measurement of `Z_x` with the decoded outcome. -/
theorem act_z (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mz x).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  sorry

-- SKEL unit=g17.su4_merge size=M route=roughMergeSplitStep_ideal, roughIdeal_eq_xx, X̄ on kets
/-- The rough merge of the patches of two logical qubits acts on encoded states as the
measurement of `X_x X_y` with the decoded outcome. -/
theorem act_xx (alg : Selection) (x y : κ) (hxy : x ≠ y)
    (θ : Finset (MergeSlot d) × R.Rec) (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, dataPatch y, dataPatch_ne hxy, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mxx x y).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  sorry

-- SKEL unit=g17.su4_merge size=M route=as act_xx; the spare patch is |+̄⟩, fixed by X̄
/-- The rough merge of the patch of a logical qubit with the spare `|+̄⟩` acts on encoded
states as the measurement of `X_x` with the decoded outcome. -/
theorem act_x (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, sparePlus, dataPatch_ne_sparePlus x, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mx x).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  sorry

variable {R} {mass : ℝ} (hmass : 0 < mass) (hR : R.IsComplete mass) (hd : 1 ≤ d) {Δ : ℕ}
  (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c) (hp : 0 ≤ p)
  (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)

/-- **The merge-and-split of two patches `i ≠ j` of a register as a patch gadget**, for a
complete enumeration of its records: the recorded bit is the decoded outcome. -/
noncomputable def patchGadget (rough : Bool) (alg : Selection) {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) : PatchGadget n (d - 1) p (uniformBound c Δ p d) where
  Slot := MergeSlot d
  Rec := R.Rec
  decEqSlot := Classical.decEq _
  bit r := alg.label (R.o r)
  pair := ⟨i, j, hij, R.step rough alg⟩
  mass := mass
  mass_pos := hmass
  complete := hR rough alg
  bad := (R.step rough alg).fails
  sound θ h := ⟨h, R.needs_step rough alg θ⟩
  witnessed := R.witnessed_step hd hΔ hc hp hr rough alg

/-- **The gadget of the measurement of `Z_x Z_y`**, `x ≠ y`: the smooth merge-and-split of the
two patches. -/
noncomputable def mzzGadget (alg : Selection) (x y : κ) (hxy : x ≠ y) :
    Gadget (regEnc (d - 1)) (LInstr.mzz x y).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr false alg (dataPatch x) (dataPatch y)
    (dataPatch_ne hxy)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_zz alg x y hxy θ φ⟩

/-- **The gadget of the measurement of `X_x X_y`**, `x ≠ y`: the rough merge-and-split of the
two patches. -/
noncomputable def mxxGadget (alg : Selection) (x y : κ) (hxy : x ≠ y) :
    Gadget (regEnc (d - 1)) (LInstr.mxx x y).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr true alg (dataPatch x) (dataPatch y)
    (dataPatch_ne hxy)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_xx alg x y hxy θ φ⟩

/-- **The gadget of the measurement of `Z_x`**: the smooth merge-and-split of the patch of `x`
with the spare patch in `|0̄⟩`. -/
noncomputable def mzGadget (alg : Selection) (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.mz x).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr false alg (dataPatch x) spareZero
    (dataPatch_ne_spareZero x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_z alg x θ φ⟩

/-- **The gadget of the measurement of `X_x`**: the rough merge-and-split of the patch of `x`
with the spare patch in `|+̄⟩`. -/
noncomputable def mxGadget (alg : Selection) (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.mx x).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr true alg (dataPatch x) sparePlus
    (dataPatch_ne_sparePlus x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => ⟨1, fun φ => by rw [one_smul]; exact R.act_x alg x θ φ⟩

end MergeRecords

end SurfaceComputation
