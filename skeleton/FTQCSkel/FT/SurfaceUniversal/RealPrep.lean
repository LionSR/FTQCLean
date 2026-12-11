/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.RealRegister

/-!
# The resets to `|0̄⟩` and `|+̄⟩` as gadgets

The reset of a patch of the library (`prepZeroStep`, `prepPlusStep` with minimum-weight
decoders: a destructive `Z` readout of the patch and the delivery of a noisily prepared patch)
is put on an explicit sample space: the faulty slots are the qubits of the readout and the
slots of the two histories of the preparation, and the records are enumerated by a
`PrepRecords`. The library does not normalize the delivered state, so the operators over the
records are complete only up to a constant factor (`PrepRecords.exists_isComplete`). On the
register of patches the step gives the gadgets of the resets `prep x zero` and `prep x plus`
of a lattice-surgery program, with a spare patch as spectator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 and 17.3.5.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector PatchRegister SurfaceUniversal

/-- **An enumeration of the records of a reset at distance `d`**: the bits of the readout of
the old patch, and the records of the preparation of the new one (the syndromes of its rounds,
its final perfect syndromes and the word of its partner patch). -/
structure PrepRecords (d : ℕ) where
  /-- The records. -/
  Rec : Type
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The bits of the readout. -/
  y : Rec → SurfaceQubit (d - 1) → F2
  /-- The `Z` syndromes of the rounds of the preparation. -/
  o : Rec → Fin (d - 1 + 1) → Early.OldWord (d - 1)
  /-- The `X` syndromes of the rounds of the preparation. -/
  xo : Rec → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2
  /-- The word of the final `Z` syndrome. -/
  w : Rec → Early.OldWord (d - 1)
  /-- The final `X` syndrome. -/
  wx : Rec → SurfaceMergeXCheck (d - 1) → F2
  /-- The word of the partner patch of the preparation. -/
  r : Rec → SurfaceQubit (d - 1) → F2

attribute [instance] PrepRecords.fintypeRec PrepRecords.decEqRec

/-- The fault slots of a reset at distance `d`: the qubits of the readout, the slots of the
`X` history and those of the `Z` history of the preparation. -/
abbrev PrepSlot (d : ℕ) : Type :=
  SurfaceQubit (d - 1) ⊕ MemSlot (d - 1) (d - 1) ⊕ MemZSlot (d - 1) (d - 1)

namespace PrepRecords

variable {d : ℕ} (R : PrepRecords d)

/-- The faulty qubits of the readout in a fault set. -/
noncomputable def rloc (θ : Finset (PrepSlot d) × R.Rec) : Finset (SurfaceQubit (d - 1)) :=
  θ.1.preimage Sum.inl Sum.inl_injective.injOn

/-- The faulty slots of the `X` history of the preparation in a fault set. -/
noncomputable def loc (θ : Finset (PrepSlot d) × R.Rec) : Finset (MemSlot (d - 1) (d - 1)) :=
  θ.1.preimage (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective).injOn

/-- The faulty slots of the `Z` history of the preparation in a fault set. -/
noncomputable def zloc (θ : Finset (PrepSlot d) × R.Rec) : Finset (MemZSlot (d - 1) (d - 1)) :=
  θ.1.preimage (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective).injOn

open scoped Classical in
/-- **The reset of the library on the explicit sample space** of fault sets and records: to
`|+̄⟩` (`plus = true`) or to `|0̄⟩` (`plus = false`), with minimum-weight decoders. -/
noncomputable def step (plus : Bool) :
    Step (Finset (PrepSlot d) × R.Rec) (Early.Word (d - 1)) (incoming (d - 1)).codeSpace :=
  if plus then
    prepPlusStep (readProblem _).minWeightDecoder (readProblem_minWeight_consistent _)
      (memProblem _ _).minWeightDecoder (decZ := (memZProblem _ _).minWeightDecoder)
      (DistProblem.isMinWeight_minWeightDecoder _).1 R.rloc (fun θ => R.y θ.2) R.loc R.zloc
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.w θ.2) (fun θ => R.wx θ.2)
      (fun θ => R.r θ.2)
  else
    prepZeroStep (readProblem _).minWeightDecoder (readProblem_minWeight_consistent _)
      (memProblem _ _).minWeightDecoder (decZ := (memZProblem _ _).minWeightDecoder)
      (DistProblem.isMinWeight_minWeightDecoder _).1 R.rloc (fun θ => R.y θ.2) R.loc R.zloc
      (fun θ => R.o θ.2) (fun θ => R.xo θ.2) (fun θ => R.w θ.2) (fun θ => R.wx θ.2)
      (fun θ => R.r θ.2)

open scoped Classical in
/-- The recorded bit of a reset: the decoded outcome of the readout of the old patch. -/
noncomputable def bit (r : R.Rec) : F2 := readOutcome (readProblem _).minWeightDecoder (R.y r)

/-- The enumeration is complete with mass `mass`: for every set of faulty slots the operators
of the reset over the records, to `|0̄⟩` or to `|+̄⟩`, have total mass `mass`. -/
def IsComplete (mass : ℝ) : Prop :=
  ∀ (plus : Bool) (F : Finset (PrepSlot d)) (ψ : Early.Word (d - 1) → ℂ),
    ∑ r, vecNormSq ((R.step plus).op (F, r) *ᵥ ψ) = mass * vecNormSq ψ

-- SKEL unit=g17.su4_prep size=L route=readout complete in y; mass of the prepared pair, unit file
/-- **The reset is a complete instrument up to a constant**: its records can be enumerated so
that, for every set of faulty slots, its operators have the same positive total mass. -/
theorem exists_isComplete (d : ℕ) :
    ∃ (R : PrepRecords d) (mass : ℝ), 0 < mass ∧ R.IsComplete mass := by
  sorry

/-- The reset has no requirement. -/
theorem needs_step (plus : Bool) (θ : Finset (PrepSlot d) × R.Rec) :
    (R.step plus).needs θ := by
  cases plus <;> trivial

/-- **The failure of the reset is witnessed** by sets of its faulty slots, with the uniform
bound at distance `d`. -/
theorem witnessed_step (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (plus : Bool) :
    Witnessed (fun θ : Finset (PrepSlot d) × R.Rec => θ.1) (fun _ => p) Finset.univ
      (R.step plus).fails (uniformBound c Δ p d) := by
  classical
  let g : PrepOp (Finset (PrepSlot d) × R.Rec) (PrepSlot d) 2 d (fun θ => θ.1) :=
    { i := 0, j := 1, ne := by decide, plus := plus
      remb := ⟨Sum.inl, Sum.inl_injective⟩
      emb := ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
      rloc := R.rloc, hrloc := fun θ q hq => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
        exact Finset.mem_preimage.mp ha
      y := fun θ => R.y θ.2, loc := R.loc, hloc := fun θ q hq => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hq
        exact Finset.mem_preimage.mp ha
      zloc := R.zloc, o := fun θ => R.o θ.2, xo := fun θ => R.xo θ.2, w := fun θ => R.w θ.2
      wx := fun θ => R.wx θ.2, r := fun θ => R.r θ.2 }
  have hstep : g.toPairStep.step = R.step plus := by
    cases plus <;> rfl
  have h := PrepOp.witnessed hd hΔ hc hp hr g
  rw [hstep] at h
  exact h.mono (subset_univ _) (fun _ h => h) le_rfl

variable {κ : Type} [Fintype κ] [DecidableEq κ]

-- SKEL unit=g17.su4_prep size=M route=ket_apply_smul: the readout row selects the kets of bit â
/-- The reset of the patch of a logical qubit to `|0̄⟩`, with the spare `|0̄⟩` as spectator,
acts on encoded states as a multiple of the reset of the logical qubit to `|0⟩` for the decoded
outcome. -/
theorem act_zero (x : κ) (θ : Finset (PrepSlot d) × R.Rec) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step false⟩ :
          PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
        c • regEnc (d - 1) ((LInstr.prep x PrepState.zero).kraus (R.bit θ.2) *ᵥ φ) := by
  sorry

-- SKEL unit=g17.su4_prep size=M route=as act_zero with ketPlus_eq on the delivered state
/-- The reset of the patch of a logical qubit to `|+̄⟩`, with the spare `|0̄⟩` as spectator,
acts on encoded states as a multiple of the reset of the logical qubit to `|+⟩` for the decoded
outcome. -/
theorem act_plus (x : κ) (θ : Finset (PrepSlot d) × R.Rec) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step true⟩ :
          PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
        c • regEnc (d - 1) ((LInstr.prep x PrepState.plus).kraus (R.bit θ.2) *ᵥ φ) := by
  sorry

variable {R} {mass : ℝ} (hmass : 0 < mass) (hR : R.IsComplete mass) (hd : 1 ≤ d) {Δ : ℕ}
  (hΔ : 10 ≤ Δ) {c p : ℝ} (hc : 36 ≤ c) (hp : 0 ≤ p)
  (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)

/-- **The reset of the patch `i` of a register as a patch gadget** (`j ≠ i` is a spectator),
for a complete enumeration of its records. -/
noncomputable def patchGadget (plus : Bool) {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    PatchGadget n (d - 1) p (uniformBound c Δ p d) where
  Slot := PrepSlot d
  Rec := R.Rec
  decEqSlot := Classical.decEq _
  bit := R.bit
  pair := ⟨i, j, hij, R.step plus⟩
  mass := mass
  mass_pos := hmass
  complete := hR plus
  bad := (R.step plus).fails
  sound θ h := ⟨h, R.needs_step plus θ⟩
  witnessed := R.witnessed_step hd hΔ hc hp hr plus

/-- **The gadget of the reset of the logical qubit `x` to `|0⟩`.** -/
noncomputable def prepZeroGadget (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.prep x PrepState.zero).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr false (dataPatch x) spareZero
    (dataPatch_ne_spareZero x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => R.act_zero x θ

/-- **The gadget of the reset of the logical qubit `x` to `|+⟩`.** -/
noncomputable def prepPlusGadget (x : κ) :
    Gadget (regEnc (d - 1)) (LInstr.prep x PrepState.plus).kraus p (uniformBound c Δ p d) :=
  (patchGadget hmass hR hd hΔ hc hp hr true (dataPatch x) spareZero
    (dataPatch_ne_spareZero x)).toGadget (regEnc (d - 1)) _ (regEnc_mem _)
    fun θ _ => R.act_plus x θ

end PrepRecords

end SurfaceComputation
