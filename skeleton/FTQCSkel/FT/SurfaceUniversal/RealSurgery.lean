/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRegisterCNOT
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

omit [DecidableEq κ] in
/-- A single-patch operator acts on a product state of the register through the factor of its
patch. -/
theorem onPatch_mulVec_prod {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] (k : Fin n)
    (B : Matrix (α → F2) (α → F2) ℂ) (f : Fin n → (α → F2) → ℂ) :
    onPatch k B *ᵥ (fun X : Reg n α => ∏ l, f l (getP l X)) =
      fun X => ∏ l, Function.update f k (B *ᵥ f k) l (getP l X) := by
  funext X
  have hc : ∀ g : Fin n → ℂ, (∀ l, l ≠ k → g l = Function.update f k (B *ᵥ f k) l (getP l X)) →
      ∏ l ∈ {k}ᶜ, g l = ∏ l ∈ {k}ᶜ, Function.update f k (B *ᵥ f k) l (getP l X) :=
    fun g hg => Finset.prod_congr rfl fun l hl => hg l (by simpa using hl)
  have h : ∀ w, ∏ l, f l (getP l (setP k X w)) =
      f k w * ∏ l ∈ {k}ᶜ, Function.update f k (B *ᵥ f k) l (getP l X) := by
    intro w
    rw [Fintype.prod_eq_mul_prod_compl k, getP_setP]
    congr 1
    exact hc _ fun l hl => by rw [getP_setP_ne hl, Function.update_of_ne hl]
  rw [onPatch_mulVec, Fintype.prod_eq_mul_prod_compl k, Function.update_self]
  simp only [h, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

omit [DecidableEq κ] in
/-- A single-patch operator with the factor of its patch as an eigenvector acts on a product
state of the register by the eigenvalue. -/
theorem onPatch_mulVec_prod_of_eq_smul {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ) (f : Fin n → (α → F2) → ℂ) (c : ℂ)
    (h : B *ᵥ f k = c • f k) :
    onPatch k B *ᵥ (fun X : Reg n α => ∏ l, f l (getP l X)) =
      c • fun X : Reg n α => ∏ l, f l (getP l X) := by
  rw [onPatch_mulVec_prod, h]
  funext X
  rw [Pi.smul_apply, smul_eq_mul, Fintype.prod_eq_mul_prod_compl k,
    Fintype.prod_eq_mul_prod_compl k, Function.update_self, Pi.smul_apply, smul_eq_mul,
    mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (by simpa using hl)]

omit [DecidableEq κ] in
/-- The state of the patch of the logical qubit `x` in the encoding of a basis state. -/
theorem patchKet_dataPatch (m : ℕ) (u : κ → F2) (x : κ) :
    patchKet m u (dataPatch x) = (surfaceLogicalBlock m).ket (u x) := by
  simp [patchKet, dataPatch]

omit [DecidableEq κ] in
/-- The state of the spare patch `|0̄⟩` in the encoding of a basis state. -/
theorem patchKet_spareZero (m : ℕ) (u : κ → F2) :
    patchKet m u spareZero = (surfaceLogicalBlock m).ket 0 := by
  simp [patchKet, spareZero]

omit [DecidableEq κ] in
/-- The state of the spare patch `|+̄⟩` in the encoding of a basis state. -/
theorem patchKet_sparePlus (m : ℕ) (u : κ → F2) :
    patchKet m u sparePlus = (surfaceLogicalBlock m).ketPlus := by
  simp [patchKet, sparePlus]

/-- Flipping the bit of the logical qubit `x` changes only the state of its patch. -/
theorem update_patchKet (m : ℕ) (u : κ → F2) (x : κ) :
    Function.update (patchKet m u) (dataPatch x) ((surfaceLogicalBlock m).ket (u x + 1)) =
      patchKet m (u + Pi.single x 1) := by
  funext l
  by_cases hl : l = dataPatch x
  · subst hl
    rw [Function.update_self, patchKet_dataPatch, Pi.add_apply, Pi.single_eq_same]
  · rw [Function.update_of_ne hl]
    induction l using Fin.addCases with
    | left q =>
      have hq : (Fintype.equivFin κ).symm q ≠ x := fun e => hl (by simp [dataPatch, ← e])
      simp [patchKet, Pi.single_eq_of_ne hq]
    | right s => simp [patchKet]

/-- The encoding of the register as a combination of the encoded basis states. -/
theorem regEnc_eq_sum (m : ℕ) (φ : (κ → F2) → ℂ) :
    regEnc m φ = ∑ u, φ u • regBasis m u := by
  funext X
  simp [regEnc, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- An operator sending every encoded basis state `u` to a multiple of the encoded basis state
`σ u` acts on encoded states through the corresponding monomial operator. -/
theorem mulVec_regEnc {m : ℕ} {M : Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ}
    (c : (κ → F2) → ℂ) (σ : (κ → F2) ≃ (κ → F2))
    (h : ∀ u, M *ᵥ regBasis m u = c u • regBasis m (σ u)) (φ : (κ → F2) → ℂ) :
    M *ᵥ regEnc m φ = regEnc m (fun u => c (σ.symm u) * φ (σ.symm u)) := by
  rw [regEnc_eq_sum, regEnc_eq_sum, Matrix.mulVec_sum,
    ← Equiv.sum_comp σ (fun u => (c (σ.symm u) * φ (σ.symm u)) • regBasis m u)]
  simp only [Matrix.mulVec_smul, h, smul_smul, Equiv.symm_apply_apply, mul_comm]

/-- The coefficient of the outcome `s` of the measurement of a product of signs
`(-1)^a (-1)^b`: the average of `1` and `(-1)^(s + a + b)` is the indicator of `a + b = s`. -/
theorem half_sgn_mul (a b s : F2) (z : ℂ) :
    1 / 2 * (z + CodeDeformation.sgn s * ((-1) ^ a.val * ((-1) ^ b.val * z))) =
      if a + b = s then z else 0 := by
  have h1 : (1 : F2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    simp [CodeDeformation.sgn, h1, show (1 : F2) + 1 = 0 from rfl] <;> ring

/-- The `Z` parity of two qubits `x`, `y` in the basis state `u`. -/
theorem sum_single_add_single_mul (x y : κ) (u : κ → F2) :
    ∑ k, ((Pi.single x 1 : κ → F2) k + (Pi.single y 1 : κ → F2) k) * u k = u x + u y := by
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

omit [DecidableEq κ] in
/-- The logical `Z̄` of the patch of `x` on an encoded basis state is the sign of its bit. -/
theorem ZL_dataPatch_regBasis (m : ℕ) (x : κ) (u : κ → F2) :
    SurfaceCNOT.ZL (dataPatch x) *ᵥ regBasis m u = ((-1 : ℂ) ^ (u x).val) • regBasis m u :=
  onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [patchKet_dataPatch]
    exact (surfaceLogicalBlock m).logZ_mulVec_ket _)

omit [DecidableEq κ] in
/-- The logical `Z̄` of the spare patch fixes the encoded basis states. -/
theorem ZL_spareZero_regBasis (m : ℕ) (u : κ → F2) :
    SurfaceCNOT.ZL spareZero *ᵥ regBasis m u = (1 : ℂ) • regBasis m u :=
  onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [patchKet_spareZero, one_smul]
    exact ((surfaceLogicalBlock m).logZ_mulVec_ket 0).trans (by simp))

/-- The logical `X̄` of the patch of `x` flips its bit in an encoded basis state. -/
theorem XL_dataPatch_regBasis (m : ℕ) (x : κ) (u : κ → F2) :
    SurfaceCNOT.XL (dataPatch x) *ᵥ regBasis m u =
      (1 : ℂ) • regBasis m (Equiv.addRight (Pi.single x 1) u) := by
  rw [one_smul]
  refine (onPatch_mulVec_prod _ _ _).trans ?_
  rw [patchKet_dataPatch]
  change (fun X => ∏ l, Function.update (patchKet m u) (dataPatch x)
    (Pauli.toMatrix (surfaceLogicalBlock m).logX *ᵥ (surfaceLogicalBlock m).ket (u x)) l
      (getP l X)) = _
  rw [(surfaceLogicalBlock m).logX_mulVec_ket, update_patchKet]
  rfl

omit [DecidableEq κ] in
/-- The logical `X̄` of the spare patch fixes the encoded basis states. -/
theorem XL_sparePlus_regBasis (m : ℕ) (u : κ → F2) :
    SurfaceCNOT.XL sparePlus *ᵥ regBasis m u = (1 : ℂ) • regBasis m (Equiv.refl _ u) :=
  onPatch_mulVec_prod_of_eq_smul _ _ _ _ (by
    rw [patchKet_sparePlus, one_smul]
    exact SurfaceCNOT.XL_plusBar)

/-- The smooth merge of the patches of two logical qubits acts on encoded states as the
measurement of `Z_x Z_y` with the decoded outcome. -/
theorem act_zz (alg : Selection) (x y : κ) (hxy : x ≠ y)
    (θ : Finset (MergeSlot d) × R.Rec) (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, dataPatch y, dataPatch_ne hxy, R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mzz x y).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  change lift (dataPatch x) (dataPatch y) (Split.parityProj (d - 1) (alg.label (R.o θ.2))) *ᵥ
    regEnc (d - 1) φ = _
  rw [SurfaceCNOT.lift_parityProj_mulVec (dataPatch_ne hxy) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ (Equiv.refl _) (ZL_dataPatch_regBasis (d - 1) y),
    mulVec_regEnc _ (Equiv.refl _) (ZL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, zProj_mulVec, sum_single_add_single_mul, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Equiv.refl_symm, Equiv.refl_apply, ite_mul, one_mul, zero_mul]
  exact half_sgn_mul _ _ _ _

/-- The smooth merge of the patch of a logical qubit with the spare `|0̄⟩` acts on encoded
states as the measurement of `Z_x` with the decoded outcome. -/
theorem act_z (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, spareZero, dataPatch_ne_spareZero x, R.step false alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mz x).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  change lift (dataPatch x) spareZero (Split.parityProj (d - 1) (alg.label (R.o θ.2))) *ᵥ
    regEnc (d - 1) φ = _
  rw [SurfaceCNOT.lift_parityProj_mulVec (dataPatch_ne_spareZero x) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ (Equiv.refl _) (ZL_spareZero_regBasis (d - 1)),
    mulVec_regEnc _ (Equiv.refl _) (ZL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, zProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Equiv.refl_symm, Equiv.refl_apply, ite_mul, one_mul, zero_mul]
  simpa [Pi.single_apply] using half_sgn_mul (u x) 0 (alg.label (R.o θ.2)) (φ u)

/-- The rough merge of the patches of two logical qubits acts on encoded states as the
measurement of `X_x X_y` with the decoded outcome. -/
theorem act_xx (alg : Selection) (x y : κ) (hxy : x ≠ y)
    (θ : Finset (MergeSlot d) × R.Rec) (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, dataPatch y, dataPatch_ne hxy, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mxx x y).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  have hI : (R.step true alg).ideal θ =
      Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask (d - 1))) (alg.label (R.o θ.2)) :=
    roughMergeSplitStep_ideal ..
  change lift (dataPatch x) (dataPatch y) ((R.step true alg).ideal θ) *ᵥ
    regEnc (d - 1) φ = _
  rw [hI, SurfaceCNOT.lift_roughProj_mulVec (dataPatch_ne hxy) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ _ (XL_dataPatch_regBasis (d - 1) y),
    mulVec_regEnc _ _ (XL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, xProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
  have hneg : ∀ v : κ → F2, -v = v := fun v => funext fun k => ZMod.neg_eq_self_mod_two _
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, hneg, one_div, add_assoc]
  rfl

/-- The rough merge of the patch of a logical qubit with the spare `|+̄⟩` acts on encoded
states as the measurement of `X_x` with the decoded outcome. -/
theorem act_x (alg : Selection) (x : κ) (θ : Finset (MergeSlot d) × R.Rec)
    (φ : (κ → F2) → ℂ) :
    (⟨dataPatch x, sparePlus, dataPatch_ne_sparePlus x, R.step true alg⟩ :
        PairStep _ (nPatch κ) (d - 1)).lift.ideal θ *ᵥ regEnc (d - 1) φ =
      regEnc (d - 1) ((LInstr.mx x).kraus (alg.label (R.o θ.2)) *ᵥ φ) := by
  have hI : (R.step true alg).ideal θ =
      Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask (d - 1))) (alg.label (R.o θ.2)) :=
    roughMergeSplitStep_ideal ..
  change lift (dataPatch x) sparePlus ((R.step true alg).ideal θ) *ᵥ regEnc (d - 1) φ = _
  rw [hI, SurfaceCNOT.lift_roughProj_mulVec (dataPatch_ne_sparePlus x) _ (regEnc_mem _ φ)]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  rw [mulVec_regEnc _ _ (XL_sparePlus_regBasis (d - 1)),
    mulVec_regEnc _ _ (XL_dataPatch_regBasis (d - 1) x),
    ← map_smul, ← map_add, ← map_smul]
  congr 1
  funext u
  simp only [LInstr.kraus, xProj_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
  have hneg : ∀ v : κ → F2, -v = v := fun v => funext fun k => ZMod.neg_eq_self_mod_two _
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Equiv.refl_symm, Equiv.refl_apply, hneg,
    one_div]
  rfl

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
