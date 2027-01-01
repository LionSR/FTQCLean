/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameUniform

/-!
# Classical records needed for extraction with a Pauli frame

The measured record must resolve both the syndrome and the frame, even
though many Kraus operators can be invisible to that record. Counting
only the reachable syndromes avoids charging for redundant checks.
-/

open Matrix Finset Pauli LocalCode

namespace KrausFamily.IsFramed

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [DecidableEq (B → F2)]
  {K : KrausFamily (ι → F2) (ι → F2)} {M : B → Pauli ι} {C : StabCode ι}
  {s : K.Index → B → F2} {F : K.Index → Pauli ι}

omit [DecidableEq (B → F2)] in
private theorem reachable (hM : C.IsGeneratedBy M) {A : K.Index → Prop} [DecidablePred A]
    (E : Pauli ι) {c : ℂ} (h : c • ((K.unframe F).restrict A).map =
      (KrausFamily.single (syndromeSpace M (syndrome M E)).projMatrix).map) :
    ∃ i, A i ∧ K.op i ≠ 0 := by
  by_contra! he
  have hz : ((K.unframe F).restrict A).map 1 = 0 := by
    rw [KrausFamily.map_apply]
    refine sum_eq_zero fun i _ => ?_
    have h0 : ((K.unframe F).restrict A).op i = 0 := by
      change (toMatrix (F i.val))ᴴ * K.op i.val = 0
      rw [he _ i.property, Matrix.mul_zero]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  have ht := congrArg (fun L : Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ =>
    (L 1).trace) h
  rw [LinearMap.smul_apply, hz, smul_zero, trace_zero, KrausFamily.map_single, Matrix.mul_one,
    Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self, Submodule.trace_projMatrix,
    hM.syndromeSpace_syndrome, StabCode.finrank_codeSpace, Nat.cast_pow, Nat.cast_ofNat] at ht
  exact (by positivity : (2 : ℂ) ^ (StabCode.conj E C).numLogical ≠ 0) ht.symm

/-- **Record cost including an arbitrary Pauli frame.** The observation
need only identify the
syndrome and the binary frame on nonzero branches. -/
theorem record_card (hM : C.IsGeneratedBy M) (h : K.IsFramed M s F)
    {dist : ι → ι → ℕ} {r : ℕ} (hf : K.FactorsAt dist r)
    {U V : Finset ι} (hd : Disjoint U V) (he : IsSeparated dist r U V)
    {I : Type} [Fintype I] (observe : K.Index → I)
    (hobs : ∀ i j, K.op i ≠ 0 → K.op j ≠ 0 → observe i = observe j →
      s i = s j ∧ (F i).toSymp = (F j).toSymp) :
    2 ^ (C.rank + shiftRank C M U V) ≤ Fintype.card I := by
  classical
  obtain ⟨b, hu⟩ := h.uniform hM hf hd he
  obtain ⟨G, hG⟩ := C.exists_isBasis
  choose E hE using hG.exists_syndrome_eq
  let T := (Fin C.rank → F2) × (Fin (shiftRank C M U V) → F2)
  have hi (t : T) : ∃ i, (s i = syndrome M (E t.1) ∧ b (F i).toSymp = t.2) ∧ K.op i ≠ 0 :=
    reachable hM (E t.1) (hu _ t.2)
  choose i hj using hi
  have hinj : Function.Injective (fun t => observe (i t)) := by
    intro t u htu
    obtain ⟨hs, hF⟩ := hobs _ _ (hj t).2 (hj u).2 htu
    have h₁ := (hj t).1.1.symm.trans (hs.trans (hj u).1.1)
    rw [hM.syndrome_eq_iff, ← hG.isGeneratedBy.syndrome_eq_iff, hE, hE] at h₁
    exact Prod.ext h₁ ((hj t).1.2.symm.trans ((congrArg b hF).trans (hj u).1.2))
  simpa only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_add]
    using Fintype.card_le_of_injective _ hinj

end KrausFamily.IsFramed
