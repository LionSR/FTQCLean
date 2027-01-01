/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CutSyndromeRank
import FTQCLean.Quantum.Channel.LocalFilters

/-!
# Repeating a syndrome test after conditioning on a sign

Projecting a Choi target on one sign adds a translated copy of its syndrome space.
Normalizers commuting with the projection still fix it. A new syndrome shift is
orthogonal to both copies if it is neither zero nor the shift just used.
-/

open Matrix KrausFamily Pauli LocalCode

namespace TransferTest

variable {ι B I : Type} [Fintype ι] [DecidableEq ι] {M : B → Pauli ι}
  {N N' : Submodule F2 (Symp ι F2)} {U : Finset ι} {Z : I → QubitOp ι}

/-- Two properties retained by the projected Choi targets. -/
structure Targets (M : B → Pauli ι) (U : Finset ι) (N : Submodule F2 (Symp ι F2))
    (Z : I → QubitOp ι) : Prop where
  fixed : ∀ E : Pauli ι, E.toSymp ∈ N → ∀ i,
    twoSided (toMatrix E) (toMatrix E) (Z i) = Z i
  orthogonal : ∀ v ∈ N, cutShift M U v ≠ 0 → ∀ G : Pauli ι, syndrome M G = cutShift M U v →
    ∀ (H : QubitOp ι) (i : I), hsPair (Z i) (twoSided (toMatrix G) H (Z i)) = 0

theorem syndrome_targets {C : StabCode ι} (hM : C.IsGeneratedBy M)
    (hN : N ≤ Symp.dual C.hat) (U : Finset ι) (s : I → B → F2) :
    Targets M U N (fun i => (syndromeSpace M (s i)).projMatrix) where
  fixed E he i := by
    have hs := hM.syndrome_eq_zero_iff.mpr (StabCode.mem_normalizer_iff_toSymp.mpr (hN he))
    rw [twoSided_apply, conjugate_syndromeProjector, hs, add_zero]
  orthogonal v _ hn G hg H i :=
    pair_zero_of_shift hM.isHermitian (s i) (hg.symm ▸ hn : syndrome M G ≠ 0) H

theorem neg_action (P R : Pauli ι) : -twoSided (toMatrix P) (toMatrix R) =
    twoSided (toMatrix (-P)) (toMatrix R) := by
  ext X : 1
  rw [AddMonoidHom.neg_apply, toMatrix_neg, twoSided_apply, twoSided_apply, Matrix.neg_mul,
    Matrix.neg_mul]

private theorem twoSided_comp (P R Q T X : QubitOp ι) :
    twoSided P R (twoSided Q T X) = twoSided (P * Q) (R * T) X := by
  rw [twoSided_mul, AddMonoidHom.comp_apply]

private theorem commute_action (P R E : Pauli ι)
    (h : Symp.form P.toSymp E.toSymp = Symp.form R.toSymp E.toSymp) :
    Function.Commute (twoSided (toMatrix P) (toMatrix R)) (twoSided (toMatrix E) (toMatrix E)) := by
  rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp E.toSymp) with h0 | h1
  · exact twoSided_commute (toMatrix_mul_eq_iff.mpr h0) (toMatrix_mul_eq_iff.mpr (h.symm.trans h0))
  intro X
  rw [twoSided_comp, twoSided_comp, toMatrix_mul_eq_neg_iff.mpr h1,
    toMatrix_mul_eq_neg_iff.mpr (h.symm.trans h1), twoSided_apply, twoSided_apply,
    conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The target invariants descend through either sign of the first observable.
For the negative sign replace `P` by `-P`. -/
theorem Targets.keep (h : Targets M U N Z) {u : Symp ι F2} (hu : u ∈ N)
    (hsub : N' ≤ N) (hne : ∀ v ∈ N', cutShift M U v ≠ cutShift M U u)
    {P R : Pauli ι} (hp : syndrome M P = cutShift M U u)
    (ha : IsHSReflection (twoSided (toMatrix P) (toMatrix R)))
    (hc : ∀ v ∈ N', Symp.form P.toSymp v = Symp.form R.toSymp v) :
    Targets M U N' (TransferTest.keep (twoSided (toMatrix P) (toMatrix R)) Z) where
  fixed E he i := by
    have hfix := h.fixed E (hsub he) i
    have hcomm := commute_action P R E (hc _ he)
    rw [TransferTest.keep, map_add, ← hcomm (Z i), hfix]
  orthogonal v hv hn G hg H i := by
    have hne' : cutShift M U (v + u) ≠ 0 := by
      rw [map_add]
      intro hz
      exact hne _ hv (by
        have he := congrArg (fun x => x + cutShift M U u) hz
        simpa only [add_assoc, F2.vec_add_self, add_zero, zero_add] using he)
    have h₀ := h.orthogonal v (hsub hv) hn
    have h₁ := h.orthogonal (v + u) (N.add_mem (hsub hv) hu) hne'
    have hGP : syndrome M (G * P) = cutShift M U (v + u) := by rw [syndrome_mul, hg, hp, map_add]
    have hPG : syndrome M (P * G) = cutShift M U (v + u) := by
      rw [syndrome_mul, hg, hp, map_add, add_comm]
    have hPGP : syndrome M (P * (G * P)) = cutShift M U v := by
      rw [syndrome_mul, syndrome_mul, add_left_comm, F2.vec_add_self, add_zero, hg]
    simp only [TransferTest.keep, map_add, hsPair_add_left, hsPair_add_right, ha.adj]
    rw [h₀ G hg, twoSided_comp, twoSided_comp, twoSided_comp,
      ← map_mul, ← map_mul, ← map_mul, h₁ _ hGP, h₁ _ hPG, h₀ _ hPGP]
    simp

end TransferTest
