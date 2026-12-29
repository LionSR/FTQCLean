/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.CommutingChecks
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

/-!
# An exponential moment after projection onto a commuting code

Let `P` be the code projector. Suppose commuting tests pass with
certainty on the input, and no two tests in `S` disturb the same
check. Write `Y` for the number of failed tests in `S`. The expectation
of `2^Y` on the unnormalized projected input is at most the input's
squared norm. In particular, the bound does not require scalar
compressions of the tests. The input can contain unprotected workspace.

The point is the paired multiplication of compressed tests and
compressed moments. A single compressed test `H` contributes
`H (2-H) = 1 - (1-H)² ≤ 1`. Commutativity then preserves the bound.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
  {Q : QCode n} {C : κ → Matrix n n ℂ} {P : JointTests ι n}

private noncomputable abbrev compress (Q : QCode n) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Q.projMatrix * A * Q.projMatrix

private theorem hermitian_compress {A : Matrix n n ℂ} (ha : A.IsHermitian) :
    (compress Q A).IsHermitian := by
  simp only [compress, IsHermitian, conjTranspose_mul, ha.eq,
    Submodule.conjTranspose_projMatrix, Matrix.mul_assoc]

private theorem nonneg_compress {A : Matrix n n ℂ} (ha : 0 ≤ A) : 0 ≤ compress Q A := by
  simpa only [Submodule.conjTranspose_projMatrix] using
    (ha.posSemidef.mul_mul_conjTranspose_same Q.projMatrix).nonneg

omit [DecidableEq n] in
private theorem hermitian_sq_nonneg {A : Matrix n n ℂ} (h : A.IsHermitian) : 0 ≤ A * A := by
  simpa only [h.eq] using (posSemidef_conjTranspose_mul_self A).nonneg

private theorem le_one_of_mul_le {A : Matrix n n ℂ} (h : A.IsHermitian)
    (hle : A * A ≤ A) : A ≤ 1 := by
  have h₁ := hermitian_sq_nonneg (isHermitian_one.sub h)
  apply sub_nonneg.mp
  calc
    _ ≤ (1 - A) * (1 - A) + (A - A * A) := add_nonneg h₁ (sub_nonneg.mpr hle)
    _ = _ := by noncomm_ring

private theorem commute_of_compressed_bound {A B : Matrix n n ℂ} (ha : 0 ≤ A)
    (hb : 0 ≤ B) (h : A * B ≤ 1) : Commute A B := by
  rw [ha.posSemidef.isHermitian.commute_iff hb.posSemidef.isHermitian]
  simpa only [sub_sub_cancel] using isHermitian_one.sub
    (sub_nonneg.mpr h).posSemidef.isHermitian

private theorem step_bound {H A B : Matrix n n ℂ} (hh : H.IsHermitian)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : Commute H A) (hc' : Commute H B)
    (h : A * B ≤ 1) : H * A * ((1 + 1 - H) * B) ≤ 1 := by
  have hk : Commute (1 + 1 - H) A :=
    ((Commute.one_left A).add_left (Commute.one_left A)).sub_left hc
  have ht : Commute (1 - H) (A * B) := (Commute.one_left _).sub_left (hc.mul_right hc')
  have h₀ := (commute_of_compressed_bound ha hb h).mul_nonneg ha hb
  have h₁ := (ht.mul_left ht).mul_nonneg
    (hermitian_sq_nonneg (isHermitian_one.sub hh)) h₀
  rw [hk.symm.mul_mul_mul_comm, show H * (1 + 1 - H) = 1 - (1 - H) * (1 - H) by
    noncomm_ring, Matrix.sub_mul, Matrix.one_mul]
  exact (sub_le_self _ h₁).trans h

private theorem sandwich_le_one {A B : Matrix n n ℂ}
    (ha : A.IsHermitian) (ha' : A * A = A) (hb : 0 ≤ B)
    (hq : compress Q B = B) (hle : compress Q A * B ≤ 1) : A * B * A ≤ 1 := by
  have ha₀ : 0 ≤ A := by simpa only [ha'] using hermitian_sq_nonneg ha
  have hc := commute_of_compressed_bound (nonneg_compress (Q := Q) ha₀) hb hle
  have h₀ : Commute B (1 - compress Q A * B) :=
    (Commute.one_right _).sub_right (hc.symm.mul_right (Commute.refl _))
  have h₁ := (h₀.mul_nonneg hb (sub_nonneg.mpr hle)).posSemidef.mul_mul_conjTranspose_same A
  have hq₁ : B * Q.projMatrix = B := by
    calc
      _ = compress Q B * Q.projMatrix := by rw [hq]
      _ = B := by
        unfold compress
        rw [Matrix.mul_assoc, Q.projMatrix_mul_self]
        exact hq
  have hq₂ : Q.projMatrix * B = B := by
    calc
      _ = Q.projMatrix * compress Q B := by rw [hq]
      _ = B := by
        unfold compress
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q.projMatrix_mul_self]
        exact hq
  refine le_one_of_mul_le ?_ ?_
  · simp only [IsHermitian, conjTranspose_mul, ha.eq, hb.posSemidef.isHermitian.eq,
      Matrix.mul_assoc]
  · have he : B * (compress Q A * B) = B * A * B := by
      unfold compress
      rw [Matrix.mul_assoc _ Q.projMatrix B, hq₂, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hq₁]
    rw [ha.eq, Matrix.mul_sub B, he, Matrix.mul_one, Matrix.mul_sub,
      Matrix.sub_mul] at h₁
    apply sub_nonneg.mp
    rw [Matrix.mul_assoc (A * B) A, ← Matrix.mul_assoc A (A * B),
      ← Matrix.mul_assoc A A, ha']
    simpa only [Matrix.mul_assoc] using h₁.nonneg

/-- Observable weighting every failed test by a factor two. -/
structure JointTests.DoubleMoment (P : JointTests ι n)
    (B : Finset ι → Matrix n n ℂ) : Prop where
  empty : B ∅ = 1
  nonneg : ∀ S, 0 ≤ B S
  insert : ∀ i S, i ∉ S → B (insert i S) = B S + B S - P.joint {i} * B S

variable {B : Finset ι → Matrix n n ℂ}

private theorem JointTests.DoubleMoment.commute (hB : P.DoubleMoment B)
    {A : Matrix n n ℂ} (S : Finset ι)
    (h : ∀ j ∈ S, Commute A (P.joint {j})) : Commute A (B S) := by
  induction S using Finset.induction_on with
  | empty => rw [hB.empty]; exact Commute.one_right _
  | insert i S hi ih =>
    have hh := ih fun j hj => h j (mem_insert_of_mem hj)
    rw [hB.insert i S hi]
    exact (hh.add_right hh).sub_right ((h i (mem_insert_self _ _)).mul_right hh)

variable [Finite κ]

private theorem CheckedBy.paired_bound (hQ : Q.CheckedBy C) (hB : P.DoubleMoment B)
    (S : Finset ι) (hs : (S : Set ι).Pairwise fun i j => ∀ a,
      Commute (C a) (P.joint {i}) ∨ Commute (C a) (P.joint {j})) :
    compress Q (P.joint S) * compress Q (B S) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [P.empty, hB.empty]
    simp only [compress, Matrix.mul_one, Q.projMatrix_mul_self]
    exact le_one_of_mul_le Q.conjTranspose_projMatrix Q.projMatrix_mul_self.le
  | insert i S hi ih =>
    rw [coe_insert, Set.pairwise_insert_of_notMem hi] at hs
    have hc (a : κ) (h : ¬ Commute (C a) (P.joint {i})) (j : ι) (hj : j ∈ S) :
        Commute (C a) (P.joint {j}) := ((hs.2 j hj).1 a).resolve_left h
    have hj (j : ι) (_ : j ∈ S) : Commute (P.joint {i}) (P.joint {j}) := by
      change P.joint {i} * P.joint {j} = _
      rw [P.union, union_comm, P.union]
    have hp : 0 ≤ P.joint S := by
      have hh := hermitian_sq_nonneg (P.hermitian S)
      rwa [P.union, union_self] at hh
    have hm (M : Matrix n n ℂ) (hM : 0 ≤ M)
        (h₁ : Commute (P.joint {i}) M)
        (h₂ : ∀ a, Commute (C a) (P.joint {i}) ∨ Commute (C a) M) :
        compress Q (P.joint {i} * M) = compress Q (P.joint {i}) * compress Q M ∧
        Commute (compress Q (P.joint {i})) (compress Q M) := by
      have he : compress Q (P.joint {i} * M) = compress Q (P.joint {i}) * compress Q M :=
        hQ.compress_mul _ _ (P.hermitian _) h₂
      refine ⟨he, ((hermitian_compress (P.hermitian _)).commute_iff
        (hermitian_compress hM.posSemidef.isHermitian)).mpr ?_⟩
      rw [← he]
      exact hermitian_compress (((P.hermitian _).commute_iff hM.posSemidef.isHermitian).mp h₁)
    obtain ⟨hp', hcp⟩ := hm _ hp (commute_joint S hj)
      (fun a => or_iff_not_imp_left.mpr fun h => commute_joint S (hc a h))
    obtain ⟨hb', hcb⟩ := hm _ (hB.nonneg S) (hB.commute S hj)
      (fun a => or_iff_not_imp_left.mpr fun h => hB.commute S (hc a h))
    have h₁ : compress Q (P.joint (insert i S)) =
        compress Q (P.joint {i}) * compress Q (P.joint S) := by
      rw [← singleton_union, ← P.union, hp']
    have h₂ : compress Q (B (insert i S)) =
        (1 + 1 - compress Q (P.joint {i})) * compress Q (B S) := by
      rw [hB.insert i S hi, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, ← hb']
      simp only [compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    rw [h₁, h₂]
    exact step_bound (hermitian_compress (P.hermitian _)) (nonneg_compress hp)
      (nonneg_compress (hB.nonneg _)) hcp hcb (ih hs.1)

/-- **Operator exponential moment for compatible tests.** The
projected input may be unnormalized. On the simultaneous success
subspace, projection onto the code followed by counting failed tests
with weight `2^Y` is a contraction in quadratic form. -/
theorem CheckedBy.doubleMoment_le_one (hQ : Q.CheckedBy C) (hB : P.DoubleMoment B)
    (S : Finset ι) (hs : (S : Set ι).Pairwise fun i j => ∀ a,
      Commute (C a) (P.joint {i}) ∨ Commute (C a) (P.joint {j})) :
    P.joint S * (Q.projMatrix * B S * Q.projMatrix) * P.joint S ≤ 1 := by
  refine sandwich_le_one (Q := Q) (P.hermitian _) (by rw [P.union, union_self])
    (nonneg_compress (hB.nonneg _)) ?_ (hQ.paired_bound hB S hs)
  simp only [compress, Matrix.mul_assoc, Q.projMatrix_mul_self]
  rw [← Matrix.mul_assoc, Q.projMatrix_mul_self]

end QCode
