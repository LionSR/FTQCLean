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

Let `P` be the code projector. Suppose no two commuting tests in a
set disturb the same check. Write `Y` for their number of failures,
`A = (1−θ)^Y` and `B = (1+θ)^Y`. Then `A P B P A ≤ A`. At `θ = 1` this
bounds the projected moment on simultaneous success. At smaller
positive `θ`, conjugating by the inverse of `A` gives a bound for
arbitrary coherent inputs.

The proof works for products of positive complementary factors.
A single compressed factor `H` contributes `H (2-H) = 1 - (1-H)² ≤ 1`.
Compatibility ensures multiplicativity after compression.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
  {Q : QCode n} {C : κ → Matrix n n ℂ}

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

private theorem sandwich_le {A B : Matrix n n ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hq : compress Q B = B) (hle : compress Q A * B ≤ 1) : A * B * A ≤ A := by
  have hc := commute_of_compressed_bound (nonneg_compress (Q := Q) ha) hb hle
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
  have he : B * (compress Q A * B) = B * A * B := by
    unfold compress
    rw [Matrix.mul_assoc _ Q.projMatrix B, hq₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq₁]
  have h₂ := ha.posSemidef.mul_mul_conjTranspose_same (1 - A * B)
  rw [ha.posSemidef.isHermitian.eq, Matrix.mul_sub B, he, Matrix.mul_one] at h₁
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    ha.posSemidef.isHermitian.eq, hb.posSemidef.isHermitian.eq] at h₂
  apply sub_nonneg.mp
  refine (add_nonneg h₁.nonneg h₂.nonneg).trans_eq ?_
  noncomm_ring

/-- Two families of positive products whose singleton factors add to
twice the identity. Positivity of the products forces commutativity
of the factors. They need not be projections. -/
structure PairedMoment (A B : Finset ι → Matrix n n ℂ) : Prop where
  empty : A ∅ = 1 ∧ B ∅ = 1
  nonneg : ∀ S, 0 ≤ A S ∧ 0 ≤ B S
  insert : ∀ i S, i ∉ S → A (insert i S) = A {i} * A S ∧
    B (insert i S) = B S + B S - A {i} * B S

variable {A B : Finset ι → Matrix n n ℂ}

private theorem PairedMoment.commute (hP : PairedMoment A B)
    {X : Matrix n n ℂ} (S : Finset ι) (h : ∀ j ∈ S, Commute X (A {j})) :
    Commute X (A S) ∧ Commute X (B S) := by
  induction S using Finset.induction_on with
  | empty => rw [hP.empty.1, hP.empty.2]; exact ⟨Commute.one_right _, Commute.one_right _⟩
  | insert i S hi ih =>
    obtain ⟨ha, hb⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    have hc := h i (mem_insert_self _ _)
    rw [(hP.insert i S hi).1, (hP.insert i S hi).2]
    exact ⟨hc.mul_right ha, (hb.add_right hb).sub_right (hc.mul_right hb)⟩

variable [Finite κ]

private theorem CheckedBy.paired_bound (hQ : Q.CheckedBy C) (hP : PairedMoment A B)
    (S : Finset ι) (hs : (S : Set ι).Pairwise fun i j => ∀ a,
      Commute (C a) (A {i}) ∨ Commute (C a) (A {j})) :
    compress Q (A S) * compress Q (B S) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [hP.empty.1, hP.empty.2]
    simp only [compress, Matrix.mul_one, Q.projMatrix_mul_self]
    exact le_one_of_mul_le Q.conjTranspose_projMatrix Q.projMatrix_mul_self.le
  | insert i S hi ih =>
    rw [coe_insert, Set.pairwise_insert_of_notMem hi] at hs
    have hc (a : κ) (h : ¬ Commute (C a) (A {i})) :=
      hP.commute (X := C a) S fun j hj => ((hs.2 j hj).1 a).resolve_left h
    have hh (T : Finset ι) := (hP.nonneg T).1.posSemidef.isHermitian
    have hj (j : ι) (hj : j ∈ S) : Commute (A {i}) (A {j}) := by
      rw [(hh _).commute_iff (hh _),
        ← (hP.insert i {j} (by simp [show i ≠ j from fun e => hi (e ▸ hj)])).1]
      exact hh _
    obtain ⟨hA, hB⟩ := hP.commute S hj
    have hm (M : Matrix n n ℂ) (hM : 0 ≤ M)
        (h₁ : Commute (A {i}) M)
        (h₂ : ∀ a, Commute (C a) (A {i}) ∨ Commute (C a) M) :
        compress Q (A {i} * M) = compress Q (A {i}) * compress Q M ∧
        Commute (compress Q (A {i})) (compress Q M) := by
      have he : compress Q (A {i} * M) = compress Q (A {i}) * compress Q M :=
        hQ.compress_mul _ _ (hh _) h₂
      refine ⟨he, ((hermitian_compress (hh _)).commute_iff
        (hermitian_compress hM.posSemidef.isHermitian)).mpr ?_⟩
      rw [← he]
      exact hermitian_compress (((hh _).commute_iff hM.posSemidef.isHermitian).mp h₁)
    obtain ⟨ha, hca⟩ := hm _ (hP.nonneg S).1 hA
      (fun a => or_iff_not_imp_left.mpr fun h => (hc a h).1)
    obtain ⟨hb, hcb⟩ := hm _ (hP.nonneg S).2 hB
      (fun a => or_iff_not_imp_left.mpr fun h => (hc a h).2)
    have h₂ : compress Q (B (insert i S)) =
        (1 + 1 - compress Q (A {i})) * compress Q (B S) := by
      rw [(hP.insert i S hi).2, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, ← hb]
      simp only [compress, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    rw [(hP.insert i S hi).1, ha, h₂]
    exact step_bound (hermitian_compress (hh _)) (nonneg_compress (hP.nonneg S).1)
      (nonneg_compress (hP.nonneg S).2) hca hcb (ih hs.1)

/-- **Operator moment transfer.** The input may have arbitrary coherence
and unprotected workspace. The paired factors can have zero eigenvalues. -/
theorem CheckedBy.pairedMoment_le (hQ : Q.CheckedBy C) (hP : PairedMoment A B)
    (S : Finset ι) (hs : (S : Set ι).Pairwise fun i j => ∀ a,
      Commute (C a) (A {i}) ∨ Commute (C a) (A {j})) :
    A S * (Q.projMatrix * B S * Q.projMatrix) * A S ≤ A S := by
  refine sandwich_le (Q := Q) (hP.nonneg S).1 (nonneg_compress (hP.nonneg S).2)
    ?_ (hQ.paired_bound hP S hs)
  simp only [compress, Matrix.mul_assoc, Q.projMatrix_mul_self]
  rw [← Matrix.mul_assoc, Q.projMatrix_mul_self]

end QCode
