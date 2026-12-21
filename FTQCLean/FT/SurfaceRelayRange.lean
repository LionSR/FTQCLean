/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceCodeLiveThreshold

/-!
# Admitting an arbitrary child into a live factory

A distillation attempt can have faulty children. On those children
we cannot assume even an encoded input to storage. We show that the
last ordinary noisy storage operation outputs a state in a definite
translated codespace on *every* tape and physical seed. The translator
is just the physical Bell release frame. Neither a code test nor a
correction of the surviving frame is applied.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell


open Time Time.Detector Memory.Extraction

/-!
## Consistency for all histories ending in a destructive word

The reports before the last word may be arbitrary. Manufacture a
history realizing these reports with report flips, followed by one
data word. Consistency then determines the syndrome of the correction.
This argument makes no assertion that this history is the true one.
-/

section Consistency

variable {P Q O : Type} {T : ℕ}

def realize (o : Fin (T + 1) → Q → F2) (e : P → F2) : FrameDem.Fault P Q T → F2
  | .inl (i, q) => if i = Fin.last _ then e q else 0
  | .inr (j, c) => o j c

theorem realize_final (o : Fin (T + 1) → Q → F2) (e : P → F2) :
    FrameDem.final (realize o e) = e := by
  funext q
  simp [FrameDem.final, Finset.sum_apply, FrameDem.data, realize]

variable [Fintype P] (A : Matrix Q P F2)

theorem realize_record (o : Fin (T + 1) → Q → F2) (e : P → F2) :
    FrameDem.record A (realize o e) =
      fun i => if h : i.val < T + 1 then o ⟨i.val, h⟩ else A *ᵥ e := by
  funext i c
  by_cases h : i.val < T + 1
  · have hz : FrameDem.acc (realize o e) i = 0 := by
      apply sum_eq_zero
      intro j hj
      have ne : j ≠ Fin.last _ := by
        intro a
        have l := Fin.le_def.mp (mem_filter.mp hj).2
        rw [a, Fin.val_last] at l
        omega
      funext q
      simp [FrameDem.data, realize, ne]
    simp [FrameDem.record, FrameDem.flipE, FrameDem.flip, realize, h, hz]
  · have k : i = Fin.last _ := Fin.ext (by rw [Fin.val_last]; omega)
    rw [k]
    simp [FrameDem.record, FrameDem.flipE, FrameDem.acc_last, realize_final]

variable [Fintype Q] [Fintype O] [DecidableEq Q] {A} {L : Matrix O P F2}

theorem consistent {d : Decoder (FrameDem.problem A L T)} (hd : d.IsConsistent)
    (o : Fin (T + 1) → Q → F2) (e : P → F2) :
    A *ᵥ FrameDem.final (d.decode (FrameDem.detect T
      (fun i => if h : i.val < T + 1 then o ⟨i.val, h⟩ else A *ᵥ e))) = A *ᵥ e := by
  have k := FrameDem.syndrome_residual hd (realize o e)
  rw [FrameDem.final_add, Matrix.mulVec_add, realize_final] at k
  rw [← realize_record, FrameDem.detect_record]
  exact add_left_cancel (k.trans (F2.vec_add_self _).symm)

end Consistency

variable {m T : ℕ}

theorem decode_joint (o : Memory.Reports m T) (r : Sheet m) :
    joint (memDecode o r) = joint r := by
  have h₁ : sz (memDecode o r) = sz r :=
    consistent (memProblem m T).isMinWeight_minWeightDecoder.1 (fun i => (o i).1) r.1
  have h₂ : sx (memDecode o r) = sx r :=
    consistent (memZProblem m T).isMinWeight_minWeightDecoder.1 (fun i => (o i).2) r.2
  rw [joint, h₁, h₂]
  rfl

/-!
## The zero projector has encoded columns

Its nonzero columns are products of CSS coset vectors, with the
cardinality of an X-check fiber accounted for by `Bell.weight`.
-/

theorem joint_column (x : Early.Word m) :
    (joint (0 : Sheet m))ᵀ x ∈ (incoming m).codeSpace := by
  classical
  by_cases hx : capH m *ᵥ x = 0
  · obtain ⟨h₁, h₂⟩ := (cap_zero x).mp hx
    have h := tensorSum_mem_codeSpace_sumBlock
      (CSSCode.cosetState_mem_codeSpace (C := surfaceCode m) h₁)
      (CSSCode.cosetState_mem_codeSpace (C := surfaceCode m) h₂)
    have eq : (joint (0 : Sheet m))ᵀ x =
        Bell.weight (mergePatchHX m) • tensorSum ((surfaceCode m).cosetState (x ∘ Sum.inl))
          ((surfaceCode m).cosetState (x ∘ Sum.inr)) := by
      funext y
      simp only [Matrix.transpose_apply, joint, sx, sz, Prod.fst_zero, Prod.snd_zero,
        Matrix.mulVec_zero, CodeGrowth.zMeas, Matrix.mul_diagonal, hx, ↓reduceIte,
        mul_one, xzero, rows_iff, Pi.smul_apply, smul_eq_mul, tensorSum, CSSCode.cosetState,
        sub_eq_add_neg, ZModModule.neg_eq_self, Pi.add_comp]
      split_ifs <;> simp_all
    rw [eq]
    exact Submodule.smul_mem _ _ h
  · have hz : (joint (0 : Sheet m))ᵀ x = 0 := by
      funext y
      simp [joint, sx, sz, CodeGrowth.zMeas, hx]
    rw [hz]
    exact Submodule.zero_mem _

theorem joint_mem (ψ : Early.Word m → ℂ) :
    joint (0 : Sheet m) *ᵥ ψ ∈ (incoming m).codeSpace := by
  have h : joint (0 : Sheet m) *ᵥ ψ = ∑ x, ψ x • (joint (0 : Sheet m))ᵀ x := by
    funext y
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (joint_column x)

theorem virtual_mem (o : Memory.Reports m T) (r : Sheet m) (ψ : Early.Word m → ℂ) :
    virtual (memDecode o r) r *ᵥ ψ ∈ (incoming m).codeSpace := by
  obtain ⟨b, hb⟩ := kick_pa (memDecode o r)
  rw [← virtual_eq, hb, Matrix.smul_mul, ← decode_joint o r, ← byproduct,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  exact Submodule.smul_mem _ _ (joint_mem _)

/-- The comparison vector is encoded even for a completely untrusted
input and arbitrarily many faults. The live output still carries the
full release Pauli of this physical terminal. -/
theorem memory_range (f : MemoryDraw m T) (d : EndDraw m) (r : MemTape m T)
    (ψ : Early.Word m → ℂ) :
    ∃ φ ∈ (incoming m).codeSpace, memory f d r *ᵥ ψ = pa d.release *ᵥ φ := by
  obtain ⟨b, hb⟩ := d.terminal_scale (memDecode r.1) r.2
  rw [memory, ← Matrix.mulVec_mulVec, hb, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  exact ⟨_, Submodule.smul_mem _ _ (virtual_mem _ _ _), rfl⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
