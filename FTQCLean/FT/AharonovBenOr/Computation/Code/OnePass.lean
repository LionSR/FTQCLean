/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ExactGate

/-!
# The printed single recovery pass for correctable inputs

For unit spread and correctable inputs, the sum charged to the
gate is bounded by the actual faults in this rectangle alone.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem group_correlated (c : Code Q S) {M : Act Q (grid A S) A}
    (hm : M ∈ neighborhood (blocksOf A S) k (KrausFamily.single (c.columns A))) :
    groupOutputs M ∈ correlated c k A := by
  let V := correlated c k A
  refine Submodule.span_induction (p := fun H _ => groupOutputs H ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) hm
  rintro _ ⟨s, hs, d, b, _, rfl⟩
  rw [KrausFamily.single_op, patch_factor, group_error]
  exact Submodule.subset_span ⟨_, factors_write c hs d b, rfl⟩

theorem block_apply (M : Act Q S S) (T : Act Q S one) :
    (show Mat (words S Q) (words S Q) from M) * outputBlock T = outputBlock (M * T) :=
  Matrix.submatrix_mul_equiv M T (Equiv.refl _) (Equiv.refl _) (oneBasis Q).symm

theorem stacked_apply (H : A → Act Q S S) (R : A → Act Q S one) :
    bank (Q := words S Q) (X := words S Q) H * bank (fun i => outputBlock (R i)) =
    bank (fun i => outputBlock (H i * R i)) :=
  (bank_mul (Q := words S Q) (X := words S Q) H (fun i => outputBlock (R i))).trans
    (congrArg bank (funext fun i => block_apply (H i) (R i)))

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem first_pass (g : W.letters) {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y)
    (hk : k + n ≤ q) {M : Act Q (grid W.arity S) (grid W.arity S)}
    (hm : Branch (h.guarded 0 g) n M)
    {T : Act Q (grid W.arity S) W.arity} (ht : groupOutputs T ∈ correlated h.code k W.arity) :
    groupOutputs (M * T) ∈ (cut h.code n).sent Y := by
  let _ := h.universal.alphabet_size
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs h.recovery W.arity).split hp
  rw [group_mul, blocks_mul, he, Matrix.mul_assoc]
  let V := (cut h.code ((∑ i, w i) + b)).sent Y
  refine Submodule.span_induction (p := fun N _ =>
    blocks R * (bank H * N) ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    choose X hx e using hl
    rw [funext e, stacked_apply H X]
    have lt : ∀ i, w i ≤ ∑ j, w j :=
      fun i => single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have ht' : ∀ i, H i * X i ∈ sector h.code (w i) :=
      fun i => h.unit_spread (by have := lt i; omega) (hh i) (hx i)
    have hy := (h.gateSpread rfl g).columns hg (h.realizes g) hr ht'
      (show b + ∑ i, w i ≤ (∑ i, w i) + b by omega) (by omega)
    rw [mul_one] at hy
    exact hy
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul, Matrix.mul_smul]
  exact V.smul_mem a hx

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
