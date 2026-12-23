/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Interface

/-!
# Serial substitution without a clean boundary assumption

The intermediate wire matrices can come from arbitrary joint
replacements on both sides. The proof splits their product on the
already marked endpoints and retains the same two fault masks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

def serial (V : Space Q C B) (U : Space Q B A) : Space Q C A :=
  Submodule.span ℂ {T | ∃ M ∈ V, ∃ N ∈ U, T = M * N}

theorem serial_mem {V : Space Q C B} {U : Space Q B A}
    {M : Act Q C B} {N : Act Q B A} (hm : M ∈ V) (hn : N ∈ U) :
    M * N ∈ serial V U :=
  Submodule.subset_span ⟨M, hm, N, hn, rfl⟩

theorem right_serial {V : Space Q C B} {U : Space Q B A} {α : A → Bool}
    (h : RightClosed U α) : RightClosed (serial V U) α := by
  intro T ht L hl
  refine Submodule.span_induction (p := fun M _ => M * bank L ∈ serial V U) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [Matrix.mul_assoc]
    exact serial_mem hm (h hn hl)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact (serial V U).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.smul_mul]
    exact (serial V U).smul_mem c hm

theorem left_serial {V : Space Q C B} {U : Space Q B A} {β : C → Bool}
    (h : LeftClosed V β) : LeftClosed (serial V U) β := by
  intro T ht L hl
  refine Submodule.span_induction (p := fun M _ => bank L * M ∈ serial V U) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨M, hm, N, hn, rfl⟩
    rw [← Matrix.mul_assoc]
    exact serial_mem (h hm hl) hn
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact (serial V U).add_mem hm hn
  · intro c M _ hm
    rw [Matrix.mul_smul]
    exact (serial V U).smul_mem c hm

variable {b : Boundary Q X} {U : Space Q B A} {V : Space Q C B}
    {S : Space X B A} {T : Space X C B}

theorem Fits.join (v : Fits b V T) (u : Fits b U S)
    {M : Act X C B} {N : Act X B A} (hm : M ∈ T) (hn : N ∈ S) :
    M * N ∈ b.through u.input v.output (serial V U) := by
  let W := b.through u.input v.output (serial V U)
  refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (v.inside hm) (u.inside hn)
  · rintro _ _ ⟨D, E, G, hd, he, hg, rfl⟩ ⟨L, R, H, hl, hr, hh, rfl⟩
    obtain ⟨m, n, hm', hn', hw⟩ := b.splice hd hr
    have hc := b.factor hl he (serial_mem (v.before hg hm') (u.after hh hn'))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (bank D) (bank R), hw]
    simpa only [Matrix.mul_assoc] using hc
  · simp
  · simp
  · intro a d e _ _ _ ha hd
    rw [Matrix.add_mul]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [Matrix.mul_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [Matrix.smul_mul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [Matrix.mul_smul]
    exact W.smul_mem c h

def Fits.compose (v : Fits b V T) (u : Fits b U S) : Fits b (serial V U) (serial T S) where
  input := u.input
  output := v.output
  before := right_serial u.before
  after := left_serial v.after
  inside := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact v.join u hm hn

end

end FTQCLean.AharonovBenOr.LevelReduction
