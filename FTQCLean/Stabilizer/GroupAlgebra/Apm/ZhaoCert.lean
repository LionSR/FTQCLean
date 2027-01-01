/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoScan

/-!
# Checked branches for the 1152-site code of Zhao et al.

Table A1 of arXiv:2604.16209, `P = 96`. The kernel evaluates a
separate certificate for each possible least site up to symmetry.
Run them sequentially to bound peak memory by the largest branch.
-/

namespace ApmZhaoTableA1.Scan

set_option Elab.async false
set_option maxRecDepth 8192

private theorem l00 : check (.inl 0) 0 = true := by decide +kernel
private theorem l01 : check (.inl 0) 1 = true := by decide +kernel
private theorem l02 : check (.inl 0) 2 = true := by decide +kernel

private theorem l10 : check (.inl 1) 0 = true := by decide +kernel
private theorem l11 : check (.inl 1) 1 = true := by decide +kernel
private theorem l12 : check (.inl 1) 2 = true := by decide +kernel

private theorem l20 : check (.inl 2) 0 = true := by decide +kernel
private theorem l21 : check (.inl 2) 1 = true := by decide +kernel
private theorem l22 : check (.inl 2) 2 = true := by decide +kernel

private theorem l30 : check (.inl 3) 0 = true := by decide +kernel
private theorem l31 : check (.inl 3) 1 = true := by decide +kernel
private theorem l32 : check (.inl 3) 2 = true := by decide +kernel

private theorem l40 : check (.inl 4) 0 = true := by decide +kernel
private theorem l41 : check (.inl 4) 1 = true := by decide +kernel
private theorem l42 : check (.inl 4) 2 = true := by decide +kernel

private theorem l50 : check (.inl 5) 0 = true := by decide +kernel
private theorem l51 : check (.inl 5) 1 = true := by decide +kernel
private theorem l52 : check (.inl 5) 2 = true := by decide +kernel

private theorem r00 : check (.inr 0) 0 = true := by decide +kernel
private theorem r01 : check (.inr 0) 1 = true := by decide +kernel
private theorem r02 : check (.inr 0) 2 = true := by decide +kernel

private theorem r10 : check (.inr 1) 0 = true := by decide +kernel
private theorem r11 : check (.inr 1) 1 = true := by decide +kernel
private theorem r12 : check (.inr 1) 2 = true := by decide +kernel

private theorem r20 : check (.inr 2) 0 = true := by decide +kernel
private theorem r21 : check (.inr 2) 1 = true := by decide +kernel
private theorem r22 : check (.inr 2) 2 = true := by decide +kernel

private theorem r30 : check (.inr 3) 0 = true := by decide +kernel
private theorem r31 : check (.inr 3) 1 = true := by decide +kernel
private theorem r32 : check (.inr 3) 2 = true := by decide +kernel

private theorem r40 : check (.inr 4) 0 = true := by decide +kernel
private theorem r41 : check (.inr 4) 1 = true := by decide +kernel
private theorem r42 : check (.inr 4) 2 = true := by decide +kernel

private theorem r50 : check (.inr 5) 0 = true := by decide +kernel
private theorem r51 : check (.inr 5) 1 = true := by decide +kernel
private theorem r52 : check (.inr 5) 2 = true := by decide +kernel

/-- All twelve block columns and all three residue classes. -/
theorem checked : ∀ q ∈ blockColumns, ∀ y ∈ [(0 : ZMod 96), 1, 2], check q y = true := by
  simp only [blockColumns, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨⟨l00, l01, l02⟩, ⟨l10, l11, l12⟩, ⟨l20, l21, l22⟩, ⟨l30, l31, l32⟩,
    ⟨l40, l41, l42⟩, ⟨l50, l51, l52⟩, ⟨r00, r01, r02⟩, ⟨r10, r11, r12⟩,
    ⟨r20, r21, r22⟩, ⟨r30, r31, r32⟩, ⟨r40, r41, r42⟩, ⟨r50, r51, r52⟩⟩

end ApmZhaoTableA1.Scan
