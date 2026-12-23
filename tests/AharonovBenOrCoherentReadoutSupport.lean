/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.RecursivePolynomialReadout

/-! A radius-two readout is not allowed to charge a three-dit shift as one error. -/

open Polynomial
open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open FTQCLean.AharonovBenOr.RecoveryFaultSets
open scoped Polynomial

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def nodes (i : Fin 7) : ZMod 11 := (i.val + 1 : ℕ)

private theorem nodes_inj : Function.Injective nodes := by decide
private theorem nodes_nz : ∀ i, nodes i ≠ 0 := by decide

private noncomputable def g : (ZMod 11)[X] := (X - 1) * (X - C 2)

private def codeword (i : Fin 7) : ZMod 11 := (nodes i - 1) * (nodes i - 2)

private def report (i : Fin 7) : ZMod 11 :=
  if i.val ≤ 4 then codeword i else 0

private theorem codeword_support : polynomialLabelKet nodes nodes_nz 2 2 codeword ≠ 0 := by
  have hg : g.natDegree ≤ 2 := by
    have h₁ : ((X - 1 : (ZMod 11)[X])).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    have h₂ : ((X - C 2 : (ZMod 11)[X])).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_mul_le.trans (add_le_add h₁ h₂)
  let hf : PolyFiber (ZMod 11) 2 2 :=
    ⟨⟨g, mem_degreeLT.mpr ((degree_le_of_natDegree_le hg).trans_lt (by decide))⟩, by
      simp [g]⟩
  have hm : codeword - (fun _ => 2) ∈ zeroLabelCode nodes nodes_nz 2 :=
    (mem_polynomialLabelFiber_iff nodes nodes_nz 2 2 codeword).mpr
      ⟨hf, fun i => by simp [hf, PolyFiber.poly, g, codeword]⟩
  rw [polynomialLabelKet, syndromeTarget,
    ite_eq_left (show _ ∈ (zeroLabelCode nodes nodes_nz 2).toAddSubgroup from hm)]
  change polynomialSampleScale nodes nodes_nz 2 ≠ 0
  exact polynomialSampleScale_ne_zero nodes nodes_nz 2

/-- Only coordinates 3, 4, 5 change from the all-zero word. The
nearest degree-two word is nevertheless the label-2 fibre. -/
example : (wordSupport report).card = 3 ∧ polynomialReadLabel nodes 2 report = 2 := by
  constructor
  · decide
  · let e : Fin 7 → ZMod 11 := report - codeword
    have hd : 2 < Fintype.card (Fin 7) := by decide
    have he := readoutDistance_of_support nodes nodes_inj hd
      (D := {5, 6}) (e := e) (by decide) (by decide)
    have hw : codeword + e = report := by
      dsimp only [e]
      abel
    simpa only [hw] using
      polynomialReadLabel_of_error nodes nodes_inj nodes_nz hd codeword_support he

private def idealTree : Word (ZMod 11) 7 2 := fun i _ => codeword i

private def badTree : Word (ZMod 11) 7 2 :=
  fun i j => show ZMod 11 from
    if i.val ≤ 1 then 1 else if j.val ≤ 1 then codeword i + 3 else codeword i

/-- Two whole children are wrong; every other child has two bad dits.
The hierarchy succeeds despite a large total number of altered dits. -/
example : Word.decodeRows (polynomialReadLabel nodes 2) badTree = 2 := by
  apply recursivePolynomialReadout_of_sparse nodes nodes_inj nodes_nz (k := 2)
    (x := idealTree) (by decide) (by decide)
  · refine ⟨codeword, codeword_support, fun i => ⟨(fun _ => codeword i), ?_, fun _ => rfl⟩⟩
    change polynomialLabelKet nodes nodes_nz 2 (codeword i) (fun _ => codeword i) ≠ 0
    rw [polynomialLabelKet_constant nodes nodes_inj nodes_nz (by decide : 2 < Fintype.card (Fin 7))]
    simp only [eq_self, ite_true]
    exact polynomialSampleScale_ne_zero nodes nodes_nz 2
  · change Labels.bad 2 (Word.differs badTree idealTree) = false
    decide

/-- Raw evaluations have mode zero even without a single fault. -/
example : (∀ a : ZMod 11, a ≠ 0 → Word.score codeword a < Word.score codeword 0) ∧
    polynomialReadLabel nodes 2 codeword = 2 := by
  refine ⟨by decide, ?_⟩
  exact polynomialRow_of_tally nodes nodes_inj nodes_nz (k := 2)
    (by decide) (by decide) 2 codeword codeword codeword_support (by decide)
