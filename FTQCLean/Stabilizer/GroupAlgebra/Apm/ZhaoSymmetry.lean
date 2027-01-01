/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoScan

/-!
# An involution interchanging the two Zhao check arrays

New symmetry of the `P = 96` code in Table A1 of arXiv:2604.16209.
A piecewise reflection of the lift coordinate conjugates every
block to its inverse. With a reversal of the block rows and an
exchange and reversal of the block columns, this identifies the
entire X and Z matrices by permutations. Thus one rank certificate
and one distance search suffice.
-/

open Matrix

namespace ApmZhaoTableA1

open Scan

/-- Reflection with a displacement that depends on the residue modulo four. -/
def reflect (x : ZMod 96) : ZMod 96 :=
  (if x.val % 4 = 1 then 14 else if x.val % 4 = 3 then 62 else 2) - x

theorem reflect_involutive : Function.Involutive reflect := by
  unfold Function.Involutive
  decide +kernel

def swapBlock : Col → Col
  | .inl j => .inr (2 - j)
  | .inr j => .inl (2 - j)

theorem swapBlock_involutive : Function.Involutive swapBlock := by
  rintro (i | i) <;> simp [swapBlock]

/-- Involutive permutation exchanging the two halves of the block. -/
def swapSites : Equiv.Perm Site :=
  Equiv.prodCongr (swapBlock_involutive.toPerm _) (reflect_involutive.toPerm _)

def swapChecks : Equiv.Perm Check :=
  Equiv.prodCongr Fin.revPerm (reflect_involutive.toPerm _)

@[simp] theorem swapSites_twice (p : Site) : swapSites (swapSites p) = p := by
  exact Prod.ext (swapBlock_involutive p.1) (reflect_involutive p.2)

@[simp] theorem swapChecks_twice (j : Check) : swapChecks (swapChecks j) = j := by
  exact Prod.ext (Fin.rev_rev j.1) (reflect_involutive j.2)

/-- The reflection conjugates all twelve generators to their inverses. -/
theorem reflect_generators :
    ∀ i x, reflect ((F i).eval x) = (F i)⁻¹.eval (reflect x) ∧
      reflect ((G i).eval x) = (G i)⁻¹.eval (reflect x) := by
  decide +kernel

theorem reflect_block (i : Fin 3) (q : Col) (x : ZMod 96) :
    reflect ((A i q).eval x) =
      (kasaiApmBlockHZ 3 F G i.rev (swapBlock q)).eval (reflect x) := by
  have he : ∀ (i : Fin 3) (j : ZMod 6), (i.rev.val : ZMod 6) - (2 - j) = j - i.val :=
    by decide
  cases q with
  | inl j =>
    simp only [A,kasaiApmBlockHX,kasaiApmBlockHZ,swapBlock,he]
    exact (reflect_generators _ _).1
  | inr j =>
    simp only [A,kasaiApmBlockHX,kasaiApmBlockHZ,swapBlock,he]
    exact (reflect_generators _ _).2

theorem check_permutation :
    (kasaiApmHZ 3 F G).submatrix swapChecks swapSites = kasaiApmHX 3 F G := by
  ext ⟨i,x⟩ ⟨q,y⟩
  change (if (kasaiApmBlockHZ 3 F G i.rev (swapBlock q)).eval (reflect x) =
      reflect y then (1 : F2) else 0) = (if (A i q).eval x = y then 1 else 0)
  simp only [← reflect_block,reflect_involutive.injective.eq_iff]

private theorem perm_rank (M : Matrix Check Site F2) :
    (M.submatrix swapChecks swapSites).rank = M.rank :=
  Matrix.rank_reindex swapChecks.symm swapSites.symm M

theorem rank_eq : (kasaiApmHX 3 F G).rank = (kasaiApmHZ 3 F G).rank := by
  rw [← check_permutation]
  exact perm_rank _

/-- The entire syndrome is transported, including for words of
arbitrary weight. -/
theorem swap_syndrome (v : Site → F2) :
    kasaiApmHX 3 F G *ᵥ (v ∘ swapSites) = (kasaiApmHZ 3 F G *ᵥ v) ∘ swapChecks := by
  rw [← check_permutation,submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

end ApmZhaoTableA1
