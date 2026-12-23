/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Physical
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Tile

/-!
# Actual site damage after a charged preparation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

def startWide := h.prepare.wires (emptyInput S) (Panel.oneRow S)

theorem startWide_timed : h.startWide.Timed := h.prepareSpread.choose

local instance startEmpty : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem startWide_step (hn : n ≤ 1) (hk : ℓ ≤ q)
    {Y : Space Q one start} (hg : loadWord (fun _ => W.blank) ∈ Y)
    {M : Act Q (grid one S) (grid start S)} (hm : Branch h.startWide n M) :
    blocks M ∈ rectangleSpace h.code ℓ (n * ℓ) Y := by
  obtain ⟨N, hN, rfl⟩ := hm
  let V := rectangleSpace h.code ℓ (n * ℓ) Y
  have hh := h.prepare_branch le_rfl
    ((Nat.mul_le_mul_right ℓ hn).trans (by simpa using hk)) hN
  refine Submodule.span_induction
    (p := fun R _ => blocks (rename (Panel.oneRow S) (emptyInput S) R) ∈ V)
    ?_ V.zero_mem (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) hh
  rintro _ ⟨T, ht, rfl⟩
  exact Submodule.subset_span ⟨fun _ => 0, fun _ => T, _, fun i => isEmptyElim i,
    fun _ => ht, hg, one_blank T W.blank⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
