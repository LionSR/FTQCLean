/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Reader
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Recipes
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeCompiler

/-!
# A complete native book and reader from the larger-spread clause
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

def wideAssemble (L : Prepared W h.code 1 ℓ) : NativeCompiler W S 1 := by
  let _ := h.sites
  let m := Reader.slots h.decode L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨m, L.time, L.width, L.matched hm,
    Reader.install h.decode L.count h.readSpread.choose W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩

theorem wide_fit (L : Prepared W h.code 1 ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    (h.wideAssemble L).Compatible h ℓ := by
  let _ := h.universal.alphabet_size
  have hm : L.count ≤ Reader.slots h.decode L.count := by unfold Reader.slots; omega
  have hk : ℓ ≤ q := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq
  exact ⟨L.rule hm h.corrects h.range hk, h.wide_install L.count hq, L.aligned hm⟩

variable (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)

def wide := h.wideAssemble (h.widePlan hf hl hq)

theorem wide_compatible : (h.wide hf hl hq).Compatible h ℓ :=
  h.wide_fit (h.widePlan hf hl hq) hq

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
