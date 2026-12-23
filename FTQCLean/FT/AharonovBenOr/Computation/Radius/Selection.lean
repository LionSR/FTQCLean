/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Library

/-!
# A fixed repeated-input compiler, independent of the classical input and noise
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

variable (D : Control (alphabet W).clocked) (hf : W.letters.Finite)
    (hq : (ℓ + 1) * ℓ ≤ q)

def radiusLibrary : InputCompiler W S 1 :=
  if hl : ℓ = 1 then
    (hl ▸ h : Definition20 (alphabet W) W S q 1).library D hf
      (show 2 * 1 ≤ q by simpa [hl] using hq)
  else
    h.wideInputs D hf (by have := h.positive; omega) hq

theorem radius_verified (hd : D.Acts h.code W.blank) :
    (h.radiusLibrary D hf hq).Verified h ℓ := by
  by_cases hl : ℓ = 1
  · subst ℓ
    rw [radiusLibrary, dite_eq_left rfl]
    exact h.library_verified D hf (show 2 * 1 ≤ q from hq) hd
  rw [radiusLibrary, dite_eq_right hl]
  exact h.wideInputs_verified D hf (by have := h.positive; omega) hq hd

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
