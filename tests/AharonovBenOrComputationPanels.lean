/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Comparison

/-!
# Noisy panels and uncharged continuation labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Seam Target Entrance

variable {W : SetUp Q}

-- A projection that keeps the proof-only labels need not be injective.
example :
    let l := [true, false, false]
    ¬ l.Nodup ∧ (l.filter id).Nodup ∧ l.filter id = [true] := by decide

-- A test using only the total count would miss this body fault.
example :
    let bad := fun n a : ℕ => decide (0 < n ∨ 1 < n + a)
    bad 0 1 = false ∧ bad 1 0 ∧ bad 0 2 := by decide

-- The physical score of a hot terminal is paid by an incoming charge.
example :
    let t := Seam.endpoint (m := 1) () (Rule.fromSlot () (fun _ => true))
      (show 2 ≤ 2 from le_rfl)
    t.run (fun _ => false) = true := by rfl

-- The smallest spread-two instance lies below the uniform allowance of six.
example (h : Definition20 (alphabet W) W S 4 2) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hd : D.Acts h.code W.blank) :
    ∃ w, Valid (Seam.library h D hf (by decide) (by decide)) h w :=
  library_valid h D hf (by decide) (by decide) hd

#check Seam.Valid.pair
#check Seam.joint_exact
#check Seam.local_read
#check Seam.local_compare
#check Seam.hide_spares
#check Seam.Watch.loaded

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
