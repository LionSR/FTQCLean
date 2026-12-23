/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Compiler

/-!
# One address width for both boundaries and all the protected instructions
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)
    (D : Control (alphabet W).clocked) (hf : W.letters.Finite) (hq : 2 * k ≤ q)

def library : InputCompiler W S k := by
  let _ := h.sites
  let L := h.prepared hf hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.finish b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨⟨m, L.time, L.width, L.matched hm, Reader.install h.finish b h.finish_timed W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩,
    (Reader.install (h.loader D) L.count (h.loader_time D) W.blank).widen (widen hb)⟩

theorem library_verified (hd : D.Acts h.code W.blank) :
    (h.library D hf hq).Verified h := by
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let L := h.prepared hf hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.finish b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  exact ⟨⟨L.rule hm h.corrects h.range (by omega), h.physical_reader b hq, L.aligned hm⟩,
    (h.physical_loader D L.count (by omega : k ≤ q) hd).widen (widen hb)⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
