/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Loader
import FTQCLean.FT.AharonovBenOr.Computation.Input.Library

/-!
# Widening the supplied code and input loader into a common slot register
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
    (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)

def wideInputs : InputCompiler W S 1 := by
  let _ := h.sites
  let L := h.widePlan hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨⟨m, L.time, L.width, L.matched hm, Reader.install h.decode b h.readSpread.choose W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩,
    (Reader.install (h.loader D) L.count (h.loader_time D) W.blank).widen (widen hb)⟩

theorem wideInputs_verified (hd : D.Acts h.code W.blank) :
    (h.wideInputs D hf hl hq).Verified h ℓ := by
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let L := h.widePlan hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hk : ℓ ≤ q := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq
  exact ⟨⟨L.rule hm h.corrects h.range hk, h.wide_install b hq, L.aligned hm⟩,
    (h.radius_loader D L.count hk hd).widen (widen hb)⟩

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
