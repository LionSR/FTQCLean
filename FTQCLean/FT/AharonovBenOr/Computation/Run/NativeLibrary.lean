/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeCompiler

/-!
# Every local compiler rule follows from Definition 20 at unit spread
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)

def assemble (L : Prepared W h.code k) : NativeCompiler W S k := by
  let _ := h.sites
  let m := Reader.slots h.finish L.count
  have hm : L.count ≤ m := by unfold m Reader.slots; omega
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨m, L.time, L.width, L.matched hm,
    Reader.install h.finish L.count h.finish_timed W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩

theorem compatible (L : Prepared W h.code k) (hq : 2 * k ≤ q) :
    (h.assemble L).Compatible h := by
  let _ := h.universal.alphabet_size
  have hm : L.count ≤ Reader.slots h.finish L.count := by unfold Reader.slots; omega
  exact ⟨L.rule hm h.corrects h.range (by omega), h.physical_reader L.count hq,
    L.aligned hm⟩

def native (hf : W.letters.Finite) (hq : 2 * k ≤ q) : NativeCompiler W S k :=
  h.assemble (h.prepared hf hq)

theorem native_compatible (hf : W.letters.Finite) (hq : 2 * k ≤ q) :
    (h.native hf hq).Compatible h := h.compatible _ hq

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
