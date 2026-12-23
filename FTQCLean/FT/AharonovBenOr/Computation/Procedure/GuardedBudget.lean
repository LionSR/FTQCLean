/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.VariableBudget

/-!
# Gate and memory procedures with an output bound counting only their own faults
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem active_step (g : W.letters) (hq : 2 * k ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.guarded k g) n M) :
    blocks M ∈ rectangleSpace h.code k n Y := by
  let _ := h.universal.alphabet_size
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  obtain ⟨w, L, T, he, hl, ht, hv⟩ :=
    h.parallel_reset k W.arity (k := k) (n := a) (by omega) (by omega) hp
  rw [blocks_mul, hv, ← Matrix.mul_assoc]
  refine rectangleSpace.of_sent ?_ hl
  have hy := (h.gateSpread rfl g).columns hg (h.realizes g) hr ht
    (show b + ∑ i, w i ≤ a + b by omega) (by omega)
  rwa [mul_one] at hy

local instance memoryNonempty : Nonempty one.Carrier := ⟨()⟩

def memory (k : ℕ) := parallelRecovery (passes h.recovery k) one

theorem memory_timed (k : ℕ) : (h.memory k).Timed :=
  parallel_timed (passes_timed h.repairTime k) one

theorem memory_step (hq : 2 * k ≤ q) {Y : Space Q one one} (hg : 1 ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid one S) (grid one S)} (hm : Branch (h.memory k) n M) :
    blocks M ∈ rectangleSpace h.code k n Y := by
  obtain ⟨w, L, T, he, hl, ht, hv⟩ :=
    h.parallel_reset k one (k := k) hn (by omega) hm
  refine Submodule.subset_span ⟨L, T, 1, hl, ?_, hg, ?_⟩
  · intro i
    have hi : w i ≤ n := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans he.le
    exact sector_mono _ hi (ht i)
  rw [Matrix.mul_one, hv]

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
