/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.RecoveryTrain

/-!
# A reset from an arbitrary block under physical faults

There are r + 1 passes and at most r faulty occurrences in total.
A clean pass determines a single logical input factor on the whole
physical space. The trailing faults only affect the output sector.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

def Reads (c : Code Q S) (k : ℕ) (L : Act Q one S) :=
  ∀ T ∈ sector c k, ∃ z : ℂ, L * T = z • (1 : Act Q one one)

theorem reads_of_embed {L : Act Q one S}
    (h : ∀ T ∈ sector c k, ∃ z : ℂ, c.embed * L * T = z • c.embed) : Reads c k L := by
  intro T ht
  obtain ⟨z, hz⟩ := h T ht
  have he := congrArg (fun M => c.embedᴴ * M) hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c.gram, Matrix.one_mul,
    Matrix.mul_smul, c.gram] at he
  exact ⟨z, he⟩

theorem clean_reset [Nonempty Q] (hc : Corrects c q u) (hr : RecoveryRange c u)
    (hk : k ≤ q) {M : Act Q S S} (hm : Branch u 0 M) :
    ∃ L : Act Q one S, Reads c k L ∧ M = c.embed * L := by
  obtain ⟨L, rfl⟩ := hr.branch hm
  exact ⟨L, reads_of_embed (fun _ ht => hc.restored hk hm ht), rfl⟩

variable {W : Target.SetUp Q}

theorem Definition20.noisy_reset [Nonempty Q] (h : Definition20 G W S q 1)
    (hn : n ≤ r) (hk : k + n ≤ q)
    {M : Act Q S S} (hm : Branch (passes h.recovery r) n M) :
    ∃ (L : Act Q one S) (T : Act Q S one),
      Reads h.code k L ∧ T ∈ sector h.code n ∧ M = T * L := by
  induction r generalizing n M with
  | zero =>
    have he : n = 0 := by omega
    subst n
    obtain ⟨L, hl, rfl⟩ := clean_reset h.corrects h.range (k := k) (by omega) hm
    exact ⟨L, h.code.embed, hl, sector_own _ _, rfl⟩
  | succ r ih =>
    obtain ⟨a, b, Y, Z, rfl, hy, hz, rfl⟩ := hm
    by_cases hb : b = 0
    · subst b
      obtain ⟨L, hl, rfl⟩ := clean_reset h.corrects h.range (k := a) (by omega) hz
      refine ⟨L * Y, h.code.embed, ?_, sector_own _ _, (Matrix.mul_assoc _ _ _)⟩
      intro T ht
      rw [Matrix.mul_assoc]
      exact hl _ (h.contained r (by omega) hy ht)
    obtain ⟨L, T, hl, ht, rfl⟩ := ih (by omega) (by omega) hy
    exact ⟨L, Z * T, hl, sector_mono _ (Nat.le_add_left _ _)
      (h.unit_spread (by omega) hz ht), (Matrix.mul_assoc _ _ _).symm⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
