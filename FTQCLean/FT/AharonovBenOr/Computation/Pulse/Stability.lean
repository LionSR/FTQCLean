/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Headline
import FTQCLean.FT.AharonovBenOr.Computation.Response.FilteredTest

/-!
# Stability of the pulled test for different incident radii
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

variable {a : A → ℕ} {b : B → ℕ} {U : Space Q B A}
    {V : Space (words S Q) B A} {Y : Space Q (grid B S) (grid A S)} {D : Act Q B B}

theorem Output.relax {β : B → Bool} {T : B → Mat (words S Q) Q}
    (ht : Output c b β T) (hb : ∀ i, b i ≤ k) : Allows (cut c k).write β T := by
  intro i hi
  obtain ⟨L, hl, he⟩ := ht i hi
  exact ⟨L, sector_mono c (hb i) hl, he⟩

theorem stable_test [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : k + 1 ≤ q) (hb : ∀ i, b i ≤ k)
    (e : Fit c a b U (grouping Y)) (hd : CommutesOn U e.output D) :
    StableTest Y ((compareBlocks c v B).adjoint.map D) := by
  apply stable_of_single
  intro M hm L hl
  apply blocks_injective
  simp only [blocks_mul, group_bank, grouped_pull]
  let E := (groupedRead c v B).adjoint.map D
  let H := bank (onRow L)
  refine Submodule.span_induction (p := fun (N : Act (words S Q) B A) _ =>
    E * (H * N) = H * (E * N)) ?_ ?_ ?_ ?_ (e.inside (blocks_mem hm))
  · rintro _ ⟨I, T, F, _, ht, hf, rfl⟩
    have he := hc.move_single hr hk (ht.relax hb) hf hd hl
    exact (by simpa only [Matrix.mul_assoc] using
      congrArg (fun Z : Matrix (Wire B (words S Q)) (Wire A Q) ℂ => Z * bank I) he)
  · simp
  · intro a b _ _ ha hb
    simp only [Matrix.mul_add, ha, hb]
  intro z a _ ha
  simp only [Matrix.mul_smul, ha]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
