/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.BlockRepetition

/-!
# Erasure ranks for two binary checks

There are three nonzero words in a plane over the binary field.
Count the words supported on the erasure and subtract one if both
generators are present. This accounts for cancellation of overlapping
checks even when neither generator is supported on the erasure.
-/

open Module Finset

namespace CSSCode

variable {ι : Type*} [Fintype ι]

open Classical in
/-- For a Z-type code with two independent checks, the stabilizer
dimension on E is the number of nonzero checks supported on E, less
one if the two given generators are supported there. -/
theorem stabilizerCount_plane {G : F2 × F2 →ₗ[F2] (ι → F2)} (hG : Function.Injective G)
    (E : Finset ι) :
    let U := (LinearCode.supported E : Submodule F2 (ι → F2))
    (zType (LinearCode.dual G.range)).toStabCode.stabilizerCount E +
        (if G (1, 0) ∈ U ∧ G (0, 1) ∈ U then 1 else 0) =
      (if G (1, 0) ∈ U then 1 else 0) + (if G (0, 1) ∈ U then 1 else 0) +
        (if G (1, 1) ∈ U then 1 else 0) := by
  intro U
  let W := U.comap G
  have hdim : (zType (LinearCode.dual G.range)).toStabCode.stabilizerCount E =
      finrank F2 W := by
    rw [stabilizerCount_zType, LinearCode.dual_dual, ← Submodule.map_comap_eq,
      ← (Submodule.equivMapOfInjective _ hG _).finrank_eq]
  have he : 2 ^ finrank F2 W =
      1 + (if G (0, 1) ∈ U then 1 else 0) + ((if G (1, 0) ∈ U then 1 else 0) +
        (if G (1, 1) ∈ U then 1 else 0)) := by
    have hcard := Module.card_eq_pow_finrank (K := F2) (V := W)
    rw [ZMod.card] at hcard
    rw [Fintype.card_subtype (fun x => x ∈ W)] at hcard
    have hsum (f : F2 → ℕ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f
    have hzero : G (0, 0) ∈ U := by
      change G 0 ∈ U
      rw [map_zero]; exact U.zero_mem
    simpa only [Finset.card_filter, Fintype.sum_prod_type, hsum,
      Submodule.mem_comap, W, ite_eq_left hzero] using hcard.symm
  have hle : finrank F2 W ≤ 2 := by
    simpa [finrank_prod] using W.finrank_le
  rw [hdim]
  interval_cases finrank F2 W <;> norm_num at he <;> grind

end CSSCode
