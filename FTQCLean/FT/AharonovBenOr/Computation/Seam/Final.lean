/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Lanes

/-!
# Only an occupied final recovery can leave more than one damaged site
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

open Target

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

theorem post_slot (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (hn : n + b ≤ 1) {H : Act Q S S}
    (hh : Branch h.reserved b H) {T : Act Q S one} (ht : T ∈ sector h.code (n * ℓ)) :
    H * T ∈ sector h.code (b * ℓ) := by
  have hk : n * ℓ ≤ ℓ := (Nat.mul_le_mul_right ℓ (show n ≤ 1 by omega)).trans (one_mul _).le
  have hv : b = 0 ∨ (n * ℓ + 1) * ℓ ≤ q := by
    by_cases hz : b = 0
    · exact .inl hz
    rw [show n = 0 by omega, zero_mul, zero_add, one_mul]
    exact .inr (by omega)
  obtain ⟨L, U, hL, hU, rfl⟩ := h.reserve_at hl (by omega) hk hv (by omega) hh
  obtain ⟨z, he⟩ := hL T ht
  rw [Matrix.mul_assoc, he, Matrix.mul_smul, Matrix.mul_one]
  exact Submodule.smul_mem _ z hU

theorem post_bank (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) {w : B → ℕ}
    (hn : n + ∑ i, w i ≤ 1) {H : B → Act Q S S} (hh : ∀ i, Branch h.reserved (w i) (H i))
    {Y : Space Q B A} {M : Act (words S Q) B A} (hm : M ∈ rectangleSpace h.code k (n * ℓ) Y) :
    bank (Q := words S Q) (X := words S Q) H * M ∈
      lanes h.code k (fun i => w i * ℓ) Y := by
  refine lane_map (v := fun _ => n * ℓ) hm (fun i T hT => ?_)
  have hx := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact post_slot h hl hq (by omega) (hh i) hT

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
