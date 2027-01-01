/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Entropy
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckTriples
import FTQCLean.Symplectic.PureTransfer

/-!
# Sharp leading lower bound on distance-four redundancy

A new application of the tri-colored sum-free bound. For every
binary check space of rank `r` satisfying the distance-four test
on `n` sites, `n³ 4ʳ ≤ 27ʳ`. In particular a binary stabilizer
needs at least `log₂(n)/H₂(1/3)` checks. The bound applies to
degenerate codes, even if the check space is not isotropic.
-/

open Module Finset F2.Tricolor Real

namespace Symp.Checks

variable {ι κ : Type*} {g : κ → Symp ι F2}

/-- Choosing an ordering of the three letters at each site
turns the three-column test into a tri-colored matching. -/
theorem NoTriangle.tricolor (h : NoTriangle g) (hs : Separate g) :
    F2.Tricolor (fun i => columns g (i, 0)) (fun i => columns g (i, 1))
      (fun i => columns g (i, 2)) := by
  intro i j k
  constructor
  · intro he
    have hij : i = j := h _ _ _ he
    subst j
    exact ⟨rfl, (Prod.mk.inj (hs.2 (show columns g (i, 2) = columns g (k, 2) from he))).1⟩
  rintro ⟨rfl, rfl⟩
  rfl

end Symp.Checks

namespace Symp

open Checks

variable {ι : Type*} [Fintype ι] {U : Submodule F2 (Symp ι F2)}

/-- The pure case of a distance-four converse, retaining the
full length and all three syndrome columns. -/
theorem tricolor_of_pure_four (h : ∀ v ∈ dual U, weight v < 4 → v = 0) :
    ∃ x y z : ι → Fin (finrank F2 U) → F2, F2.Tricolor x y z := by
  let b := Module.finBasis F2 U
  let g := U.subtype ∘ b
  have he : Submodule.span F2 (Set.range g) = U := by
    rw [show g = U.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  obtain ⟨hs, ht⟩ := (noTriangle_iff (g := g)).mpr (by rwa [he])
  exact ⟨_, _, _, ht.tricolor hs⟩

private theorem cube_step (n r m s : ℕ) (hr : 3 ≤ r) (hs : s < r) (hn : n ≤ m + 3)
    (h : m ^ 3 * 4 ^ s ≤ 27 ^ s) : n ^ 3 * 4 ^ r ≤ 27 ^ r := by
  by_cases hm : m ≤ 3
  · exact cube_mono (n := 6) (r := 3) (by decide) (by omega) hr
  have he : (4 * n) ^ 3 ≤ (7 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [mul_pow, mul_pow] at he
  have hh : n ^ 3 * 4 ≤ m ^ 3 * 27 := by omega
  refine cube_mono (r := s + 1) ?_ le_rfl hs
  rw [pow_succ, pow_succ 27]
  calc
    _ = (n ^ 3 * 4) * 4 ^ s := by ring
    _ ≤ (m ^ 3 * 27) * 4 ^ s := Nat.mul_le_mul_right _ hh
    _ = m ^ 3 * 4 ^ s * 27 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

/-- **Distance-four converse for arbitrary binary check spaces.**
No commutation assumption, logical dimension threshold or purity
requirement. Puncturing absorbs the cost of degeneracy. -/
theorem four_cube (hd : ∀ v ∈ dual U, weight v < 4 → v ∈ U) :
    Fintype.card ι ^ 3 * 4 ^ finrank F2 U ≤ 27 ^ finrank F2 U := by
  refine pure_transfer hd (P := fun n r => n ^ 3 * 4 ^ r ≤ 27 ^ r) ?_ ?_ cube_step
  · intro α _ V hv
    obtain ⟨x, y, z, h⟩ := tricolor_of_pure_four hv
    simpa using h.cube_bound
  intro n r hr hn
  refine cube_mono (n := r) ?_ hn le_rfl
  interval_cases r <;> decide

/-- Any patch already supporting `b` checks pays the same
distance-four cost on the remaining sites with `r-b` checks. -/
theorem four_cube_local (hd : ∀ v ∈ dual U, weight v < 4 → v ∈ U) (W : Finset ι) :
    let s := finrank F2 U -
      finrank F2 (U ⊓ supported (W : Set ι) : Submodule F2 (Symp ι F2))
    (Fintype.card ι - W.card) ^ 3 * 4 ^ s ≤ 27 ^ s := by
  classical
  have h := four_cube (mem_map_puncture_of_weight_lt hd W)
  rw [Fintype.card_subtype_compl (· ∈ W), Fintype.card_coe] at h
  have he := finrank_puncture_add U W
  rw [← Nat.eq_sub_of_add_eq he]
  exact h

end Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι}

/-- Integral lower bound on the number of independent checks. -/
theorem DistGE.four_cube (h : S.DistGE 4) :
    Fintype.card ι ^ 3 * 4 ^ S.rank ≤ 27 ^ S.rank :=
  Symp.four_cube (distGE_iff_symp.mp h)

/-- Distance four costs at least `log₂(n)/H₂(1/3)` checks. -/
theorem DistGE.four_log (h : S.DistGE 4) :
    log (Fintype.card ι) ≤ S.rank * rate := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) rate_pos.le
  exact (log_le_iff_le_exp (by positivity)).mpr ((cube_iff _ _).mp h.four_cube)

end StabCode
