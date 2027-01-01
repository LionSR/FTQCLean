/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.DataSliceRates

/-!
# A converse for Fowler's reset memory under circuit depolarization

This is a new lower bound for **every** syndrome decoder in the
experiment of Fowler (arXiv:1206.0800v2, Fig. 2) and its six-step
variant. It uses the actual product law on circuit operations.
Other faults are integrated out, with no conditioning on a quiet
rest of the circuit. The parameter counting independent strings is
`4(T+1)d` or `2(T+1)d`, depending on the schedule.
-/

open Finset ComposableFT MatchingGraph

namespace FowlerCircuit

open DataSlices

variable {m T : ℕ} {b : CheckBasis} {p h : ℝ}

private theorem converse_of_slices {R : Type*} [Fintype R] (r : R → Slice T)
    (hr : Function.Injective r) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hs : ∀ a, (r a).2.2 = true → h = p) (dec : Decoder (problem b m T)) :
    crossingBound m (Fintype.card R * (m + 1)) (2 * p / 3) ≤
      tvDist (memoryLaw p h dec) (pointDistOn (some 0)) := by
  classical
  let pick := fun z : R × Fin (m + 1) => (r z.1,z.2)
  have hi : Function.Injective pick := fun _ _ e =>
    Prod.ext (hr (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have hinj : Function.Injective (Function.uncurry fun z => site b (pick z)) := by
    rintro ⟨a,i⟩ ⟨c,j⟩ h
    have he := site_injective b (a₁ := (pick a,i)) (a₂ := (pick c,j)) h
    exact Prod.ext (hi (Prod.mk.inj he).1) (Prod.mk.inj he).2
  have he : Fintype.card (R × Fin (m + 1)) = Fintype.card R * (m + 1) := by simp
  rw [tvDist_memoryLaw_eq hp (by linarith) hh hh1,logicalFail,← he]
  refine (matchingGraph b m T).failProb_ge_crossingBound (σ := siteOf (b := b)) 0
    (fun z => site b (pick z)) (fun z => vertex (pick z)) hinj
    (fun _ => rfl) ?_ ?_
    ((circuit b m T).faultRate_nonneg (strength_nonneg hp hh))
    (site_le (by linarith) hh1) (by positivity) (by linarith)
    (fun z => flipRate p h (r z.1))
    (fun z => (flipRate_bounds hp hp1 _ (hs z.1)).1)
    (fun z => (flipRate_bounds hp hp1 _ (hs z.1)).2) ?_ dec
  · intro z
    change ((m + 1 : ℕ) : ℤ) = m + 1
    simp
  · intro z
    change ((m + 1 : ℕ) : ℤ) ≠ 0
    omega
  · intro z i a
    exact (bit_mass (r z.1) i z.2 b p h a).symm.le

/-- **Eight-step converse.** Every data row at each of four times per
round gives an independent opportunity for logical ambiguity. This
applies to every decoder, in either basis. -/
theorem eightStep_tvDist_ge (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (dec : Decoder (problem b m T)) :
    crossingBound m (4 * (T + 1) * (m + 1)) (2 * p / 3) ≤
      tvDist (memoryLaw p p dec) (pointDistOn (some 0)) := by
  have he : Fintype.card (Slice T) = 4 * (T + 1) := by simp [Slice]; ring
  rw [← he]
  exact converse_of_slices id Function.injective_id hp hp1 hp (by linarith)
    (fun _ _ => rfl) dec

/-- **Two data slices per round** regardless of the rate at the
Hadamard steps. This includes the six-step variant with `h = 0`. -/
theorem tvDist_memoryLaw_ge (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (dec : Decoder (problem b m T)) :
    crossingBound m (2 * (T + 1) * (m + 1)) (2 * p / 3) ≤
      tvDist (memoryLaw p h dec) (pointDistOn (some 0)) := by
  have he : Fintype.card (Fin (T + 1) × Bool) = 2 * (T + 1) := by simp; ring
  rw [← he]
  exact converse_of_slices (fun z => (z.1,z.2,false)) (fun _ _ e =>
    Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1)
    hp hp1 hh hh1 (fun _ e => absurd e Bool.false_ne_true) dec

end FowlerCircuit
