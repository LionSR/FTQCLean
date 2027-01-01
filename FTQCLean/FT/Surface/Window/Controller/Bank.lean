/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Address
import FTQCLean.FT.Surface.Routing.Resources.Costs
import FTQCLean.FT.Surface.Window.Register.Control

/-!
# A shared classical bank on the preparation calendar

Every active job gets one group of bits per output qubit.
Its register can be read back without interference from another
overlapping job. The bank includes both checks and search state.
It makes no allowance for arithmetic within one candidate test,
immutable matrices, gate records or other controller memory.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

namespace Buffered

open Timed.SpaceTime
open Initialization.Patch (Slots)

namespace Feedback

variable {K r n k : ℕ}

abbrev Storage (K r n : ℕ) := Timed.SpaceTime.Wire K r n → Slots (K + 2)

noncomputable def bits (K r n : ℕ) :=
  (12 * (K + 2) + 28) * Fintype.card (Timed.SpaceTime.Wire K r n)

theorem capacity (K r n : ℕ) : Fintype.card (Storage K r n) = 2 ^ bits K r n := by
  simp only [Storage, Slots, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from rfl, ← pow_mul, bits]

theorem bound {T : ℝ} (h : Resources K r n k T) :
    (bits K r (Timed.Pad.width n) : ℝ) ≤ (12 * T + 28) * ((n + 1) * unitSpace T) := by
  have hd := h.distance
  unfold bits
  rw [Nat.cast_mul]
  refine mul_le_mul ?_ h.space (by positivity) ?_
  · push_cast at *
    linarith
  have : 0 ≤ T := (Nat.cast_nonneg _).trans hd
  positivity

noncomputable def load (a : Storage K r n) (j : Basis.Slot K r n k) :=
  fun q => a (address j q)

noncomputable def store (a : Storage K r n) (j : Basis.Slot K r n k)
    (x : Job.Shape j → Slots (K + 2)) : Storage K r n :=
  Function.extend (address j) x a

theorem read_back (a : Storage K r n) {j : Basis.Slot K r n k} {t : ℕ} (hj : active j t)
    (x : Job.Shape j → Slots (K + 2)) : load (store a j x) j = x := by
  have inj : Function.Injective (address j) := fun _ _ h => eq_of_heq (no_alias hj hj h).2
  funext q
  exact inj.extend_apply x a q

theorem unchanged (a : Storage K r n) {j l : Basis.Slot K r n k} {t : ℕ}
    (hj : active j t) (hl : active l t) (h : j ≠ l)
    (x : Job.Shape j → Slots (K + 2)) : load (store a j x) l = load a l := by
  funext q
  have b : ¬ ∃ v, address j v = address l q := by
    rintro ⟨v, e⟩
    exact h (no_alias hj hl e).1
  exact Function.extend_apply' x a _ b

/-- The bank can store a simultaneous snapshot, irrespective of
the order in which jobs receive their next report. -/
theorem snapshot (t : ℕ) (x : ∀ j : Basis.Slot K r n k, Job.Shape j → Slots (K + 2)) :
    ∃ a : Storage K r n, ∀ j, active j t → load a j = x j := by
  let D := Σ j : {j : Basis.Slot K r n k // active j t}, Job.Shape j.val
  let f : D → Timed.SpaceTime.Wire K r n := fun z => address z.1.val z.2
  let g : D → Slots (K + 2) := fun z => x z.1.val z.2
  have inj : Function.Injective f := by
    rintro ⟨⟨j, hj⟩, q⟩ ⟨⟨l, hl⟩, v⟩ e
    have h := no_alias (q := q) (v := v) hj hl e
    obtain ⟨rfl, hh⟩ := h
    obtain rfl := eq_of_heq hh
    rfl
  refine ⟨Function.extend f g 0, fun j hj => ?_⟩
  funext q
  exact inj.extend_apply g 0 ⟨⟨j, hj⟩, q⟩

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
