/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Score

/-!
# Irreversible corrections with a single incoming word

The cut carries a report flip, a Pauli frame, the previous raw
word and a table of scores. At the first step an unknown check
offset is included in the frame. Every later step sees just the
detector and the carry, in addition to the scores. It never sees
a report from the future and never edits an earlier increment.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P Q : Type} [Fintype P] [Fintype Q] (H : Matrix Q P F2)

/-- A change of reference for the one-slice minimum, including arbitrary ties. -/
theorem translate {c d : Word P → ℕ} {a : Word P} {m : ℕ}
    (h : ∀ x, c (a + x) = m + d x) (y : Word Q) (x : Word P) :
    extend H c y (a + x) = m + extend H d (y + H *ᵥ a) x := by
  have dist (u : Word P) : (a + x) + (a + u) = x + u := by
    rw [add_add_add_comm, F2.vec_add_self, zero_add]
  have meas : y + H *ᵥ (a + x) = y + H *ᵥ a + H *ᵥ x := by
    rw [Matrix.mulVec_add, add_assoc]
  apply le_antisymm
  · obtain ⟨u, hu⟩ := extend_eq H d (y + H *ᵥ a) x
    have t := extend_le H c y (a + x) (a + u)
    rw [h, dist, meas] at t
    omega
  obtain ⟨v, hv⟩ := extend_eq H c y (a + x)
  let u := a + v
  have e : a + u = v := by rw [show u = a + v from rfl, ← add_assoc, F2.vec_add_self, zero_add]
  have t := extend_le H d (y + H *ᵥ a) x u
  rw [← e, h, dist, meas] at hv
  omega

structure Cut (P Q : Type) [Fintype P] [Fintype Q] where
  prior : Word Q
  carry : Word Q
  frame : Word P
  scores : Table P Q

def offset (known : Bool) (y : Word Q) : Word Q := if known then 0 else y

noncomputable def openCost (known : Bool) (y : Word Q) : Word P → ℕ :=
  start H known (y + offset known y)

def corrected (s : Cut P Q) (y : Word Q) : Word Q := y + s.prior + s.carry

noncomputable def localCost (s : Cut P Q) (y : Word Q) :=
  extend H (values s.scores) (corrected s y)

/-- The emitted data word of a later step. Its second output is the
report flip passed to the next slice. -/
noncomputable def emit (s : Cut P Q) (y : Word Q) : Word P × Word Q :=
  let x := pick (localCost H s y)
  (x, corrected s y + H *ᵥ x)

noncomputable def step (s : Cut P Q) (y : Word Q) : Cut P Q :=
  let e := emit H s y
  ⟨y, e.2, s.frame + e.1, center Q (localCost H s y)⟩

theorem commit (s : Cut P Q) (y : Word Q) :
    let e := emit H s y
    let t := step H s y
    t.prior = y ∧ t.frame = s.frame + e.1 ∧ t.carry = e.2 ∧
      H *ᵥ e.1 + t.carry = y + s.prior + s.carry := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  dsimp only [step, emit]
  rw [add_comm, add_assoc, F2.vec_add_self, add_zero]
  rfl

variable (A : Checks P Q) (known : Bool)

noncomputable def boot (y : Word Q) : Cut P Q :=
  let c := openCost A.H known y
  let x := pick c
  ⟨y, y + offset known y + A.H *ᵥ x, A.gauge known y + x, center Q c⟩

theorem gauge_eq (y : Word Q) :
    A.H *ᵥ A.gauge known y = offset known y := by
  cases known <;> simp [Checks.gauge, offset, A.onto]

theorem initial (y : Word Q) :
    let s := boot A known y
    A.H *ᵥ s.frame + s.carry = y := by
  dsimp only [boot]
  rw [Matrix.mulVec_add, gauge_eq, add_add_add_comm, F2.vec_add_self, add_zero, add_comm,
    add_assoc, F2.vec_add_self, add_zero]

theorem preserve {s : Cut P Q} (h : H *ᵥ s.frame + s.carry = s.prior) (y : Word Q) :
    H *ᵥ (step H s y).frame + (step H s y).carry = y := by
  have h' := (commit H s y).2.2.2
  rw [(commit H s y).2.1, Matrix.mulVec_add, add_assoc, h', ← h]
  rw [add_assoc y, add_assoc (H *ᵥ s.frame), F2.vec_add_self, add_zero, add_comm,
    add_assoc, F2.vec_add_self, add_zero]

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
