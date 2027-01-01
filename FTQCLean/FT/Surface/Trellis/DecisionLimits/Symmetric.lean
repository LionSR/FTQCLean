/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Disclosure

/-!
# Symmetry of the two physical prefix laws

Changing the encoded input can be moved to one seam row. With
no physical marks changed this exchanges the two distributions
by complementing that row in every report. It also works for an
empty prefix. The exchange requires no noise symmetry.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A) {w : ℕ} (hw : w ≤ T + 1)

def perm (z : Prefix m w) : Prefix m w :=
  fun i => ((z i).1 + unitRow (0 : Fin (m + 1)), (z i).2)

theorem twice (z : Prefix m w) : perm (perm z) = z := by
  funext i
  simp [perm, add_assoc, F2.vec_add_self]

theorem changed (o : Reports m T) :
    cut hw (twin 0 T 0 o) = perm (cut hw o) := by
  funext i
  change relabel 0 0 o (i.castLE hw) = _
  simp [relabel, late, perm, cut]

theorem symmetry (o : Reports m T) : M.raw 1 (twin 0 T 0 o) = M.raw 0 o := by
  have h (f : Ledger m T) : Paired 0 0 f f := by
    intro i
    constructor <;> simp [early]
  unfold raw
  exact sum_congr rfl fun z _ => congrArg (M.weight z * ·) (same 0 (h (physical (M.record z))) o)

theorem swap (z : Prefix m w) : M.observed hw 1 (perm z) = M.observed hw 0 z := by
  classical
  unfold observed
  rw [sum_filter, sum_filter, ← (twin 0 T 0).sum_comp]
  have inj : Function.Injective (perm (m := m) (w := w)) :=
    Function.LeftInverse.injective (g := perm) twice
  simp only [changed, symmetry, inj.eq_iff]

theorem swap_back (z : Prefix m w) : M.observed hw 0 (perm z) = M.observed hw 1 z := by
  rw [← M.swap hw (perm z), twice]

def pad (z : Prefix m w) : Reports m T :=
  fun i => if h : i.val < w then z ⟨i.val, h⟩ else 0

theorem allowed (D : Decision m T w) (o : Reports m T) :
    D.answer (pad (cut hw o)) = D.answer o := by
  apply D.past
  intro i h
  simp [pad, cut, h]

theorem factor (D : Decision m T w) (b y : F2) :
    M.law D b y = ∑ z, M.observed hw b z * D.answer (pad z) y := by
  classical
  unfold observed law
  simp_rw [sum_filter, sum_mul]
  rw [sum_comm (s := (univ : Finset (Prefix m w)))]
  simp [ite_mul, allowed hw]

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
