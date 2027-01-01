/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Distribution
import FTQCLean.FT.Surface.Trellis.MergeRecord.Toggle

/-!
# A physical readout-only submodel

Fault flags are independent on the full occurrence ledger. Only
the final Z ancilla readout for each seam row converts its flag
to a nonidentity mark. This particular submodel will saturate
the information bound. Other gates have zero effective noise.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Readout

open ToggleLaw

def selected (l : Location m T) :=
  ∃ (j : Fin (m + 1)) (i : Fin (T + 1)), l = sensor j T i

open scoped Classical in
noncomputable def applyMark (l : Location m T) : Stamp := if selected l then xStamp else 0

theorem converts (j : Fin (m + 1)) (i : Fin (T + 1)) :
    applyMark (sensor j T i) = xStamp :=
  ite_eq_left ⟨j, i, rfl⟩

variable {p : ℝ} (hp : 0 < p) (hu : p < 1)

noncomputable def source : Source Unit where
  p := p
  pos := hp
  bound := hu
  labels _ := 1
  valid := ⟨fun _ => zero_le_one, by simp⟩
  markAt l _ := applyMark l
  readout _ := xStamp
  common j i := funext fun _ => converts j i
  visible := ⟨(), rfl, zero_lt_one⟩

theorem rate : (source hp hu).rate = p := by
  simp [Source.rate, Source.frequency, source, xStamp]

variable (z : Tape Unit m T) (i : Fin (T + 1))

noncomputable def flips : Check m → F2
  | .inl _ => 0
  | .inr j => if sensor j T i ∈ Marked.support z then 1 else 0

noncomputable def board := physical ((source hp hu).record z)

theorem at_read (j : Fin (m + 1)) :
    atRound (board hp hu z) i (port j) (zBeat last) = ((flips z i (atRow j), 0), 0) := by
  have e : atRound (board hp hu z) i (port j) (zBeat last) =
      pulse (((source hp hu).record z) (sensor j T i)) :=
    slot ((source hp hu).record z) (sensor j T i)
  rw [e]
  simp only [Source.record, source, flips, atRow, Marked.support, mem_filter, mem_univ, true_and,
    converts]
  cases z (sensor j T i) <;> rfl

theorem blank (v : Vertex (Data m) (Check m) (SurfaceMergeXCheck m)) (b : Beat)
    (a : ¬ ∃ j, v = port j ∧ b = zBeat last) :
    atRound (board hp hu z) i v b = 0 := by
  let l := frameOrder _ _ _ _ (.inl (i, v))
  change physical _ l b = 0
  by_cases h : ∃ e, (table m T).place e = (l, b)
  · obtain ⟨e, eq⟩ := h
    have n : ¬ selected e := by
      rintro ⟨j, t, rfl⟩
      have u := only j (le_refl (T + 1)) i v b _ (inside j _ t t.isLt) eq
      exact a ⟨j, u.2⟩
    rw [← show ((table m T).place e).1 = l from (Prod.mk.inj eq).1,
      ← show ((table m T).place e).2 = b from (Prod.mk.inj eq).2, slot]
    simp only [Source.record, source, applyMark, ite_eq_right n]
    cases z e <;> rfl
  exact inactive _ _ _ h

end Readout
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
