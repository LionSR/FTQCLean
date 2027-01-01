/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Track
import FTQCLean.FT.Surface.Routing.Operations.Entry

/-!
# Exact positions of the two ancilla lifetimes

Each scan round starts with one data step. The next ten
pulses carry a Z ancilla from preparation to readout, then
ten carry an X ancilla. Data also occupy the closing wait.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

namespace Extraction

open Memory.Extraction (Scan Pulse Round Beat Moment first last single zBeat xBeat
  pulses beats beats_perm beat_count clock clock_length clock_perm)

variable {T : ℕ}

theorem at_injective : Function.Injective (@Offset.atMoment T) := by
  intro i j h
  have e := congrArg Fin.val h
  exact Sum.inl.inj ((order T).symm.injective (Fin.ext e))

noncomputable def index (T : ℕ) : Moment T ≃ Fin (scan T) :=
  Equiv.ofBijective Offset.atMoment ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨at_injective, by
      rw [Fintype.card_fin, ← Finset.card_univ, ← Finset.length_toList,
        ← (clock_perm T).length_eq, clock_length]
      rfl⟩)

private theorem block {A : Type} (l : List A) (i : ℕ) (hi : i < l.length)
    (j : Fin 21) (h : i * 21 + j.val < (l ×ˢ beats).length) :
    (l ×ˢ beats)[i * 21 + j.val] = (l[i], beats[j.val]'(by exact j.isLt)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.product_cons]
    cases i with
    | zero =>
      rw [List.getElem_append_left (by rw [List.length_map, zero_mul, zero_add]; exact j.isLt)]
      simp
      rfl
    | succ i =>
      have len : (beats.map (fun b => (a, b))).length = 21 := by rw [List.length_map]; rfl
      rw [List.getElem_append_right (by rw [len]; omega)]
      have e : (i + 1) * 21 + j.val - (beats.map (fun b => (a, b))).length = i * 21 + j.val := by
        rw [len]
        omega
      rw [getElem_congr_idx e]
      exact ih i (by simpa using hi) _

theorem at_round (r : Fin (T + 1)) (j : Fin 21) :
    (Offset.atMoment (.inl (r, beats[j.val]'j.isLt))).val = r.val * 21 + j.val := by
  let t := r.val * 21 + j.val
  have ht : t < (T + 1) * 21 := by dsimp [t]; omega
  let i : Fin (span T) := ⟨t, by unfold span scan; omega⟩
  have e : order T i = .inl (.inl (r, beats[j.val]'j.isLt)) := by
    change (timeline T)[t]'(by rw [timeline_length]; exact i.isLt) = _
    unfold timeline
    rw [List.getElem_append_left (by rw [List.length_map, clock_length]; omega)]
    unfold Memory.Extraction.clock
    rw [List.getElem_map, List.getElem_append_left (by
      rw [List.length_map, List.length_product, List.length_finRange]; exact ht)]
    rw [List.getElem_map]
    have hr : r.val < (List.finRange (T + 1)).length := by simpa using r.isLt
    dsimp only [t]
    rw [block _ _ hr j]
    simp
  change ((order T).symm (.inl (.inl (r, _)))).val = _
  rw [← e, Equiv.symm_apply_apply]

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
