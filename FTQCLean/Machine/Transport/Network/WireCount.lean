/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireForm
import FTQCLean.Machine.Transport.Timing.Lifetime

/-!
# Interaction intervals on a checked array

Count the individual CZs requested by each matching. On a checked
trajectory twice this count is exactly the number of endpoints
where local commutators can be redistributed.
-/

open Finset FlatCircuit

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]
  {params : Params} {c : Conf A} {o : Op A} {tr : Trace (Machine params A)}
  {l σ r : List (Op A)}

/-- Include illegal multi-qubit Raman gates until the checker has run. -/
def coupled : Op A → Finset A
  | .rydberg ps => interactions (emitRydberg ps)
  | .raman gs => interactions (gs.map CircuitInstr.gate)
  | _ => ∅

theorem interactions_emit (params : Params) (c : Conf A) (o : Op A) :
    interactions ((Machine params A).emit c o) = coupled o := by
  cases o with
  | measure qs =>
    apply interactions_eq_empty
    change ∀ g ∈ qs.map (fun i => CircuitInstr.mpp (Pauli.Z i)), g.support.card ≤ 1
    simp [GenPauli.support_Z]
  | _ => rfl

/-- Individual two-atom interactions in a single operation. -/
def czCount : Op A → ℕ
  | .rydberg ps => ps.length
  | _ => 0

/-- The interactions in a matching are exactly the paired endpoints. -/
theorem interactions_rydberg {ps : List (A × A)} (h : (ps.flatMap fun p => [p.1, p.2]).Nodup) :
    interactions (emitRydberg ps) = (ps.flatMap fun p => [p.1, p.2]).toFinset := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at h
    have hne := h.1.1
    have hc : (CircuitInstr.gate (.CZ p.1 p.2 hne)).support.card = 2 := by simp [hne]
    have he : emitRydberg (p :: ps) = CircuitInstr.gate (.CZ p.1 p.2 hne) ::
        emitRydberg ps := by simp [emitRydberg, hne]
    rw [he, interactions, hc, ite_eq_right (by decide), ih h.2.2]
    ext
    simp

theorem card_coupled (hv : (Machine params A).valid c o = true) :
    (coupled o).card = 2 * czCount o := by
  cases o with
  | rydberg ps =>
    simp only [Machine, validRydbergB, Bool.and_eq_true] at hv
    have hd := nodupB_sound hv.1.1
    rw [coupled, interactions_rydberg hd, List.toFinset_card_of_nodup hd, czCount]
    clear hv hd
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
      omega
  | raman gs =>
    rw [coupled, interactions_eq_empty (raman_support hv)]
    rfl
  | _ => rfl

/-- Count only the gates inside the chosen window. -/
theorem count_coupled
    (hr : Schedule.run (Machine params A) c (l ++ σ ++ r) = some tr) :
    countEvents coupled σ = 2 * (σ.map czCount).sum := by
  have h (o : Op A) (ho : o ∈ σ) : (coupled o).card = 2 * czCount o := by
    have h' : o ∈ l ++ σ ++ r := by simp [ho]
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp h'
    rw [← hi]
    exact card_coupled (Schedule.run_all_valid _ _ _ hr i)
  rw [countEvents, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left h)

end AtomArray.Transport
