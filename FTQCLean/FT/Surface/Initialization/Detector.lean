/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Footprint

/-!
# Detectors without a terminal observation

Known checks have a definite value zero on the product state.
Unknown checks have one random offset common to the whole record.
Delete both the fictitious final detector and, for unknown checks,
the comparison with zero in the first round.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open FrameDem

namespace Detector

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q] {T : ℕ}
  (H : Matrix Q P F2) (known : Bool)

def use (known : Bool) (i : Fin (T + 2)) := i.val ≤ T ∧ (known = true ∨ i.val ≠ 0)

instance (i : Fin (T + 2)) : Decidable (use known i) := by unfold use; infer_instance

def dem (T : ℕ) : DistProblem (Fin (T + 2) × Q) Unit (Fault P Q T) where
  H k f := if use known k.1 then detMat H T k f else 0
  L := 0

theorem row (g : Fault P Q T → F2) (k : Fin (T + 2) × Q) :
    ((dem H known T).H *ᵥ g) k =
      if use known k.1 then detect T (FrameDem.record H g) k else 0 := by
  rw [detect_record]
  by_cases h : use known k.1 <;> simp [Matrix.mulVec, dotProduct, dem, h]

theorem degree [DecidableEq P] (hw : H.RowWeightLe 4) (hc : H.ColWeightLe 2)
    (v : Fault P Q T) : ((dem H known T).adjGraph.neighborFinset v).card ≤ 10 := by
  refine le_trans (card_le_card ?_)
    (FrameDem.degree_le (Lo := (0 : Matrix Unit P F2)) (T := T) hw hc v)
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu ⊢
  obtain ⟨ne, k, a, b⟩ := hu
  refine ⟨ne, k, ?_⟩
  by_cases h : use known k.1
  · exact ⟨by simpa [dem, problem, h] using a,
      by simpa [dem, problem, h] using b⟩
  simp [dem, h] at a

def pad (r : Fin (T + 1) → Q → F2) (i : Fin (T + 2)) :=
  if h : i.val < T + 1 then r ⟨i.val, h⟩ else 0

def changes (r : Fin (T + 1) → Q → F2) (k : Fin (T + 2) × Q) :=
  if use known k.1 then detect T (pad r) k else 0

noncomputable def estimate (r : Fin (T + 1) → Q → F2) : Fault P Q T → F2 :=
  (dem H known T).minWeightDecoder.decode (changes known r)

def Matches (g : Fault P Q T → F2) (u : Q → F2) (r : Fin (T + 1) → Q → F2) :=
  (known = true → u = 0) ∧ ∀ i, r i = FrameDem.record H g i.castSucc + u

theorem on_record {g : Fault P Q T → F2} {u : Q → F2} {r : Fin (T + 1) → Q → F2}
    (h : Matches H known g u r) : changes known r = (dem H known T).H *ᵥ g := by
  funext k
  rw [changes, row]
  split
  · rename_i hi
    have a (i : Fin (T + 2)) (e : i.val ≤ T) : pad r i = FrameDem.record H g i + u := by
      rw [pad, dite_eq_left (show i.val < T + 1 by omega)]
      exact h.2 _
    rw [detect, detect, a k.1 hi.1]
    split
    · rename_i h0
      simp only [h.1 (hi.2.resolve_right (not_not.mpr h0)), add_zero]
    · rw [a _ (by have := hi.1; exact (Nat.sub_le _ 1).trans this),
        Pi.add_apply, Pi.add_apply, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rfl

theorem constant {g : Fault P Q T → F2} (h : (dem H known T).H *ᵥ g = 0)
    (i : Fin (T + 1)) : FrameDem.record H g i.castSucc = FrameDem.record H g 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    funext c
    have e := congrFun h (j.succ.castSucc, c)
    rw [row, ite_eq_left (by simp [use]), detect,
      dite_eq_right (by simp), Pi.zero_apply] at e
    change FrameDem.record H g j.succ.castSucc c +
      FrameDem.record H g j.castSucc.castSucc c = 0 at e
    exact add_left_cancel (show FrameDem.record H g j.castSucc.castSucc c + _ = _ from
      (add_comm _ _).trans (e.trans (CharTwo.add_self_eq_zero _).symm))

theorem initial {g : Fault P Q T → F2} (h : (dem H true T).H *ᵥ g = 0) :
    FrameDem.record H g 0 = 0 := by
  funext c
  have e := congrFun h (0, c)
  rw [row, ite_eq_left (by simp [use])] at e
  simpa [detect] using e

end Detector

end LatticeSurgery.Seam.Parallel.Initialization
