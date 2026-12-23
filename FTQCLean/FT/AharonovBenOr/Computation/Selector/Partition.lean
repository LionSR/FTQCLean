/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Signals

/-!
# One disjoint family of raw-control and ordinary alarm tests
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable (z : Relay x t) (S : Ports) (J : Type)

def sensor (z : Relay x t) (S : Ports) (J : Type) : J ⊕ S → Ports
  | .inl _ => one
  | .inr _ => .of (z.names ⊕ Unit)

def single (j : J) : Unit ↪ Names z S J :=
  ⟨fun _ => Sum.inl j, fun _ _ _ => rfl⟩

def partition : Family (Names z S J) (J ⊕ S) where
  dom := sensor z S J
  event
    | .inl _ => Finset.Nonempty
    | .inr _ => z.alarm
  embed
    | .inl j => single z S J j
    | .inr i => row z S J i
  apart := by
    rintro (a | b) (c | d) h i j he
    · exact h (congrArg Sum.inl (Sum.inl.inj he))
    · exact Sum.inl_ne_inr he
    · exact Sum.inr_ne_inl he
    exact h (congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj he)).1)

variable [DecidableEq J] [Fintype J] (F : Finset (Names z S J))

theorem ordinary_flag (j : J) :
    Sum.inl j ∈ (partition z S J).flags F ↔ Sum.inl j ∈ F := by
  classical
  rw [Family.flags, mem_filter, and_iff_right (mem_univ _)]
  change (Stored.cut (single z S J j) F).Nonempty ↔ _
  constructor
  · rintro ⟨i, hi⟩
    exact (mem_filter.mp hi).2
  exact fun h => ⟨(), mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem control_flag (i : S) :
    Sum.inr i ∈ (partition z S J).flags F ↔ alarm z S J F i = true := by
  classical
  rw [Family.flags, mem_filter, and_iff_right (mem_univ _), alarm, decide_eq_true_eq]
  rfl

omit [DecidableEq J] [Fintype J] in
theorem sensor_charge {δ : ℝ} (hz : Charge z.alarm δ (256 * δ))
    (hδ : 0 ≤ δ) (i : J ⊕ S) : Charge ((partition z S J).event i) δ (256 * δ) := by
  rcases i with _ | _
  · exact (one_charge δ).raise (by linarith)
  exact hz

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
