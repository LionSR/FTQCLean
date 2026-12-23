/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Outcomes
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Tableau
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Symbols
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Charge

/-!
# Timing, volume, space and external bit strings under relabelling
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}
    {u : Rows G J A B} {v : Rows G I C D}

theorem Exchange.size (h : Exchange u v i o f g n) :
    u.net.events.length = n ∧ v.net.events.length = n := by
  simpa only [List.length_map, List.length_range] using
    And.intro h.left.length_eq h.right.length_eq

theorem Exchange.billing (h : Exchange u v i o f g n)
    {b : Entrance.Budget} {s : Net K L X Y} {k : ℕ} {ε : ℝ}
    (hs : b.Holds s u.net k ε) :
    v.net.events.Nodup ∧ v.net.Timed ∧ b.Holds s v.net k ε := by
  obtain ⟨ht, hw⟩ := h.sync.resources
  have he := h.size.1.trans h.size.2.symm
  exact ⟨List.Nodup.of_map g (h.right.nodup_iff.mpr List.nodup_range), ht,
    hw ▸ hs.space, h.clock ▸ hs.time, he ▸ hs.size⟩

theorem symbols_move {x : A → ℕ} {y : B → ℕ} (hx : Numbering (A := A) x)
    (hy : Numbering (A := B) y) (e : A ≃ B) (h : ∀ j, x j = y (e j)) (a : Wire A Q) :
    symbols hx a = symbols hy (move Q e a) := by
  apply symbols_eq
  · rw [symbols_length]
    exact Fintype.card_congr e
  intro j
  have he : y j = x (e.symm j) := by rw [h, Equiv.apply_symm_apply]
  rw [he, symbols_at hx]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
