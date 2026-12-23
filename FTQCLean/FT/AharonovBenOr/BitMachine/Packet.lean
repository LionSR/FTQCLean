/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Unique
import FTQCLean.FT.AharonovBenOr.BitMachine.Storage
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.ValidTape

/-!
# Bounding every bit of a valid synthesis packet
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem word_inj (m : ℕ) : Function.Injective (word m) :=
  lists_inj (fun _ _ h => Fin.ext (unary_inj h))

theorem tape_inj (m d : ℕ) : Function.Injective (tape m d) := by
  have hs : Function.Injective signed := both_inj binary_inj binary_inj
  have hg : Function.Injective (grid d) := array_inj _ (array_inj _ (both_inj hs hs))
  exact both_inj unary_inj (both_inj (lists_inj (array_inj _ hg)) (lists_inj hg))

theorem gridBound_mono (d : ℕ) (h : j ≤ k) : gridBound d j ≤ gridBound d k :=
  record_mono le_rfl (record_mono le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _))

variable {q : Data (Fin m) d} {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    {U : Matrix.specialUnitaryGroup (Fin d) ℂ} {p : Tape m d}

theorem gate_length (hp : Valid q g U p) :
    (gates m d p.2.1).length ≤
      recordBound (q.cutoff p.1 + 1) (recordBound m (gridBound d (q.cutoff p.1))) := by
  rw [← hp.gates]
  apply lists_bound
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  apply array_bound
  intro j
  have hk : i ≤ q.cutoff p.1 := by rw [hp.gates] at hi; omega
  have h := hp.gate_size i hk j
  rw [Tape.x, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact (grid_length h).trans (gridBound_mono d hk)

theorem target_length (hp : Valid q g U p) :
    (targets d p.2.2).length ≤
      recordBound (q.cutoff p.1 + 1) (gridBound d (q.cutoff p.1)) := by
  rw [← hp.target]
  apply lists_bound
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hk : i ≤ q.cutoff p.1 := by rw [hp.target] at hi; omega
  have h := hp.target_size i hk
  rw [Tape.y, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact (grid_length h).trans (gridBound_mono d hk)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
