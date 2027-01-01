/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Cut
import FTQCLean.FT.Surface.Syndrome.Obstruction

/-!
# A physical, unit-weight instance of the cut test

Choose the corner Z check of the two-patch memory. There is one X
mark at its destructive ancilla read, in round one with zero-based
indices. The ordinary two-basis extraction circuit gives the pulse
record with unit mass on every normalized encoded input.
-/

open Finset Matrix ZFrame SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction.Cut

open SurfaceComputation.Window
open LatticeSurgery.Seam.Time
open MemoryDraw

variable (a : ℕ)

def draw : MemoryDraw (a + 1) 5
  | .inr (.inl (i, c)), .inr (.inl t) =>
      if i = 1 then readFault (P := Patches (a + 1)) (wrong a) (.inl c) t else 0
  | _, _ => 0

theorem one_fault (v) (t) : draw a v t ≠ 0 ↔
    v = .inr (.inl (1, checkCorner a)) ∧ t = zBeat last := by
  rcases v with ⟨i, q⟩|⟨i, c⟩|⟨i, c⟩ <;> rcases t with _|s|s <;> simp [draw, zBeat]
  by_cases h : i = 1 <;> simp [h, single_report]

def bit (i : Fin 6) : Early.OldWord (a + 1) := if i = 1 then wrong a else 0

def tape : Reports (a + 1) 5 := fun i => (bit a i, 0)

theorem scans (i : Fin 6) :
    zDraw (atRound (draw a) i) = readFault (bit a i) ∧ xDraw (atRound (draw a) i) = 0 := by
  constructor
  · funext v t
    rcases v with c|q <;> rcases t with _|s|_ <;>
      simp [atRound, frameOrder, zDraw, zBeat, draw, readFault, bit]
    split <;> rfl
  funext v t
  cases v <;> rfl

theorem observed {ψ : Early.Word (a + 1) → ℂ} (enc : ψ ∈ (incoming (a + 1)).codeSpace) :
    beforeTerminal (draw a) (tape a) *ᵥ ψ = ψ := by
  have r (i : Fin 6) : (pairRound (a + 1)).record (atRound (draw a) i) (bit a i) 0 *ᵥ ψ = ψ := by
    rw [Round.record, Round.scans, (scans a i).1, (scans a i).2,
      Scan.cleanX, Scan.read_record, F2.vec_add_self, project_eq]
    change (xSynProj 0 * synProj 0 * (zph 0 *
      LatticeSurgery.Seam.Persistent.shift (0 : Early.Word (a + 1)))) *ᵥ ψ = _
    simp only [zph_zero, shift_zero', Matrix.mul_one,
      ← Matrix.mulVec_mulVec, zero_syndrome enc, x_zero enc]
  have k (i : Fin 6) : (pairRound (a + 1)).run (draw a) (tape a) i *ᵥ ψ = ψ := by
    induction i using Fin.induction with
    | zero =>
      simp only [Round.run, Fin.induction_zero]
      exact r _
    | succ i ih =>
      rw [Round.run, Fin.induction_succ, ← Matrix.mulVec_mulVec]
      rw [Round.run] at ih
      rw [ih]
      exact r _
  change (LatticeSurgery.Seam.Persistent.shift (0 : Early.Word (a + 1)) * (zph 0 *
    (pairRound (a + 1)).run (draw a) (tape a) (Fin.last 5))) *ᵥ ψ = _
  simpa using k (Fin.last 5)

end LatticeSurgery.Seam.Parallel.Memory.Extraction.Cut
