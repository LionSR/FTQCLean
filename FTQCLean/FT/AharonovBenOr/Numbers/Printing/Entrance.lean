/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Period

/-!
# The printer produces the actual translation used before level reduction
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Entrance

namespace Bank

variable (R : Bank G H w d)

def run (p : ℕ × List (Token G.Symbol)) := substitute R.body p.1 p.2

theorem run_fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast (job (symbol e)) (file b) R.run :=
  substitute_fast (R.body_fast e b)

theorem entrance (u : Net G J A B) (ht : u.Timed) {ε : ℝ} (hp : 0 < ε) :
    ∃ (I : Ports) (v : Net H I A B), Translation u v (work w d) d ε ∧
      R.run (localBits u.events.length ε, encode u) = encode v := by
  let i := localBits u.events.length ε
  let L := R.impl i
  let y := canonical u
  have hf := R.fits i
  obtain ⟨hv, ht', he, hs, hc⟩ :=
    hf.compile y (canonical_numbered u).once ((canonical_timed u).mpr ht)
  refine ⟨Ports.of (L.expand y).Live, L.compile y,
    ⟨hv, ht', ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← local_clock]
    rwa [show y = canonical u from rfl, canonical_ticks] at he
  · rw [show y = canonical u from rfl, canonical_length] at hc
    exact hc.trans (Nat.mul_le_mul_left _ (local_size _ _ _ _))
  · rw [show y = canonical u from rfl, canonical_space] at hs
    exact hs.trans (Nat.mul_le_mul_left _ (work_le _ _))
  · have h := hf.translate (R.close i) (radius_pos _).le y
    rw [show y = canonical u from rfl, canonical_ideal, canonical_length] at h
    rw [← Net.packed_ideal (L.expand (canonical u))] at h
    exact h.mono (local_error _ hp)
  have hy : encode y = encode u := by
    rw [← encode_forget, canonical_forget, encode_forget]
  rw [run, ← hy, R.expand]
  exact (encode_index (L.expand y) (L.expand y).enumerate).symm

end Bank

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
