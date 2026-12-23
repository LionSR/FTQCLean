/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Translation
import FTQCLean.FT.AharonovBenOr.Printer.File.Depth

/-!
# The printed front has the exact period and accuracy needed by level reduction
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable (a : Adapter Q (words X T)) (R : Bank (a.gates G) K w d)

open Entrance

theorem front_estimate (c : ℕ) (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    Translation (a.expand u) (translated a R c u k)
      (work w d) d (reserve c k u.events.length) := by
  let i := localPrecision c k u.events.length
  let y := a.expand (canonical u)
  have hn : y.events.Nodup := by
    rw [show y = a.expand (canonical u) from rfl, a.events]
    exact (canonical_numbered u).once
  have hy : y.Timed := (a.timed _).mpr ((canonical_timed _).mpr ht)
  have h₁ : y.events.length = u.events.length :=
    (congrArg List.length (a.events _)).trans (canonical_length u)
  have h₂ : y.ticks = (a.expand u).ticks :=
    (a.ticks _).trans ((canonical_ticks _).trans (a.ticks _).symm)
  have h₃ : y.space = (a.expand u).space := by
    rw [show y = a.expand (canonical u) from rfl, a.space, canonical_space, a.space]
  have he : i = localBits u.events.length (reserve c k u.events.length) :=
    (reserve_bits _ _ _).symm
  have hf := R.fits i
  obtain ⟨hv, ht', ht₁, hs, hc⟩ := hf.compile y hn hy
  refine ⟨hv, ht', ?_, ?_, ?_, ?_⟩
  · rw [a.events, ← local_clock, ← he, ← h₂]
    exact ht₁
  · rw [h₁] at hc
    rw [a.events]
    apply hc.trans
    apply Nat.mul_le_mul_left
    rw [he]
    exact local_size _ _ _ _
  · rw [h₃] at hs
    exact hs.trans (Nat.mul_le_mul_left _ (work_le _ _))
  have h := hf.translate (R.close i) (FinitePrecision.radius_pos _).le y
  have hu : y.ideal = (a.expand u).ideal := canonical_entry _ _
  rw [hu, h₁, ← Net.packed_ideal ((R.impl i).expand y)] at h
  apply h.mono
  rw [he]
  exact local_error _ (reserve_pos _ _ _)

theorem front_depth (hs : Small K) (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    let c := installation (work w d) d
    rounds c k u.events.length =
      PhysicalClock.depth 1 (volume (translated a R c u k))
        (reserve c k u.events.length / 2 / 2) := by
  let c := installation (work w d) d
  have hu := front_estimate a R c u ht k
  have hv := hu.size
  rw [a.events] at hv
  exact depth_exact rfl ((volume_bound hs _).trans (reserve_volume hv))

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
