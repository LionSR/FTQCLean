/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Tile

/-!
# One charged fault and independent input and output radii
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {Y : Space Q B A}

theorem scaled_cost (h : 0 < ℓ) (hn : n + b ≤ 1) : n * ℓ + b ≤ ℓ := by
  have ha := Nat.mul_le_mul_right ℓ hn
  rw [Nat.add_mul, one_mul] at ha
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h) _).trans ha

def Tile.scaled [Nonempty S] [Nonempty B]
    {u : Script G.clocked (grid A S) (grid B S)} (ht : u.Timed) (hl : 0 < ℓ)
    (h : ∀ {n}, n ≤ 1 → ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c ℓ (n * ℓ) Y) :
    Tile G.clocked c 1 Y ℓ := by
  refine ⟨u.ticks, padOutput u, pad_output_timed ht, trailing_ticks u, ?_⟩
  intro t n hn M hm
  cases t with
  | zero =>
    exact rectangleSpace.remove
      ((Nat.mul_le_mul_right ℓ hn).trans (one_mul ℓ).le) (h hn hm)
  | succ t =>
    obtain ⟨a, b, P, L, rfl, hp, hl', rfl⟩ := hm
    obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ B).split hl'
    rw [blocks_mul, he]
    exact trailing_writes (fun i => waits_limited t (hh i)) (scaled_cost hl hn)
      (h (by omega) hp)

def Tile.limit (v : Tile G c ℓ Y) (hl : 1 ≤ ℓ) : Tile G c 1 Y ℓ where
  duration := v.duration
  make := v.make
  timed := v.timed
  ticks := v.ticks
  protects t _ hn _ hm := v.protects t (hn.trans hl) hm

def Tile.finalTick (v : Tile G c 1 Y ℓ) : Tile G c 1 Y ℓ where
  duration := v.duration + 1
  make t := v.make (t + 1)
  timed t := v.timed _
  ticks t := by rw [v.ticks]; omega
  protects t := v.protects _

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
