/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.TrailingWaits

/-!
# Using the same ledger for an encoded procedure and all its added waits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def Protects (c : Code Q S) (k : ℕ) (Y : Space Q B A)
    (u : Script G (grid A S) (grid B S)) (radius : ℕ := k) :=
  ∀ {n}, n ≤ k → ∀ {M}, Branch u n M →
    blocks M ∈ (cut c radius).through (Clean A) (Clean B) Y

theorem protects_trailing [Nonempty S] [Nonempty B] {c : Code Q S}
    {u : Script G.clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (h : ∀ {n}, n ≤ k → ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c k n Y)
    (t : ℕ) : Protects c k Y (padOutput u t) := by
  intro n hn M hm
  cases t with
  | zero => exact rectangleSpace.remove hn (h hn hm)
  | succ t =>
    obtain ⟨a, b, P, L, rfl, hp, hl, rfl⟩ := hm
    obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ B).split hl
    rw [blocks_mul, he]
    exact trailing_writes (fun i => waits_limited t (hh i)) hn (h (by omega) hp)

def padInput (u : Script G.clocked (grid A S) B) [Nonempty S] [Nonempty A] :
    ℕ → Script G.clocked (grid A S) B
  | 0 => u
  | t + 1 => (parallelRecovery (passes (delayBlock G S) t) A).thenDo u

variable [Nonempty S] [Nonempty A] {u : Script G.clocked (grid A S) B}

theorem leading_timed (hu : u.Timed) (t : ℕ) : (padInput u t).Timed := by
  cases t with
  | zero => exact hu
  | succ t => exact ⟨parallel_timed (passes_timed (delayBlock_timed G S) t) A, hu⟩

theorem leading_ticks (u : Script G.clocked (grid A S) B) (t : ℕ) :
    (padInput u t).ticks = u.ticks + t := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [padInput, Net.ticks, parallel_time, passes_time, delayBlock_ticks, mul_one, Nat.add_comm]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
