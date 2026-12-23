/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.IssuedLaws

/-!
# Canonical gate numbering and transport back to the original source
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

namespace NativeCompiler

variable (D : NativeCompiler W S k)

open Release

variable [Nonempty S] [Nonempty B] [Fintype J]
    (h : Definition20 (alphabet W) W S q ℓ) (hc : D.Compatible h ρ)
    (hk : 0 < k) (hq : ρ + 1 ≤ q)
    (u : Net (alphabet W).clocked J start B) (hn : u.Numbered) (ht : u.Timed)

include h hc hq in
theorem issue_simulates (hε : 0 < ε) :
    (D.issue hk u hn ht ε).Simulates u D.budget D.rate ε := by
  obtain ⟨ho, ht', he⟩ := D.issue_schedule hk u hn ht hε
  exact ⟨ho, ht', he, fun _ _ _ f =>
    ⟨D.issued_law h hc hk hq u hn ht f hε, D.issued_local h hc hk hq u hn ht f hε⟩⟩

end NativeCompiler

open Entrance

theorem Execution.Simulates.canonical {z : Execution W S B} {C : Budget} {η : ℝ}
    {u : Net (alphabet W).clocked J start B}
    (h : z.Simulates (Entrance.canonical u) C η ε) : z.Simulates u C η ε := by
  have hc := h.cost
  rw [canonical_space] at hc
  refine ⟨h.once, h.timed, ?_, ?_⟩
  · constructor
    · simpa only [canonical_length] using hc.space
    · simpa only [canonical_length, canonical_ticks] using hc.time
    simpa only [canonical_length] using hc.size
  intro O _ _ f
  have he := h.output O f
  rwa [Net.expected, canonical_ideal] at he

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
