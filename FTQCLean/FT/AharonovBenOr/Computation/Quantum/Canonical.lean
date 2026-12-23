/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Output
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeExperiments

/-!
# The schedule and estimates require no numbering hypothesis on the input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock Target Entrance

variable {Y : NativeCompiler W S 1} {h : Definition20 (alphabet W) W S q ℓ}
    [Nonempty B] [Nonempty S] {ε : ℝ}

def output (Y : NativeCompiler W S 1) (u : Net (alphabet W).clocked J A B)
    (ht : u.Timed) (ε : ℝ) : LoadedRun W S A B :=
  stage Y (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem Certified.schedule (hy : Certified Y h w)
    (u : Net (alphabet W).clocked J A B) (ht : u.Timed) (hε : 0 < ε) :
    let z := output Y u ht ε
    z.level = depth 1 (Release.volume u) (precision ε) ∧
      z.Costed u Y.budget (boundary W S) ε ∧ Encoded z h.code u (strength Y.slots w) ε := by
  intro z
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  have hb := costed Y (canonical u) hn ht' hε
  refine ⟨?_, ⟨hb.once, hb.timed, ?_, ?_⟩, ?_⟩
  · change depth 1 (Release.volume (canonical u)) (precision ε) = _
    rw [Release.volume, Release.volume, canonical_length]
  · have hc := hb.cost
    rw [canonical_space] at hc
    constructor
    · simpa only [z, output, canonical_length] using hc.space
    · simpa only [z, output, canonical_length, canonical_ticks] using hc.time
    simpa only [z, output, canonical_length] using hc.size
  · intro X
    simpa only [z, output, canonical_length] using hb.registers X
  have hh := hy.encoded (canonical u) hn ht' hε
  unfold Encoded at hh
  rwa [canonical_ideal] at hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
