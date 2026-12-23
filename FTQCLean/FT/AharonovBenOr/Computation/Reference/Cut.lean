/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Prefix

/-!
# Split the very timeline used by the measured computation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

open Target Release

variable {W : SetUp Q} {Y : NativeCompiler W S 1}
    {h : Definition20 (alphabet W) W S q ℓ} {ε : ℝ} [Nonempty S] [Nonempty B]

def Implements (z : LoadedRun W S A B) (c : Code Q S) (v : Script H S S)
    (u : Net G J A B) (μ ε : ℝ) :=
  ∃ x, Initial x z.rows ∧ EncodedMap x c v u μ (ε / 2)

theorem Certified.implies (hy : Certified Y h w)
    [Fintype I] (u : Net (alphabet W).clocked I A B) (hn : u.Numbered)
    (ht : u.Timed) (hε : 0 < ε) :
    Implements (stage Y u hn ht ε) h.code h.recovery u (strength Y.slots w) ε := by
  classical
  let _ := h.universal.alphabet_size
  let r := PhysicalClock.depth 1 (volume u) (precision ε)
  let ho := expense Y u hn ht ε
  obtain ⟨t, _, _, hh, _⟩ := hy I A B u hn ht r
  have hc : 2 * amount Y.slots w r (Fintype.card (I ⊕ B)) ≤ ε / 2 := by
    rw [← volume_eq u hn]
    exact amount_at_depth Y.slots w (volume u) hε
  let T := tail Y.book Y.reader r u
  obtain ⟨x, hx, hp⟩ := hh.prefix h.range T ho.timed ho.once hc
  refine ⟨x, hx, hp.timed, hp.once, ?_, ?_⟩
  · intro Ω _ p hm d
    have hh := hp.joint Ω p hm d
    rwa [front, Net.ideal_index] at hh
  intro d hd
  have hh := hp.coherent d hd
  rwa [front, Net.ideal_index] at hh

theorem Certified.channel (hy : Certified Y h w)
    (u : Net (alphabet W).clocked J A B) (ht : u.Timed) (hε : 0 < ε) :
    Implements (output Y u ht ε) h.code h.recovery u (strength Y.slots w) ε := by
  obtain ⟨x, hx, hp⟩ := hy.implies (Entrance.canonical u) (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) hε
  refine ⟨x, hx, hp.timed, hp.once, ?_, ?_⟩
  · intro Ω _ p hm d
    have hh := hp.joint Ω p hm d
    rwa [Entrance.canonical_ideal] at hh
  intro d hd
  have hh := hp.coherent d hd
  rwa [Entrance.canonical_ideal] at hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
