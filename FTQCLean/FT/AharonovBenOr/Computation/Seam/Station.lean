/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Place
import FTQCLean.FT.AharonovBenOr.Computation.Book.MatchedSchedule
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerUniform

/-!
# Scheduled replacements keep a fixed path profile through common padding
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

theorem quiet_of_zero {s : Signal B} (h : s.cost ≤ 0) : s = .quiet := by
  cases s <;> simp_all [Signal.cost]

theorem State.clear {u : Script G (grid A S) (grid B S)} {Y : Space Q B A}
    (h : State c ℓ u Y) (hl : 1 ≤ ℓ) : Protects c 0 Y u ℓ := by
  intro n hn M hm
  obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  let z := Script.place u le_rfl
  obtain ⟨s, hs, he⟩ := h.place le_rfl (fun _ => false)
  rw [tally_eq_filter_card] at hs
  obtain rfl := quiet_of_zero (by simpa using hs : s.cost ≤ 0)
  have hc : M ∈ z.path (fun _ => false) := by
    obtain ⟨i, rfl⟩ := clean_branch hm
    have hh := z.ideal_mem
    rw [show z.ideal = _ from Script.place_ideal _ _] at hh
    exact hh i
  exact rectangleSpace.remove hl (he (by change 0 < 2; decide) (blocks_mem hc))

structure Station (G : Alphabet Q) (c : Code Q S) (ℓ : ℕ) (Y : Space Q B A)
    extends Tile G c 0 Y ℓ where
  valid : ∀ t, State c ℓ (make t) Y

variable (h : Definition20 (Target.alphabet W) W S q ℓ) [Nonempty S] [Nonempty B]

def station (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    {u : Script (Target.alphabet W).clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (ht : u.Timed) (hu : Core h.code ℓ u Y) :
    Station (Target.alphabet W).clocked h.code ℓ Y := by
  let v := u.thenDo (parallelRecovery h.reserved B)
  have hv : v.Timed := ⟨ht, parallel_timed h.reserved_timed B⟩
  have hp (t : ℕ) : State h.code ℓ (padOutput v t) Y :=
    Profile.padded (final_profile h hl hq hu) hl t
  exact ⟨⟨v.ticks, padOutput v, pad_output_timed hv, trailing_ticks v,
    fun t => State.clear (hp t) hl.le⟩, hp⟩

def Station.lastTick {Y : Space Q B A} (v : Station G c ℓ Y) : Station G c ℓ Y :=
  ⟨⟨v.duration + 1, fun t => v.make (t + 1), fun _ => v.timed _,
    fun _ => by rw [v.ticks]; omega, fun _ => v.protects _⟩, fun _ => v.valid _⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
