/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Execute

/-!
# A receipt tied to the actual compiler and calibrated implementation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Target

variable {Z : Installation W S H} {h : Definition20 (alphabet W) W S q ℓ}

variable [Nonempty S] [Nonempty A] [Nonempty B]

/-- A receipt contains a local implementation at the allocated precision
and an equality to its chosen physical gate schedule. All global error
and resource assertions are proved separately. -/
def Receipt [Fintype J] (Z : Installation W S H) (k w d : ℕ) (u : Net G J A B)
    (ε : ℝ) (z : Seam.Panel H A B) :=
  let v := u.events.length
  let s := count k w d v ε
  let r := depth 1 (Fintype.card (((Labels A J) × Fin s) ⊕ B)) (precision ε)
  ∃ L : Implementation (symbols G W.blank) (alphabet W).clocked s,
    L.Fits (duration k w d v ε) w ∧ L.Approximates (perGate k v ε) ∧
    LaidOut Z r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z

def Built (Z : Installation W S H) (k w d : ℕ) (u : Net G J A B)
    (ε : ℝ) (z : Seam.Panel H A B) :=
  Receipt Z k w d (Entrance.canonical u) (ε / 2) z

variable {u : Net G J A B}

theorem receipt [Fintype J] (Z : Installation W S H) (k : ℕ)
    (hl : Script.Library (symbols G W.blank) (alphabet W).clocked w d)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) :
    ∃ z, Receipt Z k w d u ε z := by
  obtain ⟨L, hs, ha⟩ := get_library hl k u.events.length he
  let s := count k w d u.events.length ε
  let r := depth 1 (Fintype.card (((Labels A J) × Fin s) ⊕ B)) (precision ε)
  have ho := hs.nodup _ (program_once W.blank u hn.once)
  have hc := hs.timed_expand _ (program_timed W.blank u ht)
  obtain ⟨z, hz⟩ := construct (L.expand (first G J W.blank A)) (L.expand (rest W.blank u))
    Z (show 0 < r from Nat.succ_pos _) ho hc
  exact ⟨z, L, hs, ha, hz⟩

theorem build (Z : Installation W S H) (k : ℕ)
    (hl : Script.Library (symbols G W.blank) (alphabet W).clocked w d)
    (ht : u.Timed) (he : 0 < ε) : ∃ z, Built Z k w d u ε z :=
  receipt Z k hl (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)
    (show 0 < ε / 2 by positivity)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
