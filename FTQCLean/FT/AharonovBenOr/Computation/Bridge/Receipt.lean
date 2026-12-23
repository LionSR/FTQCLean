/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Invoice

/-!
# Only local synthesis choices and a schedule are recorded
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

open Launch

variable {D : Backend Z g Y} {V : Alphabet T} {u : Net V J A B}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]

/-- The source symbols are expanded into code registers, then locally
approximated. The final equality in OnHardware identifies a schedule of
the expanded computation, including its initial and terminal hardware. -/
def Receipt [Fintype J] (D : Backend Z g Y) (a : Adapter T (words X Q))
    (b w d : ℕ) (u : Net V J A B) (ε : ℝ) (z : Seam.Panel Y A B) :=
  let v := a.expand u
  let k := b * Fintype.card X
  let s := count k w d v.events.length ε
  let r := depth 1 (Fintype.card (((Launch.Labels (grid A X) J) × Fin s) ⊕ grid B X))
    (precision ε)
  ∃ L : Implementation (symbols (a.gates V) W.blank) (alphabet W).clocked s,
    L.Fits (duration k w d v.events.length ε) w ∧ L.Approximates (perGate k v.events.length ε) ∧
    OnHardware D a r (L.expand (first (a.gates V) J W.blank (grid A X)))
      (L.expand (rest W.blank v)) z

def Built (D : Backend Z g Y) (a : Adapter T (words X Q)) (b w d : ℕ) (u : Net V J A B)
    (ε : ℝ) (z : Seam.Panel Y A B) :=
  Receipt D a b w d (Entrance.canonical u) (ε / 2) z

theorem receipt [Fintype J] (D : Backend Z g Y) (a : Adapter T (words X Q)) (b : ℕ)
    (hl : Script.Library (symbols (a.gates V) W.blank) (alphabet W).clocked w d)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) : ∃ z, Receipt D a b w d u ε z := by
  let v := a.expand u
  let k := b * Fintype.card X
  obtain ⟨L, hs, ha⟩ := get_library hl k v.events.length he
  let s := count k w d v.events.length ε
  let r := depth 1 (Fintype.card (((Launch.Labels (grid A X) J) × Fin s) ⊕ grid B X))
    (precision ε)
  have ho := hs.nodup _ (program_once W.blank v (numbered a hn).once)
  have hc := hs.timed_expand _ (program_timed W.blank v ((a.timed u).mpr ht))
  obtain ⟨z, hz⟩ := construct (L.expand (first (a.gates V) J W.blank (grid A X)))
    (L.expand (rest W.blank v)) D a (show 0 < r from Nat.succ_pos _) ho hc
  exact ⟨z, L, hs, ha, hz⟩

theorem build (D : Backend Z g Y) (a : Adapter T (words X Q)) (b : ℕ)
    (hl : Script.Library (symbols (a.gates V) W.blank) (alphabet W).clocked w d)
    (ht : u.Timed) (he : 0 < ε) : ∃ z, Built D a b w d u ε z :=
  receipt D a b hl (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)
    (show 0 < ε / 2 by positivity)

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
