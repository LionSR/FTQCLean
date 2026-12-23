/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Checked
import FTQCLean.FT.AharonovBenOr.Computation.Press.Cost

/-!
# Realizing the approximation library on the actual digit-converting hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    {L : Synthesis W (a.gates V) w d} {z : Seam.Panel Y A B}
    {h : Definition20 (Target.alphabet W) W S q ℓ} {u : Net V J A B} {j : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]

def Issued [Fintype J] (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (u : Net V J A B) (z : Seam.Panel Y A B) :=
  let v := a.expand u
  let b := k * Fintype.card X
  let P := implementation L b j v.events.length
  Transit.OnHardware D a (height w d b j v.events.length)
    (P.expand (Launch.first (a.gates V) J W.blank (grid A X))) (P.expand (Launch.rest W.blank v)) z

def Installed (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (u : Net V J A B) (z : Seam.Panel Y A B) :=
  Issued D a L k j (Entrance.canonical u) z

theorem issue [Fintype J] (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (hn : u.Numbered) (ht : u.Timed) :
    ∃ z, Issued D a L k j u z := by
  let v := a.expand u
  let b := k * Fintype.card X
  let P := implementation L b j v.events.length
  have hs := implementation_fits L b j v.events.length
  have ho := hs.nodup _ (Launch.program_once W.blank v (Transit.numbered a hn).once)
  have hc := hs.timed_expand _ (Launch.program_timed W.blank v ((a.timed u).mpr ht))
  exact Transit.construct (P.expand (Launch.first (a.gates V) J W.blank (grid A X)))
    (P.expand (Launch.rest W.blank v)) D a
    (show 0 < height w d b j v.events.length from Nat.succ_pos _) ho hc

theorem install (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (ht : u.Timed) :
    ∃ z, Installed D a L k j u z :=
  issue D a L k j (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
