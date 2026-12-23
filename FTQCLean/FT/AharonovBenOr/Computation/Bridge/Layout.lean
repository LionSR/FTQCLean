/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Expense

/-!
# A physical layout on any chosen universal hardware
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

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

abbrev Backend (Z : Installation W S H) (g : Adapter Q (words E T)) (Y : Alphabet T) :=
  JointBackend (InputMap.alphabet (g.gates (menu (alphabet W).clocked W.blank))) Y Z.accuracy

variable {D : Backend Z g Y}
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Fintype J]
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))

open scoped Classical in
def OnHardware (D : Backend Z g Y) (a : Adapter T (words X Q)) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))
    (z : Seam.Panel Y A B) :=
  ∃ d', (Release.tail Z.code.book Z.code.reader r (u.thenDo p)).body = some d' ∧
    ∃ b : D.compiler.Schedule (schedule g a Z.code.book u p W.blank r d') true,
      z = panel g a Z.code.book Z.code.reader u p W.blank D b

def Costed (D : Backend Z g Y) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q (grid A X)))
    (p : Net (alphabet W).clocked J (grid Q (grid A X)) (grid B X))
    (z : Seam.Panel Y A B) :=
  charges S E r Z.code.slots Z.code.period (max Z.code.width Z.code.reader.body.space)
    (Z.code.period + Z.code.reader.body.ticks) D.slots D.width D.ticks u p z

omit [Fintype J] in
theorem construct [Finite J] (D : Backend Z g Y) (a : Adapter T (words X Q)) (hr : 0 < r)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) :
    ∃ z, OnHardware D a r u p z := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨d', ha⟩ := terminal_body Z.code.book Z.code.reader
    (Terminal.root (alphabet W).clocked (Release.leaf J (grid B X))) hr
  obtain ⟨ho, hz, _⟩ := prepare_cost Z.code.book Z.code.reader r u p Z.code.schedule hn ht ha
  obtain ⟨h₁, h₂⟩ := occupied_rows g a Z.code.book u p W.blank ho hz
  let b := D.clock _ h₂ h₁.once
  exact ⟨_, d', ha, b, rfl⟩

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
