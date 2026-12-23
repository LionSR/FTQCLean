/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Installation

/-!
# Two-dimensional error and cost budgets for every such installation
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

theorem Issued.receipt [Fintype J] (hi : Issued D a L k j u z)
    (hg : V.Bounded k) (hn : u.Numbered) :
    Transit.Receipt D a k (work w d) d u
      (accuracy w d (k * Fintype.card X) j u.events.length) z := by
  let b := k * Fintype.card X
  let v := a.expand u
  have hv : u.events.length = v.events.length := (congrArg List.length (a.events u)).symm
  rw [hv]
  refine ⟨implementation L b j _, implementation_fits _ _ _ _, implementation_close _ _ _ _, ?_⟩
  have he := allocation b j v.events.length
    (Launch.translated_size (a.bounded hg) (Transit.numbered a hn) (work w d) d
      (accuracy w d b j v.events.length))
  rw [← he]
  exact hi

def bill (D : Transit.Backend Z g Y) (X : Ports) (k w d : ℕ) :=
  prices (factor w d) (k * Fintype.card X)
    (Transit.bill D X (k * Fintype.card X) (work w d) d)

theorem Installed.certified (hi : Installed D a L k j u z)
    (hz : Z.Ready h) (hg : V.Bounded k) (ht : u.Timed) (hp : Precision j ε) :
    (bill D X k w d).Holds u z ε ∧ Launch.Physical z u D.threshold ε := by
  have hr := Issued.receipt hi hg (Entrance.canonical_numbered u)
  have he : 0 < accuracy w d (k * Fintype.card X) j (Entrance.canonical u).events.length :=
    reserve_pos _ _ _
  obtain ⟨hc, hs⟩ := Transit.Receipt.checked hz hg (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) he hr
  obtain ⟨hb, hy⟩ := Launch.unnumber hc hs
  rw [Entrance.canonical_length] at hb hy
  refine ⟨charge_total hp hb, Launch.Simulates.physical ?_⟩
  intro b O _ _ f
  apply (hy b O f).transfer (δ := 0)
  · simp [statDist]
  rw [add_zero]
  exact hp.local _ _

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
