/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Budget
import FTQCLean.FT.AharonovBenOr.Computation.Press.Source
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Variations

/-!
# Every admissible layout uses the printed implementation and actual recursion height
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

abbrev Synthesis (W : Target.SetUp Q) (G : Alphabet Q) (w d : ℕ) :=
  Bank (Launch.symbols G W.blank) (Target.alphabet W).clocked w d

open Seam

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

def Issued [Fintype J] (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (u : Net G J A B) (z : Seam.Panel H A B) :=
  let v := u.events.length
  let L := implementation D k j v
  Launch.LaidOut Z (height w d k j v)
    (L.expand (Launch.first G J W.blank A)) (L.expand (Launch.rest W.blank u)) z

def Installed (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (u : Net G J A B) (z : Seam.Panel H A B) :=
  Issued Z D k j (Entrance.canonical u) z

theorem issue [Fintype J] (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (hn : u.Numbered) (ht : u.Timed) :
    ∃ z, Issued Z D k j u z := by
  let L := implementation D k j u.events.length
  have hs := implementation_fits D k j u.events.length
  have ho := hs.nodup _ (Launch.program_once W.blank u hn.once)
  have hc := hs.timed_expand _ (Launch.program_timed W.blank u ht)
  exact Launch.construct (L.expand (Launch.first G J W.blank A))
    (L.expand (Launch.rest W.blank u)) Z (show 0 < height w d k j u.events.length from
      Nat.succ_pos _) ho hc

theorem install (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (ht : u.Timed) : ∃ z, Installed Z D k j u z :=
  issue Z D k j (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)

theorem Issued.receipt [Fintype J] (hi : Issued Z D k j u z)
    (hg : G.Bounded k) (hn : u.Numbered) :
    Launch.Receipt Z k (work w d) d u (accuracy w d k j u.events.length) z := by
  refine ⟨implementation D k j _, implementation_fits _ _ _ _, implementation_close _ _ _ _, ?_⟩
  have he := allocation k j u.events.length
    (Launch.translated_size hg hn (work w d) d (accuracy w d k j u.events.length))
  rw [← he]
  exact hi

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
