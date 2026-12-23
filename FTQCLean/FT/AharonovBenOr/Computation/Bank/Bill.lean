/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Integer

/-!
# Convert the complete physical bill to a polylogarithmic overhead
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

open Seam Entrance

structure Cost where
  program : Budget
  input : Polylog
  output : Polylog

structure Cost.Holds (C : Cost) (u : Net G J A B) (z : Seam.Panel H A B) (ε : ℝ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  work : C.program.Holds u z.rows.net u.space ε
  pins : (Fintype.card z.pins : ℝ) ≤ Fintype.card A * C.input.cost u.events.length ε
  endPins : (Fintype.card z.outputs : ℝ) ≤ Fintype.card B * C.output.cost u.events.length ε

variable (Z : Installation W S H) {u : Net G J A B} {z : Seam.Panel H A B}

def base (k w d : ℕ) := enlarge k (charge w d (radix Z) 1)

def bill (k w d : ℕ) : Cost :=
  let C := base Z k w d
  ⟨⟨fifth C (widthPrice Z), fifth C (timePrice Z), fifth C (sizePrice Z k)⟩,
    fifth C 5, fifth C 1⟩

theorem times_fifth (a : ℕ) {C : Polylog} {M t : ℕ}
    (h : (M : ℝ) ≤ C.cost n ε) (hs : s ≤ t * (a * M ^ 5)) :
    (s : ℝ) ≤ (t : ℝ) * (fifth C a).cost n ε := by
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (fifth_bound a h) (by positivity)

theorem invoice (he : 0 < ε)
    (hv : s ≤ Launch.volume k u.events.length * Launch.scale k w d u.events.length ε)
    (hp : Priced Z k (multiplier Z k w d u.events.length (depth 1 s (precision ε)) ε) u z) :
    (bill Z k w d).Holds u z ε := by
  have hh := (multiplier_polylog Z hv u.events_pos he).trans (larger _ k u.events_pos he)
  exact ⟨hp.once, hp.timed, ⟨times_fifth _ hh hp.width, times_fifth _ hh hp.ticks,
    times_fifth _ hh hp.volume⟩, times_fifth _ hh hp.input, times_fifth _ hh hp.output⟩

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
