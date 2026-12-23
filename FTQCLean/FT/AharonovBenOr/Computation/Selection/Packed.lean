/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Measured

/-!
# Using the occupied prefix and suffix as distinct tests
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

open Selector SignedClock RecordChronology

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}

variable [Fintype J] {u : Net G J C B}

theorem Trial.packed (h : Trial u a D y f g ideal first last) :
    let b := u.thenDo a
    Trial (u.index b.enumerate) (a.index b.enumerate) D y f g ideal
      (fun E => first (pull (live b) E)) (fun E => last (pull (live b) E)) := by
  intro b
  have he (E : Finset b.Live) (i) (hi : i ∈ b.events) :
      decide (b.enumerate i ∈ E) = decide (i ∈ pull (live b) E) :=
    decide_eq_decide.mpr (packed_cut b E i hi)
  have hp (E : Finset b.Live) (X) (hx : (u.index b.enumerate).Supports
      (G.intact _) (fun i => decide (i ∈ E)) X) :
      u.Supports (G.intact _) (fun i => decide (i ∈ pull (live b) E)) X := by
    refine ⟨hx.tp, ?_⟩
    rw [← Net.full_index u b.enumerate (fun i => decide (i ∈ E)) _
      (fun i hi => he E i (List.mem_append.mpr (.inl hi)))]
    exact hx.mem
  refine ⟨fun E hE X hx => h.compare _ hE X (hp E _ hx), ?_⟩
  intro E hE X Y hx hy
  refine h.read _ hE X Y (hp E _ hx) ⟨hy.tp, ?_⟩
  rw [← Net.full_index a b.enumerate (fun i => decide (i ∈ E)) _
    (fun i hi => he E i (List.mem_append.mpr (.inr hi)))]
  exact hy.mem

omit [Fintype J] in
theorem Trial.together (h : Trial u a D y f g ideal first last) (E : Finset J)
    (ht : first E) (hs : last E) (M)
    (hm : (u.thenDo a).Accounts (G.intact _) (fun i => decide (i ∈ E)) M) :
    born g (M.map (Entrance.density y)) = ideal := by
  obtain ⟨X, Y, hx, hy, rfl⟩ := hm.stages
  rw [KrausFamily.map_comp, h.read E hs X Y hx hy, h.compare E ht X hx]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
