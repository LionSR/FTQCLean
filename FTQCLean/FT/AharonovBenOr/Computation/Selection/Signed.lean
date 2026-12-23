/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Masks

/-!
# Cancel both comparisons on the actual local trajectory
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
    [Fintype O] [Fintype J] {u : Net G J C B}
    [Fintype I] [DecidableEq I] [DecidableEq L] [Fintype L]
    {φ : Finset J → Finset I} {U V : Finset L} {δ μ : ℝ}

theorem Trial.distance (t : Chain m w r U) (s : Chain m w r V)
    (wire : L × Address m r → Option I) (hw : ReuseLE wire 1)
    (h : Trial u a D y f g ideal (fun E => t.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ δ (strength m w)) (hδ : 0 ≤ δ)
    (hn : (u.thenDo a).events.Nodup) (hd : D.IsTP) (hi : IsProbDist ideal) (hb : μ ≤ δ) :
    (u.thenDo a).LocalOutput y g ideal μ (2 * amount m w r (Fintype.card L)) := by
  intro η _ hη d he
  have hz := he.mono (hη.le.trans hb)
  have hp := Entrance.density_psd y
  have ht := Entrance.density_trace y
  refine ⟨Net.noisy_dist _ _ hp (by rw [ht, Complex.one_re]) _, ?_⟩
  let X := (u.thenDo a).reports d (Entrance.density y) g
  let Y := measuredAfter u d (Entrance.density y) D f
  have h1 : rectangularTraceNorm (Entrance.density y) = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, ht, Complex.one_re]
  have hx := Net.inclusive_bound _ hn d hz hδ (Entrance.density y) g
  have hu : u.events.Nodup := (List.nodup_append.mp hn).1
  have hy := after_bound _ hu d hz hδ (Entrance.density y) D hd f
  rw [h1] at hx hy
  have h₁ := hc.distance s wire hw X Y hx hy (fun _ hP _ hE => h.mask_read d hP hE)
  have h₂ := hc.distance t wire hw Y (fun _ => ideal) hy (constant_bound _ hi hδ)
    (fun _ hP _ hE => h.mask_compare d hP hE)
  have ha : enabled (active J) = fun _ => true := by
    funext j
    simp [enabled, active]
  rw [Net.noisy, ← ha, two_mul]
  exact (statDist_triangle _ (Y (active J)) _).trans (add_le_add h₁ h₂)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
