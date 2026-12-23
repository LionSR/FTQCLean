/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Signed
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Replay

/-!
# Replay both tests on the same joint physical record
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
    {K : Implementation G H k} {η : ℝ}

theorem Trial.replay (t : Chain m w r U) (s : Chain m w r V)
    (wire : L × Address m r → Option I) (hw : ReuseLE wire 1)
    (h : Trial u a D y f g ideal (fun E => t.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ μ (strength m w))
    (c : K.Calibration δ) (p : K.Schedule (u.thenDo a) true) (hu : (u.thenDo a).Numbered)
    (hi : IsProbDist ideal) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η)
    (he : k * η + δ ≤ μ) :
    p.rows.Accurate y g ideal η (2 * amount m w r (Fintype.card L)) := by
  intro Ω _ a hr d
  let M (ω : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    (p.replay (p.rows.flags ω.1) (d ω.1 ω.2)).run (c.virtual V)
  let out (ω : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    born g ((M ω V).map (Entrance.density y))
  let z (ω : Finset (p.rows.net.Live ⊕ J) × Ω) := (ω.1.toLeft, ω.2)
  let b := Draw.withCoins a J δ hδ h₁
  let w (ω : Finset (p.rows.net.Live ⊕ J) × Ω) := out (z ω) ω.1.toRight
  have ho (ω) : IsProbDist (w ω) := by
    have ht := ((p.replay _ (d (z ω).1 (z ω).2)).support (c.virtual ω.1.toRight)).tp
    refine born_dist _ ((M (z ω) ω.1.toRight).map_posSemidef (Entrance.density_psd y)) ?_
    rw [KrausFamily.trace_map ht, Entrance.density_trace, Complex.one_re]
  have ha : p.rows.law y g a d = mix b w := by
    refine Eq.trans ?_ (Draw.withCoins_mix a hδ h₁ out).symm
    funext o
    refine sum_congr rfl fun ω _ => congrArg (a.joint ω.1 ω.2 * ·) ?_
    exact c.average hu (p.replay _ (d ω.1 ω.2)) g (Entrance.density y) o
  rw [ha]
  refine ⟨mix_isProbDist b w ho, hc.parents t s b (Draw.parent p.rows.ledger)
    (fun j => (Draw.parent_rate a _ hδ h₁ hη hr j).trans he) wire hw w ho hi ?_⟩
  intro ω hy hz
  exact h.together _ hy hz _ (c.charged p ω.1 (d ω.1.toLeft ω.2))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
