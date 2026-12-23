/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Parents
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayAccuracy

/-!
# Accuracy after the calibrated replay with both boundary tests
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

variable [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
    {L : Implementation G H s} {u : Net G J A B} [Fintype I] [DecidableEq I]
    {δ η : ℝ} {U V : Finset I}

theorem replay_pair (t : Chain m w r U) (t' : Chain m w r V)
    (c : L.Calibration δ)
    (p : L.Schedule u true) (hu : u.Numbered)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (wire : I × Address m r → Option J) (hw : ReuseLE wire 1)
    (hgood : ∀ F : Finset J, t.coarse wire F = ∅ → t'.coarse wire F = ∅ →
      ∀ M : Device Q A B,
      u.Accounts (G.intact J) (fun j => decide (j ∈ F)) M →
        born f (M.map (Entrance.density x)) = ideal)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η)
    (he : s * η + δ ≤ strength m w) :
    p.rows.Accurate x f ideal η (2 * amount m w r (Fintype.card I)) := by
  intro Ω _ a hr d
  let M (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    (p.replay (p.rows.flags y.1) (d y.1 y.2)).run (c.virtual V)
  let out (y : Finset p.rows.net.Live × Ω) (V : Finset J) :=
    born f ((M y V).map (Entrance.density x))
  let z (y : Finset (p.rows.net.Live ⊕ J) × Ω) := (y.1.toLeft, y.2)
  let b := Draw.withCoins a J δ hδ h₁
  let w (y : Finset (p.rows.net.Live ⊕ J) × Ω) := out (z y) y.1.toRight
  have ho (y) : IsProbDist (w y) := by
    have ht := ((p.replay _ (d (z y).1 (z y).2)).support (c.virtual y.1.toRight)).tp
    refine born_dist _ ((M (z y) y.1.toRight).map_posSemidef (Entrance.density_psd x)) ?_
    rw [KrausFamily.trace_map ht, Entrance.density_trace, Complex.one_re]
  have ha : p.rows.law x f a d = mix b w := by
    refine Eq.trans ?_ (Draw.withCoins_mix a hδ h₁ out).symm
    funext o
    refine sum_congr rfl fun y _ => congrArg (a.joint y.1 y.2 * ·) ?_
    exact c.average hu (p.replay _ (d y.1 y.2)) f (Entrance.density x) o
  rw [ha]
  refine ⟨mix_isProbDist b w ho, parents t t' b (Draw.parent p.rows.ledger)
    (fun j => (Draw.parent_rate a _ hδ h₁ hη hr j).trans he) wire hw w ho hi ?_⟩
  intro y hy hz
  exact hgood _ hy hz _ (c.charged p y.1 (d y.1.toLeft y.2))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
