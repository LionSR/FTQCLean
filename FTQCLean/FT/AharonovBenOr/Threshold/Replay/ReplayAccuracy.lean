/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayLedger

/-!
# The stochastic error bound on a compiled physical schedule

The physical gates are sampled only on the live occurrences. Given
the entire sample and its side record, a single arbitrary channel
acts on all struck output wires of each tick. Transfer to the
protected computation costs the sum of physical and compiler rates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PhysicalClock SupportedChannel

namespace Implementation

variable [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
    {L : Implementation G H s} {u : Net G J A B} {I : Type} [Fintype I] [DecidableEq I]

theorem Calibration.transfer (c : L.Calibration δ)
    (p : L.Schedule u true) (hu : u.Numbered)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (wire : I × Address m r → Option J) (hw : ReuseLE wire 1) (k : ℕ)
    (hgood : ∀ F : Finset J, coarse wire k F = ∅ → ∀ M : Device Q A B,
      u.Accounts (G.intact J) (fun j => decide (j ∈ F)) M →
        born f (M.map (Entrance.density x)) = ideal)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hη : 0 ≤ η) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (he : s * η + δ ≤ q) :
    p.rows.Accurate x f ideal η (Fintype.card I * bound m k q r) := by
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
  refine ⟨mix_isProbDist b w ho, Draw.owner_mix b (Draw.parent p.rows.ledger)
    (fun j => (Draw.parent_rate a _ hδ h₁ hη hr j).trans he) wire k hw hq hq1 w ho hi ?_⟩
  intro y hy
  exact hgood _ hy _ (c.charged p y.1 (d y.1.toLeft y.2))

end Implementation

end

end FTQCLean.AharonovBenOr.LevelReduction
