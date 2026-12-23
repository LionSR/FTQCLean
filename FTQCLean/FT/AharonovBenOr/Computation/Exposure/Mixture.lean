/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Paths
import FTQCLean.FT.AharonovBenOr.Computation.Run.RowBound

/-!
# Bounding joint noisy rows by two events on the same occurrence set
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

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r J)] [Fintype O] [DecidableEq O]
    {U V : Finset J}

def stateLaw [DecidableEq I] {Ω : Type} [Fintype Ω] (z : Rows G I A B)
    (ρ : Act Q A A) (f : Wire B Q → O)
    (p : FaultRecordLaw z.net.Live Ω) (d : ∀ F, Ω → z.Fault F) : O → ℝ :=
  mix p fun y => born f ((z.operate (z.flags y.1) (d y.1 y.2)).map ρ)

def StateBound [DecidableEq I] (z : Rows G I A B)
    (ρ : Act Q A A) (f : Wire B Q → O) (ideal : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω), (∀ i, p.rates i ≤ q) →
    ∀ d, IsProbDist (stateLaw z ρ f p d) ∧ statDist (stateLaw z ρ f p d) ideal ≤ ε

theorem state_mixture (t : Chain m w r U) (s : Chain m w r V) (z : Rows G (sites m r J) A B)
    (ρ : Act Q A A) (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (hs : ∀ F, t.project F = ∅ → s.project F = ∅ →
      ∀ d : z.Noise (flatten m r (marks F)),
      born f ((z.operate (flatten m r (marks F)) d).map ρ) = ideal) :
    StateBound z ρ f ideal (strength m w) (2 * amount m w r (Fintype.card J)) := by
  classical
  intro Ω _ law hq d
  let out := fun y : Finset z.net.Live × Ω =>
    born f ((z.operate (z.flags y.1) (d y.1 y.2)).map ρ)
  have hd (y) : IsProbDist (out y) := by
    let M := z.operate (z.flags y.1) (d y.1 y.2)
    refine born_dist _ (M.map_posSemidef hp) ?_
    rw [KrausFamily.trace_map (z.operate_tp _ _), ht]
  refine ⟨mix_isProbDist law out hd, ?_⟩
  refine le_trans ?_ (t.failures s _ (rowLocation_once z) law hq)
  refine statDist_mixture_le (fun _ => law.joint_nonneg _ _)
    (by rw [Fintype.sum_prod_type]; exact law.stochastic.sum_eq_one) hd hi _ ?_
  intro y hy
  rw [not_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hy
  suffices ∀ T : z.Noise (z.flags y.1),
      born f ((z.operate (z.flags y.1) T).map ρ) = ideal from
    this (d y.1 y.2)
  rw [row_marked z y.1]
  exact hs _ hy.1 hy.2

theorem mixture (t : Chain m w r U) (s : Chain m w r V) (z : Rows G (sites m r J) A B)
    (x : Wire A Q) (f : Wire B Q → O) {ideal : O → ℝ} (hi : IsProbDist ideal)
    (hs : ∀ F, t.project F = ∅ → s.project F = ∅ →
      ∀ d : z.Noise (flatten m r (marks F)),
      born f ((z.operate (flatten m r (marks F)) d).map (Entrance.density x)) = ideal) :
    z.Accurate x f ideal (strength m w) (2 * amount m w r (Fintype.card J)) :=
  state_mixture t s z (Entrance.density x) (Entrance.density_psd x)
    (by rw [Entrance.density_trace, Complex.one_re]) f hi hs

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
