/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Masks
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Mixture
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.ClockCoherence

/-!
# Physical measurement bound after encoding a quantum input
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

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} [Fintype O] [DecidableEq O]

def StateLocal (z : Net G I A B) (ρ : Act Q A A) (f : Wire B Q → O)
    (ideal : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ d : Hardware G I, d.Close q →
    IsProbDist (z.noisy d ρ f) ∧ statDist (z.noisy d ρ f) ideal ≤ ε

theorem AlignedTests.local_bound [Nonempty Q]
    (h : AlignedTests c v P R u o w r) (hr : RecoveryRange c v)
    (ρ : Act Q A A) (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1) (f : Wire B Q → O) :
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    (T.finish b).events.Nodup → ∀ hn,
      StateLocal (T.timeline b hn).net ((repeatedEncode c r A).map ρ) (f ∘ R.ballot r B)
        (born f (u.ideal.map ρ)) (strength m w) (2 * amount m w r (Fintype.card J)) := by
  classical
  let _ := Fintype.ofEquiv (J × Address m r) (address m r J).symm
  intro T b ho hn d hd
  obtain ⟨t, U, s, h, g⟩ := h
  let M := (repeatedEncode c r A).map ρ
  have hm := (repeatedEncode c r A).map_posSemidef hp
  have hh : M.trace.re = 1 := by
    unfold M
    rw [KrausFamily.trace_map (repeatedEncode_tp c r A), ht]
  refine ⟨Net.noisy_dist _ _ hm hh _, ?_⟩
  let X := (T.finish b).reports d M (f ∘ R.ballot r B)
  let Y := measuredAfter b d M (repeatedRead c v r B) f
  let Z := born f (u.ideal.map ρ)
  have he : rectangularTraceNorm M = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hm, hh]
  have hx := Net.inclusive_bound _ ho d hd (strength_pos m w).le M (f ∘ R.ballot r B)
  have hy := after_bound _ (ho.sublist (part T b)) d hd (strength_pos m w).le M _
    (hr.repeatedRead_tp r B) f
  rw [he] at hx hy
  have hz : IsProbDist Z := born_dist _ (u.ideal.map_posSemidef hp)
    (by rw [KrausFamily.trace_map u.ideal_tp, ht])
  have h₁ := s.distance _ (slots_once m r J) X Y hx hy
    (fun _ hF _ hE => g.subset hF hE M f)
  have h₂ := t.distance _ (slots_once m r J) Y (fun _ => Z) hy
    (constant_bound _ hz (strength_pos m w).le)
    (fun _ hF _ hE => h.subset hF hE ρ f)
  have ha : enabled (active (sites m r J)) = fun _ => true := by
    funext i
    simp [enabled, active]
  rw [Net.noisy, (T.timeline_spec b hn).run d, ← ha, two_mul]
  exact (statDist_triangle _ (Y (active _)) _).trans (add_le_add h₁ h₂)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
