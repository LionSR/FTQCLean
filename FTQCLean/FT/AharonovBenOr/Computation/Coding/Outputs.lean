/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Report

/-!
# The measured stochastic and local diamond conclusions on one channel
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

variable {c : Coding Q S} {μ ε : ℝ} {u : Net K J A B}
    [Fintype O] [DecidableEq O] [DecidableEq I]
    {z : Rows G I (region S r A) (region S r B)}

theorem Channel.stochastic (h : Channel (c.load r A) (c.unpack r B) z u μ ε)
    {ρ : Act Q A A} (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    (f : Wire B Q → O) {Ω : Type} [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω)
    (hq : ∀ i, p.rates i ≤ μ) (d : ∀ s, Ω → z.Fault s) :
    let out := stateLaw z ((c.load r A).map ρ) (f ∘ c.outcome r B) p d
    IsProbDist out ∧ Entrance.variation out (born f (u.ideal.map ρ)) ≤ ε := by
  intro out
  constructor
  · refine mix_isProbDist _ _ fun i => ?_
    let M := z.operate (z.flags i.1) (d i.1 i.2)
    refine born_dist _ (M.map_posSemidef ((c.load r A).map_posSemidef hp)) ?_
    rw [KrausFamily.trace_map (z.operate_tp _ _), KrausFamily.trace_map (c.load_tp _ _), ht]
  have he := report_bound (h.joint Ω p hq d) hp ht f
  rwa [averaged_report] at he

omit [DecidableEq I] [Fintype O] in
theorem through_report (c : Coding Q S) (d : Hardware G I)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    born f (through (c.load r A) (c.unpack r B) (z.net.run (fun _ => true) d) ρ) =
      z.net.noisy d ((c.load r A).map ρ) (f ∘ c.outcome r B) :=
  c.born_unpack _ _ _ _

theorem Channel.local_report (h : Channel (c.load r A) (c.unpack r B) z u μ ε)
    {ρ : Act Q A A} (hp : ρ.PosSemidef) (ht : ρ.trace.re = 1)
    (f : Wire B Q → O) (d : Hardware G I) (hd : d.Close μ) :
    let out := z.net.noisy d ((c.load r A).map ρ) (f ∘ c.outcome r B)
    IsProbDist out ∧ Entrance.variation out (born f (u.ideal.map ρ)) ≤ ε := by
  intro out
  refine ⟨Net.noisy_dist _ _ ((c.load r A).map_posSemidef hp) ?_ _, ?_⟩
  · rw [KrausFamily.trace_map (c.load_tp _ _), ht]
  have he := report_bound (h.coherent d hd) hp ht f
  rwa [through_report] at he

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
