/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Synthesis

/-!
# No quantum comparison device is required to read the final digits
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

theorem report_bound {L : Process (Wire A Q) (Wire B Q)}
    (h : Diamond (L - u.ideal.map) ε) {ρ : Act Q A A} (hp : ρ.PosSemidef)
    (ht : ρ.trace.re = 1) (f : Wire B Q → O) :
    Entrance.variation (born f (L ρ)) (born f (u.ideal.map ρ)) ≤ ε := by
  change (SignedClock.variation O).size (born f (L ρ) - born f (u.ideal.map ρ)) ≤ _
  rw [← read_sub]
  have he := h.plain ρ
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, ht, mul_one, LinearMap.sub_apply] at he
  exact (read_variation _ _).trans he

omit [Fintype O] [DecidableEq I] in
theorem combine_report {I : Type} [Fintype I] (p : I → ℝ)
    (L : I → Process (Wire A Q) (Wire B Q)) (ρ : Act Q A A) (f : Wire B Q → O) (o : O) :
    born f (combine p L ρ) o = ∑ i, p i * born f (L i ρ) o := by
  unfold born SupportedChannel.mass combine
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

omit [Fintype O] in
theorem averaged_report {Ω : Type} [Fintype Ω] (c : Coding Q S)
    (p : FaultRecordLaw z.net.Live Ω) (d : ∀ s, Ω → z.Fault s)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    born f (averageMap (c.load r A) (c.unpack r B) z p d ρ) =
      stateLaw z ((c.load r A).map ρ) (f ∘ c.outcome r B) p d := by
  funext o
  rw [averageMap, combine_report, stateLaw, mix]
  exact sum_congr rfl fun i _ =>
    congrArg (fun t => p.joint i.1 i.2 * t o) (c.born_unpack r B f _)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
