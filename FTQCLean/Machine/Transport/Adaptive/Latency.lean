/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.ProtocolMoment
import FTQCLean.Machine.Transport.Adaptive.InstrumentRoute
import FTQCLean.Machine.Transport.Adaptive.InstrumentExtraction

/-!
# Mean latency of arbitrary adaptive syndrome extraction

The transport constraint holds on successful histories, averaged
using their contribution to the test. Its leading scale is the same
as for an exact deterministic protocol. There is no constraint on
latency after unsuccessful outcomes. Initial data may be entangled
with a reference and the controller may choose the output carriers.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I J B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r β d u v e R w : ℕ} {H : ℕ → ℕ}
  {f : Ω → δ ↪ A} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {M : B → Pauli δ} {η q x τ : ℝ}

/-- Transfer a weighted test on the controller with public flags to a
conditional mean under the ordinary unobserved dephasing channel. -/
theorem from_discount {m a b : ℝ} (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hT : ∀ z, 0 ≤ T z) (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (g : List (Op A) → ℝ)
    (h : exp (q / m * log 2) * weighted
      (fun σ => exp (-(a / m * log 2) * g σ)) κ params f T p.refineFlags c X ≤ b) :
    exp ((q - a * p.givenPass κ f T X g) / m * log 2) * p.score κ f T X ≤ b := by
  let μ := -(a / m * log 2)
  have hle := p.tilt κ hT X g μ
  rw [p.mass_eq κ (fun σ ω y => (ht ω y).scale (exp (μ * g σ)))] at hle
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hle (exp_pos _).le).trans h)
  rw [← mul_assoc, ← exp_add]
  congr 2
  unfold μ
  ring

/-- Pass from a schedule-dependent discount to a constraint on the
conditional mean, without a union bound over stopping times. -/
theorem mean_price (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0) (hη : 0 ≤ η)
    (hebit : q * log 2 ≤ C.numLogical * η) (hdisc : 0 < x)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (ht : ∀ ω a, BornTest (fun Y => T ⟨ω, a, Y⟩))
    (g : List (Op A) → ℝ) (a : ℝ)
    (hW : RoutePrice params c u H (Fintype.card δ) d (4 * w / (r : ℝ)) (q / (2 * r)) 0
      (fun σ => exp (-(a / (8 * w) * log 2) * g σ))) :
    exp ((q - a * p.givenPass κ f T X g) / (8 * w) * log 2) * p.score κ f T X ≤
      2 ^ β / x := by
  apply p.from_discount κ (fun t => (hT t.out t.bits).nonneg _) ht
  have h := p.valid.sparse_route κ hp hsep hr hd hd' hG hw hw' hX hx hη hebit hdisc hT
    (y := 0) (W := fun σ => exp (-(a / (8 * w) * log 2) * g σ)) (by rw [zero_div]; exact hW)
  rwa [sub_zero] at h

/-- **Mean transport before success, with sparse motion.** A schedule
moving only a few atoms pays its actual total link length. Averaging
the geometric mean retains the correlation between work and parallel
displacement. The move law and dephasing rate are arbitrary. -/
theorem transport (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0) (hη : 0 ≤ η)
    (hebit : q * log 2 ≤ C.numLogical * η) (hdisc : 0 < x)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (ht : ∀ ω a, BornTest (fun Y => T ⟨ω, a, Y⟩)) :
    let z := p.givenPass κ f T X fun σ =>
      √(108 * Fintype.card δ * budget params c σ * work (links params c σ) / (d : ℝ))
    exp ((q - 2 * r * z) / (8 * w) * log 2) * p.score κ f T X ≤ 2 ^ β / x := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine p.mean_price κ hp hsep hr hd hd' hG hw hw' hX hx hη hebit hdisc hT ht _ _ ?_
  have hh := RoutePrice.geometric params c u (Fintype.card δ) H (Z := q / (2 * r)) hd'
    (by positivity : 0 < 4 * w / (r : ℝ))
  convert hh using 1
  funext σ
  congr 1
  field_simp
  ring

/-- **Expected elapsed time conditioned on success.** At unit score
from an unentangled seed, mean latency is at least `τ` whenever the
displayed space-time condition holds with positive `q` and `x = 1`.
For soft tests or postselection the loss is logarithmic in the score. -/
theorem latency (p : Protocol params Ω r u (fun t => v * t ^ e) c) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hu : 0 < u) (he : 0 < e) (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hg : u * R ≤ v * params.tRydberg ^ e)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0) (hη : 0 ≤ η)
    (hebit : q * log 2 ≤ C.numLogical * η) (hdisc : 0 < x)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (ht : ∀ ω a, BornTest (fun Y => T ⟨ω, a, Y⟩)) (hq : 0 ≤ q) (hτ : 0 < τ)
    (hcap : (432 : ℝ) * r ^ 2 * Fintype.card δ * Fintype.card A * v ^ 2 * τ ^ (2 * e) ≤
      u ^ 2 * q ^ 2 * d) :
    let t := p.givenPass κ f T X fun σ => ((σ.map ((Machine params A).dur c)).sum : ℝ)
    exp ((q - q / τ * t) / (8 * w) * log 2) * p.score κ f T X ≤ 2 ^ β / x := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine p.mean_price κ hp hsep hr hd hd' hG hw hw' hX hx hη hebit hdisc hT ht _ _ ?_
  have hc : (108 : ℝ) * Fintype.card δ * Fintype.card A * v ^ 2 * τ ^ (2 * e) ≤
      u ^ 2 * (q / (2 * r)) ^ 2 * d := by
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hcap]
  have hh := RoutePrice.laplace hp hsep he hR hg hd' hu
    (by positivity : 0 < 4 * w / (r : ℝ)) (by positivity) hτ hc
  convert hh using 1
  funext σ
  congr 1
  field_simp
  ring

/-- **Framed syndrome extraction.** Initialize data and reference
in Bell pairs and test the reported sector and Pauli frame jointly.
This uses only the maximum check weight of a generating family, which
may differ from the checks actually reported. -/
theorem extraction_latency (p : Protocol params Ω r u (fun t => v * t ^ e) c) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hu : 0 < u) (he : 0 < e) (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hg : u * R ≤ v * params.tRydberg ^ e)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → B → F2) (F : ∀ ω, Outside (f ω) → Pauli δ) (hτ : 0 < τ)
    (hcap : (432 : ℝ) * r ^ 2 * Fintype.card δ * Fintype.card A * v ^ 2 * τ ^ (2 * e) ≤
      u ^ 2 * C.numLogical ^ 2 * d) :
    let T := extraction M f s F
    let t := p.givenPass κ f T (initAncilla g a) fun σ =>
      ((σ.map ((Machine params A).dur c)).sum : ℝ)
    exp ((C.numLogical - C.numLogical / τ * t) / (8 * w) * log 2) *
      p.score κ f T (initAncilla g a) ≤ 1 := by
  simpa only [pow_zero, div_one] using p.latency κ hp hsep hu he hR hg hr hd hd' hG hw hw'
    (Seed.bell g a) (bell_ne_zero g a) (log_nonneg (by norm_num)) le_rfl zero_lt_one
    (T := extraction M f s F) (fun ω i => MatrixScore.frame hM (s ω i) (F ω i))
    (fun ω i => BornTest.line (Pauli.frameLine M (s ω i) (F ω i))) (by positivity) hτ hcap

end AtomArray.Transport.PhaseNoise.Protocol
