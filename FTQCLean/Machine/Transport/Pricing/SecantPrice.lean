/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.DemandSecant
import FTQCLean.Machine.Transport.Network.LinearDemand

/-!
# A family of affine converses for ordinary protocols

The same score need only obey a probability bound and one discounted
cut estimate. Use either a bounded-weight generating family, with any
positive number of groups, or the distance guarantee by itself.
-/

open Matrix Real

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u w d β : ℕ} {H : ℕ → ℕ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {C : StabCode δ} {G : J → Pauli δ} {η x m z : ℝ}

private theorem secant (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hr : 1 ≤ r) (hX : Seed β X)
    (hT : ∀ ω i, MatrixScore C η x (fun Y => T ⟨ω, i, Y⟩))
    (h₁ : ∀ ω i, MatrixScore C 0 1 (fun Y => T ⟨ω, i, Y⟩))
    (hz : 0 < z) (hm : 0 < m)
    (hpack : ∀ (pos : δ → Point) E y,
      (∀ U, exp (C.cutEbits (sites pos U) * η) * y ≤ 2 ^ (β + r * crossings E U)) →
        ScoreDemand pos E d ((z + scorePenalty m (2 ^ β / x)) / r) (m / r) (2 ^ β) y) :
    p.LinearDemand κ f T X d (z / (1 - residualScore m z)) (residualScore m z) := by
  unfold LinearDemand
  intro f' P V y σ R hy ha tr htr
  have hb : 0 < 2 ^ β / x := div_pos (by positivity) (hT y.out.2 y.bits).positive
  have hv : V y ≤ 1 := by
    simpa only [pow_zero, div_one] using conditional_le (β := 0) le_rfl
      (T := logged (fun _ => T)) (fun z i => h₁ z.2 i) y
  apply ScoreDemand.secant hr hm hb hz le_rfl hv
  intro hy'
  exact (p.valid.recorded []).charge (κ.reference params) hX hr
    (T := logged (fun _ => T)) (fun z i => hT z.2 i) hpack y σ R hy hy' ha tr htr

/-- The traffic certificate for any group count, allowing coherent
errors in the accepted output and entanglement in the input. -/
theorem grouped_secant (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hX : Seed β X) (hη : 0 ≤ η)
    (hT : ∀ ω i, MatrixScore C η x (fun Y => T ⟨ω, i, Y⟩))
    (h₁ : ∀ ω i, MatrixScore C 0 1 (fun Y => T ⟨ω, i, Y⟩))
    (hz : 0 < z) {a : ℕ} (ha : 0 < a)
    (hprice : (z + scorePenalty a (2 ^ β / x)) * log 2 ≤
      ((a : ℝ) - 2 * w) * C.numLogical * η / a) :
    p.LinearDemand κ f T X d (z / (1 - residualScore a z)) (residualScore a z) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  refine p.secant κ hr hX hT h₁ hz (by positivity) fun _ _ _ =>
    ScoreDemand.of_groups hη hr hd hG hw ha ?_ (by positivity) ?_
  · rwa [← mul_assoc, div_mul_cancel₀ _ hr'.ne']
  rw [div_mul_cancel₀ _ hr'.ne']

/-- The distance-only certificate, without an upper bound on the
weight of any stabilizer or the cardinality of a generating family. -/
theorem distance_secant (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 0 < d) (hX : Seed β X) (hη : 0 ≤ η)
    (hT : ∀ ω i, MatrixScore C η x (fun Y => T ⟨ω, i, Y⟩))
    (h₁ : ∀ ω i, MatrixScore C 0 1 (fun Y => T ⟨ω, i, Y⟩))
    (hz : 0 < z) (hm : ((max 1 (2 * Fintype.card δ / d) : ℕ) : ℝ) ≤ m)
    (hprice : (z + scorePenalty m (2 ^ β / x)) * log 2 ≤ C.numLogical * η) :
    p.LinearDemand κ f T X d (z / (1 - residualScore m z)) (residualScore m z) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine p.secant κ hr hX hT h₁ hz hm' fun _ _ _ =>
    ScoreDemand.of_cut hη hr hd hd' ?_ (by positivity) ?_
  · rwa [← mul_assoc, div_mul_cancel₀ _ hr'.ne']
  rwa [div_mul_cancel₀ _ hr'.ne']

end AtomArray.Transport.PhaseNoise.Protocol
