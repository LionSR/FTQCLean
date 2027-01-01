/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.RoutePrice
import FTQCLean.Machine.Transport.Adaptive.ProtocolLaw

/-!
# Time and displacement for adaptive quantum instruments

Any terminal score satisfying a cut-rank inequality can be weighted
by a price on the executed schedule. The proof permits the same
changes of carrier, Kraus operators, postselection and public flags
as the pulse-count bound. No coherence-time assumption is used.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r β d u v e R L w : ℕ} {H : ℕ → ℕ}
  {f : Ω → δ ↪ A} {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {η Z x m y : ℝ} {W : List (Op A) → ℝ}

/-- Expected score, multiplied on each history by its own price. -/
noncomputable def weighted (W : List (Op A) → ℝ) (κ : JointLaw A) (params : Params)
    (f : Ω → δ ↪ A) (T : Result f I → ℝ) (p : InstrumentTree A Ω) (c : Conf A)
    (X : Matrix (A → F2) I ℂ) : ℝ :=
  integrate κ params (fun z : List (Op A) × Ω => f z.2)
    (Protocol.logged (fun σ t => W σ * T t)) (record p []) c X / ‖X‖ ^ 2

omit [Fintype A] [DecidableEq A] in
/-- Uniform ceiling for the normalized score, including any initial rank allowance. -/
theorem conditional_le (hη : 0 ≤ η)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩)) (t : Result f I) :
    conditional T t ≤ 2 ^ β / x := by
  have hs := hT t.out t.bits
  rw [le_div_iff₀ hs.positive, mul_comm]
  refine le_trans ?_ (one_le_pow₀ (by norm_num))
  by_cases h : t.amplitude = 0
  · simp [conditional, h]
  rw [conditional, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  have hc := hs.cut t.amplitude ∅ 0 fun i => by
    rw [pow_zero]
    exact ManyBody.cutRank_empty_le_one _
  rw [pow_zero, one_mul] at hc
  exact (le_mul_of_one_le_left (mul_nonneg hs.positive.le (hs.nonneg _))
    (one_le_exp_iff.mpr (mul_nonneg (by positivity) hη))).trans hc

/-- Separate the price from the test. The trial uses the weighted
score and its cut demand concerns the original, unweighted score. -/
theorem Valid.weighted_trial (hv : Valid params r u H c p) (κ : JointLaw A)
    (W : List (Op A) → ℝ) (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hpack : ∀ (pos : δ → Point) E z,
      (∀ U, exp (C.cutEbits (sites pos U) * η) * z ≤ 2 ^ (β + r * crossings E U)) →
        ScoreDemand pos E d Z m (2 ^ β) z) :
    let K := κ.reference params
    let g := fun z : List (Op A) × Ω => f z.2
    let V := conditional (Protocol.logged (fun _ => T))
    let P := Branch K g (record p []) c X
    Trial K u H (fun t => W t.out.1 * V t) c P (weighted W κ params f T p c X) ∧
    Trial.Demands params c P V (fun t => g t.out) d Z (2 ^ β / x) m := by
  let K := κ.reference params
  let g := fun z : List (Op A) × Ω => f z.2
  let T₀ : Result g I → ℝ := Protocol.logged (fun _ => T)
  let T₁ : Result g I → ℝ := Protocol.logged (fun σ t => W σ * T t)
  have hc := (hv.recorded []).charge K hX hr (T := T₀) (fun z a => hT z.2 a) hpack
  have hz : ∀ t, t.amplitude = 0 → T₁ t = 0 := by
    rintro ⟨z, a, Y⟩ rfl
    exact mul_eq_zero_of_right _ (hT z.2 a).zero
  have ht := (hv.recorded []).trial K hz hx
  have he : conditional T₁ = fun t => W t.out.1 * conditional T₀ t := by
    funext t
    exact mul_div_assoc _ _ _
  rw [he] at ht
  exact ⟨ht, hc⟩

/-- **Success versus realized transport.** The packing argument may
use check weight, distance, or any stronger spatial demand estimate. -/
theorem Valid.transport_price (hv : Valid params r u H c p) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : 2 ≤ d) (hη : 0 ≤ η)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hpack : ∀ (pos : δ → Point) E z,
      (∀ U, exp (C.cutEbits (sites pos U) * η) * z ≤ 2 ^ (β + r * crossings E U)) →
        ScoreDemand pos E d Z m (2 ^ β) z)
    (hW : RoutePrice params c u H (Fintype.card δ) d m Z y W) :
    exp ((Z - y) / m * log 2) * weighted W κ params f T p c X ≤ 2 ^ β / x := by
  obtain ⟨ht, hc⟩ := hv.weighted_trial κ W hX hx hr hT hpack
  let T₀ := Protocol.logged (fun _ => T)
  refine ht.route hp hsep hd (by positivity)
    (conditional_le hη (T := T₀) (fun z a => hT z.2 a)) hc (fun _ => hW.nonneg _) ?_
  intro t σ R h hm tr hr k hk
  rw [h.recorded, List.nil_append]
  exact hW.cost σ hm tr hr k hk

omit [DecidableEq δ] in
theorem weighted_deadline (κ : JointLaw A) (cost : Op A → ℕ) :
    weighted (fun σ => if (σ.map cost).sum ≤ L then 1 else 0) κ params f T p c X =
      byCost cost κ params f T L p c X := by
  have he : Protocol.logged (fun σ t => (if (σ.map cost).sum ≤ L then 1 else 0) * T t) =
      early cost L T := by
    funext t
    simp [Protocol.logged, early, ite_mul]
  rw [weighted, he]
  rfl

/-- Charge the physical budget against `y` bits of logical demand.
Every remaining `8 w` bits cost one bit of success probability.
There is no dephasing or gate-count assumption in this bound. -/
theorem Valid.sparse_route {q : ℝ} (hv : Valid params r u H c p) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0) (hη : 0 ≤ η)
    (hebit : q * log 2 ≤ C.numLogical * η) (hdisc : 0 < x)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hW : RoutePrice params c u H (Fintype.card δ) d (4 * w / (r : ℝ))
      (q / (2 * r)) (y / (2 * r)) W) :
    exp ((q - y) / (8 * w) * log 2) * weighted W κ params f T p c X ≤ 2 ^ β / x := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : q / (2 * r) * (r * log 2) ≤ C.numLogical * η / 2 := by
    rw [show q / (2 * r) * (r * log 2) = q * log 2 / 2 by field_simp]
    exact div_le_div_of_nonneg_right hebit (by norm_num)
  rw [show (q - y) / (8 * w) = (q / (2 * r) - y / (2 * r)) / (4 * w / r) by
    field_simp; ring]
  refine hv.transport_price κ hp hsep hX hx hr hd' hη hdisc hT (fun _ _ _ => ?_) hW
  exact ScoreDemand.of_weight hη hr hd hG hw hw' hs (by positivity)
    (by rw [div_mul_cancel₀ _ hr'.ne'])

/-- **Time converse at bounded check weight.** The velocity or acceleration
limit applies on all moves. The duration cap is only an event in the
joint probability on the left. All later outcomes are unconstrained. -/
theorem Valid.byTime {q : ℝ} (hv : Valid params r u (fun t => v * t ^ e) c p) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hu : 0 < u) (he : 0 < e) (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hg : u * R ≤ v * params.tRydberg ^ e)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0) (hη : 0 ≤ η)
    (hebit : q * log 2 ≤ C.numLogical * η) (hdisc : 0 < x)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩)) (hy : 0 ≤ y)
    (hcap : (432 : ℝ) * r ^ 2 * Fintype.card δ * Fintype.card A * v ^ 2 * L ^ (2 * e) ≤
      u ^ 2 * y ^ 2 * d) :
    exp ((q - y) / (8 * w) * log 2) *
      byCost ((Machine params A).dur c) κ params f T L p c X ≤ 2 ^ β / x := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [← weighted_deadline (A := A) κ ((Machine params A).dur c)]
  refine hv.sparse_route κ hp hsep hr hd hd' hG hw hw' hX hx hη hebit hdisc hT
    (RoutePrice.deadline hp hsep he hR hg hd' hu (by positivity) (by positivity) ?_)
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hcap]

end AtomArray.Transport.PhaseNoise.InstrumentTree
