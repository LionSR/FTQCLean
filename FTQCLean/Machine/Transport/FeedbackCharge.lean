/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.FeedbackNetwork
import FTQCLean.Machine.Transport.TilePrice
import FTQCLean.Machine.Transport.SiteCZ

/-!
# Adaptive measurement and motion budget

The controller may choose different operations, program lengths and
output locations on different histories. A bound on gate count will be
needed only on the histories being tested, so protocols that herald
success or restart are covered with their unconditional success mass.
-/

open Finset Module Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ J : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {prog : Feedback A Ω}
  {κ : SiteLaw A} {ν : Conf A → PhaseNoise A} {K : κ.Split ν params}
  {u l d w : ℕ} {H : ℕ → ℕ} {T₂ D η s q : ℝ}
  {C : StabCode δ} {G : J → Pauli δ}

local notation "Test" => Ω → List (Op A) → List (MaskedLayer A) → List F2 → ℝ

theorem Path.demand [DecidableEq δ] {σ : List (Op A)} {R : List (MaskedLayer A)}
    {r : List F2} {ω : Ω}
    {tr : Trace (Machine params A)} (hpath : Path K c prog ω σ R r)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hd : C.DistGE d) (hd' : 0 < d) (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (f : δ ↪ A) :
    let t := C.rank - finrank F2 (checks R f C)
    CutDemand (Conf.pos tr.finalConf ∘ f) (wireNetwork params c σ R) d
      (survivingDemand (Fintype.card δ) C.numLogical d w t) := by
  intro t
  have ht : C.rank ≤ finrank F2 (checks R f C) + t := by unfold t; omega
  exact common_demand hd hd' hG hw inf_le_left ht (network_checks hr hpath.aligned f C)

private theorem cost_of_path {σ : List (Op A)} {R : List (MaskedLayer A)} {r : List F2} {ω : Ω}
    (hl : Legal K u H c prog) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hℓ : 0 < l) (hdℓ : l ^ 2 < d) (hs : 0 ≤ s)
    (hs' : blockWidth (Fintype.card δ) d w * s ≤ η)
    (f : δ ↪ A) (hpath : Path K c prog ω σ R r) :
    let t := C.rank - finrank F2 (checks R f C)
    exp (survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) ≤
      ((wireNetwork params c σ R).map (tileWeight l s)).prod * exp (t * η) := by
  classical
  intro t
  obtain ⟨tr, hr⟩ := hpath.run hl
  have hj := (run_spec hp hsep hr).1.comp f.injective
  have hc := hpath.demand hr hd (by omega) hG hw f
  have hb := hc.separated_bound hj hℓ hdℓ
  have h₁ : survivingDemand (Fintype.card δ) C.numLogical d w 0 * s ≤
      (((wireNetwork params c σ R).map (separated l)).sum : ℝ) * (2 * s / l ^ 2) + t * η := by
    refine price_arithmetic hℓ hs hs' ?_
    simpa only [survivingDemand, mul_zero, Nat.sub_zero] using hb
  have h₂ := exp_le_exp.mpr h₁
  rw [exp_add, exp_prod] at h₂
  exact h₂

/-- A branch with `t` missing checks pays `t * η` in log mass. The other
cost is computed from its actual number of gates. The inequality is
unconditional and permits arbitrary leaf-dependent rescaling of the test. -/
theorem charge (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hℓ : 0 < l) (hdℓ : l ^ 2 < d) (hs : 0 ≤ s)
    (hs' : blockWidth (Fintype.card δ) d w * s ≤ η)
    (f : Ω → δ ↪ A) (x : A → F2) (T : Test)
    (ht : ∀ ω σ R r, Path K c prog ω σ R r → 0 < T ω σ R r →
      let t := C.rank - finrank F2 (checks R (f ω) C)
      exp (t * η) * T ω σ R r ≤
        exp (survivingDemand (Fintype.card δ) C.numLogical d w 0 * s -
          gatePrice (2 * s * contactLength params / l) ((exp (2 * s) - 1) * D / l) σ) *
        recordMass R x r) :
    collect K c prog T ≤ 1 := by
  have hprice := tile_price params hs hℓ hu hD
  refine le_trans (collect_le K c prog _ _ ?_) (network_product hl hk hH hprice x)
  intro ω σ R r hpath
  have hr := recordMass_nonneg R x r
  by_cases hpos : 0 < T ω σ R r
  · apply le_of_mul_le_mul_left _ (exp_pos
      (((C.rank - finrank F2 (checks R (f ω) C) : ℕ) : ℝ) * η))
    refine (ht ω σ R r hpath hpos).trans ?_
    rw [sub_eq_add_neg, exp_add]
    have hc := cost_of_path hl hp hsep hd hG hw hℓ hdℓ hs hs' (f ω) hpath
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
      (exp_pos _).le) hr).trans_eq ?_
    ring
  exact (le_of_not_gt hpos).trans (mul_nonneg (mul_nonneg (exp_pos _).le
    (List.prod_nonneg fun y hy => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
      exact hprice.nonneg e)) hr)

omit [Fintype A] [DecidableEq A] in
private theorem gatePrice_le (params : Params) (σ : List (Op A))
    (hs : 0 ≤ s) (hD : 0 ≤ D) (hl : 0 < l) :
    gatePrice (2 * s * contactLength params / l) ((exp (2 * s) - 1) * D / l) σ ≤
      (σ.map czCount).sum *
        ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * D) / l) := by
  have h : 0 ≤ exp (2 * s) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  unfold gatePrice
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [add_div, mul_assoc (2 : ℝ) _ D]
  apply add_le_add le_rfl
  rw [mul_div_assoc (2 : ℝ) ((exp (2 * s) - 1) * D)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (log_le_sub_one_of_pos (by positivity)).trans_eq (add_sub_cancel_left ..)

/-- A leaf test includes the Born mass of the record. It can depend on
the classical output, all previous flags and the entire public word. -/
abbrev LeafTest (A Ω : Type) [Fintype A] [DecidableEq A] :=
  Ω → List (MaskedLayer A) → List F2 → ℝ

open scoped Classical in
/-- Joint score of a heralding event and a test, with no renormalization. -/
noncomputable def accepted (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω)
    (ok : Ω → Prop) (T : LeafTest A Ω) : ℝ :=
  collect K c prog (fun ω _ R r => if ok ω then T ω R r else 0)

/-- The protocol pays at least `q` independent bits on all tests with an
exponential bound per missing stabilizer direction. Different accepted
results can route the data to different carriers. -/
def Deficit (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω) (ok : Ω → Prop)
    (C : StabCode δ) (f : Ω → δ ↪ A) (q : ℝ) : Prop :=
  ∀ ⦃η b : ℝ⦄, 0 < η → η ≤ log 2 → ∀ (x : A → F2) (T : LeafTest A Ω),
    (∀ ω R r, ok ω →
      let t := C.rank - finrank F2 (checks R (f ω) C)
      exp (t * η) * T ω R r ≤ exp b * recordMass R x r) →
    accepted K c prog ok T ≤ exp (b - q * η)

/-- **Adaptive CZ converse.** The controller can spend arbitrarily many gates
on histories with zero score. There is no penalty for the number of attempts,
sites, measured bits or possible locations of the final data carriers. -/
theorem few_cz (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hk' : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hℓ : 0 < l) (hdℓ : l ^ 2 < d)
    (f : Ω → δ ↪ A) (ok : Ω → Prop)
    (hcost : ∀ ω σ R r, Path K c prog ω σ R r → ok ω →
      2 * ((σ.map czCount).sum : ℝ) * (contactLength params + 3 * D) +
        blockWidth (Fintype.card δ) d w * q * l ≤
          survivingDemand (Fintype.card δ) C.numLogical d w 0 * (l : ℝ)) :
    Deficit K c prog ok C f q := by
  classical
  intro η b hη hη' x T ht
  let m := blockWidth (Fintype.card δ) d w
  let s := η / m
  have hsq : 0 < l ^ 2 := by positivity
  have hm₀ : 3 ≤ m := width_pos hd (by omega) hk' hG hw
  have hm : 2 ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hm' : 0 < (m : ℝ) := by linarith
  have hs : 0 ≤ s := div_nonneg hη.le hm'.le
  have he : (m : ℝ) * s = η := mul_div_cancel₀ _ hm'.ne'
  rw [accepted, ← mul_one (exp _), ← inv_mul_le_iff₀ (exp_pos _), ← exp_neg, ← collect_mul]
  apply charge hl hk hu hH hD hp hsep hd hG hw hℓ hdℓ hs he.le f x
  intro ω σ R r hpath hpos t
  have hok : ok ω := by
    by_contra hno
    simp [hno] at hpos
  rw [ite_eq_left hok, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (ht ω R r hok) (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_right _ (recordMass_nonneg ..)
  apply exp_le_exp.mpr
  have h₁ := cost_exponent hη hη' hD' hm (by positivity) (by positivity)
    (hcost ω σ R r hpath hok)
  have h₂ := gatePrice_le params σ hs hD' hℓ
  linarith only [h₁, h₂]

end AtomArray.Transport.PhaseNoise.Feedback
