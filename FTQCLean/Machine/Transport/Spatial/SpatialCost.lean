/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.GatePulse

/-!
# A distance-only deficit for arbitrary stabilizer codes

The gate and gate-pulse converses have the same dependence on the code.
Taking their minimum gives a continuous resource variable. A shortfall of
`k - y` in supported demand costs at least `(k - y) d / (2 n)` checks,
even if every generating set is dense. For sparse generators one can keep
the stronger block-width estimate.
-/

open Real Finset

namespace AtomArray.Transport

variable {A δ J : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {ν : Conf A → PhaseNoise A} {κ : PhaseNoise.SiteLaw A} {D y : ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {w d : ℕ} {f : δ ↪ A}

theorem CheckDeficit.mono {E : (FlatCircuit A → ℝ) → ℝ} {a b : ℝ}
    (h : CheckDeficit C f E a) (hle : b ≤ a) : CheckDeficit C f E b := by
  intro η T hT
  exact (h hT).trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle hT.pos.le)))

/-- With `G` CZ gates in `P` nonempty pulses, this is
`min (16 G²) (36 G P n) (R + 3 D)²`, where `R` bounds the gate range in
Manhattan distance and `D` bounds the mean length of a coherent wire. -/
noncomputable def spatialCost (params : Params) (D : ℝ) (σ : List (Op A)) (n : ℕ) : ℝ :=
  min (16 * ((σ.map czCount).sum : ℝ) ^ 2)
    (36 * (σ.map czCount).sum * (σ.map pulsing).sum * (n : ℝ)) *
    (contactLength params + 3 * D) ^ 2

namespace PhaseNoise.SiteLaw

/-- A single tile size works for all histories within a given gate budget. -/
theorem scale_of_gates (hd : 2 ≤ d) (hy : 0 ≤ y) :
    ∃ l : ℕ, 0 < l ∧ l ^ 2 < d ∧ ∀ ⦃L G : ℝ⦄,
      16 * G ^ 2 * L ^ 2 ≤ y ^ 2 * d → 2 * G * L ≤ y * (l : ℝ) := by
  let l := Nat.sqrt (d - 1)
  have hl : 0 < l := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ d - 1)
  refine ⟨l, hl, by rw [pow_two]; exact (Nat.sqrt_le _).trans_lt (by omega), ?_⟩
  have hd' : (d : ℝ) ≤ (2 * (l : ℝ)) ^ 2 := by
    have h₁ : d - 1 < (l + 1) ^ 2 := Nat.lt_succ_sqrt' (d - 1)
    exact_mod_cast le_trans (by omega : d ≤ (l + 1) ^ 2)
      (Nat.pow_le_pow_left (by omega : l + 1 ≤ 2 * l) 2)
  intro L G h
  exact le_of_sq_le_sq (by linarith only [h, mul_le_mul_of_nonneg_left hd' (sq_nonneg y)])
    (by positivity)

/-- Dense generators lose at most `2 n / d` units of demand per missing bit. -/
theorem distance_le_deficit (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hy' : y ≤ C.numLogical) :
    let n := Fintype.card δ
    ((C.numLogical : ℝ) - y) * d / (2 * n) ≤
      (survivingDemand n C.numLogical d n 0 - y) / (blockWidth n d n : ℝ) := by
  intro n
  let m := blockWidth n d n
  obtain ⟨M, hM⟩ := C.exists_isBasis
  have hw : ∀ j, (M j).support.card ≤ n := fun _ => card_le_univ _
  have hm : 3 ≤ m := width_pos hd hd' hk hM.isGeneratedBy hw
  have hmd : (m : ℝ) * d ≤ 2 * n := by
    have he : m ≤ 2 * n / d := by
      unfold m blockWidth at *
      omega
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp he
  have hs : (C.numLogical : ℝ) ≤ survivingDemand n C.numLogical d n 0 := by
    exact_mod_cast surviving_lower (k := C.numLogical) (n := n) (d := d) (w := n) hm
  have hn : 0 < n := by unfold n; have := C.rank_add_numLogical; omega
  have hm' : 0 < m := by omega
  rw [div_le_div_iff₀ (by change 0 < 2 * (n : ℝ); positivity)
    (by change 0 < (m : ℝ); positivity)]
  linarith only [mul_le_mul_of_nonneg_left hmd (sub_nonneg.mpr hy'),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]

/-- Gate count and parallelism control the same deficit for every test. -/
theorem Split.spatial_deficit (K : κ.Split ν params)
    (hlk : κ.BoundedLinks params c D σ) (hD : 0 ≤ D)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hy : 0 ≤ y) (hbudget : spatialCost params D σ (Fintype.card δ) ≤ y ^ 2 * d) :
    CheckDeficit C f (evolve ν params c σ)
      ((survivingDemand (Fintype.card δ) C.numLogical d w 0 - y) /
        blockWidth (Fintype.card δ) d w) := by
  rw [spatialCost, min_mul_of_nonneg _ _ (sq_nonneg _), min_le_iff] at hbudget
  rcases hbudget with h | h
  · obtain ⟨l, hl, hl', hc⟩ := scale_of_gates hd' hy
    apply K.few_cz_failure hlk hD hr hd hk hG hw hl hl'
      ((run_spec hp hsep hr).1.comp f.injective)
    have hm : 0 < (blockWidth (Fintype.card δ) d w : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (width_pos hd hd' hk hG hw)
    rw [mul_div_cancel₀ _ hm.ne']
    linarith only [hc h]
  exact K.gate_pulse_score hlk hD hr hp hsep hd hd' hk hG hw hy h

/-- A deficit independent of the choice, weight and degree of the checks. -/
theorem Split.distance_deficit (K : κ.Split ν params)
    (hlk : κ.BoundedLinks params c D σ) (hD : 0 ≤ D)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hy : 0 ≤ y) (hy' : y ≤ C.numLogical)
    (hbudget : spatialCost params D σ (Fintype.card δ) ≤ y ^ 2 * d) :
    CheckDeficit C f (evolve ν params c σ)
      (((C.numLogical : ℝ) - y) * d / (2 * Fintype.card δ)) := by
  obtain ⟨M, hM⟩ := C.exists_isBasis
  have hw : ∀ j, (M j).support.card ≤ Fintype.card δ := fun _ => card_le_univ _
  exact (K.spatial_deficit hlk hD hr hp hsep hd hd' hk hM.isGeneratedBy hw hy hbudget).mono
    (distance_le_deficit hd hd' hk hy')

end PhaseNoise.SiteLaw

end AtomArray.Transport
