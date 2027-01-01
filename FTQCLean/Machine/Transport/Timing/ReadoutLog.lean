/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.ReadoutDemand
import FTQCLean.Codes.Quantum.ExtractionLimits.MaskSurvival

/-!
# A logarithmic reliability cost for syndrome instruments

Smith, *The lifetime of a quantum memory under independent dephasing*,
Hexagon 2612.09711v1, Theorem 1 and Corollary 6, gives the fixed-noise
scaling for unitary storage with a reset budget. Here a direct Clifford
argument charges actual recorded bits in any interval. It allows
unequal exposures and arbitrary terminal classical processing.
-/

open Symp Real FlatCircuit

namespace AtomArray.Transport.PhaseNoise

variable {T₂ p q α : ℝ} {h : ℕ}

private theorem exposure_cost (hp : q ≤ p) (hq : 0 < q)
    (ha : 0 < α) (ha' : α ≤ 1 / 2) (hh : h * α ≤ 1 / 2)
    (he : 2 * h * α * q = q ^ h) (g : ℕ) :
    (g + (h : ℝ)) * q * α ≤ maskCost p (1 - α)⁻¹ g h := by
  have hl : 1 / 2 ≤ (1 - α) ^ h := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) h)
  have hq' : h * q * α ≤ (p / (1 - α)⁻¹) ^ h := by
    rw [div_inv_eq_mul, mul_pow]
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ hq.le hp h) hl
      (by norm_num) (pow_nonneg (hq.le.trans hp) _))
    linarith only [he]
  rw [maskCost]
  simp only [one_div, inv_inv, sub_sub_cancel]
  have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp ha.le)
    (Nat.cast_nonneg (α := ℝ) g)
  have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp ha.le)
    (Nat.cast_nonneg (α := ℝ) h)
  rw [add_mul, add_mul]
  exact add_le_add (by linarith only [hg]) (le_min (by linarith only [hh']) hq')

/-- Count the layers whose probability of a forgotten Z measurement
at each site is at least `q`. The physical phase flip probability is
half that measurement probability. -/
noncomputable def rounds (T₂ q : ℝ) (times : List ℕ) : ℕ :=
  (times.filter fun t : ℕ => q ≤ 1 - exp (-(t / T₂))).length

private theorem many_rounds (hT : 0 < T₂) (hq : 0 < q)
    (ha : 0 < α) (ha' : α ≤ 1 / 2) (hh : h * α ≤ 1 / 2)
    (he : 2 * h * α * q = q ^ h) (g : ℕ) (times : List ℕ) :
    rounds T₂ q times * ((g + (h : ℝ)) * q * α) ≤
      (times.map fun t : ℕ => maskCost (1 - exp (-(t / T₂))) (1 - α)⁻¹ g h).sum := by
  induction times with
  | nil => simp [rounds]
  | cons t ts ih =>
    let p := 1 - exp (-(t / T₂))
    have hp : 0 ≤ p := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    rw [List.map_cons, List.sum_cons]
    by_cases hq' : q ≤ p
    · have hr : rounds T₂ q (t :: ts) = rounds T₂ q ts + 1 := by
        unfold p at hq'
        simp [rounds, hq']
      rw [hr, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact add_le_add (exposure_cost hq' hq ha ha' hh he g) ih
    have hr : rounds T₂ q (t :: ts) = rounds T₂ q ts := by
      unfold p at hq'
      simp [rounds, hq']
    rw [hr]
    refine le_add_of_nonneg_of_le ?_ ih
    change 0 ≤ maskCost p _ _ _
    simp only [maskCost, div_inv_eq_mul, one_mul, sub_sub_cancel]
    have hα : 0 ≤ 1 - α := by linarith
    exact add_nonneg (by positivity) (le_min (by positivity) (by positivity))

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {l σ r : List (Op A)} {ν : PhaseNoise A}
  {M : B → Pauli δ} {C : StabCode δ} {η b : ℝ} {τ : Op A → ℕ}
  {g f : δ ↪ A} {a : A → F2}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

private theorem DephasesFor.full_rate (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    (hk : 0 < C.numLogical) (hη : 1 / 2 < η) (hb : 1 ≤ b)
    {w : ℕ → ℝ} (hw : MaskRate A T₂ b C.numLogical w) :
    ((σ.map τ).map w).sum ≤
      ((Fintype.card A : ℝ) - C.numLogical + readouts params c σ) * log b -
      log (2 * η - 1) := by
  let d := C.numLogical - 1
  have he : d + 1 = C.numLogical := Nat.sub_add_cancel hk
  have he' : (d : ℝ) + 1 = C.numLogical := by exact_mod_cast he
  have hc : (2 : ℝ) ^ d / 2 ^ C.numLogical = 1 / 2 := by
    rw [← he, pow_succ]
    field_simp
  have hr := hν.rate_bound hT hM hs (show d < C.numLogical by omega) (hc.trans_lt hη)
    hb (show MaskRate A T₂ b (d + 1) w by rw [he]; exact hw)
  rw [hc, show (η - 1 / 2) / (1 - 1 / 2) = 2 * η - 1 by ring, he'] at hr
  linarith only [hr]

/-- **Logarithmic reliability cost.** In any interval with `n` layers
of mask probability at least `q`, choose any positive integer `h` for
which `n q^h ≥ -4 log(2η - 1)`. For fixed noise this permits `h` of
order `log(n / ε)` at fidelity `η = 1 - ε`. Every measured bit inside
the interval counts once, regardless of its use in the final decoder. -/
theorem DephasesFor.reliable_readout (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hM : C.IsGeneratedBy M)
    (hs : η ≤ ν.average params c (l ++ σ ++ r) (wordScore M g f a s F))
    (hk : 0 < C.numLogical) (hη : 1 / 2 < η) (hq : 0 < q) (hq' : q ≤ 1)
    (hh : 0 < h)
    (hfit : -4 * log (2 * η - 1) ≤ rounds T₂ q (σ.map τ) * q ^ h) :
    rounds T₂ q (σ.map τ) * q * (2 * C.numLogical + (h : ℝ)) ≤
      4 * ((Fintype.card A : ℝ) - C.numLogical + readouts params c σ) := by
  let α := q ^ h / (2 * h * q)
  have ha : 0 < α := by unfold α; positivity
  have he : 2 * h * α * q = q ^ h := by unfold α; field_simp
  have hc : h * α ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [he, pow_le_of_le_one hq.le hq' hh.ne']
  have ha' : α ≤ 1 / 2 := (le_mul_of_one_le_left ha.le
    (by exact_mod_cast hh : 1 ≤ (h : ℝ))).trans hc
  have hb : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ (by linarith : 0 < 1 - α)).mpr (by linarith)
  have hl : log (1 - α)⁻¹ ≤ 2 * α := by
    refine (log_le_sub_one_of_pos (zero_lt_one.trans_le hb)).trans ?_
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - α)]
    nlinarith
  let w := fun t : ℕ => maskCost (1 - exp (-(t / T₂))) (1 - α)⁻¹ C.numLogical h
  have hw : MaskRate A T₂ (1 - α)⁻¹ C.numLogical w := fun t V =>
    mask_survival (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
      (sub_le_self _ (exp_pos _).le) hb hk h V
  have h₁ := (many_rounds hT hq ha ha' hc he C.numLogical (σ.map τ)).trans
    (hν.full_rate hT hM hs hk hη hb hw)
  have hN : C.numLogical ≤ Fintype.card A :=
    (Nat.sub_le _ _).trans (Fintype.card_le_of_embedding g)
  have hr := add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hN : (C.numLogical : ℝ) ≤
    Fintype.card A)) (Nat.cast_nonneg (α := ℝ) (readouts params c σ))
  rw [← he] at hfit
  apply le_of_mul_le_mul_right _ ha
  linarith only [h₁, hfit, mul_le_mul_of_nonneg_left hl hr]

end AtomArray.Transport.PhaseNoise
