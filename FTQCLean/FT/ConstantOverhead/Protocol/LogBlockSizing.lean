/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Theorem

/-!
# Finite block sizing at linear distance

In the multi-block architecture of Gottesman (arXiv:1310.2984,
Sections 2–5) keep the ceiling cost additive. A family with distance
at least `δ n` needs only logarithmic block length. The same estimate
gives simultaneous exponential depth and exponentially small error for
any fixed positive additive slack in the space multiplier.
-/

open Filter Real

namespace ConstantOverhead.GoodLDPCFamily

variable (F : GoodLDPCFamily) {δ p : ℝ}

noncomputable section

/-- Per-qubit coefficient in the Peierls bound. -/
def coefficient (p : ℝ) :=
  F.C_v / (exp 1 * F.Δ * (1 - peierlsRatio F.Δ p))

/-- Exponential rate per physical qubit of a block at relative distance
`δ`. At zero noise every positive decay rate works. -/
def decay (δ p : ℝ) : ℝ :=
  δ * (if peierlsRatio F.Δ p = 0 then 1 else -log (peierlsRatio F.Δ p))

theorem coefficient_pos (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    0 < F.coefficient p := by
  have hr := sub_pos.mpr ((peierlsRatio_lt_one_iff F.hΔ_pos hp0).mpr hp)
  have hd : 0 < F.Δ := F.hΔ_pos
  exact div_pos F.hCv_pos (by positivity)

theorem decay_pos (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) :
    0 < F.decay δ p := by
  have hr := (peierlsRatio_lt_one_iff F.hΔ_pos hp0).mpr hp
  refine mul_pos hδ ?_
  split_ifs with h
  · exact one_pos
  exact neg_pos.mpr (log_neg ((peierlsRatio_nonneg _ _).lt_of_ne (Ne.symm h)) hr)

/-- The last, partly filled block costs less than one extra block,
even when the logical width is smaller than one block's capacity. -/
theorem packed_le (m W : ℕ) :
    (F.numBlocks m W : ℝ) * F.n m ≤ W / F.R + F.n m := by
  have h := mul_le_mul_of_nonneg_right (F.numBlocks_le_add_one m W)
    (Nat.cast_nonneg (F.n m) : (0 : ℝ) ≤ _)
  calc
    _ ≤ _ := h
    _ = W * ((F.n m : ℝ) / F.k m) + F.n m := by ring
    _ ≤ W * (1 / F.R) + F.n m := by
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (F.div_k_le_inv_rate m) (Nat.cast_nonneg W)) _
    _ = _ := by ring

theorem covers (m W : ℕ) : (W : ℝ) ≤ F.numBlocks m W * (F.n m : ℝ) := by
  have hk : 0 < (F.k m : ℝ) := Nat.cast_pos.mpr (F.hk_pos m)
  have h : (W : ℝ) / F.k m ≤ F.numBlocks m W := Nat.le_ceil _
  exact ((div_le_iff₀ hk).mp h).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast F.hk_le_n m) (Nat.cast_nonneg _))

theorem phys_le_add (κ m W : ℕ) :
    (F.physQubits κ m W : ℝ) ≤ κ * (W / F.R + F.n m) := by
  rw [physQubits, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.packed_le _ _) (Nat.cast_nonneg _)

/-- Choose the first length at least `x`. No monotonicity of lengths
or of logical dimensions is required. -/
theorem choose_length (x : ℝ) :
    ∃ m, x ≤ F.n m ∧ (F.n m : ℝ) ≤ max (F.n 0 : ℝ) (F.γ * x) := by
  classical
  have hex : ∃ m, x ≤ (F.n m : ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp F.n_tendsto).eventually (eventually_ge_atTop x)).exists
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  generalize he : Nat.find hex = m
  cases m with
  | zero => exact le_max_left _ _
  | succ m =>
    have hl : (F.n m : ℝ) < x := lt_of_not_ge (Nat.find_min hex (by omega : m < Nat.find hex))
    exact le_max_of_le_right ((F.jump_le m).trans
      (mul_le_mul_of_nonneg_left hl.le (zero_le_one.trans F.hγ_ge)))

theorem ratio_pow_le (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) (m : ℕ)
    (hd : δ * F.n m ≤ F.d m) :
    peierlsRatio F.Δ p ^ F.d m ≤ exp (-(F.decay δ p * F.n m)) := by
  rw [decay]
  split_ifs with h
  · rw [h, zero_pow (by have := F.hd_pos m; omega)]
    exact (exp_pos _).le
  have h0 := (peierlsRatio_nonneg F.Δ p).lt_of_ne (Ne.symm h)
  have h1 := (peierlsRatio_lt_one_iff F.hΔ_pos hp0).mpr hp
  rw [← exp_log h0]
  rw [← exp_natCast_mul, log_exp]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonpos_right hd (log_neg h0 h1).le])

/-- **Finite width-depth tradeoff.** Keep a single spare block in
the prefactor and the full exponential decay from the Peierls sum. -/
theorem totalFail_exp_le (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    (m W D : ℕ) (hd : δ * F.n m ≤ F.d m) :
    F.totalFail m W D p ≤ (W / F.R + F.n m) * D * F.coefficient p *
      exp (-(F.decay δ p * F.n m)) := by
  have hc := F.coefficient_pos hp0 hp
  have hr := F.hR_pos
  calc
    _ = (F.numBlocks m W : ℝ) * F.n m * D * F.coefficient p * peierlsRatio F.Δ p ^ F.d m := by
      unfold totalFail blockFail peierlsBlockFail coefficient
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ _ := by
      have := peierlsRatio_nonneg F.Δ p
      gcongr
      · exact F.packed_le _ _
      · exact F.ratio_pow_le hp0 hp _ hd
/-- A width scale absorbing the linear factor of `n` in the error
bound. The extra `2/a` ensures a strictly positive remaining exponent
even on a very narrow machine. -/
def widthScale (δ p : ℝ) (W : ℕ) : ℝ := W / F.R + 2 / F.decay δ p

theorem widthScale_pos (ha : 0 < F.decay δ p) (W : ℕ) : 0 < F.widthScale δ p W := by
  have := F.hR_pos
  unfold widthScale
  positivity

theorem exponent_pos (ha : 0 < F.decay δ p) (W : ℕ) :
    0 < F.decay δ p - (F.widthScale δ p W)⁻¹ := by
  have hp := F.widthScale_pos ha W
  apply sub_pos.mpr
  rw [← one_div, div_lt_iff₀ hp, widthScale, mul_add, mul_div_cancel₀ _ ha.ne']
  have := F.hR_pos
  linarith [show 0 ≤ F.decay δ p * (W / F.R) by positivity]

/-- Requested length before rounding to an available block. -/
def request (δ p : ℝ) (W D : ℕ) (ε : ℝ) : ℝ :=
  log (F.widthScale δ p W * (D + 1 : ℝ) * F.coefficient p / ε) /
    (F.decay δ p - (F.widthScale δ p W)⁻¹)

theorem absorbed_le (ha : 0 < F.decay δ p) (m W : ℕ) :
    W / F.R + (F.n m : ℝ) ≤ F.widthScale δ p W * exp ((F.widthScale δ p W)⁻¹ * F.n m) := by
  have hp := F.widthScale_pos ha W
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le)
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_one, widthScale]
  linarith [show 0 ≤ 2 / F.decay δ p by positivity]

/-- **Finite logarithmic sizing rule.** The width, depth and reciprocal
error budget enter only through a logarithm. -/
theorem totalFail_le_request (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    (m W D : ℕ) {ε : ℝ} (hε : 0 < ε) (hd : δ * F.n m ≤ F.d m)
    (hm : F.request δ p W D ε ≤ F.n m) : F.totalFail m W D p ≤ ε := by
  have ha := F.decay_pos hδ hp0 hp
  have hc := F.coefficient_pos hp0 hp
  have hb := F.widthScale_pos ha W
  have hR := F.hR_pos
  let P := F.widthScale δ p W
  let b := F.decay δ p - P⁻¹
  have h : log (P * (D + 1 : ℝ) * F.coefficient p / ε) ≤ F.n m * b :=
    (div_le_iff₀ (F.exponent_pos ha W)).mp hm
  have hq : 0 < P * (D + 1 : ℝ) * F.coefficient p / ε := by unfold P; positivity
  have ht := exp_le_exp.mpr h
  rw [exp_log hq, div_le_iff₀ hε] at ht
  refine (F.totalFail_exp_le hp0 hp m W D hd).trans ?_
  calc
    _ ≤ P * exp (P⁻¹ * F.n m) * (D + 1 : ℝ) * F.coefficient p *
        exp (-(F.decay δ p * F.n m)) := by
      have : 0 < P := hb
      gcongr
      · exact F.absorbed_le ha m W
      · linarith
    _ = P * (D + 1 : ℝ) * F.coefficient p / exp (F.n m * b) := by
      rw [div_eq_mul_inv, ← exp_neg, show -((F.n m : ℝ) * b) =
        P⁻¹ * F.n m + -(F.decay δ p * F.n m) by unfold b; ring, exp_add]
      ring
    _ ≤ ε := (div_le_iff₀ (exp_pos _)).mpr (by rwa [mul_comm ε])

/-- **Finite spatial cost** for every target, including sub-block
widths. The rounding penalty is additive, bounded by one block with
the family's jump factor. -/
theorem log_blocks (hδ : 0 < δ) (hd : ∀ m, δ * F.n m ≤ F.d m)
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ) (W D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, (F.n m : ℝ) ≤ max (F.n 0 : ℝ) (F.γ * F.request δ p W D ε) ∧
      F.totalFail m W D p ≤ ε ∧ ∀ κ : ℕ, (F.physQubits κ m W : ℝ) ≤
        κ * (W / F.R + max (F.n 0 : ℝ) (F.γ * F.request δ p W D ε)) := by
  obtain ⟨m,hm,hu⟩ := F.choose_length (F.request δ p W D ε)
  refine ⟨m,hu,F.totalFail_le_request hδ hp0 hp m W D hε (hd m) hm,fun κ => ?_⟩
  exact (F.phys_le_add κ m W).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hu _) (Nat.cast_nonneg _))

/-- At positive subthreshold noise, the same Peierls certificate
requires a logarithmic distance. This is a lower bound on the certificate,
not a claim about a decoder's actual failure probability. -/
theorem log_cost_le (hp0 : 0 < p) (hp : p < peierlsThreshold F.Δ)
    {m W D : ℕ} (hW : 0 < W) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε)
    (h : F.totalFail m W D p ≤ ε) :
    log ((W : ℝ) * D * F.coefficient p / ε) ≤ F.d m * -log (peierlsRatio F.Δ p) := by
  have hr := peierlsRatio_pos F.hΔ_pos hp0
  have hc := F.coefficient_pos hp0.le hp
  have he : (W : ℝ) * D * F.coefficient p * peierlsRatio F.Δ p ^ F.d m ≤ ε := by
    refine le_trans ?_ h
    calc
      _ ≤ (F.numBlocks m W : ℝ) * F.n m * D * F.coefficient p * peierlsRatio F.Δ p ^ F.d m := by
        gcongr
        exact F.covers _ _
      _ = _ := by
        unfold totalFail blockFail peierlsBlockFail coefficient
        simp only [div_eq_mul_inv, mul_inv]
        ring
  have ht := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_pow] at ht
  rw [log_div (by positivity) hε.ne']
  linarith only [ht]

/-- The sufficient length before rounding has the exact leading
coefficient `1 / (δ log(1/r))` for positive noise. Depth and accuracy
can vary simultaneously and need not be polynomial. -/
theorem request_limit (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    (D : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ W, 0 < ε W) (hε' : ∀ W, ε W ≤ 1) :
    Tendsto (fun W : ℕ => F.request δ p W (D W) (ε W) /
      log ((W : ℝ) * (D W + 1 : ℝ) / ε W)) atTop (nhds (1 / F.decay δ p)) := by
  have ha := F.decay_pos hδ hp0 hp
  have hc := F.coefficient_pos hp0 hp
  have hR := F.hR_pos
  let V (W : ℕ) := (W : ℝ) * (D W + 1 : ℝ) / ε W
  have hV : Tendsto V atTop atTop := by
    refine tendsto_atTop_mono (fun W => ?_) tendsto_natCast_atTop_atTop
    unfold V
    apply (le_div_iff₀ (hε W)).mpr
    exact mul_le_mul_of_nonneg_left ((hε' W).trans (by simp)) (Nat.cast_nonneg _)
  have hL := tendsto_log_atTop.comp hV
  have hP : Tendsto (F.widthScale δ p) atTop atTop := by
    refine tendsto_atTop_mono (fun W => ?_) (tendsto_natCast_atTop_atTop.atTop_div_const hR)
    exact le_add_of_nonneg_right (by positivity : 0 ≤ 2 / F.decay δ p)
  have hQ : Tendsto (fun W : ℕ => F.widthScale δ p W / W) atTop (nhds (1 / F.R)) := by
    have h := (tendsto_const_nhds (x := 2 / F.decay δ p)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' := (tendsto_const_nhds (x := 1 / F.R)).add h
    rw [add_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with W hW
    have hn : 0 < (W : ℝ) := by exact_mod_cast hW
    unfold widthScale
    rw [add_div]
    field_simp
  have hsmall := ((hQ.mul_const (F.coefficient p)).log (by positivity)).div_atTop hL
  have hnum := (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
  have hden := (tendsto_const_nhds (x := F.decay δ p)).sub hP.inv_tendsto_atTop
  rw [add_zero] at hnum
  rw [sub_zero] at hden
  refine (hnum.div hden ha.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0, hV.eventually (eventually_gt_atTop 1)] with W hW hv
  have hn : 0 < (W : ℝ) := by exact_mod_cast hW
  have he := hε W
  have hv0 := log_pos hv
  have hq := F.widthScale_pos ha W
  have hb := F.exponent_pos ha W
  have ht : F.widthScale δ p W * (D W + 1 : ℝ) * F.coefficient p / ε W =
      V W * (F.widthScale δ p W / W * F.coefficient p) := by
    unfold V
    field_simp
  change (1 + log (F.widthScale δ p W / W * F.coefficient p) / log (V W)) /
    (F.decay δ p - (F.widthScale δ p W)⁻¹) = F.request δ p W (D W) (ε W) / log (V W)
  rw [request, ht, log_mul (by linarith : V W ≠ 0) (by positivity)]
  field_simp

/-- The prefactor `C W` fits any fixed positive exponent budget after
an explicit initial width. -/
theorem linear_le_exp {W C s : ℝ} (hW : 0 ≤ W) (hs : 0 < s) (hw : 2 * C / s ^ 2 ≤ W) :
    C * W ≤ exp (s * W) := by
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hw) hW
  have hu := mul_nonneg hs.le hW
  nlinarith [quadratic_le_exp_of_nonneg hu]

/-- **Simultaneous exponential depth and accuracy** for every split
of the exponent below `t δ log(1/r)`. The width threshold has no
dependence on the depth or the ancilla multiplier. -/
theorem exponential (hδ : 0 < δ) (hd : ∀ m, δ * F.n m ≤ F.d m)
    (hp0 : 0 ≤ p) (hp : p < peierlsThreshold F.Δ)
    {t b u : ℝ} (ht : 0 < t) (hbu : b + u < F.decay δ p * t) :
    ∀ᶠ W : ℕ in atTop, ∃ m, (F.n m : ℝ) ≤ F.γ * t * W ∧
      (∀ κ : ℕ, (F.physQubits κ m W : ℝ) ≤ κ * ((1 / F.R + F.γ * t) * W)) ∧
      ∀ D : ℕ, (D : ℝ) ≤ exp (b * W) → F.totalFail m W D p ≤ exp (-(u * W)) := by
  have ha := F.decay_pos hδ hp0 hp
  have hc := F.coefficient_pos hp0 hp
  have hR := F.hR_pos
  have hg : 0 < F.γ := lt_of_lt_of_le zero_lt_one F.hγ_ge
  let C := (1 / F.R + F.γ * t) * F.coefficient p
  let s := F.decay δ p * t - (b + u)
  have hs : 0 < s := sub_pos.mpr hbu
  have hn : Tendsto (fun W : ℕ => (W : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(hn.const_mul_atTop (mul_pos hg ht)).eventually (eventually_ge_atTop (F.n 0 : ℝ)),
    hn.eventually (eventually_ge_atTop (2 * C / s ^ 2))] with W hW hw
  obtain ⟨m,hm,hu⟩ := F.choose_length (t * W)
  rw [← mul_assoc, max_eq_right hW] at hu
  have hpack : W / F.R + (F.n m : ℝ) ≤ (1 / F.R + F.γ * t) * W := by
    rw [add_mul, one_div, inv_mul_eq_div]
    exact add_le_add_right hu _
  refine ⟨m,hu,fun κ => (F.phys_le_add _ _ _).trans
    (mul_le_mul_of_nonneg_left hpack (Nat.cast_nonneg _)),fun D hD => ?_⟩
  refine (F.totalFail_exp_le hp0 hp m W D (hd m)).trans ?_
  calc
    _ ≤ (1 / F.R + F.γ * t) * W * exp (b * W) * F.coefficient p *
        exp (-(F.decay δ p * (t * W))) := by gcongr
    _ = C * W * exp (b * W) * exp (-(F.decay δ p * (t * W))) := by unfold C; ring
    _ ≤ exp (s * W) * exp (b * W) * exp (-(F.decay δ p * (t * W))) := by
      have := linear_le_exp (Nat.cast_nonneg W) hs hw
      gcongr
    _ = exp (-(u * W)) := by rw [← exp_add, ← exp_add]; unfold s; congr 1; ring


end

end ConstantOverhead.GoodLDPCFamily
