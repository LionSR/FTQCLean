/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.LogBlockSizing
import FTQCLean.FT.ConstantOverhead.QuantumTanner.Unconditional

/-!
# Logarithmic blocks and exponential depth with quantum Tanner codes

A finite rule including the last partial block and an exponential
depth guarantee for every fixed positive space slack. The circuit
noise model, including hooks and both CSS sectors, is the one in
`CSSLDPCFamily.css_constant_overhead_threshold`.
-/

open ConstantOverhead ConstantOverheadCircuit ConstantOverheadCSS Filter

namespace ConstantOverheadCSS.CSSLDPCFamily

variable (F : CSSLDPCFamily)

/-- The composable TV guarantee for the two-sector noisy circuits.
The protocol must agree with the ideal law off the bad events. The
quantifiers allow arbitrary Pauli labels conditional on the faulty set. -/
def TVGuarantee (T S m W D : ℕ) (p ε : ℝ) : Prop :=
  ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S) {Out : Type} [Fintype Out]
    (runComposed : Finset (Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
      Bit (F.Q m) (F.Cp m) T ⊕ Bit (F.Q m) (F.Cb m) T) → ComposableFT.OptionOutLaw Out)
    (ideal : Out → ℝ),
    (∀ E, (∀ k : Fin ((F.spacetimeFamily T).numBlocks m W * D),
        ((F.spacetimeFamily T).blockBad m).Avoiding (ComposableFT.restrictStage k E)) →
      runComposed E = ComposableFT.liftIdeal ideal) →
    (∀ E, IsProbDist (runComposed E)) → IsProbDist ideal →
    ∀ {w : Finset (Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
        CSSLoc (F.Q m) (F.Cp m) (F.Cb m) S T) → ℝ},
      IsLocalStochastic w (fun _ => p) →
    ∀ {κ' : Finset (Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
        CSSLoc (F.Q m) (F.Cp m) (F.Cb m) S T) →
        ((Σ _ : Fin ((F.spacetimeFamily T).numBlocks m W * D),
          CSSLoc (F.Q m) (F.Cp m) (F.Cb m) S T) → Pauli2) → ℝ},
      (∀ ω x, 0 ≤ κ' ω x) → (∀ ω, ∑ x, κ' ω x = 1) →
      ComposableFT.tvDist
        (ComposableFT.mixedLaw
          (inducedWeight w κ' (cssStageBits (F.Pp m).H τp (F.Pb m).H τb)) runComposed)
        (ComposableFT.liftIdeal ideal) ≤ ε

theorem tv_of_totalFail {T S m W D : ℕ} {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp : p < F.cssThreshold S)
    (hf : (F.spacetimeFamily T).totalFail m W D (spRate (secK F.r F.c S) (2 * secM F.r F.c) p)
      ≤ ε) : F.TVGuarantee T S m W D p ε := by
  obtain ⟨hlt,hK⟩ := F.spRate_lt_of_lt_cssThreshold hp0 hp
  have hq := spRate_nonneg (secK F.r F.c S) (2 * secM F.r F.c) hp0
  intro τp τb Out _ run ideal hstages hrun hideal w hw labels h0 h1
  have hLS := isLocalStochastic_cssStageBits (N := (F.spacetimeFamily T).numBlocks m W * D)
    (F.hrowp m) (F.hcolp m) (F.hrowb m) (F.hcolb m) τp τb hw h0 h1 hp0 hK
  exact ((F.spacetimeFamily T).multiBlock_faultTolerant_tv_le m W D hstages hrun hideal
    hLS hq hlt).2.trans hf

end ConstantOverheadCSS.CSSLDPCFamily

namespace QuantumTanner.RatioFamily

variable {R p ε : ℝ} (F : RatioFamily R)

/-- The required block size as a function of logical width, depth and
accuracy, including the factor 512 for gaps between available lengths. -/
noncomputable def blockCap (T S W D : ℕ) (p ε : ℝ) : ℝ :=
  max (F.n 0 : ℝ) (512 *
    (F.css.spacetimeFamily T).request F.relative (F.effective S p) W D ε)

theorem effective_nonneg (S : ℕ) (hp0 : 0 ≤ p) : 0 ≤ F.effective S p :=
  spRate_nonneg _ _ hp0

theorem subthreshold {S : ℕ} (hp0 : 0 ≤ p) (hp : p < F.css.cssThreshold S) :
    F.effective S p < peierlsThreshold F.css.cssΔ :=
  (F.css.spRate_lt_of_lt_cssThreshold hp0 hp).1

/-- **Logarithmic blocks, finite widths.** One family works for all
widths, depths and targets. The cap is logarithmic in `W (D+1)/ε`
once the width grows and the circuit parameters are fixed. -/
theorem sizing (T S W D : ℕ) (hp0 : 0 ≤ p) (hp : p < F.css.cssThreshold S) (hε : 0 < ε) :
    ∃ m, (F.n m : ℝ) ≤ F.blockCap T S W D p ε ∧
      (∀ κ : ℕ, ((F.css.spacetimeFamily T).physQubits κ m W : ℝ) ≤
        κ * (W / R + F.blockCap T S W D p ε)) ∧ F.css.TVGuarantee T S m W D p ε := by
  obtain ⟨m,hm,hf,hs⟩ := (F.css.spacetimeFamily T).log_blocks F.relative_pos
    F.linear (F.effective_nonneg S hp0) (F.subthreshold hp0 hp) W D hε
  exact ⟨m,hm,hs,F.css.tv_of_totalFail hp0 hp hf⟩

/-- The cap divided by the log volume, including the factor for
rounding to this specific family. -/
theorem cap_limit (T S : ℕ) (hp0 : 0 ≤ p) (hp : p < F.css.cssThreshold S)
    (D : ℕ → ℕ) (e : ℕ → ℝ) (he : ∀ W, 0 < e W) (he' : ∀ W, e W ≤ 1) :
    Tendsto (fun W : ℕ => F.blockCap T S W (D W) p (e W) /
      Real.log ((W : ℝ) * (D W + 1 : ℝ) / e W)) atTop
      (nhds (512 / (F.css.spacetimeFamily T).decay F.relative (F.effective S p))) := by
  let L (W : ℕ) := Real.log ((W : ℝ) * (D W + 1 : ℝ) / e W)
  have hl : Tendsto L atTop atTop := by
    refine Real.tendsto_log_atTop.comp
      (f := fun W : ℕ => (W : ℝ) * (D W + 1 : ℝ) / e W) ?_
    refine tendsto_atTop_mono (fun W => ?_) tendsto_natCast_atTop_atTop
    apply (le_div_iff₀ (he W)).mpr
    exact mul_le_mul_of_nonneg_left ((he' W).trans (by simp)) (Nat.cast_nonneg _)
  have h₁ := (tendsto_const_nhds (x := (F.n 0 : ℝ))).div_atTop hl
  have h₂ := ((F.css.spacetimeFamily T).request_limit F.relative_pos
    (F.effective_nonneg S hp0) (F.subthreshold hp0 hp) D e he he').const_mul (512 : ℝ)
  have hd := (F.css.spacetimeFamily T).decay_pos F.relative_pos (F.effective_nonneg S hp0)
    (F.subthreshold hp0 hp)
  have h := h₁.max h₂
  rw [max_eq_right (by positivity), ← mul_div_assoc, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually (eventually_ge_atTop (0 : ℝ))] with W hW
  rw [blockCap, ← max_div_div_right hW, mul_div_assoc 512]

/-- **Near-unit data space, exponential depth and exponentially small
error at once.** For every fixed `η∈(0,1]` a family exists, with no
graph input. Below its positive circuit threshold, for large enough
width the space bound is `(1+η) κ W`. The same block works for every
depth up to `exp(a W)` with TV error at most `exp(-a W)`.
The ancilla multiplier `κ` is the one in Gottesman's architecture. -/
theorem exponential_depth {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ (R : ℝ) (F : RatioFamily R), (1 / R = 1 + η / 2) ∧
      ∀ S : ℕ, 0 < F.css.cssThreshold S ∧
        ∀ (T : ℕ) (p : ℝ), 0 ≤ p → p < F.css.cssThreshold S →
          ∃ a : ℝ, 0 < a ∧ ∀ᶠ W : ℕ in atTop, ∃ m, F.logical m ≤ W ∧
            (∀ κ : ℕ, ((F.css.spacetimeFamily T).physQubits κ m W : ℝ) ≤
              (1 + η) * κ * W) ∧
            ∀ D : ℕ, (D : ℝ) ≤ Real.exp (a * W) →
              F.css.TVGuarantee T S m W D p (Real.exp (-(a * W))) := by
  let R := 1 / (1 + η / 2)
  have hR : 0 < R := by unfold R; positivity
  have hR' : R < 1 := by unfold R; rw [div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨F⟩ := exists_family hR hR'
  have he : 1 / R = 1 + η / 2 := one_div_one_div _
  refine ⟨R,F,he,fun S => ⟨F.css.cssThreshold_pos S,?_⟩⟩
  intro T p hp0 hp
  let G := F.css.spacetimeFamily T
  let t := η / 1024
  let a := G.decay F.relative (F.effective S p) * t / 3
  have ht : 0 < t := by unfold t; positivity
  have hd := G.decay_pos F.relative_pos (F.effective_nonneg S hp0) (F.subthreshold hp0 hp)
  have ha : 0 < a := by unfold a; positivity
  have hl : a + a < G.decay F.relative (F.effective S p) * t := by unfold a at *; linarith
  have hj : G.γ * t = η / 2 := by change 512 * (η / 1024) = _; ring
  refine ⟨a,ha,?_⟩
  filter_upwards [G.exponential F.relative_pos F.linear (F.effective_nonneg S hp0)
    (F.subthreshold hp0 hp) ht hl] with W hW
  obtain ⟨m,hm,hs,hf⟩ := hW
  rw [hj] at hm hs
  refine ⟨m,(F.logical_le m).trans ?_,fun κ => (hs κ).trans_eq ?_,fun D hD =>
    F.css.tv_of_totalFail hp0 hp (hf D hD)⟩
  · have hu : (G.n m : ℝ) ≤ W := hm.trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
    exact_mod_cast hu
  · rw [show 1 / G.R = 1 + η / 2 from he]
    ring

end QuantumTanner.RatioFamily
