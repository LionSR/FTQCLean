/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Tower
import FTQCLean.FT.Tower.Register.NoiselessCertificate

/-!
# The Hamming tower from certificates of logical register gadgets

The accuracy and the threshold of the constant-overhead tower of quantum Hamming codes
(`Hamming.totalVariationDistance_out_ideal_le`, `Hamming.exists_level`) with the register
certificates of the levels replaced by certificates of logical register gadgets
(`RGadgets.RLogicalCertT`): the noiseless simulation of the registers of `K_{l+2}` logical qubits
and the records condition are no longer hypotheses, being derived from identities of the single
fragments (`RGadgets.IsLogical.law`, `RGadgets.IsLogical.SupportedIn.recordsIdeal`).

**Scope restriction (Hamming gadgets as hypotheses):** the register gadgets of `Q_{l+2}`, their
certificates and the bound on their exRecs remain hypotheses. Documented in
`docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, Section `sec:constant_overhead`, Theorem
`general_logical_error_rate`, eqs. `bound`, `p_th` and `p_L`, with `r_l = l + 2`.

## Main statements

* `FTQCLean.Tower.Hamming.totalVariationDistance_out_ideal_le_of_logical`: the accuracy.
* `FTQCLean.Tower.Hamming.exists_level_of_logical`: the threshold `2^{-2 α}`.
-/

open Finset

namespace FTQCLean.Tower.Hamming

variable {G : ∀ l, RGadgets (Logical l)} {a b : ℝ} {Out : Type} [Fintype Out] [DecidableEq Out]
  {I : Type*} [Fintype I]

/-- **The accuracy of the Hamming tower from certificates of logical register gadgets**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eqs.
`bound` and `p_L`, with `r_l = l + 2`): `Hamming.totalVariationDistance_out_ideal_le` with the
noiseless simulation of the registers derived. -/
theorem totalVariationDistance_out_ideal_le_of_logical (Γ : ∀ l, (G (l + 1)).RLogicalCertT 1)
    (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ l, ((G (l + 1)).toGadgets.exRecBound : ℝ) ≤ a * (2 : ℝ) ^ (b * ((l + 1 : ℕ) + 2)))
    (L : ℕ) (C₀ : RCirc (Lanes Logical L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * alpha a b) * p) ^ 2 ^ L /
        (2 : ℝ) ^ (alpha a b * (L + 2 : ℕ))) :=
  totalVariationDistance_out_ideal_le (fun l => (Γ l).toRCertificateT) ha hb hA L C₀ hC₀ hp ν hν

/-- **The threshold of the Hamming tower from certificates of logical register gadgets**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` and the threshold
`p_th = 2^{-2 α}`, `α = 6 (log₂ a + b)`): `Hamming.exists_level` with the noiseless simulation
of the registers derived. -/
theorem exists_level_of_logical (Γ : ∀ l, (G (l + 1)).RLogicalCertT 1) (ha : 1 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ l, ((G (l + 1)).toGadgets.exRecBound : ℝ) ≤ a * (2 : ℝ) ^ (b * ((l + 1 : ℕ) + 2)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * alpha a b))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes Logical L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε :=
  exists_level (fun l => (Γ l).toRCertificateT) ha hb hA hp hpth T hε

end FTQCLean.Tower.Hamming
