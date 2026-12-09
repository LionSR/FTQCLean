/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.LogicalTower
import FTQCLean.FT.Tower.Register.TableauCertificate

/-!
# The Hamming tower from tableau certificates of register gadgets

The accuracy and the threshold of the constant-overhead tower of quantum Hamming codes
(`Hamming.totalVariationDistance_out_ideal_le_of_logical`, `Hamming.exists_level_of_logical`)
with the certificates of logical register gadgets of the levels replaced by tableau certificates
(`RGadgets.RTableauCertT`): the logical register gadgets and the support of their junk states
are derived from certificates of the single fragments at frame `0`
(`RGadgets.RTableauCert0.isLogical`, `RGadgets.RTableauCert0.supportedIn_of`). A block of the
level `l ≥ 1` carries `K_{l+2} ≥ 1` logical qubits (`Hamming.hammingK_pos`), so the frame laws
follow from tracking on every lane.

**Scope restriction (Hamming gadgets as hypotheses):** the register gadgets of `Q_{l+2}`, their
tableau certificates and the bound on their exRecs remain hypotheses; no gadget set of `Q_r`
with `K_r > 1` is constructed. Documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, Section `sec:constant_overhead`, Theorem
`general_logical_error_rate`, eqs. `bound`, `p_th` and `p_L`, with `r_l = l + 2`.

## Main statements

* `FTQCLean.Tower.Hamming.totalVariationDistance_out_ideal_le_of_tableau`: the accuracy.
* `FTQCLean.Tower.Hamming.exists_level_of_tableau`: the threshold `2^{-2 α}`.
-/

open Finset

namespace FTQCLean.Tower.Hamming

/-- **A block of the level `l ≥ 1` carries a logical qubit**: `K_{l+3} = 2^{l+3} - 1 - 2 (l + 3)`
is positive (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `K_r`, `r ≥ 3`). -/
theorem hammingK_pos (l : ℕ) : 0 < ConcatRate.hammingK (l + 1 + 2) := by
  have h := ConcatRate.two_mul_add_one_lt_two_pow (r := l + 1 + 2) (by omega)
  unfold ConcatRate.hammingK
  omega

instance (l : ℕ) : Nonempty (Logical (l + 1)) := ⟨⟨0, hammingK_pos l⟩⟩

variable {G : ∀ l, RGadgets (Logical l)} {a b : ℝ} {Out : Type} [Fintype Out] [DecidableEq Out]
  {I : Type*} [Fintype I]

/-- **The accuracy of the Hamming tower from tableau certificates of register gadgets**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eqs.
`bound` and `p_L`, with `r_l = l + 2`): `Hamming.totalVariationDistance_out_ideal_le_of_logical`
with the logical register gadgets derived from certificates of the fragments at frame `0`. -/
theorem totalVariationDistance_out_ideal_le_of_tableau (Γ : ∀ l, (G (l + 1)).RTableauCertT 1)
    (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ l, ((G (l + 1)).toGadgets.exRecBound : ℝ) ≤ a * (2 : ℝ) ^ (b * ((l + 1 : ℕ) + 2)))
    (L : ℕ) (C₀ : RCirc (Lanes Logical L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * alpha a b) * p) ^ 2 ^ L /
        (2 : ℝ) ^ (alpha a b * (L + 2 : ℕ))) :=
  totalVariationDistance_out_ideal_le_of_logical (fun l => (Γ l).toRLogicalCertT) ha hb hA L C₀
    hC₀ hp ν hν

/-- **The threshold of the Hamming tower from tableau certificates of register gadgets**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` and the threshold
`p_th = 2^{-2 α}`, `α = 6 (log₂ a + b)`): `Hamming.exists_level_of_logical` with the logical
register gadgets derived from certificates of the fragments at frame `0`. -/
theorem exists_level_of_tableau (Γ : ∀ l, (G (l + 1)).RTableauCertT 1) (ha : 1 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ l, ((G (l + 1)).toGadgets.exRecBound : ℝ) ≤ a * (2 : ℝ) ^ (b * ((l + 1 : ℕ) + 2)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * alpha a b))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes Logical L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε :=
  exists_level_of_logical (fun l => (Γ l).toRLogicalCertT) ha hb hA hp hpth T hε

end FTQCLean.Tower.Hamming
