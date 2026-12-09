/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.TableauTower
import FTQCLean.FT.Tower.Register.CSS

/-!
# The Hamming tower from register gadgets of CSS codes

The threshold of the constant-overhead tower of quantum Hamming codes
(`Hamming.exists_level_of_tableau`) for register gadgets of self-dual CSS codes
(`CSS.rgadgets`): the frame fields of the certificates are proved generically
(`CSS.rcertificate`), and the bound `A(l) ≤ a 2^{b r_l}` on the exRecs follows from bounds on the
code-specific fragments (`CSS.exRecBound_le_mul_two_pow`), with the explicit constant
`a = 4 + 6 c` for preparation and error-correction fragments of at most `c 2^{b r_l}` locations,
blocks of at most `2^{r_l}` qubits and the transversal phase gate `S ^ m` with `m ≤ 3`.

**Scope restriction (Hamming gadgets as hypotheses):** the code-specific checks of the register
gadgets of `Q_{l+2}` (`CSS.RChecks`), the certificates of their fault-free fragments on the
`K_{l+2}` logical qubits (`RGadgets.RTableauCert0`) and the size bounds of their preparation and
error-correction fragments are hypotheses; no instance is constructed. Documented in
`docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, Section `sec:constant_overhead`, Theorem
`general_logical_error_rate`, eqs. `bound`, `p_th` and `p_L`, with `r_l = l + 2`.

## Main statements

* `FTQCLean.Tower.Hamming.exRecBound_le_of_css`: the exRec bound with explicit constants.
* `FTQCLean.Tower.Hamming.exists_level_of_css`: the threshold `2^{-2 α}`,
  `α = 6 (log₂ (4 + 6 c) + b)`.
-/

open Finset

namespace FTQCLean.Tower.Hamming

/-- **The exRec bound of the Hamming tower from CSS register gadgets** (Yamasaki–Koashi,
arXiv:2207.08826v3, `A(l) ≤ 2^{α l}`): blocks of at most `2^{l+3}` qubits, the phase gate `S ^ m`
with `m ≤ 3`, and preparation and error-correction fragments of at most `c 2^{b (l + 3)}`
locations give `A(l + 1) ≤ (4 + 6 c) 2^{b ((l + 1) + 2)}`. -/
theorem exRecBound_le_of_css {D : CSS.Data} {l b c : ℕ} (hb : 1 ≤ b)
    (hB : Fintype.card D.B ≤ 2 ^ (l + 3)) (hs : D.sPow ≤ 3)
    (h0 : Fintype.card D.prepZero.Loc ≤ c * 2 ^ (b * (l + 3)))
    (hP : Fintype.card D.prepPlus.Loc ≤ c * 2 ^ (b * (l + 3)))
    (hE : Fintype.card D.ec.Loc ≤ c * 2 ^ (b * (l + 3))) :
    ((CSS.gadgets D).exRecBound : ℝ) ≤
      (4 + 6 * c : ℝ) * (2 : ℝ) ^ ((b : ℝ) * ((l + 1 : ℕ) + 2)) := by
  have h := CSS.exRecBound_le_mul_two_pow D hb hB hs h0 hP hE
  have hexp : (b : ℝ) * ((l + 1 : ℕ) + 2) = ((b * (l + 3) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_natCast]
  exact_mod_cast h

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold of the Hamming tower from register gadgets of CSS codes**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` and the threshold
`p_th = 2^{-2 α}` with `α = 6 (log₂ (4 + 6 c) + b)`): for self-dual CSS codes `C (l + 1)` on
blocks of at most `2^{l+3}` qubits carrying the `K_{l+3}` logical qubits of the level `l + 1`,
with code-specific checks `X l`, certificates `Θ l` of the fault-free fragments whose
detector-consistent records have trivial syndromes, phase gates `S ^ m` with `m ≤ 3`, and
preparation and error-correction fragments of at most `c 2^{b (l + 3)}` locations (`1 ≤ b`),
every target accuracy is reached at a finite level below the threshold, uniformly in the
well-formed register circuits of bounded size.

**Scope restriction:** the hypotheses on the codes and fragments are not discharged for `Q_r`. -/
theorem exists_level_of_css {D : ℕ → CSS.Data} {C : ∀ l, CSSCode (D l).B}
    (hC : ∀ l, (C l).IsSelfDual) (X : ∀ l, CSS.RChecks (D (l + 1)) (C (l + 1)) (Logical (l + 1)))
    (Θ : ∀ l, (X l).G.RTableauCert0) (hR : ∀ l k, (Θ l).R k ⊆ (X l).R k)
    (hRec : ∀ l, (Θ l).Rec ⊆ (X l).Rec) {G : ∀ l, RGadgets (Logical l)}
    (hG : ∀ l, G (l + 1) = (X l).G) {b c : ℕ} (hb : 1 ≤ b)
    (hB : ∀ l, Fintype.card (D (l + 1)).B ≤ 2 ^ (l + 3)) (hs : ∀ l, (D (l + 1)).sPow ≤ 3)
    (h0 : ∀ l, Fintype.card (D (l + 1)).prepZero.Loc ≤ c * 2 ^ (b * (l + 3)))
    (hP : ∀ l, Fintype.card (D (l + 1)).prepPlus.Loc ≤ c * 2 ^ (b * (l + 3)))
    (hE : ∀ l, Fintype.card (D (l + 1)).ec.Loc ≤ c * 2 ^ (b * (l + 3)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * alpha (4 + 6 * c) b))) (T : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes Logical L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε := by
  refine exists_level_of_tableau
    (fun l => (hG l) ▸ CSS.rcertificate (hC (l + 1)) (X l) (Θ l) (hR l) (hRec l))
    (by have : (0 : ℝ) ≤ c := Nat.cast_nonneg c; linarith) (Nat.cast_nonneg b) (fun l => ?_) hp
    hpth T hε
  rw [hG l]
  exact exRecBound_le_of_css hb (hB l) (hs l) (h0 l) (hP l) (hE l)

end FTQCLean.Tower.Hamming
