/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Certificate

/-!
# The constant-overhead tower of quantum Hamming codes

The concatenation of Yamasaki–Koashi (arXiv:2207.08826v3, Section `sec:constant_overhead`): the
level `l ≥ 1` of the tower encodes registers of `K_{l+2} = 2^{l+2} - 1 - 2 (l + 2)` logical
qubits into blocks of the quantum Hamming code `Q_{l+2}` of `N_{l+2} = 2^{l+2} - 1` qubits
(`r_l = l + 2`). From certificates of the register gadgets of the levels for `t = 1`
(`RGadgets.RCertificateT`) with exRec sizes `A(l) ≤ a 2^{b r_l}`, the tower

* has the accuracy `|C₀| (2^{2 α} p)^{2^L} / 2^{α (L + 2)}` at level `L` with
  `α = 6 (log₂ a + b)` (`Hamming.totalVariationDistance_out_ideal_le`);
* has the threshold `2^{-2 α}`: below it, every target accuracy is reached at a finite level,
  uniformly in the logical circuits of bounded size (`Hamming.exists_level`);
* uses a constant number of physical data qubits per logical qubit
  (`Hamming.exists_card_data_le`).

**Scope restriction (Hamming gadgets as hypotheses):** the register gadgets of `Q_{l+2}`, their
certificates and the bound on their exRecs are hypotheses of the statements; the certificates
carry the noiseless simulation of a register as a field (`RGadgets.RCertificateT`). Documented
in `docs/paper-gaps/yamasaki_koashi_registers.tex`.

## Main statements

* `FTQCLean.Tower.Hamming.totalVariationDistance_out_ideal_le`: the accuracy at level `L`.
* `FTQCLean.Tower.Hamming.exists_level`: the threshold `2^{-2 α}`.
* `FTQCLean.Tower.Hamming.exists_card_data_le`: constant data-qubit overhead.
-/

open Finset ConcatRate

namespace FTQCLean.Tower.Hamming

/-- The exponent `α = 6 (log₂ a + b)` of the exRec constants `C(A(l), 2) ≤ 2^{α l}` from exRec
sizes `A(l) ≤ a 2^{b r_l}` with `r_l = l + 2` (Yamasaki–Koashi, arXiv:2207.08826v3,
`A(l) ≤ 2^{α l}`). -/
noncomputable def alpha (a b : ℝ) : ℝ := 6 * (Real.logb 2 a + b)

theorem alpha_nonneg {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) : 0 ≤ alpha a b :=
  mul_nonneg (by norm_num) (add_nonneg (Real.logb_nonneg one_lt_two ha) hb)

/-- The logical qubits of a block of the level `l`: the `K_{l+2}` logical qubits of `Q_{l+2}`. -/
abbrev Logical (l : ℕ) : Type := Fin (hammingK (l + 2))

variable {G : ∀ l, RGadgets (Logical l)} {a b : ℝ}

/-- **The exRec constants of the Hamming tower** (Yamasaki–Koashi, arXiv:2207.08826v3,
`A(l) ≤ 2^{α l}`): exRec sizes `A(l) ≤ a 2^{b r_l}` with `r_l = l + 2` give
`C(A(l), 2) ≤ 2^{α l}` at every level `l ≥ 1`. -/
theorem choose_two_le (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ l, ((G (l + 1)).toGadgets.exRecBound : ℝ) ≤ a * (2 : ℝ) ^ (b * ((l + 1 : ℕ) + 2)))
    (l : ℕ) :
    ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (alpha a b * (l + 1 : ℕ)) :=
  choose_two_le_two_rpow_of_le_mul_two_rpow ha hb (Nat.le_add_left 1 l) (hA l)

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The accuracy of the Hamming tower** (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem
`general_logical_error_rate` for `t = 1`, eqs. `bound` and `p_L`, with `r_l = l + 2`): from
certificates of the register gadgets of `Q_{l+2}` for `t = 1` with exRec sizes
`A(l) ≤ a 2^{b (l + 2)}`, the level-`L` compilation of a well-formed register circuit `C₀` under
adversarial noise of rate at most `p` is within `|C₀| (2^{2 α} p)^{2^L} / 2^{α (L + 2)}` of the
ideal output law, `α = 6 (log₂ a + b)`. -/
theorem totalVariationDistance_out_ideal_le (Γ : ∀ l, (G (l + 1)).RCertificateT 1) (ha : 1 ≤ a)
    (hb : 0 ≤ b)
    (hA : ∀ l, ((G (l + 1)).toGadgets.exRecBound : ℝ) ≤ a * (2 : ℝ) ^ (b * ((l + 1 : ℕ) + 2)))
    (L : ℕ) (C₀ : RCirc (Lanes Logical L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * alpha a b) * p) ^ 2 ^ L /
        (2 : ℝ) ^ (alpha a b * (L + 2 : ℕ))) :=
  RGadgets.RCertificateT.totalVariationDistance_out_ideal_le Γ (choose_two_le ha hb hA) L C₀
    hC₀ hp ν hν

/-- **The threshold of the Hamming tower** (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem
`general_logical_error_rate` and the threshold `p_th = 2^{-2 α}`): under the hypotheses of
`Hamming.totalVariationDistance_out_ideal_le`, for every rate `p < 2^{-2 α}`, every bound `T` on
the size of the logical circuit and every target accuracy `ε > 0`, there is a level `L₀` from
which every compiled well-formed register circuit of size at most `T` is `ε`-accurate. -/
theorem exists_level (Γ : ∀ l, (G (l + 1)).RCertificateT 1) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ l, ((G (l + 1)).toGadgets.exRecBound : ℝ) ≤ a * (2 : ℝ) ^ (b * ((l + 1 : ℕ) + 2)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * alpha a b))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes Logical L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε :=
  exists_level_reg_of_le_two_rpow (fun l => (Γ l).isLaneFT) (alpha_nonneg ha hb)
    (choose_two_le ha hb hA) hp hpth T hε

omit [Fintype Out] [DecidableEq Out] in
/-- **Constant data-qubit overhead of the Hamming tower** (Yamasaki–Koashi, arXiv:2207.08826v3,
eq. `space_overhead`, the data part; Theorem `general_rate`): if the blocks of the level `l ≥ 1`
have `N_{l+2}` qubits, there is one constant `c > 0`, the infinite product
`∏_{l ≥ 1} K_{l+2} / N_{l+2}`, such that for every level `L` and every logical register circuit
`C`, `c` times the number of physical data qubits of its registers is at most the number of
logical qubits they carry. -/
theorem exists_card_data_le
    (hB : ∀ l, Fintype.card (G (l + 1)).toGadgets.B = hammingN (l + 1 + 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) (C : RCirc (Lanes Logical L) Out),
      c * Fintype.card (C.Q × DataIdx G L) ≤ Fintype.card (C.Q × Lanes Logical L) :=
  card_data_le_mul_card_lanes_hamming G hB fun _ => Fintype.card_fin _

end FTQCLean.Tower.Hamming
