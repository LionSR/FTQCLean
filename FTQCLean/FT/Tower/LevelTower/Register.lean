/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LevelTower
import FTQCLean.FT.Tower.Register.Tower

/-!
# The register tower with bounded exRec constants

The register tower `regLevelCompile G L` of `FTQCLean.FT.Tower.Register.Tower` compiles a level-`L`
register circuit, whose registers carry the lanes `Lanes μ L = μ L × ⋯ × μ 1`, down to the
physical level. The compile map of each level changes the lane type (`RGadgets.compile` sends
register circuits with lanes `μ × κ` to register circuits with lanes `κ`), so the tower is not
the iterate of one endomorphism, and the threshold statements of
`FTQCLean.FT.Tower.Register.Tower` are stated uniformly in the logical circuits of bounded size.
This file adds the case of **bounded constants** `c_l ≤ c`, which covers a fixed code at every
level (Gottesman, Theorem 10.4; Yamasaki–Koashi, arXiv:2207.08826v3, eq. `bound` with
`A(l) = A` constant): the rates are `levelRate (fun _ => c) p L = (c p)^{2^L} / c`
(`levelRate_const`), so the accuracy is `|C₀| (c p)^{2^L} / c`, and the threshold is `1 / c`.

**Scope restriction (Yamasaki–Koashi, Theorem `general_logical_error_rate` and registers):** as
for `FTQCLean.FT.Tower.Register.Tower`: `t = 1`, non-adaptive stabilizer gadgets with Pauli
faults, locations acting uniformly on the lanes of their registers, product lane semantics.
Documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, the proof of the threshold theorem (eqs. `bound`, `p_th`,
`p_L`); Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4.

## Main statements

* `FTQCLean.Tower.totalVariationDistance_out_ideal_le_reg_of_le_const`: accuracy
  `|C₀| (c p)^{2^L} / c`.
* `FTQCLean.Tower.exists_level_reg_of_le_const`: the threshold `1 / c`, uniformly in the logical
  circuits of bounded size.
* `FTQCLean.Tower.toleratesRate_regLevelCompile_of_le_const`: the threshold `1 / c` for a family of
  logical circuits of bounded size with one ideal output distribution.
* `FTQCLean.Tower.totalVariationDistance_out_ideal_le_reg_of_isLaneFT_of_le_const`,
  `FTQCLean.Tower.exists_level_reg_of_isLaneFT_of_le_const`: the same from the lane hypotheses
  with `C(exRecBound (G l), 2) ≤ c`.
-/

open Filter Topology

namespace FTQCLean.Tower

variable {μ : ℕ → Type} {Out : Type} [∀ l, Fintype (μ l)] [∀ l, DecidableEq (μ l)]
  [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The accuracy of the register tower with bounded constants** (Gottesman, Theorem 10.4 and
eq. (14.57), `t = 1`; Yamasaki–Koashi, arXiv:2207.08826v3, eq. `bound` with a constant `A(l)`).
Let the register gadget sets of the levels `l ≥ 1` be well formed, and let the encoding by
`G (l + 1)` of every well-formed register circuit reduce the rate `q ≥ 0` per register location
to `c q²` for one constant `c > 0`. Then for every level `L`, every well-formed logical register
circuit `C₀` with the lanes `Lanes μ L` and every `p ≥ 0`, adversarial noise of rates at most `p`
per physical location of the level-`L` tower gives an output distribution within
`|C₀| (c p)^{2^L} / c` of the ideal output distribution of `C₀`. -/
theorem totalVariationDistance_out_ideal_le_reg_of_le_const {G : ∀ l, RGadgets (μ l)} {c : ℝ}
    (hc0 : 0 < c) (hG : ∀ l, (G (l + 1)).toGadgets.IsWellFormed)
    (hred : ∀ l (C : RCirc (Lanes μ (l + 1)) Out), C.frag.WellFormed → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (RCirc.regModel ((G (l + 1)).compile C)) (RCirc.regModel C) q (c * q ^ 2))
    (L : ℕ) (C₀ : RCirc (Lanes μ L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * ((c * p) ^ 2 ^ L / c) := by
  have h := totalVariationDistance_out_ideal_le_reg_levelRate (c := fun _ => c) hG
    (fun _ => hc0.le) hred L C₀ hC₀ hp ν hν
  rwa [levelRate_const hc0.ne'] at h

/-- **The threshold `1 / c` of the register tower with bounded constants** (Gottesman,
Theorem 10.4, `t = 1`; Yamasaki–Koashi, arXiv:2207.08826v3, eq. `p_th` with a constant
`A(l)`). Under the hypotheses of `totalVariationDistance_out_ideal_le_reg_of_le_const` and
`0 ≤ p` with `c p < 1`, for every bound `T` on the number of logical locations and every accuracy
`ε > 0` there is a level `L₀` such that at every level `L ≥ L₀`, every well-formed logical register
circuit with at most `T` locations is simulated within `ε` under adversarial noise of rates at most
`p`. -/
theorem exists_level_reg_of_le_const {G : ∀ l, RGadgets (μ l)} {c : ℝ} (hc0 : 0 < c)
    (hG : ∀ l, (G (l + 1)).toGadgets.IsWellFormed)
    (hred : ∀ l (C : RCirc (Lanes μ (l + 1)) Out), C.frag.WellFormed → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (RCirc.regModel ((G (l + 1)).compile C)) (RCirc.regModel C) q (c * q ^ 2))
    {p : ℝ} (hp : 0 ≤ p) (hθ : c * p < 1) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes μ L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε := by
  set x := c * p
  have hx0 : 0 ≤ x := mul_nonneg hc0.le hp
  have ht : Tendsto (fun n : ℕ => (T / c : ℝ) * x ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hθ).const_mul (T / c : ℝ)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨L₀, fun L hL C₀ hC₀ hT ν hν => ?_⟩
  refine (totalVariationDistance_out_ideal_le_reg_of_le_const hc0 hG hred L C₀ hC₀ hp ν
    hν).trans ((?_ : _ ≤ (T / c : ℝ) * x ^ 2 ^ L).trans (hL₀ _ (hL.trans Nat.lt_two_pow_self.le)))
  rw [mul_div_assoc', div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hT)
    (pow_nonneg hx0 _)) hc0.le

/-- **The register tower tolerates every rate below `1 / c`** (Gottesman, Theorem 10.4, `t = 1`;
Yamasaki–Koashi, arXiv:2207.08826v3, eq. `p_th` with a constant `A(l)`), for one logical
computation presented at every level: let `C k` be a well-formed logical register circuit with
the lanes `Lanes μ k`, with at most `T` locations, and with the ideal output distribution of
`C 0`. Under the hypotheses of `totalVariationDistance_out_ideal_le_reg_of_le_const` and
`0 ≤ p` with `c p < 1`, the tower `k ↦ regModel (regLevelCompile G k (C k))` tolerates the rate
`p`. -/
theorem toleratesRate_regLevelCompile_of_le_const {G : ∀ l, RGadgets (μ l)} {c : ℝ}
    (hc0 : 0 < c) (hG : ∀ l, (G (l + 1)).toGadgets.IsWellFormed)
    (hred : ∀ l (C : RCirc (Lanes μ (l + 1)) Out), C.frag.WellFormed → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (RCirc.regModel ((G (l + 1)).compile C)) (RCirc.regModel C) q (c * q ^ 2))
    (C : ∀ k, RCirc (Lanes μ k) Out) (hC : ∀ k, (C k).frag.WellFormed) {T : ℕ}
    (hT : ∀ k, Fintype.card (C k).Loc ≤ T)
    (hideal : ∀ k, (RCirc.regModel (C k)).ideal = (RCirc.regModel (C 0)).ideal) {p : ℝ}
    (hp : 0 ≤ p) (hθ : c * p < 1) :
    ToleratesRate I (fun k => RCirc.regModel (regLevelCompile G k (C k))) p := by
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := exists_level_reg_of_le_const hc0 hG hred hp hθ T hε
  refine ⟨L₀, fun k hk ν hν => ?_⟩
  have h := hL₀ k hk (C k) (hC k) (hT k) ν hν
  rw [hideal k] at h
  exact h

/-- **The accuracy of the register tower from the lane hypotheses with bounded constants**
(Gottesman, Theorem 10.4, `t = 1`; Yamasaki–Koashi, arXiv:2207.08826v3, eq. `bound` with a
constant `A(l)`): if the register gadget sets of the levels `l ≥ 1` satisfy the lane hypotheses of
fault tolerance for `t = 1` with `C(exRecBound (G l), 2) ≤ c`, `c > 0`, the level-`L` tower is
within `|C₀| (c p)^{2^L} / c` of the ideal output distribution of `C₀`. -/
theorem totalVariationDistance_out_ideal_le_reg_of_isLaneFT_of_le_const
    {G : ∀ l, RGadgets (μ l)} (hG : ∀ l, (G (l + 1)).IsLaneFT 1) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ c) (L : ℕ)
    (C₀ : RCirc (Lanes μ L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * ((c * p) ^ 2 ^ L / c) := by
  refine totalVariationDistance_out_ideal_le_reg_of_le_const hc0 (fun l => (hG l).wellFormed)
    (fun l C hC q hq ν₁ hν₁ => ?_) L C₀ hC₀ hp ν hν
  obtain ⟨ν₀, hout, hrate⟩ := (hG l).levelReduces (I := I) hC hq ν₁ hν₁
  exact ⟨ν₀, hout, fun x => (hrate x).trans (mul_le_mul_of_nonneg_right (hc l) (sq_nonneg q))⟩

/-- **The threshold `1 / c` of the register tower from the lane hypotheses** (Gottesman,
Theorem 10.4, `t = 1`; Yamasaki–Koashi, arXiv:2207.08826v3, eq. `p_th` with a constant `A(l)`):
under the hypotheses of `totalVariationDistance_out_ideal_le_reg_of_isLaneFT_of_le_const` and
`0 ≤ p` with `c p < 1`, for every bound `T` on the number of logical locations and every `ε > 0`
there is a level beyond which every well-formed logical register circuit with at most `T`
locations is simulated within `ε`. -/
theorem exists_level_reg_of_isLaneFT_of_le_const {G : ∀ l, RGadgets (μ l)}
    (hG : ∀ l, (G (l + 1)).IsLaneFT 1) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ c) {p : ℝ} (hp : 0 ≤ p)
    (hθ : c * p < 1) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes μ L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε := by
  refine exists_level_reg_of_le_const hc0 (fun l => (hG l).wellFormed)
    (fun l C hC q hq ν₁ hν₁ => ?_) hp hθ T hε
  obtain ⟨ν₀, hout, hrate⟩ := (hG l).levelReduces (I := I) hC hq ν₁ hν₁
  exact ⟨ν₀, hout, fun x => (hrate x).trans (mul_le_mul_of_nonneg_right (hc l) (sq_nonneg q))⟩

end FTQCLean.Tower
