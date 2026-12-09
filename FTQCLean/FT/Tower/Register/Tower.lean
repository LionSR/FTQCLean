/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Compile
import FTQCLean.Stabilizer.ConcatenationRate

/-!
# The concatenation tower of registers

Yamasaki and Koashi concatenate codes whose blocks carry several logical qubits, interleaved:
a level-`L` register has `K^{(L)} = ∏_{l ≤ L} K_{r_l}` lanes, the lanes `μ L × Lanes (L - 1)` of
its block of `N_{r_L}` level-`(L - 1)` registers (arXiv:2207.08826v3, eq. `k_Q_l`). This file
builds the register tower of a sequence of register gadget sets `G l : RGadgets (μ l)` and proves
its level reduction and threshold for `t = 1`.

**Indexing**, as in `FTQCLean.FT.Tower.LevelTower`: level `0` is physical, with one lane
(`Lanes μ 0 = Unit`), and a logical circuit of level `L` is a register circuit with the lanes
`Lanes μ L`, compiled top-down by `G L`, …, `G 1` (`regLevelCompile`).

**Main theorem.** If the register gadget sets of the levels `l ≥ 1` satisfy the lane hypotheses
of fault tolerance for `t = 1` (`RGadgets.IsLaneFT`, the `K`-qubit form of the hypotheses of the
tower) and `C(exRecBound (G l), 2) ≤ 2^{α l}`, then adversarial local stochastic Pauli noise of
rate `p` per physical location gives an output distribution within
`|C₀| (2^{2α} p)^{2^L} / 2^{α (L + 2)}` of the ideal one, for every level `L` and every logical
register circuit `C₀` of level `L` (`totalVariationDistance_out_ideal_le_reg_of_le_two_rpow`),
hence the threshold `2^{-2α}` uniformly in circuits of bounded size
(`exists_level_reg_of_le_two_rpow`). For exRecs of size polynomial in the block size,
`exRecBound (G l) ≤ a · 2^{b (l + 2)}` (the block size of `Q_{l+2}` is `2^{l+2} - 1`), the
exponent is `α = 6 (log₂ a + b)` (`choose_two_le_two_rpow_of_le_mul_two_rpow`).

For one logical qubit per block (`μ l = Unit`) the lane hypotheses are a certificate of every
level (`totalVariationDistance_out_ideal_le_reg_of_certificate`); this is the register form of
Target A, for any number of physical lanes.

**Space.** The physical *data* qubits of a level-`L` register are the `∏_{l ≤ L} N_l` qubits of
its blocks of blocks (`dataEmb`, injective), while it carries `∏_{l ≤ L} K_l` logical qubits
(`card_lanes`); for the quantum Hamming codes the ratio is the inverse rate of `Q^{(L)}`, bounded
uniformly in `L` (`card_data_le_mul_card_lanes_hamming`). The ancillas are not counted: the compile
map gives every rectangle fresh ancillas, and the width of a circuit (qubits in use at one time,
unit U8) is not formalized.

**Scope restriction (Yamasaki–Koashi, Theorem `general_logical_error_rate` and registers):**
`t = 1`; non-adaptive stabilizer gadgets with Pauli faults; locations act uniformly on the lanes
of their registers; the lane semantics is the product semantics of `RCirc.out`; for more than one
logical qubit per block the lane hypotheses are assumed, not derived from a certificate.
Documented in `docs/paper-gaps/yamasaki_koashi_registers.tex` and
`docs/paper-gaps/yamasaki_koashi_general_threshold.tex`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, registers (eq. `k_Q_l`), the proof of the threshold theorem
(eqs. `bound`, `p_th`, `p_L`), Theorem `general_logical_error_rate`, and the space overhead
(eq. `space_overhead`).

## Main definitions

* `FTQCLean.Tower.Lanes`: the lanes of a level-`m` register.
* `FTQCLean.Tower.regLevelCompile`: the register tower.
* `FTQCLean.Tower.DataIdx`, `FTQCLean.Tower.dataEmb`: the data qubits of a register.

## Main statements

* `FTQCLean.Tower.levelReduces_regLevelCompile`: the level reductions compose.
* `FTQCLean.Tower.totalVariationDistance_out_ideal_le_reg_of_le_two_rpow`,
  `FTQCLean.Tower.exists_level_reg_of_le_two_rpow`: accuracy and threshold.
* `FTQCLean.Tower.totalVariationDistance_out_ideal_le_reg_of_certificate`: one logical qubit per
  block, from certificates.
* `FTQCLean.Tower.choose_two_le_two_rpow_of_le_mul_two_rpow`: polynomial exRecs.
* `FTQCLean.Tower.card_regLevelCompile_loc_le`: size of the tower.
* `FTQCLean.Tower.card_data_le_mul_card_lanes_hamming`: data qubits per logical qubit.
-/

open Finset Filter Topology

namespace FTQCLean.Tower

/-! ### Lanes -/

/-- **The lanes of a level-`m` register** (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `k_Q_l`):
one lane at the physical level, and the logical qubits `μ (m + 1)` of the code of level `m + 1`
times the lanes of the level-`m` registers of its block. -/
def Lanes (μ : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | m + 1 => μ (m + 1) × Lanes μ m

namespace Lanes

variable {μ : ℕ → Type}

instance instFintype [∀ l, Fintype (μ l)] : ∀ m, Fintype (Lanes μ m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => letI := instFintype m; inferInstanceAs (Fintype (μ (m + 1) × Lanes μ m))

instance instDecidableEq [∀ l, DecidableEq (μ l)] : ∀ m, DecidableEq (Lanes μ m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 => letI := instDecidableEq m; inferInstanceAs (DecidableEq (μ (m + 1) × Lanes μ m))

/-- A level-`m` register carries `K^{(m)} = ∏_{l ≤ m} |μ l|` lanes (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `k_L`). -/
theorem card_lanes [∀ l, Fintype (μ l)] :
    ∀ m, Fintype.card (Lanes μ m) = ∏ l ∈ range m, Fintype.card (μ (l + 1))
  | 0 => rfl
  | m + 1 => by
    rw [prod_range_succ, ← card_lanes m, mul_comm]
    exact Fintype.card_prod _ _

end Lanes

/-! ### The tower -/

variable {μ : ℕ → Type} {Out : Type}

/-- **The register tower** (Yamasaki–Koashi, arXiv:2207.08826v3, the compilation of a level-`L`
circuit on registers of `K^{(L)}` lanes down to the physical level): `G L` is applied first,
`G 1` last, and `G 0` is not used. -/
noncomputable def regLevelCompile (G : ∀ l, RGadgets (μ l)) :
    (L : ℕ) → RCirc (Lanes μ L) Out → RCirc (Lanes μ 0) Out
  | 0, C => C
  | L + 1, C => regLevelCompile G L ((G (L + 1)).compile C)

theorem regLevelCompile_succ (G : ∀ l, RGadgets (μ l)) (L : ℕ) (C : RCirc (Lanes μ (L + 1)) Out) :
    regLevelCompile G (L + 1) C = regLevelCompile G L ((G (L + 1)).compile C) := rfl

/-- **The size of the register tower**: at most `∏_{l ≤ L} rectBound (G l)` times the number of
locations of the logical circuit. -/
theorem card_regLevelCompile_loc_le (G : ∀ l, RGadgets (μ l)) :
    ∀ (L : ℕ) (C : RCirc (Lanes μ L) Out), Fintype.card (regLevelCompile G L C).Loc ≤
      (∏ l ∈ range L, (G (l + 1)).toGadgets.rectBound) * Fintype.card C.Loc
  | 0, C => by rw [prod_range_zero, one_mul]; exact le_rfl
  | L + 1, C => by
    calc Fintype.card (regLevelCompile G (L + 1) C).Loc
        ≤ (∏ l ∈ range L, (G (l + 1)).toGadgets.rectBound) *
            Fintype.card ((G (L + 1)).compile C).Loc :=
          card_regLevelCompile_loc_le G L _
      _ ≤ (∏ l ∈ range L, (G (l + 1)).toGadgets.rectBound) *
            ((G (L + 1)).toGadgets.rectBound * Fintype.card C.Loc) :=
          Nat.mul_le_mul_left _ ((G (L + 1)).card_compile_loc_le C)
      _ = (∏ l ∈ range (L + 1), (G (l + 1)).toGadgets.rectBound) * Fintype.card C.Loc := by
          rw [prod_range_succ, mul_assoc]

/-- **Every level of the register tower is well formed** when the gadget sets are. -/
theorem wellFormed_regLevelCompile {G : ∀ l, RGadgets (μ l)}
    (hG : ∀ l, (G (l + 1)).toGadgets.IsWellFormed) :
    ∀ (L : ℕ) (C : RCirc (Lanes μ L) Out), C.frag.WellFormed →
      (regLevelCompile G L C).frag.WellFormed
  | 0, _, hC => hC
  | L + 1, C, hC => wellFormed_regLevelCompile hG L _ ((G (L + 1)).wellFormed_compile C (hG L) hC)

/-! ### Level reduction along the tower -/

variable [∀ l, Fintype (μ l)] [∀ l, DecidableEq (μ l)] [Fintype Out] [DecidableEq Out]
  {I : Type*} [Fintype I]

/-- **The level reductions compose along the register tower** (Yamasaki–Koashi,
arXiv:2207.08826v3, the recursion `p_l ≤ A(l) p_{l-1}²` preceding eq. `bound`). If the gadget
sets are well formed and the encoding by `G (l + 1)` of every well-formed register circuit reduces
the rate `q ≥ 0` per register location to `c (l + 1) q ²`, then noise of rate `p` per physical
location of the level-`L` tower is simulated by noise of rate `levelRate c p L` per location of
the logical circuit. -/
theorem levelReduces_regLevelCompile {G : ∀ l, RGadgets (μ l)} {c : ℕ → ℝ}
    (hG : ∀ l, (G (l + 1)).toGadgets.IsWellFormed) (hc0 : ∀ l, 0 ≤ c (l + 1))
    (hred : ∀ l (C : RCirc (Lanes μ (l + 1)) Out), C.frag.WellFormed → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (RCirc.regModel ((G (l + 1)).compile C)) (RCirc.regModel C) q
        (c (l + 1) * q ^ 2)) :
    ∀ (L : ℕ) (C : RCirc (Lanes μ L) Out), C.frag.WellFormed → ∀ {p : ℝ}, 0 ≤ p →
      LevelReduces I (RCirc.regModel (regLevelCompile G L C)) (RCirc.regModel C) p
        (levelRate c p L)
  | 0, _, _, _, _ => fun ν hν => ⟨ν, rfl, hν⟩
  | L + 1, C, hC, p, hp => by
    have h1 := levelReduces_regLevelCompile hG hc0 hred L ((G (L + 1)).compile C)
      ((G (L + 1)).wellFormed_compile C (hG L) hC) hp
    exact h1.trans (hred L C hC _ (levelRate_nonneg (L := L) hp (fun m _ => hc0 m) L le_rfl))

/-- **The accuracy of the register tower**: under the hypotheses of
`levelReduces_regLevelCompile`, adversarial noise of rates at most `p` per physical location of
the level-`L` tower is within `|C₀| · levelRate c p L` of the ideal output distribution of the
logical circuit `C₀`. -/
theorem totalVariationDistance_out_ideal_le_reg_levelRate {G : ∀ l, RGadgets (μ l)} {c : ℕ → ℝ}
    (hG : ∀ l, (G (l + 1)).toGadgets.IsWellFormed) (hc0 : ∀ l, 0 ≤ c (l + 1))
    (hred : ∀ l (C : RCirc (Lanes μ (l + 1)) Out), C.frag.WellFormed → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (RCirc.regModel ((G (l + 1)).compile C)) (RCirc.regModel C) q
        (c (l + 1) * q ^ 2))
    (L : ℕ) (C₀ : RCirc (Lanes μ L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * levelRate c p L := by
  obtain ⟨ν', hout, hrate⟩ := levelReduces_regLevelCompile hG hc0 hred L C₀ hC₀ hp ν hν
  rw [← hout]
  exact ν'.totalVariationDistance_out_ideal_le_card_mul hrate

/-- **The level reductions of a register tower from the lane hypotheses** (`t = 1`), with the
constants `C(exRecBound (G l), 2)`. -/
theorem levelReduces_regLevelCompile_of_isLaneFT {G : ∀ l, RGadgets (μ l)}
    (hG : ∀ l, (G (l + 1)).IsLaneFT 1) (L : ℕ) (C : RCirc (Lanes μ L) Out)
    (hC : C.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) :
    LevelReduces I (RCirc.regModel (regLevelCompile G L C)) (RCirc.regModel C) p
      (levelRate (fun l => ((G l).toGadgets.exRecBound.choose 2 : ℝ)) p L) :=
  levelReduces_regLevelCompile (c := fun l => ((G l).toGadgets.exRecBound.choose 2 : ℝ))
    (fun l => (hG l).wellFormed) (fun _ => Nat.cast_nonneg _)
    (fun l _ hC _ hq => (hG l).levelReduces hC hq) L C hC hp

/-- **The accuracy of the register tower with exponentially growing exRec constants**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eqs.
`bound` and `p_L`, for registers of `K^{(L)}` logical qubits). Let the register gadget sets of
the levels `l ≥ 1` satisfy the lane hypotheses of fault tolerance for `t = 1`, with
`C(exRecBound (G l), 2) ≤ 2^{α l}`. Then for every level `L`, every well-formed logical register
circuit `C₀` with `K^{(L)}` lanes and every `p ≥ 0`, adversarial local stochastic Pauli noise of
rates at most `p` per physical location gives an output distribution within
`|C₀| (2^{2α} p)^{2^L} / 2^{α (L + 2)}` of the ideal output distribution of `C₀`.

**Scope restriction:** see the module docstring and
`docs/paper-gaps/yamasaki_koashi_registers.tex`. -/
theorem totalVariationDistance_out_ideal_le_reg_of_le_two_rpow {G : ∀ l, RGadgets (μ l)}
    (hG : ∀ l, (G (l + 1)).IsLaneFT 1) {α : ℝ}
    (hα : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    (L : ℕ) (C₀ : RCirc (Lanes μ L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) := by
  obtain ⟨ν', hout, hrate⟩ := levelReduces_regLevelCompile_of_isLaneFT hG L C₀ hC₀ hp ν hν
  rw [← hout]
  refine (ν'.totalVariationDistance_out_ideal_le_card_mul hrate).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact le_div_two_rpow_of_rec_le_two_rpow_mul
    (c := fun l => ((G l).toGadgets.exRecBound.choose 2 : ℝ)) L
    (levelRate_nonneg hp fun _ _ => Nat.cast_nonneg _) (fun _ _ => le_rfl) fun l _ => hα l

/-- **The threshold `2^{-2α}` of the register tower** (Yamasaki–Koashi, arXiv:2207.08826v3,
Theorem `general_logical_error_rate` for `t = 1`, eq. `p_th`). Under the hypotheses of
`totalVariationDistance_out_ideal_le_reg_of_le_two_rpow` with `α ≥ 0` and `0 ≤ p < 2^{-2α}`,
for every bound `T` on the number of logical locations and every accuracy `ε > 0` there is a
level `L₀` such that at every level `L ≥ L₀`, every well-formed logical register circuit with at
most `T` locations is simulated within `ε` under adversarial noise of rates at most `p`.

**Scope restriction:** see the module docstring and
`docs/paper-gaps/yamasaki_koashi_registers.tex`. -/
theorem exists_level_reg_of_le_two_rpow {G : ∀ l, RGadgets (μ l)}
    (hG : ∀ l, (G (l + 1)).IsLaneFT 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes μ L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos two_pos _
  set x := (2 : ℝ) ^ (2 * α) * p
  have hx0 : 0 ≤ x := mul_nonneg h2.le hp
  have hx1 : x < 1 := by
    calc x < (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 * α)) := mul_lt_mul_of_pos_left hpth h2
      _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have ht : Tendsto (fun n : ℕ => (T : ℝ) * x ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul (T : ℝ)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨L₀, fun L hL C₀ hC₀ hT ν hν => ?_⟩
  refine (totalVariationDistance_out_ideal_le_reg_of_le_two_rpow hG hα L C₀ hC₀ hp ν hν).trans
    ((?_ : _ ≤ (T : ℝ) * x ^ 2 ^ L).trans (hL₀ _ (hL.trans Nat.lt_two_pow_self.le)))
  refine mul_le_mul (by exact_mod_cast hT) ?_ (div_nonneg (pow_nonneg hx0 _)
    (Real.rpow_nonneg zero_le_two _)) (Nat.cast_nonneg _)
  refine div_le_self (pow_nonneg hx0 _) (Real.one_le_rpow one_le_two ?_)
  positivity

/-! ### One logical qubit per block -/

/-- **The accuracy of the register tower from certificates**, one logical qubit per block
(`μ l = Unit`; Target A of `docs/coverage/constant_overhead.md` in the register model, with any
number of physical lanes): if every gadget set `G l`, `l ≥ 1`, has a certificate with
`C((G l).exRecBound, 2) ≤ 2^{α l}`, the register tower of `G l` is within
`|C₀| (2^{2α} p)^{2^L} / 2^{α (L + 2)}` of the ideal output distribution of `C₀`.

**Scope restriction:** `t = 1`, non-adaptive stabilizer gadgets with one logical qubit per block
and Pauli faults; see the module docstring. -/
theorem totalVariationDistance_out_ideal_le_reg_of_certificate {G : ℕ → Gadgets}
    (Γ : ∀ l, (G (l + 1)).Certificate) {α : ℝ}
    (hα : ∀ l, ((G (l + 1)).exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    (L : ℕ) (C₀ : RCirc (Lanes (fun _ => Unit) L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ}
    (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile (fun l => (G l).toReg) L C₀)) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) :=
  totalVariationDistance_out_ideal_le_reg_of_le_two_rpow (μ := fun _ => Unit)
    (G := fun l => (G l).toReg) (fun l => (Γ l).toCertificateT.isLaneFT_toReg) hα L C₀ hC₀ hp ν hν

/-! ### Polynomial exRecs -/

/-- **An exRec of size at most `2^{β (l + 2)}` has at most `2^{6 β l}` pairs** of locations, for
`l ≥ 1`: the exRec size of a level-`l` gadget set of `Q_{l+2}` polynomial in the block size
`2^{l+2} - 1` gives the hypothesis `c_l ≤ 2^{α l}` of the threshold theorem (Yamasaki–Koashi,
arXiv:2207.08826v3, the bound `A(l) ≤ 2^{α l}` from eq. `G_l_def` and the exRec size). -/
theorem choose_two_le_two_rpow_of_le {A : ℕ} {β : ℝ} (hβ : 0 ≤ β) {l : ℕ} (hl : 1 ≤ l)
    (hA : (A : ℝ) ≤ (2 : ℝ) ^ (β * (l + 2))) : (A.choose 2 : ℝ) ≤ (2 : ℝ) ^ (6 * β * l) := by
  have hc : (A.choose 2 : ℝ) ≤ (A : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow A 2
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  calc (A.choose 2 : ℝ) ≤ (A : ℝ) ^ 2 := hc
    _ ≤ ((2 : ℝ) ^ (β * (l + 2))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA 2
    _ = (2 : ℝ) ^ (2 * β * (l + 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        ring_nf
    _ ≤ (2 : ℝ) ^ (6 * β * l) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- **ExRecs polynomial in the block size**: if `A ≤ a · 2^{b (l + 2)}` with `a ≥ 1`, `b ≥ 0`,
then `C(A, 2) ≤ 2^{α l}` for `l ≥ 1` with `α = 6 (log₂ a + b)`. With the block size
`N_{r} = 2^r - 1 ≤ 2^r` of `Q_r` and `r_l = l + 2`, an exRec bound `a N_{r_l}^b` is of this form
(Yamasaki–Koashi, arXiv:2207.08826v3, `A(l) ≤ 2^{α l}` for `G(l) = poly(N_{r_l})`). -/
theorem choose_two_le_two_rpow_of_le_mul_two_rpow {A : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    {l : ℕ} (hl : 1 ≤ l) (hA : (A : ℝ) ≤ a * (2 : ℝ) ^ (b * (l + 2))) :
    (A.choose 2 : ℝ) ≤ (2 : ℝ) ^ (6 * (Real.logb 2 a + b) * l) := by
  have hla : 0 ≤ Real.logb 2 a := Real.logb_nonneg one_lt_two ha
  refine choose_two_le_two_rpow_of_le (add_nonneg hla hb) hl (hA.trans ?_)
  have hl2 : (1 : ℝ) ≤ (l : ℝ) + 2 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  calc a * (2 : ℝ) ^ (b * (l + 2)) = (2 : ℝ) ^ (Real.logb 2 a) * (2 : ℝ) ^ (b * (l + 2)) := by
        rw [Real.rpow_logb two_pos (by norm_num) (by linarith)]
    _ ≤ (2 : ℝ) ^ (Real.logb 2 a * (l + 2)) * (2 : ℝ) ^ (b * (l + 2)) := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          (Real.rpow_nonneg zero_le_two _)
        nlinarith
    _ = (2 : ℝ) ^ ((Real.logb 2 a + b) * (l + 2)) := by
        rw [← Real.rpow_add two_pos]
        ring_nf

/-! ### Data qubits -/

section Data

variable {μ : ℕ → Type} {Out : Type}

/-- **The data qubits of a level-`L` register at the physical level**: one qubit of the block of
every level `L, L - 1, …, 1` (the qubits of `Q^{(L)}` of Yamasaki–Koashi, arXiv:2207.08826v3,
eq. `n_L`). -/
def DataIdx (G : ∀ l, RGadgets (μ l)) : ℕ → Type
  | 0 => Unit
  | L + 1 => (G (L + 1)).toGadgets.B × DataIdx G L

instance DataIdx.instFintype (G : ∀ l, RGadgets (μ l)) : ∀ L, Fintype (DataIdx G L)
  | 0 => inferInstanceAs (Fintype Unit)
  | L + 1 => letI := DataIdx.instFintype G L
    inferInstanceAs (Fintype ((G (L + 1)).toGadgets.B × DataIdx G L))

/-- A level-`L` register has `∏_{l ≤ L} N_l` physical data qubits. -/
theorem card_dataIdx (G : ∀ l, RGadgets (μ l)) :
    ∀ L, Fintype.card (DataIdx G L) = ∏ l ∈ range L, Fintype.card (G (l + 1)).toGadgets.B
  | 0 => rfl
  | L + 1 => by
    rw [prod_range_succ, ← card_dataIdx G L, mul_comm]
    exact Fintype.card_prod _ _

/-- **The data qubits of the logical registers in the physical circuit**: the register `q` of
the logical circuit and a data index `d` give the physical qubit of the block of blocks of `q`
at `d`. -/
def dataEmb (G : ∀ l, RGadgets (μ l)) :
    ∀ (L : ℕ) (C : RCirc (Lanes μ L) Out), C.Q × DataIdx G L → (regLevelCompile G L C).Q
  | 0, _, x => x.1
  | L + 1, C, x => dataEmb G L ((G (L + 1)).compile C) (Sum.inl (x.1, x.2.1), x.2.2)

theorem dataEmb_injective (G : ∀ l, RGadgets (μ l)) :
    ∀ (L : ℕ) (C : RCirc (Lanes μ L) Out), Function.Injective (dataEmb G L C)
  | 0, _ => fun x y h => Prod.ext h (Subsingleton.elim _ _)
  | L + 1, C => fun x y h => by
    have h' := dataEmb_injective G L ((G (L + 1)).compile C) h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1.1 (Prod.ext h'.1.2 h'.2)

/-- **Data qubits per logical qubit of the quantum Hamming registers** (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `space_overhead`, the data part; Theorem `general_rate`): if the block of
level `l` is `Q_{l+2}` (`N_{l+2} = 2^{l+2} - 1` qubits, `K_{l+2} = 2^{l+2} - 1 - 2 (l + 2)` logical
qubits), there is one constant `c > 0` such that for every level `L` and every logical register
circuit `C`, `c` times the number of physical data qubits of its registers is at most the number
of logical qubits they carry: `c |C.Q| ∏ N ≤ |C.Q| ∏ K`, with the data qubits embedded in the
physical circuit by `dataEmb`. The ancillas are not counted (fresh ancillas per rectangle; the
width of the circuit, unit U8, is not formalized). -/
theorem card_data_le_mul_card_lanes_hamming [∀ l, Fintype (μ l)] (G : ∀ l, RGadgets (μ l))
    (hB : ∀ l, Fintype.card (G (l + 1)).toGadgets.B = hammingN (l + 1 + 2))
    (hμ : ∀ l, Fintype.card (μ (l + 1)) = hammingK (l + 1 + 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) (C : RCirc (Lanes μ L) Out),
      c * Fintype.card (C.Q × DataIdx G L) ≤ Fintype.card (C.Q × Lanes μ L) := by
  refine ⟨_, hamming_tprod_pos, fun L C => ?_⟩
  have hrate := hamming_tprod_le_rate L
  have hN : (0 : ℝ) < ∏ l ∈ range L, (hammingN (l + 1 + 2) : ℝ) :=
    prod_pos fun l _ => by
      have := hammingK_lt_hammingN (r := l + 1 + 2) (by omega)
      exact_mod_cast (Nat.zero_le _).trans_lt this
  rw [rate, prod_div_distrib, le_div_iff₀ hN] at hrate
  rw [Fintype.card_prod, Fintype.card_prod, card_dataIdx, Lanes.card_lanes, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  simp only [hB, hμ]
  calc _ = (Fintype.card C.Q : ℝ) * ((∏' l : ℕ, (hammingK (l + 1 + 2) : ℝ) /
        hammingN (l + 1 + 2)) * ∏ l ∈ range L, (hammingN (l + 1 + 2) : ℝ)) := by ring
    _ ≤ (Fintype.card C.Q : ℝ) * ∏ l ∈ range L, (hammingK (l + 1 + 2) : ℝ) :=
        mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg _)

end Data

end FTQCLean.Tower
