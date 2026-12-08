/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificate
import FTQCLean.FT.Threshold.LevelDependent

/-!
# A concatenation tower whose gadgets change with the level

In the protocol of Yamasaki and Koashi the code changes from one level of concatenation to the
next: the level `l` code is `Q_{r_l}`, with block size growing with `l`, and the size `A(l)` of
its extended rectangles grows with `l`. This file builds the concatenation tower of a sequence
of gadget sets `G : ℕ → Gadgets` and proves its threshold theorem for `t = 1` with the
level-dependent constants `c l ≥ C((G l).exRecBound, 2)`.

**Indexing.** Levels are counted as in the source: level `0` is physical, and `C₀` is the
level `L` (logical) circuit. The gadget set `G l` is the code of level `l`: it encodes a level
`l` circuit into a level `l - 1` circuit. The compilation runs top-down,

`levelCompile G 0 C₀ = C₀`, `levelCompile G (L + 1) C₀ = levelCompile G L ((G (L + 1)).compile C₀)`
(`levelCompile_succ`),

so `levelCompile G L C₀ = (G 1).compile (… ((G L).compile C₀))`: `G L` is applied first
(outermost code), `G 1` last (innermost code, acting on physical qubits). The value `G 0` is not
used. Peeling off levels from the physical side, the level reduction through `G l` turns the rate
`q` into `c l * q ^ 2`, so the rates are `levelRate c p` of `FTQCLean.FT.Threshold.LevelDependent`.

**Block types.** `Gadgets` carries its block type `B` as a field, and `Gadgets.compile` sends
`Circ Out` to `Circ Out` for every gadget set. So the gadget sets of different levels may have
different block types (a growing code family), and no restriction on `B` is needed.

**Scope restriction (Yamasaki–Koashi, Theorem `general_logical_error_rate`):** `t = 1`;
non-adaptive Clifford circuits with Pauli-basis preparations and measurements (`Circ`); one
logical qubit per block (`Gadgets.Certificate` has one pair of logical maps `lx`, `lz`); adversarial
local stochastic Pauli faults (`pauliModel`) rather than arbitrary fault channels. The adaptive
preparations with verification, the abbreviated Clifford and `R_y(±π/4)` gadgets and the
registers with several logical qubits of the source are outside the model. Documented in
`docs/paper-gaps/yamasaki_koashi_general_threshold.tex` (the case `t = 1` and the summability
condition) and `docs/coverage/constant_overhead.md` (§ Yamasaki–Koashi from the concatenation
tower).

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Proof of existence of threshold", eqs. `bound`,
`p_th`, `p_L`, and Theorem `general_logical_error_rate`; Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Theorem 10.4 and Section 14.3.2; Nguyen, Pattison,
arXiv:2411.03632v2, Lemma `concat-threshold`.

## Main definitions

* `FTQCLean.Tower.levelTower G m n C`: the encoding of `C` by `G (m + n)`, …, `G (m + 1)`.
* `FTQCLean.Tower.levelCompile G L C₀`: the level `L` tower, `levelTower G 0 L C₀`.

## Main statements

* `FTQCLean.Tower.levelReduces_levelCompile`: the level reductions compose along the tower.
* `FTQCLean.Tower.totalVariationDistance_out_ideal_le_levelRate_of_certificate`: accuracy
  `|C₀| · levelRate c p L`.
* `FTQCLean.Tower.totalVariationDistance_out_ideal_le_of_certificate_of_le_two_rpow`,
  `FTQCLean.Tower.toleratesRate_levelCompile_of_le_two_rpow`: `c l ≤ 2^{α l}` gives
  `|C₀| (2^{2α} p)^{2^L} / 2^{α (L + 2)}` and the threshold `2^{-2α}` (Target A of the ledger).
* `FTQCLean.Tower.exists_threshold_levelCompile_of_summable_log`: `∑ 2^{-l} log c_l < ∞` gives a
  positive threshold.
* `FTQCLean.Tower.totalVariationDistance_out_ideal_le_of_certificate_of_le_const`,
  `FTQCLean.Tower.toleratesRate_levelCompile_of_le_const`: bounded constants.
* `FTQCLean.Tower.card_levelCompile_loc_le`: the level `L` circuit has at most
  `∏_{l ≤ L} rectBound (G l)` times the locations of `C₀`.
-/

open Finset Filter Topology

namespace FTQCLean.Tower

variable {Out : Type}

/-! ### The tower -/

/-- The encoding of `C` by the gadget sets `G (m + n)`, …, `G (m + 1)`, the highest first:
`levelTower G m 0 C = C` and `levelTower G m (n + 1) C = (G (m + 1)).compile (levelTower G (m + 1)
n C)`. The level `m + n` circuit `C` becomes a level `m` circuit. -/
noncomputable def levelTower (G : ℕ → Gadgets) : ℕ → ℕ → Circ Out → Circ Out
  | _, 0, C => C
  | m, n + 1, C => (G (m + 1)).compile (levelTower G (m + 1) n C)

/-- **The level `L` concatenation tower with level-dependent gadgets** (Yamasaki–Koashi,
arXiv:2207.08826v3, the level `l` code `Q_{r_l}` at concatenation level `l`): the physical
circuit `(G 1).compile (… ((G L).compile C₀))` of the logical circuit `C₀`. The gadget set `G l`
encodes level `l` into level `l - 1`; `G 0` is not used. -/
noncomputable def levelCompile (G : ℕ → Gadgets) (L : ℕ) (C : Circ Out) : Circ Out :=
  levelTower G 0 L C

@[simp]
theorem levelTower_zero (G : ℕ → Gadgets) (m : ℕ) (C : Circ Out) : levelTower G m 0 C = C := rfl

theorem levelTower_succ (G : ℕ → Gadgets) (m n : ℕ) (C : Circ Out) :
    levelTower G m (n + 1) C = (G (m + 1)).compile (levelTower G (m + 1) n C) := rfl

/-- The tower from the top: the highest gadget set `G (m + n + 1)` is applied first. -/
theorem levelTower_succ' (G : ℕ → Gadgets) :
    ∀ (m n : ℕ) (C : Circ Out),
      levelTower G m (n + 1) C = levelTower G m n ((G (m + n + 1)).compile C)
  | _, 0, _ => rfl
  | m, n + 1, C => by
    rw [levelTower_succ, levelTower_succ' G (m + 1) n C, levelTower_succ,
      show m + 1 + n + 1 = m + (n + 1) + 1 by omega]

@[simp]
theorem levelCompile_zero (G : ℕ → Gadgets) (C : Circ Out) : levelCompile G 0 C = C := rfl

/-- The recursive description of the tower: the level `L + 1` tower of `C` is the level `L`
tower of `(G (L + 1)).compile C`. -/
theorem levelCompile_succ (G : ℕ → Gadgets) (L : ℕ) (C : Circ Out) :
    levelCompile G (L + 1) C = levelCompile G L ((G (L + 1)).compile C) := by
  unfold levelCompile
  rw [levelTower_succ', zero_add]

/-- A constant family of gadget sets gives the iterated encoding of one gadget set. -/
theorem levelTower_const (G : Gadgets) :
    ∀ (m n : ℕ) (C : Circ Out), levelTower (fun _ => G) m n C = G.compile^[n] C
  | _, 0, _ => rfl
  | m, n + 1, C => by
    rw [levelTower_succ, levelTower_const G (m + 1) n C, Function.iterate_succ_apply']

/-- A constant family of gadget sets gives the tower `k ↦ G.compile^[k] C` of
`FTQCLean.FT.Tower.Threshold`. -/
theorem levelCompile_const (G : Gadgets) (L : ℕ) (C : Circ Out) :
    levelCompile (fun _ => G) L C = G.compile^[L] C :=
  levelTower_const G 0 L C

/-- **Every level of the tower is well formed** when the gadget sets of the levels `≥ 1` are. -/
theorem wellFormed_levelTower {G : ℕ → Gadgets} (hG : ∀ l, (G (l + 1)).IsWellFormed)
    {C : Circ Out} (hC : C.frag.WellFormed) : ∀ m n, (levelTower G m n C).frag.WellFormed
  | _, 0 => hC
  | m, n + 1 => (hG m).wellFormed_compile (wellFormed_levelTower hG hC (m + 1) n)

/-! ### Size -/

/-- The size of a partial tower: at most `∏_{j < n} rectBound (G (m + j + 1))` times the number
of locations of `C` (Gottesman, Section 14.3.2, p. 272). -/
theorem card_levelTower_loc_le (G : ℕ → Gadgets) (C : Circ Out) :
    ∀ m n, Fintype.card (levelTower G m n C).Loc ≤
      (∏ j ∈ range n, (G (m + j + 1)).rectBound) * Fintype.card C.Loc
  | _, 0 => by rw [prod_range_zero, one_mul]; exact le_rfl
  | m, n + 1 => by
    calc Fintype.card (levelTower G m (n + 1) C).Loc
        ≤ (G (m + 1)).rectBound * Fintype.card (levelTower G (m + 1) n C).Loc :=
          (G (m + 1)).card_compile_loc_le _
      _ ≤ (G (m + 1)).rectBound *
            ((∏ j ∈ range n, (G (m + 1 + j + 1)).rectBound) * Fintype.card C.Loc) :=
          Nat.mul_le_mul_left _ (card_levelTower_loc_le G C (m + 1) n)
      _ = (∏ j ∈ range (n + 1), (G (m + j + 1)).rectBound) * Fintype.card C.Loc := by
          rw [prod_range_succ', add_zero, ← mul_assoc, mul_comm (G (m + 1)).rectBound]
          congr 2
          exact prod_congr rfl fun j _ => by rw [show m + (j + 1) + 1 = m + 1 + j + 1 by omega]

/-- **The size of the level `L` tower**: at most `∏_{l = 1}^{L} rectBound (G l)` times the
number of locations of `C₀` (Gottesman, Section 14.3.2, p. 272; Yamasaki–Koashi,
arXiv:2207.08826v3, the location count of a level `L` circuit). -/
theorem card_levelCompile_loc_le (G : ℕ → Gadgets) (C₀ : Circ Out) (L : ℕ) :
    Fintype.card (levelCompile G L C₀).Loc ≤
      (∏ l ∈ range L, (G (l + 1)).rectBound) * Fintype.card C₀.Loc := by
  have h := card_levelTower_loc_le G C₀ 0 L
  simp only [zero_add] at h
  exact h

/-! ### Level reduction along the tower -/

variable [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **One level of encoding from a certificate** (Gottesman, Theorem 14.6 with eq. (14.49),
`t = 1`): `Gadgets.levelReduces_compile` for the gadgets of a certificate. -/
theorem levelReduces_compile_of_certificate {G : Gadgets} (Γ : G.Certificate) (C : Circ Out)
    (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (pauliModel (G.compile C)) (pauliModel C) q
      (G.exRecBound.choose 2 * q ^ 2) :=
  Gadgets.levelReduces_compile Γ.isFT Γ.dist Γ.frameLogical Γ.tracked (Γ.cert.isLogical Γ.tracked)
    (Γ.cert.supportedIn_of Γ.tracked Γ.R Γ.Rec Γ.cert_R Γ.cert_Rec) C hC hq

/-- **The level reductions compose along the tower** (Yamasaki–Koashi, arXiv:2207.08826v3,
Section "Proof of existence of threshold", the recursive application of the argument of
Gottesman preceding eq. `bound`). Suppose the gadget sets of the levels `l ≥ 1` are well formed
and the encoding by `G l` of every well-formed circuit reduces the rate `q ≥ 0` to
`c l * q ^ 2` (as `Gadgets.levelReduces_compile` gives from the six hypotheses on `G l` at
`t = 1`, with `c l = C((G l).exRecBound, 2)`). Then noise of rate `p` on the level `L` tower of a
well-formed circuit `C₀` is simulated by noise of rate `levelRate c p L` on `C₀`. -/
theorem levelReduces_levelCompile {G : ℕ → Gadgets} {c : ℕ → ℝ}
    (hG : ∀ l, (G (l + 1)).IsWellFormed) (hc0 : ∀ l, 0 ≤ c (l + 1))
    (hred : ∀ l (C : Circ Out), C.frag.WellFormed → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (pauliModel ((G (l + 1)).compile C)) (pauliModel C) q (c (l + 1) * q ^ 2))
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (L : ℕ) :
    LevelReduces I (pauliModel (levelCompile G L C₀)) (pauliModel C₀) p (levelRate c p L) := by
  have key : LevelReduces I (pauliModel (levelTower G 0 (L - 0) C₀))
      (pauliModel (levelTower G L (L - L) C₀)) (levelRate c p 0) (levelRate c p L) :=
    LevelReduces.chain (Loc := fun m => (levelTower G m (L - m) C₀).Loc)
      (fun m => pauliModel (levelTower G m (L - m) C₀)) (levelRate c p) L fun m hm => by
        have h : L - m = L - (m + 1) + 1 := by omega
        change LevelReduces I (pauliModel (levelTower G m (L - m) C₀))
          (pauliModel (levelTower G (m + 1) (L - (m + 1)) C₀)) _ _
        rw [h]
        exact hred m _ (wellFormed_levelTower hG hC₀ _ _) _
          (levelRate_nonneg (L := m) hp (fun k _ => hc0 k) m le_rfl)
  rw [Nat.sub_self] at key
  exact key

/-- **The accuracy of the level `L` tower with level-dependent constants**, from the one-level
reductions (Yamasaki–Koashi, arXiv:2207.08826v3, the recursion `p_l ≤ A(l) p_{l-1}²` preceding
eq. `bound`): under the hypotheses of `levelReduces_levelCompile`, adversarial noise of rates at
most `p` on the level `L` tower gives an output distribution within `|C₀| · levelRate c p L` of
the ideal output distribution of `C₀`. -/
theorem totalVariationDistance_out_ideal_le_levelRate_of_levelReduces {G : ℕ → Gadgets}
    {c : ℕ → ℝ} (hG : ∀ l, (G (l + 1)).IsWellFormed) (hc0 : ∀ l, 0 ≤ c (l + 1))
    (hred : ∀ l (C : Circ Out), C.frag.WellFormed → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (pauliModel ((G (l + 1)).compile C)) (pauliModel C) q (c (l + 1) * q ^ 2))
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (ν : AdvNoise (pauliModel (levelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.Loc * levelRate c p L := by
  obtain ⟨ν', hout, hrate⟩ := levelReduces_levelCompile hG hc0 hred C₀ hC₀ hp L ν hν
  rw [← hout]
  exact ν'.totalVariationDistance_out_ideal_le_card_mul hrate

/-- **The accuracy of the level `L` tower from certificates** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, before solving the
recursion; Gottesman, Theorem 10.4 at each level). Let every gadget set `G l`, `l ≥ 1`, have a
certificate, and let `C((G l).exRecBound, 2) ≤ c l`. Then for every well-formed circuit `C₀`
and `p ≥ 0`, adversarial local stochastic Pauli noise of rates at most `p` on the level `L`
tower gives an output distribution within `|C₀| · levelRate c p L` of the ideal output
distribution of `C₀`, where `levelRate c p 0 = p` and
`levelRate c p (l + 1) = c (l + 1) · (levelRate c p l)²`.

**Scope restriction:** `t = 1`, non-adaptive stabilizer gadgets with one logical qubit per
block and Pauli faults; see the module docstring and
`docs/paper-gaps/yamasaki_koashi_general_threshold.tex`. -/
theorem totalVariationDistance_out_ideal_le_levelRate_of_certificate {G : ℕ → Gadgets}
    (Γ : ∀ l, (G (l + 1)).Certificate) {c : ℕ → ℝ}
    (hc : ∀ l, ((G (l + 1)).exRecBound.choose 2 : ℝ) ≤ c (l + 1)) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (ν : AdvNoise (pauliModel (levelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.Loc * levelRate c p L := by
  refine totalVariationDistance_out_ideal_le_levelRate_of_levelReduces
    (fun l => (Γ l).wellFormed) (fun l => (Nat.cast_nonneg _).trans (hc l)) ?_ C₀ hC₀ hp L ν hν
  intro l C hC q hq ν₁ hν₁
  obtain ⟨ν₀, hout, hrate⟩ := levelReduces_compile_of_certificate (Γ l) C hC hq ν₁ hν₁
  exact ⟨ν₀, hout, fun x => (hrate x).trans (mul_le_mul_of_nonneg_right (hc l) (sq_nonneg q))⟩

/-! ### Solving the recursion -/

omit [DecidableEq Out] in
/-- A tower whose level `L` accuracy is at most `K x ^ (2 ^ L)` with `0 ≤ x < 1` tolerates the
rate. -/
theorem toleratesRate_of_le_mul_pow_two_pow {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) {p K x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (h : ∀ L (ν : AdvNoise (N L) I), (∀ l, ν.rate l ≤ p) →
      totalVariationDistance ν.out (N 0).ideal ≤ K * x ^ 2 ^ L) :
    ToleratesRate I N p := by
  intro ε hε
  have ht : Tendsto (fun n : ℕ => K * x ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul K
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  exact ⟨l₀, fun l hl ν hν => (h l ν hν).trans
    (hl₀ _ (hl.trans (Nat.lt_two_pow_self).le))⟩

/-- **The level `L` accuracy with exponentially growing exRec constants** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, with eqs. `bound` and
`p_L`; Target A of `docs/coverage/constant_overhead.md`). Let every gadget set `G l`, `l ≥ 1`,
have a certificate with `C((G l).exRecBound, 2) ≤ 2^{α l}`. Then for every well-formed `C₀`
and `p ≥ 0`, adversarial local stochastic Pauli noise of rates at most `p` on the level `L`
tower gives an output distribution within `|C₀| (2^{2α} p)^{2^L} / 2^{α (L + 2)}` of the ideal
output distribution of `C₀`.

**Scope restriction:** `t = 1`, non-adaptive stabilizer gadgets with one logical qubit per
block and Pauli faults; see the module docstring and
`docs/paper-gaps/yamasaki_koashi_general_threshold.tex`. -/
theorem totalVariationDistance_out_ideal_le_of_certificate_of_le_two_rpow {G : ℕ → Gadgets}
    (Γ : ∀ l, (G (l + 1)).Certificate) {α : ℝ}
    (hα : ∀ l, ((G (l + 1)).exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (ν : AdvNoise (pauliModel (levelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) := by
  set c : ℕ → ℝ := fun l => ((G l).exRecBound.choose 2 : ℝ)
  refine (totalVariationDistance_out_ideal_le_levelRate_of_certificate Γ (c := c)
    (fun _ => le_rfl) C₀ hC₀ hp L ν hν).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact le_div_two_rpow_of_rec_le_two_rpow_mul L
    (levelRate_nonneg hp fun _ _ => Nat.cast_nonneg _) (fun _ _ => le_rfl) fun l _ => hα l

/-- **The threshold `2^{-2α}` of the level-dependent tower** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eq. `p_th`; Target A of
`docs/coverage/constant_overhead.md`). Under the hypotheses of
`totalVariationDistance_out_ideal_le_of_certificate_of_le_two_rpow` with `α ≥ 0`, the tower
`L ↦ pauliModel (levelCompile G L C₀)` tolerates every rate `0 ≤ p < 2^{-2α}`.

**Scope restriction:** `t = 1`, non-adaptive stabilizer gadgets with one logical qubit per
block and Pauli faults; see the module docstring and
`docs/paper-gaps/yamasaki_koashi_general_threshold.tex`. -/
theorem toleratesRate_levelCompile_of_le_two_rpow {G : ℕ → Gadgets}
    (Γ : ∀ l, (G (l + 1)).Certificate) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ l, ((G (l + 1)).exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hpth : p < (2 : ℝ) ^ (-(2 * α))) :
    ToleratesRate I (fun L => pauliModel (levelCompile G L C₀)) p := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos two_pos _
  have hx1 : (2 : ℝ) ^ (2 * α) * p < 1 := by
    calc (2 : ℝ) ^ (2 * α) * p < (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 * α)) :=
          mul_lt_mul_of_pos_left hpth h2
      _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  refine toleratesRate_of_le_mul_pow_two_pow (K := Fintype.card C₀.Loc) _
    (mul_nonneg h2.le hp) hx1 fun L ν hν => ?_
  refine (totalVariationDistance_out_ideal_le_of_certificate_of_le_two_rpow Γ hα C₀ hC₀ hp L ν
    hν).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine div_le_self (pow_nonneg (mul_nonneg h2.le hp) _) (Real.one_le_rpow one_le_two ?_)
  positivity

/-- **A positive threshold from `∑ 2^{-l} log c_l < ∞`** (Nguyen–Pattison, arXiv:2411.03632v2,
Lemma `concat-threshold`; the sharp form of the growth hypothesis of Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate`, for `t = 1`). Let every gadget set
`G l`, `l ≥ 1`, have a certificate with `C((G l).exRecBound, 2) ≤ c l`, where `c l > 0` and
`∑_{l ≥ 1} log c_l / 2^l` converges. Then there is `p_th > 0` such that for every well-formed
circuit `C₀` and `p ≥ 0` the level `L` tower is within `|C₀| (p / p_th)^{2^L} p_th` of the ideal
output distribution of `C₀` under adversarial local stochastic Pauli noise of rates at most `p`,
and the tower tolerates every rate `p < p_th`.

**Scope restriction:** `t = 1`, non-adaptive stabilizer gadgets with one logical qubit per
block and Pauli faults; see the module docstring and
`docs/paper-gaps/yamasaki_koashi_general_threshold.tex`. -/
theorem exists_threshold_levelCompile_of_summable_log {G : ℕ → Gadgets}
    (Γ : ∀ l, (G (l + 1)).Certificate) {c : ℕ → ℝ}
    (hc : ∀ l, ((G (l + 1)).exRecBound.choose 2 : ℝ) ≤ c (l + 1)) (hcpos : ∀ l, 0 < c (l + 1))
    (hsum : Summable fun l : ℕ => Real.log (c (l + 1)) / 2 ^ (l + 1)) :
    ∃ pth : ℝ, 0 < pth ∧ ∀ C₀ : Circ Out, C₀.frag.WellFormed → ∀ p : ℝ, 0 ≤ p →
      (∀ (L : ℕ) (ν : AdvNoise (pauliModel (levelCompile G L C₀)) I), (∀ l, ν.rate l ≤ p) →
        totalVariationDistance ν.out (pauliModel C₀).ideal ≤
          Fintype.card C₀.Loc * ((p / pth) ^ 2 ^ L * pth)) ∧
      (p < pth → ToleratesRate I (fun L => pauliModel (levelCompile G L C₀)) p) := by
  obtain ⟨pth, hpth, H⟩ := exists_threshold_of_summable_log hcpos hsum
  have hbound : ∀ C₀ : Circ Out, C₀.frag.WellFormed → ∀ p : ℝ, 0 ≤ p →
      ∀ (L : ℕ) (ν : AdvNoise (pauliModel (levelCompile G L C₀)) I), (∀ l, ν.rate l ≤ p) →
        totalVariationDistance ν.out (pauliModel C₀).ideal ≤
          Fintype.card C₀.Loc * ((p / pth) ^ 2 ^ L * pth) := by
    intro C₀ hC₀ p hp L ν hν
    refine (totalVariationDistance_out_ideal_le_levelRate_of_certificate Γ hc C₀ hC₀ hp L ν
      hν).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    simpa only [levelRate_zero] using H (levelRate c p)
      (fun l => levelRate_nonneg (L := l) hp (fun m _ => (hcpos m).le) l le_rfl)
      (fun l => le_rfl) L
  refine ⟨pth, hpth, fun C₀ hC₀ p hp => ⟨hbound C₀ hC₀ p hp, fun hlt => ?_⟩⟩
  refine toleratesRate_of_le_mul_pow_two_pow (K := Fintype.card C₀.Loc * pth) _
    (div_nonneg hp hpth.le) ((div_lt_one hpth).2 hlt) fun L ν hν => ?_
  exact (hbound C₀ hC₀ p hp L ν hν).trans_eq (by ring)

/-! ### Bounded constants -/

/-- The rates of a constant recursion `q_{l+1} = c̄ q_l²`: `q_L = (c̄ p)^{2^L} / c̄`. -/
theorem levelRate_const {c : ℝ} (hc : c ≠ 0) (p : ℝ) :
    ∀ L, levelRate (fun _ => c) p L = (c * p) ^ 2 ^ L / c
  | 0 => by simp [hc]
  | L + 1 => by
    rw [levelRate_succ, levelRate_const hc p L, pow_succ 2 L, pow_mul]
    field_simp

/-- **The level `L` accuracy with bounded exRec constants** (Gottesman, Theorem 10.4 and
eq. (14.57), `t = 1`, for a tower whose gadget set may change with the level). Let every gadget
set `G l`, `l ≥ 1`, have a certificate with `C((G l).exRecBound, 2) ≤ c` for one constant
`c > 0`. Then the level `L` tower is within `|C₀| (c p)^{2^L} / c` of the ideal output
distribution of `C₀` under adversarial local stochastic Pauli noise of rates at most `p ≥ 0`.

**Scope restriction:** `t = 1`, non-adaptive stabilizer gadgets with one logical qubit per
block and Pauli faults; see the module docstring. -/
theorem totalVariationDistance_out_ideal_le_of_certificate_of_le_const {G : ℕ → Gadgets}
    (Γ : ∀ l, (G (l + 1)).Certificate) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ l, ((G (l + 1)).exRecBound.choose 2 : ℝ) ≤ c) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (ν : AdvNoise (pauliModel (levelCompile G L C₀)) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.Loc * ((c * p) ^ 2 ^ L / c) := by
  have h := totalVariationDistance_out_ideal_le_levelRate_of_certificate Γ (c := fun _ => c) hc C₀
    hC₀ hp L ν hν
  rwa [levelRate_const hc0.ne'] at h

/-- **The threshold `1 / c` with bounded exRec constants** (Gottesman, Theorem 10.4, `t = 1`):
under the hypotheses of `totalVariationDistance_out_ideal_le_of_certificate_of_le_const`, the
tower `L ↦ pauliModel (levelCompile G L C₀)` tolerates every rate `0 ≤ p` with `c p < 1`.

**Scope restriction:** `t = 1`, non-adaptive stabilizer gadgets with one logical qubit per
block and Pauli faults; see the module docstring. -/
theorem toleratesRate_levelCompile_of_le_const {G : ℕ → Gadgets}
    (Γ : ∀ l, (G (l + 1)).Certificate) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ l, ((G (l + 1)).exRecBound.choose 2 : ℝ) ≤ c) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) (hθ : c * p < 1) :
    ToleratesRate I (fun L => pauliModel (levelCompile G L C₀)) p := by
  refine toleratesRate_of_le_mul_pow_two_pow (K := Fintype.card C₀.Loc / c) _
    (mul_nonneg hc0.le hp) hθ fun L ν hν => ?_
  exact (totalVariationDistance_out_ideal_le_of_certificate_of_le_const Γ hc0 hc C₀ hC₀ hp L ν
    hν).trans_eq (by ring)

end FTQCLean.Tower
