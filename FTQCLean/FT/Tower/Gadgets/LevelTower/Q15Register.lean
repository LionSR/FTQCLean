/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.LevelTower.Register
import FTQCLean.FT.Tower.Register.QuantumCircuit
import FTQCLean.FT.Tower.Codes.Hamming.Q15Register

/-!
# The register tower of the `[[15, 7, 3]]` quantum Hamming code

The concatenation of the `[[15, 7, 3]]` code `Q_4` with itself at every level, on registers
(Yamasaki–Koashi, arXiv:2207.08826v3, the construction of eq. `k_Q_l` with `r_l = 4` at every
level): a level-`L` register carries the `7^L` lanes `Lanes (fun _ => Fin 7) L`, and the
register gadgets `Q15.rchecks.G` encode a level-`(l + 1)` register circuit into a level-`l` one.
The one-level reduction `Q15.levelReduces` holds with no hypothesis and with the constant
`2299440 = C(2145, 2)`, so the bounded-constant form of the register tower gives:

* the accuracy `|C₀| (2299440 p)^{2^L} / 2299440` of the level-`L` tower
  (`Q15.regLevelCompile_totalVariationDistance_out_ideal_le`);
* the threshold `1 / 2299440`, uniformly in the logical circuits of bounded size
  (`Q15.exists_level_regLevelCompile`) and for a family of logical circuits with one ideal output
  (`Q15.regLevelCompile_toleratesRate`);
* the counts: `7^L` logical qubits on `15^L` data qubits per register (the rate `(7/15)^L` of the
  `L`-fold concatenation of `Q_4`), `15 |Q| + 210 |Loc|` qubits after one level of encoding
  (`30` ancillas per gate rectangle and `90` per error correction, two error corrections per
  location), and at most `15^L |Q| + 210 L 891^L |Loc|` qubits and `891^L |Loc|` locations after
  `L` levels (`891 = 15 + 2 · 438` is the largest rectangle, the transversal CNOT with its two
  error corrections).

The data qubits per logical qubit are `(15/7)^L`, unbounded in `L`: for a fixed code the space
overhead is not constant, which is why Yamasaki–Koashi let `r_l` grow with the level.

**Scope restriction (Yamasaki–Koashi, Theorem `general_logical_error_rate` and registers):**
`t = 1`; the code `Q_4` at every level, not the family `Q_{r_l}` with `r_l` growing;
non-adaptive stabilizer gadgets with Pauli faults; locations act uniformly on the lanes of their
registers; every rectangle uses fresh ancillas, so the qubit count is not the width of the
circuit. The product-lane semantics is proved equal to the genuine `QICLean` quantum circuit on
`Q × κ` in `FTQCLean.FT.Tower.Register.QuantumCircuit` (`regLevelCompile_pauliModel_toCirc_le`,
`exists_level_pauliModel_regLevelCompile_toCirc` below). Documented in
`docs/paper-gaps/yk22_registers.tex`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, registers (eq. `k_Q_l`), the proof of the threshold theorem
(eqs. `bound`, `p_th`, `p_L`) and the space count (eq. `space_overhead`); Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Theorem 10.4 and Section 14.3.2.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.levelReduces_regLevelCompile`: the level-`L` reduction to the rate
  `(2299440 p)^{2^L} / 2299440`.
* `FTQCLean.Tower.Hamming.Q15.regLevelCompile_totalVariationDistance_out_ideal_le`,
  `FTQCLean.Tower.Hamming.Q15.exists_level_regLevelCompile`,
  `FTQCLean.Tower.Hamming.Q15.regLevelCompile_toleratesRate`: accuracy and threshold.
* `FTQCLean.Tower.Hamming.Q15.card_lanes`, `FTQCLean.Tower.Hamming.Q15.card_dataIdx`,
  `FTQCLean.Tower.Hamming.Q15.card_lanes_eq_rate_mul`: `7^L` logical and `15^L` data qubits.
* `FTQCLean.Tower.CSS.rectBound_le`, `FTQCLean.Tower.Hamming.Q15.rectBound_le`: the largest
  rectangle, `891` locations for `Q_4`.
* `FTQCLean.Tower.Hamming.Q15.card_compile_q`,
  `FTQCLean.Tower.Hamming.Q15.card_regLevelCompile_q_le`,
  `FTQCLean.Tower.Hamming.Q15.card_regLevelCompile_loc_le`: qubits and locations of the tower.
-/

open Finset

namespace FTQCLean.Tower.Hamming.Q15

open _root_.FTQCLean.Tower.CSS

/-! ### Accuracy and threshold -/

section Threshold

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The level-`L` register reduction of `Q_4`** (Yamasaki–Koashi, arXiv:2207.08826v3, the
recursion `p_l ≤ A p_{l-1}²` preceding eq. `bound` with `A = C(2145, 2) = 2299440` at every
level; Gottesman, eq. (14.57)): for every well-formed logical register circuit `C₀` with the
`7^L` lanes of a level-`L` register and `p ≥ 0`, noise of rate `p` per physical location of the
level-`L` tower is simulated by noise of rate `(2299440 p)^{2^L} / 2299440` per location of
`C₀`. -/
theorem levelReduces_regLevelCompile (L : ℕ) (C₀ : RCirc (Lanes (fun _ => Fin 7) L) Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p) :
    LevelReduces I (RCirc.regModel (regLevelCompile (fun _ => rchecks.G) L C₀))
      (RCirc.regModel C₀) p ((2299440 * p) ^ 2 ^ L / 2299440) := by
  have h := _root_.FTQCLean.Tower.levelReduces_regLevelCompile (I := I) (μ := fun _ => Fin 7)
    (G := fun _ => rchecks.G) (c := fun _ => 2299440) (fun _ => isLaneFT.wellFormed)
    (fun _ => by norm_num) (fun _ C hC _ hq => levelReduces C hC hq) L C₀ hC₀ hp
  rwa [levelRate_const (by norm_num)] at h

/-- **The accuracy of the register tower of `Q_4`** (Yamasaki–Koashi, arXiv:2207.08826v3,
eq. `p_L` with the constant `A = 2299440`; Gottesman, Theorem 10.4, `t = 1`): for every level
`L`, every well-formed logical register circuit `C₀` with the `7^L` lanes of a level-`L` register
and every `p ≥ 0`, adversarial local stochastic Pauli noise of rates at most `p` per physical
location of the level-`L` tower gives an output distribution within
`|C₀| (2299440 p)^{2^L} / 2299440` of the ideal output distribution of `C₀`. -/
theorem regLevelCompile_totalVariationDistance_out_ideal_le (L : ℕ)
    (C₀ : RCirc (Lanes (fun _ => Fin 7) L) Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (RCirc.regModel (regLevelCompile (fun _ => rchecks.G) L C₀)) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (RCirc.regModel C₀).ideal ≤
      Fintype.card C₀.Loc * ((2299440 * p) ^ 2 ^ L / 2299440) :=
  totalVariationDistance_out_ideal_le_reg_of_le_const (μ := fun _ => Fin 7)
    (G := fun _ => rchecks.G) (by norm_num) (fun _ => isLaneFT.wellFormed)
    (fun _ C hC _ hq => levelReduces C hC hq) L C₀ hC₀ hp ν hν

/-- **The threshold `1 / 2299440` of the register tower of `Q_4`** (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `p_th` with the constant `A = 2299440`; Gottesman, Theorem 10.4,
`t = 1`): for `0 ≤ p` with `2299440 p < 1`, every bound `T` on the number of logical locations
and every accuracy `ε > 0`, there is a level `L₀` such that at every level `L ≥ L₀`, every
well-formed logical register circuit with the `7^L` lanes of a level-`L` register and at most `T`
locations is simulated within `ε` under adversarial local stochastic Pauli noise of rates at most
`p` per physical location. -/
theorem exists_level_regLevelCompile {p : ℝ} (hp : 0 ≤ p) (hθ : 2299440 * p < 1) (T : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes (fun _ => Fin 7) L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T →
        ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile (fun _ => rchecks.G) L C₀)) I,
          (∀ l, ν.rate l ≤ p) → statDist ν.out (RCirc.regModel C₀).ideal ≤ ε :=
  exists_level_reg_of_le_const (μ := fun _ => Fin 7) (G := fun _ => rchecks.G) (by norm_num)
    (fun _ => isLaneFT.wellFormed) (fun _ C hC _ hq => levelReduces C hC hq) hp hθ T hε

/-- **The register tower of `Q_4` tolerates every rate below `1 / 2299440`** (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `p_th` with the constant `A = 2299440`; Gottesman, Theorem 10.4,
`t = 1`): let `C k` be, for every level `k`, a well-formed logical register circuit with the `7^k`
lanes of a level-`k` register, at most `T` locations, and the ideal output distribution of
`C 0`. Then for `0 ≤ p` with `2299440 p < 1` the tower
`k ↦ regModel (regLevelCompile (fun _ => rchecks.G) k (C k))` tolerates the rate `p`. -/
theorem regLevelCompile_toleratesRate (C : ∀ k, RCirc (Lanes (fun _ => Fin 7) k) Out)
    (hC : ∀ k, (C k).frag.WellFormed) {T : ℕ} (hT : ∀ k, Fintype.card (C k).Loc ≤ T)
    (hideal : ∀ k, (RCirc.regModel (C k)).ideal = (RCirc.regModel (C 0)).ideal) {p : ℝ}
    (hp : 0 ≤ p) (hθ : 2299440 * p < 1) :
    ToleratesRate I (fun k => RCirc.regModel (regLevelCompile (fun _ => rchecks.G) k (C k))) p :=
  toleratesRate_regLevelCompile_of_le_const (μ := fun _ => Fin 7) (G := fun _ => rchecks.G)
    (by norm_num) (fun _ => isLaneFT.wellFormed) (fun _ C hC _ hq => levelReduces C hC hq) C hC
    hT hideal hp hθ

/-- **End-to-end quantum-circuit accuracy of the `Q_4` register tower (no hypotheses)**: under
adversarial local stochastic Pauli noise `ν` of rates at most `p` on the genuine compiled
physical quantum circuit `(regLevelCompile (fun _ => rchecks.G) L C₀).toPhysicalCirc`, the
output distribution `ν.out` is within `|C₀| (2299440 p)^{2^L} / 2299440` in total variation
distance of the genuine `QICLean` ideal quantum circuit `(C₀.toCirc ord).out 0` on
`C₀.Q × Lanes (fun _ => Fin 7) L` qubits (`7^L` logical qubits per register), for every
lane-order-preserving schedule `ord` (including `toCircByLane` and `toCircByLoc`). -/
theorem regLevelCompile_pauliModel_toCirc_le (L : ℕ)
    (C₀ : RCirc (Lanes (fun _ => Fin 7) L) Out) (hC₀ : C₀.frag.WellFormed)
    (ord : List (C₀.Loc × Lanes (fun _ => Fin 7) L)) (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord)
    (hproj : ∀ i, laneProj i ord = C₀.frag.order) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (pauliModel (regLevelCompile (fun _ => rchecks.G) L C₀).toPhysicalCirc) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out ((C₀.toCirc ord hnd hmem).out 0) ≤
      Fintype.card C₀.Loc * ((2299440 * p) ^ 2 ^ L / 2299440) := by
  obtain ⟨ν', hout, hrate⟩ :=
    RCirc.levelReduces_pauliModel_toPhysicalCirc (regLevelCompile (fun _ => rchecks.G) L C₀) p ν hν
  rw [← hout, C₀.toCirc_out_zero_eq ord hnd hmem hproj]
  exact regLevelCompile_totalVariationDistance_out_ideal_le L C₀ hC₀ hp ν' hrate

/-- **End-to-end quantum-circuit threshold `1 / 2299440` of the `Q_4` register tower
(no hypotheses)** comparing the genuine compiled physical circuit under `pauliModel` directly
against the genuine ideal logical quantum circuits `C₀.toCircByLoc` and `C₀.toCircByLane` on
`C₀.Q × Lanes (fun _ => Fin 7) L` physical qubits. -/
theorem exists_level_pauliModel_regLevelCompile_toCirc {p : ℝ} (hp : 0 ≤ p)
    (hθ : 2299440 * p < 1) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes (fun _ => Fin 7) L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T →
      ∀ ν : AdvNoise (pauliModel (regLevelCompile (fun _ => rchecks.G) L C₀).toPhysicalCirc) I,
        (∀ l, ν.rate l ≤ p) →
        statDist ν.out (C₀.toCircByLoc.out 0) ≤ ε ∧
          statDist ν.out (C₀.toCircByLane.out 0) ≤ ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_regLevelCompile (Out := Out) (I := I) hp hθ T hε
  refine ⟨L₀, fun L hL C₀ hC₀ hT ν hν => ?_⟩
  obtain ⟨ν', hout, hrate⟩ :=
    RCirc.levelReduces_pauliModel_toPhysicalCirc (regLevelCompile (fun _ => rchecks.G) L C₀) p ν hν
  have hbound := hL₀ L hL C₀ hC₀ hT ν' hrate
  rw [← hout]
  exact ⟨by rwa [C₀.toCircByLoc_out_zero_eq], by rwa [C₀.toCircByLane_out_zero_eq]⟩

end Threshold

/-! ### Counts -/

/-- **The largest rectangle of the gadgets of a CSS code**: at most
`max (|B| max(m, 1) + 2 |E|) (max |P₀| |P₊| + |E|)` locations, a transversal gate with an error
correction on each of its (at most two) output blocks, or a preparation with one error correction
(Gottesman, Definition 10.6 and Section 13.1). -/
theorem _root_.FTQCLean.Tower.CSS.rectBound_le (D : Data) :
    (gadgets D).rectBound ≤ max (Fintype.card D.B * max D.sPow 1 + 2 * Fintype.card D.ec.Loc)
      (max (Fintype.card D.prepZero.Loc) (Fintype.card D.prepPlus.Loc) +
        Fintype.card D.ec.Loc) := by
  have hcol : ∀ k', Fintype.card (D.colFrag k').Loc ≤ Fintype.card D.B * max D.sPow 1 := by
    intro k'
    rw [Fintype.card_eq_nat_card]
    change Nat.card (D.B × Fin (colCircuit D.sPow k').length) ≤ _
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine Nat.mul_le_mul_left _ ?_
    cases k' <;> simp [colCircuit]
  refine Finset.sup_le fun k _ => ?_
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h3 : k.outArity * Fintype.card D.ec.Loc ≤ 2 * Fintype.card D.ec.Loc :=
    Nat.mul_le_mul_right _ ((Kind.outArity_le_arity k).trans (Kind.arity_le_two k))
  change Fintype.card (D.gate k).Loc + k.outArity * Fintype.card D.ec.Loc ≤ _
  cases k
  case prep0 =>
    change Fintype.card D.prepZero.Loc + 1 * Fintype.card D.ec.Loc ≤ _
    omega
  case prepPlus =>
    change Fintype.card D.prepPlus.Loc + 1 * Fintype.card D.ec.Loc ≤ _
    omega
  all_goals exact le_max_of_le_left (Nat.add_le_add (hcol _) h3)

section Counts

variable {Out : Type}

/-- The block of `Q_4` has `15` qubits. -/
theorem card_block : Fintype.card rchecks.G.toGadgets.B = 15 := Fintype.card_fin _

/-- The ancillas of a gate rectangle of `Q_4`: two check blocks, `30` qubits. -/
theorem card_gateAnc : Fintype.card rchecks.G.toGadgets.GAnc = 30 := Fintype.card_fin _

/-- The ancillas of an error correction of `Q_4`: six blocks, `90` qubits. -/
theorem card_ecAnc : Fintype.card rchecks.G.toGadgets.EAnc = 90 := Fintype.card_fin _

/-- **A level-`L` register of the `Q_4` tower carries `7^L` logical qubits** (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `k_L` with `K_{r_l} = 7`). -/
theorem card_lanes (L : ℕ) : Fintype.card (Lanes (fun _ => Fin 7) L) = 7 ^ L := by
  rw [Lanes.card_lanes, Fintype.card_fin, prod_const, card_range]

/-- **A level-`L` register of the `Q_4` tower has `15^L` physical data qubits** (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `n_L` with `N_{r_l} = 15`). -/
theorem card_dataIdx (L : ℕ) :
    Fintype.card (DataIdx (μ := fun _ => Fin 7) (fun _ => rchecks.G) L) = 15 ^ L := by
  rw [_root_.FTQCLean.Tower.card_dataIdx, prod_congr rfl fun _ _ => card_block, prod_const,
    card_range]

/-- **The rate of the `Q_4` tower is `(7/15)^L`** (Yamasaki–Koashi, arXiv:2207.08826v3,
Theorem `general_rate` for the constant sequence `r_l = 4`): for every logical register circuit
`C` of level `L`, its registers carry `(7/15)^L` times as many logical qubits as they have
physical data qubits (embedded in the physical circuit by `dataEmb`). -/
theorem card_lanes_eq_rate_mul (L : ℕ) (C : RCirc (Lanes (fun _ => Fin 7) L) Out) :
    (Fintype.card (C.Q × Lanes (fun _ => Fin 7) L) : ℝ) =
      (7 / 15 : ℝ) ^ L *
        Fintype.card (C.Q × DataIdx (μ := fun _ => Fin 7) (fun _ => rchecks.G) L) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_lanes, card_dataIdx, div_pow]
  push_cast
  field_simp

/-- **One level of encoding in `Q_4` uses `15 |Q| + 210 |Loc|` qubits**: `15` data qubits for every
register, and for every location the `30` ancillas of its rectangle and the `90` ancillas of each
of its two error corrections (Gottesman, Section 13.1; Yamasaki–Koashi, arXiv:2207.08826v3,
Figs. `preparation_0` and `error_correction`, with fresh ancillas for every rectangle). -/
theorem card_compile_q {κ : Type} (C : RCirc (Fin 7 × κ) Out) :
    Fintype.card (rchecks.G.compile C).Q = 15 * Fintype.card C.Q + 210 * Fintype.card C.Loc := by
  change Fintype.card (C.Q × rchecks.G.toGadgets.B ⊕
    C.Loc × (rchecks.G.toGadgets.GAnc ⊕ Fin 2 × rchecks.G.toGadgets.EAnc)) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_prod, card_block, card_gateAnc, card_ecAnc, Fintype.card_fin]
  ring

/-- **The largest rectangle of `Q_4` has `891` locations**: the transversal CNOT (`15`
locations) with its two error corrections (`438` each); a preparation with its error correction
has `189 + 438` (Gottesman, Definition 10.6). -/
theorem rectBound_le : rchecks.G.toGadgets.rectBound ≤ 891 := by
  refine (CSS.rectBound_le data).trans ?_
  obtain ⟨h0, hP, hE⟩ := card_loc_four rules
  have hB : Fintype.card data.B = 15 := Fintype.card_fin _
  rw [h0, hP, hE, hB, sPow_data]
  norm_num

/-- **The locations of the `Q_4` register tower**: at most `891^L` times the locations of the
logical circuit (Gottesman, Section 14.3.2, p. 272). -/
theorem card_regLevelCompile_loc_le (L : ℕ) (C : RCirc (Lanes (fun _ => Fin 7) L) Out) :
    Fintype.card (regLevelCompile (fun _ => rchecks.G) L C).Loc ≤ 891 ^ L * Fintype.card C.Loc :=
  (_root_.FTQCLean.Tower.card_regLevelCompile_loc_le (μ := fun _ => Fin 7) _ L C).trans
    (Nat.mul_le_mul_right _
      ((prod_le_pow_card _ _ _ fun _ _ => rectBound_le).trans_eq (by rw [card_range])))

/-- **The qubits of the `Q_4` register tower**: the level-`L` physical circuit of a logical register
circuit `C` acts on at most `15^L |Q| + 210 L 891^L |Loc|` qubits, the `15^L` data qubits of every
logical register and the fresh ancillas of the rectangles of every level (Gottesman,
Section 14.3.2; Yamasaki–Koashi, arXiv:2207.08826v3, eq. `space_overhead` without reuse of the
ancillas). -/
theorem card_regLevelCompile_q_le :
    ∀ (L : ℕ) (C : RCirc (Lanes (fun _ => Fin 7) L) Out),
      Fintype.card (regLevelCompile (fun _ => rchecks.G) L C).Q ≤
        15 ^ L * Fintype.card C.Q + 210 * L * 891 ^ L * Fintype.card C.Loc
  | 0, C => by
    change Fintype.card C.Q ≤ _
    simp
  | L + 1, C => by
    have ih := card_regLevelCompile_q_le L (rchecks.G.compile C)
    have hQ := card_compile_q C
    have hLoc : Fintype.card (rchecks.G.compile C).Loc ≤ 891 * Fintype.card C.Loc :=
      (rchecks.G.card_compile_loc_le C).trans (Nat.mul_le_mul_right _ rectBound_le)
    have h15 : 15 ^ L ≤ 891 ^ L := Nat.pow_le_pow_left (by norm_num) L
    change Fintype.card (regLevelCompile (fun _ => rchecks.G) L (rchecks.G.compile C)).Q ≤ _
    calc _ ≤ 15 ^ L * Fintype.card (rchecks.G.compile C).Q +
          210 * L * 891 ^ L * Fintype.card (rchecks.G.compile C).Loc := ih
      _ ≤ 15 ^ L * (15 * Fintype.card C.Q + 210 * Fintype.card C.Loc) +
          210 * L * 891 ^ L * (891 * Fintype.card C.Loc) := by
          rw [hQ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hLoc) _
      _ ≤ 15 ^ (L + 1) * Fintype.card C.Q + 210 * (L + 1) * 891 ^ (L + 1) * Fintype.card C.Loc := by
          rw [pow_succ, pow_succ]
          have h891 : 15 ^ L * 210 * Fintype.card C.Loc ≤
              210 * 891 ^ L * 891 * Fintype.card C.Loc := by
            have : 15 ^ L ≤ 891 ^ L * 891 := h15.trans (Nat.le_mul_of_pos_right _ (by norm_num))
            nlinarith
          nlinarith

end Counts

end FTQCLean.Tower.Hamming.Q15
