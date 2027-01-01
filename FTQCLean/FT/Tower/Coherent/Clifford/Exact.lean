/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.Tower
import FTQCLean.FT.Tower.Coherent.ExactCoeff

/-!
# Theorem 15.5 for the Clifford tower with exact leading coefficients

`FTQCLean.FT.Tower.Coherent.Clifford.Tower` proves Gottesman's Theorem 15.5 for the quantum Clifford
tower (7-qubit Steane code, coherent non-Markovian noise with a shared bath) below
`p_th = 1 / 10484640`, from the truncated Lemma 15.7 with the level map
`q ↦ 2 C(810, 2) 4 ^ 2 q ^ 2`. With the exact leading coefficients of
`FTQCLean.FT.Tower.Coherent.ExactCoeff` (`DagExRec.Wiring.norm_sum_superset_bad_le_exactRate`, with
`K = 51/50`) the level map is `q ↦ C(810, 2) (51/50)² (1 + 51 q/50) ^ 1620 q ^ 2`, at most
`c q ^ 2` with

`c = C(810, 2) · (51/50)² · (101/100) = 327645 · 2601/2500 · 101/100`

below `1 / c` (`QCoh.cohX`, `QCoh.exactRate_le_cohX`). The threshold is `1 / c`
(`QCoh.exists_level_wrongProbQ_exact`). The theorems of `CoherentCliffordTower` with
`p_th = 1 / 10484640` are unchanged.

The model and the restrictions are those of `FTQCLean.FT.Tower.Coherent.Clifford.Tower`.

## Main statements

* `QCoh.isLocallyBounded_pushS_exact`: Lemma 15.7 at every level of the tower, with the constant
  `cohX`.
* `QCoh.wrongProbQ_tower_le_exact`, `QCoh.exists_level_wrongProbQ_exact`: Theorem 15.5 for the
  quantum Clifford tower below `1 / cohX`.
-/

open Finset

namespace DagExRec.Wiring

open CoherentTower

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : Wiring Loc Lk} [DecidableEq Loc]
  [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
  [∀ j, DecidableEq (Lg j)]

/-- **The coherent level reduction with exact leading coefficients**: the level-`(k + 1)`
operators are locally bounded with the rate `exactRate A t K q`. -/
theorem isLocallyBounded_bad_exact {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q) (hW : IsLocallyBounded Wt fun _ => q)
    {t A : ℕ} (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) {K : ℝ}
    (hK : 1 ≤ K) (hsmall : (1 + 2 * K * q) ^ A ≤ K) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (W.bad t) (AddMonoidHom.id E) Wt)
      fun _ => exactRate A t K q :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    rw [prod_const]
    exact norm_sum_superset_bad_le_exactRate hq hW hA hK hsmall S

end DagExRec.Wiring

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### The constant -/

/-- **The constant of the level map with exact leading coefficients**:
`c = C(810, 2) (51/50)² (101/100) = 327645 · 2601/2500 · 101/100`. -/
noncomputable def cohX : ℝ := 327645 * (2601 / 2500) * (101 / 100)

theorem cohX_pos : 0 < cohX := by unfold cohX; norm_num

theorem thresholdRate_cohX : thresholdRate cohX 1 = 1 / cohX := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- `(1 + a) ^ n ≤ 1 / (1 - n a)` for `0 ≤ a ≤ 1` and `n a < 1`. -/
theorem one_add_pow_le_inv {a : ℝ} (n : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : n * a < 1) :
    (1 + a) ^ n ≤ 1 / (1 - n * a) := by
  have h1 : (1 + a) ^ n * (1 - a) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - n * a ≤ (1 - a) ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -a by linarith) n
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have hpos : 0 < 1 - n * a := by linarith
  rw [le_div_iff₀ hpos]
  calc (1 + a) ^ n * (1 - n * a) ≤ (1 + a) ^ n * (1 - a) ^ n :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 1 := h1

/-- Below `1 / cohX`: `(1 + 2 K q) ^ 810 ≤ K` with `K = 51/50`. -/
theorem small_exact {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / cohX) :
    (1 + 2 * (51 / 50) * q) ^ 810 ≤ 51 / 50 := by
  have hc : 1 / cohX ≤ 1 / 300000 := by
    rw [div_le_div_iff₀ cohX_pos (by norm_num)]; unfold cohX; norm_num
  have hq3 : q ≤ 1 / 300000 := hq'.trans hc
  refine (one_add_pow_le_inv 810 (by positivity) (by linarith) (by push_cast; nlinarith)).trans ?_
  rw [div_le_div_iff₀ (by push_cast; nlinarith) (by norm_num)]
  push_cast
  nlinarith

/-- Below `1 / cohX`: `(1 + K q) ^ 810 (1 + K q) ^ 810 ≤ 101/100` with `K = 51/50`. -/
theorem small_exact' {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / cohX) :
    (1 + 51 / 50 * q) ^ 810 * (1 + 51 / 50 * q) ^ 810 ≤ 101 / 100 := by
  have hc : 1 / cohX ≤ 1 / 300000 := by
    rw [div_le_div_iff₀ cohX_pos (by norm_num)]; unfold cohX; norm_num
  have hq3 : q ≤ 1 / 300000 := hq'.trans hc
  rw [← pow_add]
  refine (one_add_pow_le_inv 1620 (by positivity) (by linarith) (by push_cast; nlinarith)).trans ?_
  rw [div_le_div_iff₀ (by push_cast; nlinarith) (by norm_num)]
  push_cast
  nlinarith

/-- **The level map is at most `cohX q ^ 2`** below `1 / cohX`. -/
theorem exactRate_le_cohX {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / cohX) :
    exactRate 810 1 (51 / 50) q ≤ cohX * q ^ (1 + 1) := by
  have h := small_exact' hq hq'
  have hch : ((810 : ℕ).choose (1 + 1) : ℝ) = 327645 := by
    norm_num [Nat.choose_two_right]
  unfold exactRate cohX
  rw [hch, mul_assoc, mul_assoc]
  have hq2 : 0 ≤ (51 / 50 * q) ^ (1 + 1) := by positivity
  calc (327645 : ℝ) * ((51 / 50 * q) ^ (1 + 1) * ((1 + 51 / 50 * q) ^ 810 *
        (1 + 51 / 50 * q) ^ 810))
      ≤ 327645 * ((51 / 50 * q) ^ (1 + 1) * (101 / 100)) := by
        gcongr
    _ = 327645 * (2601 / 2500) * (101 / 100) * q ^ (1 + 1) := by ring

/-! ### The tower -/

section Tower

variable {Out : Type} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem pushS_succ (C : STower.Circuit Out) (m : ℕ) (Wt : Finset (towerS C (m + 1)).L → E) :
    pushS C (m + 1) Wt = pushS C m
      (NonMarkovianLevel.levelWeight (badX (towerS C m).fixC.nodup) (AddMonoidHom.id E) Wt) := by
  funext Ω
  simp only [pushS, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  exact BitTower.sum_filter_comp_eq (badX (towerS C m).fixC.nodup) (cbadS C m) Wt Ω

/-- **Lemma 15.7 for every level of the Clifford tower, with exact leading coefficients**: as
`isLocallyBounded_pushS`, with the constant `cohX` and no separate smallness hypothesis. -/
theorem isLocallyBounded_pushS_exact (C : STower.Circuit Out) {q₀ : ℝ}
    (hth : q₀ ≤ thresholdRate cohX 1) :
    ∀ (m : ℕ) (Wt : Finset (towerS C m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushS C m Wt) fun _ => NonMarkovianLevel.towerRate cohX 1 q m := by
  rw [thresholdRate_cohX] at hth
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushS C 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, NonMarkovianLevel.towerRate_zero cohX_pos]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hq1 : q ≤ 1 / cohX := hle.trans hth
    have hstep := DagExRec.Wiring.isLocallyBounded_bad_exact
      (W := wir (towerS C m).fixC.nodup) (Le := Bool × HLoc) (Lg := fun _ => HLoc) (t := 1) hq hW
      (fun j => card_exRec_le (towerS C m).fixC.toHCircuit.toCircuit j _) (by norm_num)
      (small_exact hq hq1)
    have hstep' := NonMarkovianLevel.IsLocallyBounded.mono_const hstep
      (exactRate_nonneg _ _ (by norm_num) hq) (exactRate_le_cohX hq hq1)
    have hq' : 0 ≤ cohX * q ^ (1 + 1) := by have := cohX_pos; positivity
    have hle' : cohX * q ^ (1 + 1) ≤ q₀ := by
      refine (mul_pow_le_self cohX_pos (r := 1 + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hq1.trans (le_of_eq (by rw [thresholdRate_cohX]))
    have h := ih _ (cohX * q ^ (1 + 1)) hq' hle' hstep'
    rw [pushS_succ]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [BitTower.towerRate_eq_iterate' 1 cohX_pos le_rfl,
      BitTower.towerRate_eq_iterate' 1 cohX_pos le_rfl, Function.iterate_succ_apply]

end Tower

end QCoh

namespace QCoh

open CSSTower HTower STower CoherentTower

section Tower

variable {Out : Type} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bad part of the coherent Clifford tower, with the constant `cohX`. -/
theorem norm_sum_cbadS_ne_le_exact (C : STower.Circuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hth : q₀ ≤ thresholdRate cohX 1) (m : ℕ)
    (Wt : Finset (towerS C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadS C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohX 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushS_exact C hth m Wt q₀ hq₀ le_rfl hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold pushS
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadS C m)
    (fun Φ => if cbadS C m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

end Tower

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

variable [Nontrivial H]

/-- **Fault-path weights of a noisy Clifford circuit**: the three properties of the noise that
the proof of Theorem 15.5 uses. The evolution of computer and bath is the sum `∑ Φ, W Φ` over
fault paths (`FaultWeights.evolution`); the weights are locally bounded with rate `q` (Gottesman,
eqs. (15.41)-(15.42)); and every fault path `Φ` acts on the initial state as a combination of
circuits with Pauli faults confined to `Φ` (Lemma 14.5 in its support form). Coherent
non-Markovian noise (`QNoise.toFaultWeights`) has these properties; so do noise models obtained
by regrouping, such as leakage after the reduction of Aliferis and Terhal. -/
structure FaultWeights (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (q : ℝ) where
  /-- The weight (fault-path operator) of each fault path. -/
  W : Finset D.L → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The weights are locally bounded with rate `q`. -/
  isLocallyBounded : IsLocallyBounded W fun _ => q
  /-- Each fault path acts as a combination of circuits with Pauli faults on its locations. -/
  pauli : ∀ (Φ : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q), W Φ (initVec D.L D.Q h₀) p ≠ 0 →
    ∃ F : D.L → Fault, (∀ l, l ∉ Φ → F l = 0) ∧
      0 < D.bornLaw F (D.readout (regRec D.prog p.1))

/-- The evolution of computer and bath: the sum of the weights. -/
noncomputable def FaultWeights.evolution {D : STower.Circuit Out} {q : ℝ}
    (N : FaultWeights D H q) : CoherentTower.Op (Cfg D.L D.Q) H :=
  ∑ Φ, N.W Φ

/-- Coherent non-Markovian noise gives fault-path weights. -/
noncomputable def QNoise.toFaultWeights {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) :
    FaultWeights D H q where
  W := N.pathOp
  isLocallyBounded := N.sum_pathOp_and_isLocallyBounded.2
  pauli := N.bornLaw_pos_of_pathOp_ne_zero

theorem QNoise.toFaultWeights_evolution {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) :
    N.toFaultWeights.evolution = N.evolution :=
  N.sum_pathOp_and_isLocallyBounded.1

omit [Nontrivial H] in
/-- **Theorem 15.5 for the quantum Clifford tower, the bound** (Gottesman, Theorem 15.5 with
Lemmas 15.6, 15.7, Procedure 14.1 and eqs. (15.97)-(15.104)). Let `C` be a Clifford circuit with
`T` locations acting on prepared qubits, `L` a level of its Steane tower, and let the level-`L`
circuit undergo noise given by fault-path weights (`FaultWeights`) with amplitude `q₀` per location,
`q₀ ≤ p_th = 1 / cohX` (`thresholdRate cohX 1`). From `|0⟩ ⊗ |0…0⟩ ⊗ h₀`, the final state gives an
outcome that the ideal circuit `C` never produces with probability at most
`(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`, `p_L = p_th (q₀ / p_th) ^ (2 ^ L)`. Nothing is assumed of the
levels. -/
theorem wrongProbQ_tower_le_weights (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hth : q₀ ≤ thresholdRate cohX 1)
    (N : FaultWeights (towerS C L) H q₀) (h₀ : H) :
    wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  have hsum : ∑ Φ, N.W Φ = N.evolution := rfl
  have hW := N.isLocallyBounded
  set ψ₀ := initVec (towerS C L).L (towerS C L).Q h₀
  set good := ∑ Φ with cbadS C L Φ = ∅, N.W Φ with hgooddef
  set bad := ∑ Φ with ¬ cbadS C L Φ = ∅, N.W Φ with hbaddef
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1 :=
    norm_sum_cbadS_ne_le_exact C hq₀ hth L N.W hW
  have hgood : ∀ p, C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0 →
      good ψ₀ p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    obtain ⟨F, hF, hpos⟩ := N.pauli Φ h₀ p hne
    rw [bornLaw_eq_of_cbadS_eq_empty C hC L Φ F hF (mem_filter.mp hΦ).2, hp] at hpos
    exact lt_irrefl _ hpos
  rw [hev]
  have h1 : wrongProbQ C (towerS C L) ((good + bad) ψ₀) =
      ∑ p with C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 := by
    refine sum_congr rfl fun p hp => ?_
    rw [_root_.add_apply, PiLp.add_apply, hgood p (mem_filter.mp hp).2, zero_add]
  rw [h1]
  calc ∑ p with C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0,
        ‖bad ψ₀ p‖ ^ 2 ≤ ∑ p, ‖bad ψ₀ p‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ‖bad ψ₀‖ ^ 2 := (PiLp.norm_sq_eq_of_L2 _ _).symm
    _ ≤ (‖bad‖ * ‖ψ₀‖) ^ 2 := by
        gcongr
        exact bad.le_opNorm ψ₀
    _ ≤ _ := by
        rw [norm_initVec]
        gcongr

/-- **Theorem 15.5 for the quantum Clifford tower, the bound, for coherent non-Markovian noise**:
`wrongProbQ_tower_le_weights` for the weights of `QNoise`. -/
theorem wrongProbQ_tower_le_exact (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hth : q₀ ≤ thresholdRate cohX 1)
    (N : QNoise (towerS C L) H q₀) (h₀ : H) :
    wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  rw [← N.toFaultWeights_evolution]
  exact wrongProbQ_tower_le_weights C hC L hq₀ hth N.toFaultWeights h₀

omit [Nontrivial H] in
/-- **Theorem 15.5 for the quantum Clifford tower, the threshold**: below the threshold, for every
`ε > 0` there is a level from which on every simulation of `C` under every noise given by
fault-path weights of amplitude `q₀` gives an impossible outcome with probability at most
`ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_le_weights (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < thresholdRate cohX 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : FaultWeights (towerS C L) H q₀) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohX_pos one_ne_zero hq₀
    hlt (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL N h₀ => ?_⟩
  refine (wrongProbQ_tower_le_weights C hC L hq₀ hlt.le N h₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohX_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohX 1 q₀ L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-- `exists_level_wrongProbQ_le_weights` for coherent non-Markovian noise. -/
theorem exists_level_wrongProbQ_le_exact (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < thresholdRate cohX 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, h⟩ := exists_level_wrongProbQ_le_weights C hC hq₀ hlt hε (H := H)
  exact ⟨L₀, fun L hL N h₀ => N.toFaultWeights_evolution ▸ h L hL N.toFaultWeights h₀⟩

end Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Theorem 15.5 for the quantum Clifford tower with exact leading coefficients**: every
coherent amplitude `q₀ < 1 / cohX` per location, `cohX = 327645 · 2601/2500 · 101/100`, is below
threshold. For every `ε > 0`, from some level on, every simulation of `C` under coherent
non-Markovian noise of amplitude `q₀` with any bath gives an impossible outcome with probability at
most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_exact (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / cohX) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 :=
  exists_level_wrongProbQ_le_exact C hC hq₀ (by rw [thresholdRate_cohX]; exact hlt) hε

omit [Nontrivial H] in
/-- **Theorem 15.5 for the quantum Clifford tower below `1 / cohX`, for any fault-path weights**
(`FaultWeights`): the threshold of `exists_level_wrongProbQ_exact` for every noise whose fault-path
weights are locally bounded with rate `q₀` and act as Pauli-fault circuits on their paths. -/
theorem exists_level_wrongProbQ_exact_weights (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / cohX) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : FaultWeights (towerS C L) H q₀) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 :=
  exists_level_wrongProbQ_le_weights C hC hq₀ (by rw [thresholdRate_cohX]; exact hlt) hε

end QCoh
