/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentClifford
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Theorem 15.5 for the quantum Clifford tower under coherent non-Markovian noise

This file proves Gottesman's Theorem 15.5 (the threshold for coherent, non-Markovian noise with a
shared bath) **for quantum circuits**: the Clifford circuits of `FTQCLean.FT.Tower.PhaseCircuit`
(preparations of `|0⟩`/`|+⟩`, `CNOT`, `H`, `S`, `S†`, waits, `Z` and `X` measurements), concatenated
with the 7-qubit Steane code (`STower.towerS`), under the coherent noise model `QCoh.QNoise` of
`FTQCLean.FT.Tower.CoherentClifford`. Until now the coherent threshold was proved only for bit
circuits (`CoherentTower.exists_level_wrongProb_trunc_le`); the quantum Clifford tower had a
threshold only for stochastic Pauli noise (`STower.towerS_born_statDist_le`).

## The argument (Section 15.8.3)

1. **Fault-path expansion** (eq. (15.34), `QCoh.QNoise.sum_pathOp_and_isLocallyBounded`): the
   evolution of the level-`L` circuit is `∑_Φ W_Φ`, with `‖∑_{Φ ⊇ S} W_Φ‖ ≤ q ^ |S|`.
2. **Amplitude level reduction** (Lemma 15.7 for the multi-block Steane exRecs with the truncation
   of Procedure 14.1, `QCoh.isLocallyBounded_pushS`): the exRecs of `FT(D)` overlap in shared EC
   gadgets and are cut by Procedure 14.1; the library's count
   `DagExRec.Wiring.norm_sum_superset_bad_le_truncRate` gives the level map
   `q ↦ c q ^ 2`, `c = 2 C(810, 2) 4 ^ 2 = 10484640` (`t = 1`, exRecs of at most `810` locations).
3. **Lemma 14.5 in Hilbert space** (`QCoh.bornLaw_eq_of_cbadS_eq_empty` with
   `QCoh.QNoise.bornLaw_pos_of_pathOp_ne_zero`): a fault path whose level-`0` image is empty
   (every exRec good at every level) only produces registers whose decoded outcome has positive
   probability in the ideal circuit. The fault path is expanded into Pauli faults
   (`QCoh.mem_span_skraus`), and each Pauli-fault circuit is handled by the Born-rule level
   reduction `STower.levelReductionS` (Lemma 14.5 and Theorem 14.6 for the Steane tower).
4. **Theorem 15.5** (`QCoh.wrongProbQ_tower_le`, `QCoh.exists_level_wrongProbQ_le`): the
   probability of an outcome that the ideal circuit never produces is at most
   `(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`, `p_L = p_th (q / p_th) ^ (2 ^ L)`, `p_th = 1 / 10484640`; it
   tends to `0` with the level below threshold, and the accuracy `δ` is reached with
   `450 x ^ (log₂ 450) T` locations, `x = O(log (T / δ))` (`QCoh.exists_level_polylog`).
5. **Approximate gates** (Section 15.1.1, `QCoh.rotNoise`, `QCoh.exists_level_wrongProbQ_rot`):
   every location followed by the coherent over-rotation `exp(-i θ Z)` on its first qubit is
   coherent noise of amplitude `√(2 - 2 cos θ) ≤ |θ|`; every `|θ| < 1 / 10484640` is below
   threshold. With the circuit `S² H |0⟩` measured in the `X` basis (`STower.phaseMinus`), the wrong
   outcome `0` has vanishing probability (`QCoh.phaseMinus_rot_wrong`).

## Restrictions (explicit)

* **Outcomes outside the ideal support.** The theorem bounds the probability of the outcomes `o`
  with `C.bornLaw 0 o = 0` (for a computation with a deterministic answer: the wrong answers). The
  good part of the final state is a coherent superposition of Pauli-fault circuits sharing the
  bath, and only its support is controlled; a statistical-distance bound for random ideal outcomes
  would need the decoded good part to be the ideal state tensored with junk (the book's ideal
  decoder), which is not proved here. The statistical-distance bound, for isometric noise with
  outcome-independent ideal bath dynamics, is `QCoh.exists_level_polylog_statDist_clifford`
  (`FTQCLean.FT.Tower.CoherentCliffordPolylog`).
* The Steane code (`t = 1`), Clifford circuits whose locations act on prepared qubits
  (`HTower.PrepFirstH`), all qubits starting in `|0⟩`, a pure initial bath state `h₀`; the tower is
  `STower.towerS` (waits on unprepared qubits turned into preparations).
* The faulty part of a location is a finite sum of operators `M ⊗ (cell write) ⊗ E` with `M` local
  to the qubits of the location (`QCoh.IsLocalFault`): every operator on those qubits, the cell and
  the bath, written in the algebraic tensor product.
* Classical processing (the decoder, in the readout) is noiseless.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.1.1, Section 15.8.2 (eqs. (15.33)-(15.38)), Section 15.8.3 (Definition 15.2,
Theorem 15.5, Lemmas 15.6, 15.7, Claim 15.8, eqs. (15.59)-(15.104)), with Procedure 14.1,
Lemma 14.5 and Theorem 14.6.
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### Lemma 14.5 iterated: the good part of the tower -/

section Tower

variable {Out : Type}

/-- **The level-`0` fault path** of a fault path of the level-`m` circuit of the Clifford tower,
with the bad locations of Procedure 14.1 at every level (Definition 15.1). -/
noncomputable def cbadS (C : STower.Circuit Out) : (m : ℕ) → Finset (towerS C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadS C m (badX (towerS C m).fixC.nodup Φ)

/-- **Lemma 14.5 and Theorem 14.6, iterated**: Pauli faults confined to a fault path of the
level-`m` circuit whose level-`0` fault path is empty give the ideal Born-rule outcome
distribution of `C`. -/
theorem bornLaw_eq_of_cbadS_eq_empty [DecidableEq Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) :
    ∀ (m : ℕ) (Φ : Finset (towerS C m).L) (F : (towerS C m).L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadS C m Φ = ∅ → (towerS C m).bornLaw F = C.bornLaw 0
  | 0, Φ, F, hF, h => by
    have hF0 : F = 0 := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    rfl
  | m + 1, Φ, F, hF, h => by
    have hD := prepFirstH_towerS C hC m
    obtain ⟨G, hG, hlaw⟩ := bornLaw_sft (towerS C m).fixC
      (CSSTower.prepFirstS_fixC (towerS C m).toHCircuit.toCircuit hD.prepFirst) (Φ := Φ) hF
    have h1 := bornLaw_eq_of_cbadS_eq_empty C hC m _ G hG h
    change (towerS C m).fixC.bornLaw G = (towerS C (m + 1)).bornLaw F at hlaw
    rw [← hlaw, (towerS C m).bornLaw_fixC hD G, h1]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The level-`0` operators** of the level-`m` circuit (eq. (15.67) iterated, identity
decoder). -/
noncomputable def pushS (C : STower.Circuit Out) (m : ℕ) (Wt : Finset (towerS C m).L → E)
    (Ω : Finset C.L) : E :=
  ∑ Φ with cbadS C m Φ = Ω, Wt Φ

omit [NormedSpace ℝ E] in
/-- Summing over the fibres of a composite map. -/
theorem sum_filter_comp_eq {A B C₀ : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [DecidableEq C₀] (bad : Finset A → Finset B) (cb : Finset B → Finset C₀)
    (W : Finset A → E) (Ω : Finset C₀) :
    ∑ Φ with cb (bad Φ) = Ω, W Φ = ∑ Ψ with cb Ψ = Ω, ∑ Φ with bad Φ = Ψ, W Φ := by
  rw [sum_filter, sum_filter, ← sum_fiberwise univ bad
    (fun Φ : Finset A => if cb (bad Φ) = Ω then W Φ else 0)]
  refine sum_congr rfl fun Ψ _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun Φ hΦ => ?_
    exact ite_eq_left ((congrArg cb (mem_filter.mp hΦ).2).trans h)
  · refine sum_eq_zero fun Φ hΦ => ?_
    exact ite_eq_right fun h' => h (((congrArg cb (mem_filter.mp hΦ).2).symm.trans h'))

omit [NormedSpace ℝ E] in
theorem pushS_succ (C : STower.Circuit Out) (m : ℕ) (Wt : Finset (towerS C (m + 1)).L → E) :
    pushS C (m + 1) Wt = pushS C m
      (NonMarkovianLevel.levelWeight (badX (towerS C m).fixC.nodup) (AddMonoidHom.id E) Wt) := by
  funext Ω
  simp only [pushS, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  exact sum_filter_comp_eq (badX (towerS C m).fixC.nodup) (cbadS C m) Wt Ω

/-- The constant of the coherent level map of the Steane tower: `c = 2 C(810, 2) 4 ^ 2`. -/
noncomputable abbrev cohS : ℝ := truncConst 810 1

theorem cohS_eq : cohS = 10484640 := by
  norm_num [cohS, truncConst, Nat.choose_two_right]

theorem cohS_pos : 0 < cohS := by
  rw [cohS_eq]
  norm_num

/-- **Lemma 15.7 for every level of the Clifford tower, concatenated** (eqs. (15.91)-(15.96), with
truncated multi-block exRecs). If the fault-path operators of the level-`m` circuit are locally
bounded with the uniform rate `q ≤ q₀`, `(1 + 4 q₀) ^ 810 ≤ 2` and `q₀ ≤ p_th = 1 / c`, then the
level-`0` operators are locally bounded with the rate `p_th (q / p_th) ^ (2 ^ m)`. -/
theorem isLocallyBounded_pushS (C : STower.Circuit Out) {q₀ : ℝ}
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1) :
    ∀ (m : ℕ) (Wt : Finset (towerS C m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushS C m Wt) fun _ => NonMarkovianLevel.towerRate cohS 1 q m := by
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    have h : pushS C 0 Wt = Wt := by
      funext Ω
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), Wt Φ = Wt Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, NonMarkovianLevel.towerRate_zero cohS_pos]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hsq : (1 + 4 * q) ^ 810 ≤ 2 :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hsmall
    have hstep := DagExRec.Wiring.isLocallyBounded_bad
      (W := wir (towerS C m).fixC.nodup) (Le := Bool × HLoc) (Lg := fun _ => HLoc) (t := 1) hq hW
      (fun j => card_exRec_le (towerS C m).fixC.toHCircuit.toCircuit j _) hsq
    have hstep' := NonMarkovianLevel.IsLocallyBounded.mono_const hstep
      (truncRate_nonneg _ _ hq) (truncRate_le (t := 1) hq hsq)
    have hq' : 0 ≤ cohS * q ^ (1 + 1) := by have := cohS_pos; positivity
    have hle' : cohS * q ^ (1 + 1) ≤ q₀ := by
      refine (mul_pow_le_self cohS_pos (r := 1 + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans hth
    have h := ih _ (cohS * q ^ (1 + 1)) hq' hle' hstep'
    rw [pushS_succ]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [BitTower.towerRate_eq_iterate' 1 cohS_pos le_rfl,
      BitTower.towerRate_eq_iterate' 1 cohS_pos le_rfl, Function.iterate_succ_apply]

/-- **The bad part of the coherent Clifford tower** (eqs. (15.97)-(15.102)): the sum of the
fault-path operators over the fault paths with a nonempty level-`0` fault path has norm at most
`(1 + p_m) ^ T - 1`, `T` the number of locations of `C`. -/
theorem norm_sum_cbadS_ne_le (C : STower.Circuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1) (m : ℕ)
    (Wt : Finset (towerS C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadS C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohS 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushS C hsmall hth m Wt q₀ hq₀ le_rfl hW)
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

/-! ### Theorem 15.5 for the Clifford tower -/

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- **The probability of an impossible outcome**: the weight of the registers of the final state
`Ψ` of `D` whose outcome (the readout of the record read from the register) has probability `0`
in the ideal circuit `C`. For a computation with a deterministic answer these are the wrong
answers. -/
noncomputable def wrongProbQ (C : STower.Circuit Out) (D : STower.Circuit Out)
    (Ψ : StateSp (Cfg D.L D.Q) H) : ℝ :=
  ∑ p with C.bornLaw 0 (D.readout (regRec D.prog p.1)) = 0, ‖Ψ p‖ ^ 2

/-- The norm of the initial state is that of the bath state. -/
theorem norm_initVec (L Q : Type) [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (h₀ : H) : ‖initVec L Q h₀‖ = ‖h₀‖ := by
  have h : ‖initVec L Q h₀‖ ^ 2 = ‖h₀‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, sum_eq_single ((0 : L → Bool), (0 : Q → F2))]
    · simp [initVec, vec_apply]
    · rintro ⟨s, u⟩ _ hp
      by_cases hs : s = 0
      · by_cases hu : u = 0
        · exact absurd (by rw [hs, hu]) hp
        · simp [initVec, vec_apply, hs, hu]
      · simp [initVec, vec_apply, hs]
    · simp
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

variable [Nontrivial H]

/-- **Theorem 15.5 for the quantum Clifford tower, the bound** (Gottesman, Theorem 15.5 with
Lemmas 15.6, 15.7, Procedure 14.1 and eqs. (15.97)-(15.104)). Let `C` be a Clifford circuit with
`T` locations acting on prepared qubits, `L` a level of its Steane tower, and let the level-`L`
circuit undergo coherent non-Markovian noise with a shared bath (`QNoise`) with amplitude `q₀` per
location, `(1 + 4 q₀) ^ 810 ≤ 2` and `q₀ ≤ p_th = 1 / 10484640` (`thresholdRate cohS 1`). From
`|0⟩ ⊗ |0…0⟩ ⊗ h₀`, the final state gives an outcome that the ideal circuit `C` never produces
with probability at most `(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`, `p_L = p_th (q₀ / p_th) ^ (2 ^ L)`.
Nothing is assumed of the levels. -/
theorem wrongProbQ_tower_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : QNoise (towerS C L) H q₀) (h₀ : H) :
    wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  set ψ₀ := initVec (towerS C L).L (towerS C L).Q h₀
  set good := ∑ Φ with cbadS C L Φ = ∅, N.pathOp Φ with hgooddef
  set bad := ∑ Φ with ¬ cbadS C L Φ = ∅, N.pathOp Φ with hbaddef
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1 :=
    norm_sum_cbadS_ne_le C hq₀ hsmall hth L N.pathOp hW
  have hgood : ∀ p, C.bornLaw 0 ((towerS C L).readout (regRec (towerS C L).prog p.1)) = 0 →
      good ψ₀ p = 0 := by
    intro p hp
    rw [hgooddef, FunLike.coe_sum, Finset.sum_apply, sum_apply']
    refine sum_eq_zero fun Φ hΦ => ?_
    by_contra hne
    obtain ⟨F, hF, hpos⟩ := N.bornLaw_pos_of_pathOp_ne_zero Φ h₀ p hne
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

/-- **Theorem 15.5 for the quantum Clifford tower, the threshold**: below the threshold, for every
`ε > 0` there is a level from which on every simulation of `C` under every coherent non-Markovian
noise of amplitude `q₀` gives an impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hlt : q₀ < thresholdRate cohS 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀
    hlt (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL N h₀ => ?_⟩
  refine (wrongProbQ_tower_le C hC L hq₀ hsmall hlt.le N h₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

end Threshold

/-! ### The threshold `1 / 10484640` and the overhead -/

section Constants

theorem thresholdRate_cohS : thresholdRate cohS 1 = 1 / 10484640 := by
  rw [cohS_eq, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- `(1 + a) ^ n ≤ 2` when `n a ≤ 1 / 2` (Bernoulli's inequality for `(1 - a) ^ n`). -/
theorem one_add_pow_le_two {a : ℝ} (n : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : n * a ≤ 1 / 2) :
    (1 + a) ^ n ≤ 2 := by
  have h1 : (1 + a) ^ n * (1 - a) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - n * a ≤ (1 - a) ^ n := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -a by linarith) n
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have h4 : 0 < (1 - a) ^ n := lt_of_lt_of_le (by linarith) h2
  have h5 : (1 + a) ^ n ≤ 1 / (1 - a) ^ n := by
    rw [le_div_iff₀ h4]
    exact h1
  calc (1 + a) ^ n ≤ 1 / (1 - a) ^ n := h5
    _ ≤ 1 / (1 / 2) := by gcongr; linarith
    _ = 2 := by norm_num

/-- Below `1 / 10484640` the smallness condition `(1 + 4 q) ^ 810 ≤ 2` holds. -/
theorem small_cohS {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10484640) : (1 + 4 * q) ^ 810 ≤ 2 :=
  one_add_pow_le_two 810 (by positivity) (by linarith) (by push_cast; linarith)

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Theorem 15.5 for the quantum Clifford tower, unconditionally**: every coherent amplitude
`q₀ < 1 / 10484640` per location is below threshold. For every `ε > 0`, from some level on, every
simulation of `C` under coherent non-Markovian noise of amplitude `q₀` with any bath gives an
impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀) (h₀ : H),
      wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 :=
  exists_level_wrongProbQ_le C hC hq₀ (small_cohS hq₀ hlt.le)
    (by rw [thresholdRate_cohS]; exact hlt) hε

/-- **Theorem 15.5 with its overhead, for the quantum Clifford tower** (Gottesman, Theorem 15.5:
"the overhead is polylogarithmic in `T / ε`"). For every coherent amplitude
`0 < q < 1 / 10484640` and every accuracy `0 < δ ≤ 1` there is a level `L` such that every
simulation of `C` at level `L` under coherent non-Markovian noise of amplitude `q` gives an
impossible outcome with probability at most `(δ ‖h₀‖) ^ 2`, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`,
`c = 10484640`: polylogarithmic in `T / δ`. -/
theorem exists_level_polylog (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q) (h₀ : H),
        wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  set c : ℝ := 10484640 with hcdef
  set T := Fintype.card C.L with hT
  have hc : 0 < c := by norm_num [hcdef]
  have hcq : c * q < 1 := by
    calc c * q < c * (1 / 10484640) := by gcongr
      _ = 1 := by norm_num [hcdef]
  have hcq0 : 0 < c * q := mul_pos hc hq
  have hth : q ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hq1.le
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L := ⌈Real.logb 2 x⌉₊ with hL
  have h2L : x ≤ ((2 ^ L : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = ((2 ^ L : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  refine ⟨L, fun N h₀ => ?_, ?_⟩
  · refine (wrongProbQ_tower_le C hC L hq.le (small_cohS hq.le hq1.le) hth N h₀).trans ?_
    rw [CoherentTower.towerRate_eq_iterate cohS_pos le_rfl, cohS_eq,
      iterate_sq_eq (by norm_num : (10484640 : ℝ) ≠ 0)]
    have hrate0 : 0 ≤ (c * q) ^ 2 ^ L / c := by positivity
    have hbound : (1 + (c * q) ^ 2 ^ L / c) ^ T - 1 ≤ δ := by
      rcases Nat.eq_zero_or_pos T with hT0 | hTpos
      · rw [hT0, pow_zero, sub_self]
        exact hδ.le
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
      have he := Real.exp_pos 1
      have hδ' : 0 < c * δ / (Real.exp 1 * T) := by positivity
      have hlog : Real.log (c * δ / (Real.exp 1 * T)) / Real.log (c * q) ≤ ((2 ^ L : ℕ) : ℝ) := by
        refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans h2L)
        have h1 : Real.log (c * δ / (Real.exp 1 * T)) = -Real.log (Real.exp 1 * T / (c * δ)) := by
          rw [← Real.log_inv, inv_div]
        have h2 : Real.log (c * q) = -Real.log (1 / (c * q)) := by
          rw [← Real.log_inv, one_div, inv_inv]
        rw [h1, h2, neg_div_neg_eq]
      have hpow := pow_le_of_log_div_log_le hcq0 hcq hδ' hlog
      have hp : (c * q) ^ 2 ^ L / c ≤ δ / (Real.exp 1 * T) := by
        rw [div_le_iff₀ hc]
        calc (c * q) ^ 2 ^ L ≤ c * δ / (Real.exp 1 * T) := hpow
          _ = δ / (Real.exp 1 * T) * c := by ring
      have hTp : (T : ℝ) * ((c * q) ^ 2 ^ L / c) ≤ δ / Real.exp 1 := by
        calc (T : ℝ) * ((c * q) ^ 2 ^ L / c) ≤ T * (δ / (Real.exp 1 * T)) :=
              mul_le_mul_of_nonneg_left hp hT0.le
          _ = δ / Real.exp 1 := by field_simp
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hTp1 : (T : ℝ) * ((c * q) ^ 2 ^ L / c) ≤ 1 :=
        hTp.trans ((div_le_one he).mpr (hδ1.trans he1))
      refine (NonMarkovianOverhead.one_add_pow_sub_one_le hrate0 hTp1).trans ?_
      calc Real.exp 1 * (T * ((c * q) ^ 2 ^ L / c)) ≤ Real.exp 1 * (δ / Real.exp 1) :=
            mul_le_mul_of_nonneg_left hTp he.le
        _ = δ := by field_simp
    have h0 : 0 ≤ (1 + (c * q) ^ 2 ^ L / c) ^ T - 1 := by
      have : (1 : ℝ) ≤ (1 + (c * q) ^ 2 ^ L / c) ^ T := one_le_pow₀ (by linarith)
      linarith
    gcongr
  · have h1 : (Fintype.card (towerS C L).L : ℝ) ≤ ((450 ^ L : ℕ) : ℝ) * T := by
      exact_mod_cast card_towerS_le C L
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1
    push_cast
    exact h2

end Constants

/-! ### Approximate gates: coherent over-rotations -/

section Rotation

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem inner_sum_smul (a a' : (Q → F2) → ℂ) (v : (Q → F2) → H) :
    inner ℂ (∑ y, a y • v y) (∑ y', a' y' • v y') =
      ∑ y, ∑ y', star (a y) * a' y' * inner ℂ (v y) (v y') := by
  rw [sum_inner]
  refine sum_congr rfl fun y _ => ?_
  rw [inner_smul_left, inner_sum, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  rw [inner_smul_right, ← mul_assoc]
  rfl

/-- `‖∑_y K x y • v y‖²` summed over `x`, for a family of matrices with `∑_b K_bᴴ K_b = c`. -/
theorem sum_norm_sq_mulVec {M : Bool → Matrix (Q → F2) (Q → F2) ℂ} {c : ℝ}
    (hM : ∑ b, (M b)ᴴ * M b = (c : ℂ) • 1) (v : (Q → F2) → H) :
    ∑ b, ∑ x, ‖∑ y, M b x y • v y‖ ^ 2 = c * ∑ y, ‖v y‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ w : H, ((‖w‖ : ℂ)) ^ 2 = inner ℂ w w := fun w =>
    (inner_self_eq_norm_sq_to_K w).symm
  simp only [e, inner_sum_smul]
  have hent : ∀ y y', ∑ b, ∑ x, star (M b x y) * M b x y' = if y = y' then (c : ℂ) else 0 := by
    intro y y'
    have := congrFun (congrFun hM y) y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  have hswap : ∀ f : Bool → (Q → F2) → (Q → F2) → (Q → F2) → ℂ,
      ∑ b, ∑ x, ∑ y, ∑ y', f b x y y' = ∑ y, ∑ y', ∑ b, ∑ x, f b x y y' := by
    intro f
    have h1 : ∀ b, ∑ x, ∑ y, ∑ y', f b x y y' = ∑ y, ∑ y', ∑ x, f b x y y' := fun b => by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    simp only [h1]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  rw [hswap]
  simp only [← sum_mul, hent, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]

omit [Fintype L] in
theorem sum_update_split (l : L) [Fintype L] (g : (L → Bool) → ℝ) :
    ∑ s, g s = ∑ s, if s l = false then ∑ b, g (Function.update s l b) else 0 := by
  rw [← sum_filter]
  simp only [Fintype.sum_bool]
  rw [sum_add_distrib]
  have h1 : ∑ s with s l = false, g (Function.update s l false) =
      ∑ s with s l = false, g s := sum_congr rfl fun s hs => by
        rw [← (mem_filter.mp hs).2, Function.update_eq_self]
  have h2 : ∑ s with s l = false, g (Function.update s l true) = ∑ s with s l = true, g s := by
    refine sum_nbij' (fun s => Function.update s l true) (fun s => Function.update s l false)
      (fun s _ => by simp) (fun s _ => by simp) (fun s hs => ?_) (fun s hs => ?_) fun _ _ => rfl
    · rw [Function.update_idem, ← (mem_filter.mp hs).2, Function.update_eq_self]
    · rw [Function.update_idem, ← (mem_filter.mp hs).2, Function.update_eq_self]
  rw [h1, h2, ← sum_filter_add_sum_filter_not univ (fun s => s l = true) g]
  congr 1

/-- **The norm of a location with the identity on the bath**: if `∑_b M_bᴴ M_b = c`, the location
has norm at most `√c` (`c = 1`: an instrument, which is a contraction). -/
theorem norm_slotOp_le (l : L) {M : Bool → Matrix (Q → F2) (Q → F2) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∑ b, (M b)ᴴ * M b = (c : ℂ) • 1) :
    ‖slotOp (H := H) l M (fun _ => ContinuousLinearMap.id ℂ H)‖ ≤ Real.sqrt c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c) fun Ψ => ?_
  have hsq : ‖slotOp (H := H) l M (fun _ => ContinuousLinearMap.id ℂ H) Ψ‖ ^ 2 ≤
      c * ‖Ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [slotOp_apply, ContinuousLinearMap.id_apply]
    rw [sum_update_split l]
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    split_ifs with hs
    · have e : ∀ b, Function.update (Function.update s l b) l false = s := fun b => by
        rw [Function.update_idem, ← hs, Function.update_eq_self]
      simp only [Function.update_self, e]
      rw [sum_norm_sq_mulVec hM]
    · exact mul_nonneg hc (sum_nonneg fun _ _ => by positivity)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
theorem slotOp_sub (l : L) [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (M M' : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H) :
    slotOp l M E - slotOp l M' E = slotOp l (M - M') E := by
  ext Ψ p
  simp only [_root_.sub_apply, PiLp.sub_apply, slotOp_apply, Pi.sub_apply,
    Matrix.sub_apply, sub_smul, sum_sub_distrib]

/-- **The coherent over-rotation** `exp(-i θ Z_q) = cos θ - i sin θ Z_q`: the systematic error of
an approximate gate (Section 15.1.1). -/
noncomputable def zRot (θ : ℝ) (q : Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  (Real.cos θ : ℂ) • 1 + (-(Complex.I * Real.sin θ)) • pmat 0 (Pi.single q 1)

theorem conj_mul_pauli (Z : Matrix (Q → F2) (Q → F2) ℂ) (hZ : Zᴴ = Z) (hZZ : Z * Z = 1)
    (a b : ℂ) : (a • (1 : Matrix (Q → F2) (Q → F2) ℂ) + b • Z)ᴴ * (a • 1 + b • Z) =
      (star a * a + star b * b) • 1 + (star a * b + star b * a) • Z := by
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hZ]
  simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hZZ]
  module

theorem cos_sq_add_sin_sq_C (θ : ℝ) : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
    Complex.ofReal_one]

theorem zRot_conj_mul (θ : ℝ) (q : Q) : (zRot θ q)ᴴ * zRot θ q = 1 := by
  rw [zRot, conj_mul_pauli _ (pmat_single_conjTranspose' q) (pmatZ_mul_self q)]
  have hcs := cos_sq_add_sin_sq_C θ
  have h1 : star (Real.cos θ : ℂ) * Real.cos θ + star (-(Complex.I * Real.sin θ)) *
      (-(Complex.I * Real.sin θ)) = 1 := by
    simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have h2 : star (Real.cos θ : ℂ) * (-(Complex.I * Real.sin θ)) +
      star (-(Complex.I * Real.sin θ)) * Real.cos θ = 0 := by
    simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

theorem zRot_sub_conj_mul (θ : ℝ) (q : Q) :
    (zRot θ q - 1)ᴴ * (zRot θ q - 1) = ((2 - 2 * Real.cos θ : ℝ) : ℂ) • 1 := by
  have e : zRot θ q - 1 =
      ((Real.cos θ : ℂ) - 1) • 1 + (-(Complex.I * Real.sin θ)) • pmat 0 (Pi.single q 1) := by
    rw [zRot, sub_smul, one_smul]
    abel
  rw [e, conj_mul_pauli _ (pmat_single_conjTranspose' q) (pmatZ_mul_self q)]
  have h1 : star ((Real.cos θ : ℂ) - 1) * ((Real.cos θ : ℂ) - 1) +
      star (-(Complex.I * Real.sin θ)) * (-(Complex.I * Real.sin θ)) =
        ((2 - 2 * Real.cos θ : ℝ) : ℂ) := by
    simp only [Complex.star_def, map_neg, map_mul, map_sub, map_one, Complex.conj_ofReal,
      Complex.conj_I]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination cos_sq_add_sin_sq_C θ - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have h2 : star ((Real.cos θ : ℂ) - 1) * (-(Complex.I * Real.sin θ)) +
      star (-(Complex.I * Real.sin θ)) * ((Real.cos θ : ℂ) - 1) = 0 := by
    simp only [Complex.star_def, map_neg, map_mul, map_sub, map_one, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [h1, h2, zero_smul, add_zero]

theorem isLocalMat_zRot (θ : ℝ) {q : Q} {S : Finset Q} (hq : q ∈ S) : IsLocalMat S (zRot θ q) :=
  ((isLocalMat_one S).smul _).add
    ((isLocalMat_pmat (zero_mem_supF S) (single_mem_supF q 1 hq)).smul _)

/-- The over-rotation amplitude `√(2 - 2 cos θ) = 2 |sin (θ / 2)|` is at most `|θ|`. -/
theorem sqrt_two_sub_two_cos_le (θ : ℝ) : Real.sqrt (2 - 2 * Real.cos θ) ≤ |θ| := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

end Rotation

section RotNoise

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The first qubit of a location. -/
def opQ {Q : Type} : Op Q → Q
  | .prep q => q
  | .cnot a _ _ => a
  | .meas q => q
  | .wait q => q

theorem opQ_mem {Q : Type} [DecidableEq Q] (op : Op Q) : opQ op ∈ opSupp op := by
  cases op <;> simp [opQ, opSupp]

/-- The operation of a location of a circuit. -/
noncomputable def opOf (D : STower.Circuit Out) (l : D.L) : Op D.Q :=
  Classical.choose (List.mem_map.mp (D.complete l))|>.2

theorem opOf_eq (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    (x.1, opOf D x.1) = x := by
  have h := Classical.choose_spec (List.mem_map.mp (D.complete x.1))
  have hinj := List.inj_on_of_nodup_map D.nodup h.1 hx h.2
  change (x.1, (Classical.choose (List.mem_map.mp (D.complete x.1))).2) = x
  rw [hinj]

theorem opOf_eq' (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    opOf D x.1 = x.2 := by
  exact (Prod.ext_iff.mp (opOf_eq D hx)).2

/-- The ideal Kraus operators of a location form an instrument. -/
theorem sum_idealK_conj (D : STower.Circuit Out) (x : D.L × Op D.Q) :
    ∑ b, (idealK D x b)ᴴ * idealK D x b = ((1 : ℝ) : ℂ) • 1 := by
  rw [Complex.ofReal_one, one_smul]
  exact ATower.sum_skraus_conj _ _ _ _ _ _

/-- **Approximate gates as coherent noise** (Section 15.1.1): every location of `D` is followed by
the coherent over-rotation `exp(-i θ Z)` on its first qubit, the bath being idle. This is coherent
noise of amplitude `√(2 - 2 cos θ)`, with ideal parts the ideal locations. -/
noncomputable def rotNoise (D : STower.Circuit Out) (θ : ℝ) :
    QNoise D H (Real.sqrt (2 - 2 * Real.cos θ)) where
  V l := slotOp l (fun b => zRot θ (opQ (opOf D l)) * idealK D (l, opOf D l) b)
    (fun _ => ContinuousLinearMap.id ℂ H)
  G l := slotOp l (fun b => idealK D (l, opOf D l) b) (fun _ => ContinuousLinearMap.id ℂ H)
  norm_V_le l := by
    have h := norm_slotOp_le (H := H) l (M := fun b => zRot θ (opQ (opOf D l)) *
      idealK D (l, opOf D l) b) zero_le_one (by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
        simp only [← Matrix.mul_assoc (zRot θ _)ᴴ, zRot_conj_mul, Matrix.one_mul]
        exact sum_idealK_conj D _)
    rwa [Real.sqrt_one] at h
  ideal x hx := ⟨fun _ => ContinuousLinearMap.id ℂ H, by rw [opOf_eq D hx]⟩
  local_fault x hx := by
    refine ⟨1, fun _ b => (zRot θ (opQ x.2) - 1) * idealK D x b,
      fun _ _ => ContinuousLinearMap.id ℂ H, fun _ b => ?_, ?_⟩
    · exact ((isLocalMat_zRot θ (opQ_mem x.2)).sub (isLocalMat_one _)).mul
        (isLocalMat_skraus _ _ _ _ _ _)
    · rw [Fin.sum_univ_one, slotOp_sub]
      simp only [opOf_eq' D hx, Prod.mk.eta]
      congr 1
      funext b
      simp only [Pi.sub_apply, sub_mul, Matrix.one_mul]
  norm_sub_le l := by
    rw [slotOp_sub]
    refine norm_slotOp_le (H := H) l (c := 2 - 2 * Real.cos θ)
      (by linarith [Real.cos_le_one θ]) ?_
    have e : ∀ b, ((fun b => zRot θ (opQ (opOf D l)) * idealK D (l, opOf D l) b) -
        fun b => idealK D (l, opOf D l) b) b =
          (zRot θ (opQ (opOf D l)) - 1) * idealK D (l, opOf D l) b := fun b => by
      simp [sub_mul]
    simp only [e, conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (zRot θ _ - 1)ᴴ, zRot_sub_conj_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, ← smul_sum]
    have hs := sum_idealK_conj D (l, opOf D l)
    rw [Complex.ofReal_one, one_smul] at hs
    rw [hs]

variable [DecidableEq Out] [Nontrivial H]

/-- **Theorem 15.5 for approximate gates on the quantum Clifford tower** (Section 15.1.1 with
Theorem 15.5): every over-rotation angle `|θ| < 1 / 10484640` is below threshold. For every
`ε > 0`, from some level on, the simulation of `C` with every location followed by
`exp(-i θ Z)` gives an impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_rot (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {θ : ℝ} (hθ : |θ| < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H,
      wrongProbQ C (towerS C L) ((rotNoise (towerS C L) θ).evolution (initVec _ _ h₀)) ≤
        ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProbQ (H := H) C hC (Real.sqrt_nonneg _)
    ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hε
  exact ⟨L₀, fun L hL h₀ => hL₀ L hL _ h₀⟩

/-- **The phase circuit under coherent over-rotations**: for `S² H |0⟩` measured in the `X` basis
(ideal outcome `1` with certainty, `STower.phaseMinus_ideal`), every over-rotation angle
`|θ| < 1 / 10484640` and every `ε > 0`, from some level of the tower on the wrong outcome `0` has
probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem phaseMinus_rot_wrong {θ : ℝ} (hθ : |θ| < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H,
      ∑ p with (towerS phaseMinus L).readout (regRec (towerS phaseMinus L).prog p.1) = false,
        ‖(rotNoise (towerS phaseMinus L) θ).evolution (initVec _ _ h₀) p‖ ^ 2 ≤
          ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProbQ_rot (H := H) phaseMinus prepFirstH_phaseMinus hθ hε
  refine ⟨L₀, fun L hL h₀ => le_trans (le_of_eq ?_) (hL₀ L hL h₀)⟩
  unfold wrongProbQ
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_univ, true_and]
  have h := congrFun phaseMinus_ideal
  rw [snoisy_ideal] at h
  rw [h]
  cases (towerS phaseMinus L).readout (regRec (towerS phaseMinus L).prog p.1) <;> simp

end RotNoise

end QCoh
