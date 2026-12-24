/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityUniv
import FTQCLean.FT.Hamiltonian.MixedThreshold
import FTQCLean.FT.Hamiltonian.PreWordThreshold

/-!
# Theorem 15.5 with every qubit coupled from time `0` and no regularity in time

The forms of Theorem 15.5 (p. 309) in which a qubit is coupled to the bath before its first
location (`QHam.HamSimulatesPre`, `QHam.FFSimulatesPre`, `QHam.FFSimulatesWrongPre`) ask the
Hamiltonian of the bath and the couplings to be continuous in time. Definition 15.2 (p. 308)
states no regularity in time. Here these forms are stated for every Hamiltonian of the bath
integrable over the computation and every strongly measurable coupling of each qubit of norm at
most `η`. The Hamiltonian model of the level is chosen before them.

## Main definitions

* `QHam.HamSimulatesPreReg`, `QHam.FFSimulatesPreReg`, `QHam.FFSimulatesPreRegMixed`,
  `QHam.FFSimulatesWrongPreReg`.

## Main statements

* `QHam.exists_hamModel_pfill_noise`, `QHam.exists_ffHamModelP_noise`: the Hamiltonian models of
  the scheduled circuits with their prewaits carry every integrable bath Hamiltonian and
  measurable coupling.
* `QHam.exists_level_statDist_towerW_pre_reg`, `QHam.exists_level_polylog_statDist_towerW_pre_reg`,
  `QHam.exists_level_statDist_clifford_hamiltonian_pre_reg`: Clifford circuits.
* `QHam.thm155WordDistance_pre_reg`, `QHam.thm155WordDistance_pre_mixed_reg`,
  `QHam.thm155GateSetDistance_pre_reg`, `QHam.thm155GateSetDistance_pre_mixed_reg`,
  `QHam.exists_threshold_word_hamiltonian_pre_reg`: words and gate sets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309); Section 15.1.1.
-/

open Matrix Finset MeasureTheory

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

section Model

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 for a scheduled circuit with its prewaits, with
no regularity in time.** As `QHam.exists_hamModel_pfill`: the model is chosen first, and it
carries every integrable bath Hamiltonian and every strongly measurable coupling of norm at
most `η`, the sum of the coupling terms at every time being the sum of the `g q` over the
qubits that are not done at the step. -/
theorem exists_hamModel_pfill_noise (D : STower.Circuit Out) (σ : D.L → ℕ)
    (hσ : IsSched D.prog σ) (hfull : IsFull D.prog σ) :
    ∃ M : HamModel (pfill D σ ∅) H (Fintype.card (pfill D σ ∅).Q - 1),
      M.steps = wsteps σ ∧ M.time = ptime D.prog σ ∅ ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H),
        (∀ s, IsSelfAdjoint (HB s)) →
        (∀ s, HB s ∈ qloc (pfill D σ ∅).L H (∅ : Finset (pfill D σ ∅).Q)) →
        IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
        ∀ (g : (pfill D σ ∅).Q → ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (pfill D σ ∅).L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N : M.Noise, N.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) ∧
            ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
              ∑ q with ¬ Done D.prog σ j q, g q (j + s) := by
  obtain ⟨M, hsteps, htime, hloc, hM⟩ := exists_hamModel_sched_noise (H := H) (pfill D σ ∅)
    (ptime D.prog σ ∅) (wsteps σ) (isSched_pprog hσ ∅) (sorted_pprog D.prog σ ∅)
    (ptime_lt D.prog σ ∅) (Nat.succ_pos _)
  refine ⟨M, hsteps, htime, hloc, fun HB hB hBm hBi g hg hgm hgi η hη hgη => ?_⟩
  obtain ⟨N, h1, h2, h3⟩ := hM HB hB hBm hBi g hg hgm hgi hη hgη
  refine ⟨N, h1, h2, fun j hj s hs => ?_⟩
  rw [h3 j hj s hs, sum_filter, sum_filter]
  exact Finset.sum_congr rfl fun q _ =>
    if_congr (busy_pfill_iff_not_done hfull (hsteps ▸ hj) q) rfl rfl

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 on the scheduled tower with magic states and its
prewaits, with no regularity in time of the bath and of the coupling.** As
`QHam.exists_ffHamModelP`: the model with feed-forward of the level `n` with its prewaits is
chosen first, with at most two coupling terms at every location, and it carries every
integrable bath Hamiltonian and every strongly measurable coupling of norm at most `η`, the sum
of the coupling terms at every time being the sum of the `g q` over the coupled qubits. -/
theorem exists_ffHamModelP_noise (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) :
    ∃ Mh : FFHamModel ((jlevelP M n).toI σ) H (Fintype.card (jlevelP M n).B.Q - 1),
      Mh.time = jtimeP M n ∧ (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg (jlevelP M n).B.L (jlevelP M n).B.Q) H),
        (∀ s, IsSelfAdjoint (HB s)) →
        (∀ s, HB s ∈ qloc (jlevelP M n).B.L H (∅ : Finset (jlevelP M n).B.Q)) →
        IntegrableOn HB (Set.Icc 0 (Mh.steps : ℝ)) →
        ∀ (g : (jlevelP M n).B.Q → ℝ →
            CoherentTower.Op (Cfg (jlevelP M n).B.L (jlevelP M n).B.Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (jlevelP M n).B.L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (Mh.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N : Mh.Noise, N.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖N.hSB a s‖ ≤ η) ∧
            ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
              ∑ q with PreCoupled (jlevelW M n) (jtimeW M n) j q, g q (j + s) := by
  obtain ⟨M₀, hst, htime, hcount, hN₀⟩ := exists_hamModel_sched_noise (H := H) (jlevelP M n).B
    (jtimeP M n) (wsteps (jtimeW M n)) (isSched_pprog (isSched_jtimeW M n) _)
    (sorted_pprog _ _ _) (ptime_lt _ _ _) (Nat.succ_pos _)
  obtain ⟨Mh, h1, h2, -, -, h5⟩ := exists_ffHamModel_of_hamModel
    ((jgood_levelP M n).igood hσ) M₀ fun l l' h => by rw [htime]; exact rank_jtimeP M n l l' h
  refine ⟨Mh, h2.trans htime, by rw [h1, h5]; exact hcount,
    fun HB hB hBm hBi g hgs hgm hgi η hη hgη => ?_⟩
  rw [h1] at hBi hgi
  obtain ⟨N₀, hNB, hNη, hNsum⟩ := hN₀ HB hB hBm hBi g hgs hgm hgi hη hgη
  obtain ⟨N, hNB', hNh⟩ := FFHamModel.exists_noise_of_hamModel N₀ Mh h1 h2 h5
  refine ⟨N, hNB'.trans hNB, by rw [hNh, h1]; exact hNη, fun j hj s hs => ?_⟩
  rw [hNh]
  rw [h1] at hj
  refine (hNsum j hj s hs).trans ?_
  rw [sum_filter, sum_filter]
  exact sum_congr rfl fun q _ =>
    if_congr (busy_pfillW_iff _ _ (isFull_jtimeW M n) (hst ▸ hj) q) rfl rfl

end Model

section Clifford

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Out] [DecidableEq Out]

open scoped Classical in
variable (H) in
/-- **The circuit `D` with the schedule `σ` and its prewaits simulates the distribution `P`
within `ε` in the Hamiltonian model with coupling strength `η`, every qubit coupled from time
`0`, with no regularity in time** (Gottesman, Definition 15.2, p. 308). There is a Hamiltonian
model of `QHam.pfill D σ ∅` with its schedule such that for every self-adjoint Hamiltonian of
the bath integrable over the computation and every strongly measurable self-adjoint coupling of
each qubit of norm at most `η`, the model carries this bath Hamiltonian and coupling terms
whose sum at every time is the sum of the couplings of the qubits that are not done at the
step, and from every normalized state of the bath the outcome distribution is within
statistical distance `ε` of `P`.

Restricted relative to Definition 15.2: a qubit is not coupled after its last location. -/
def HamSimulatesPreReg (D : STower.Circuit Out) (σ : D.L → ℕ) (P : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : HamModel (pfill D σ ∅) H (Fintype.card (pfill D σ ∅).Q - 1),
    M.time = ptime D.prog σ ∅ ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H),
      (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc (pfill D σ ∅).L H (∅ : Finset (pfill D σ ∅).Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : (pfill D σ ∅).Q → ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (pfill D σ ∅).L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with ¬ Done D.prog σ j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 →
            statDist (outDistQ (readQ (pfill D σ ∅)) (N.evolution (initVec _ _ h₀))) P ≤ ε

/-- **The levels `k + 1` of the tower with its prewaits simulate the ideal distribution with no
regularity in time** within the bound of `QHam.statDist_ptowerW_le_of_hamModel` for `m = 2`:
the model is that of `QHam.exists_hamModel_pfill_noise`, and the bound for all models
continuous during each step passes to the limit (Lemma 15.6). -/
theorem hamSimulatesPreReg_towerW_succ (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 ≤ η) (hth : 2 * η ≤ 1 / cohW) (k : ℕ) {ε : ℝ}
    (hε : ((1 + NonMarkovianLevel.towerRate cohW 1 (2 * η) (k + 1)) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohW 1 (2 * η) (k + 1)) ^
          Fintype.card C.L - 1)) ≤ ε) :
    HamSimulatesPreReg H (towerW C τ (k + 1)) (timeW C τ (k + 1)) (C.bornLaw 0) η ε := by
  obtain ⟨M, -, hMt, hMm, hM⟩ := exists_hamModel_pfill_noise (H := H) (towerW C τ (k + 1))
    (timeW C τ (k + 1)) (isSched_towerW C τ hτ (k + 1)) (isFull_towerW C τ hfull (k + 1))
  refine ⟨M, hMt, fun HB hB hBm hBi g hg hgm hgi hgη => ?_⟩
  obtain ⟨N, hNB, hNη, hNs⟩ := hM HB hB hBm hBi g hg hgm hgi hη hgη
  refine ⟨N, hNB, hNs, fun h₀ hn₀ => ?_⟩
  refine N.evolution_mem_of_isClosed (S := {U | statDist (outDistQ
      (readQ (pfill (towerW C τ (k + 1)) (timeW C τ (k + 1)) ∅))
      (U (initVec _ _ h₀))) (C.bornLaw 0) ≤ ε}) hNη
    (isClosed_le (by unfold statDist outDistQ; fun_prop) continuous_const)
    fun M' hst _ _ hcl hη' => ?_
  have h := statDist_ptowerW_le_of_hamModel C τ hC hτ hfull (k + 1) M' hη'
    (fun l => by rw [hcl, hst]; exact hMm _) (by rw [Nat.cast_ofNat]; exact hth) h₀ hn₀
  rw [Nat.cast_ofNat] at h
  exact h.trans hε

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, the
threshold, every qubit coupled from time `0`, with no regularity in time of the bath and of
the coupling** (Gottesman, Theorem 15.5, p. 309). As `QHam.exists_level_statDist_towerW_pre`,
for every Hamiltonian of the bath integrable over the computation and every strongly measurable
coupling of each qubit of norm at most `η` (`QHam.HamSimulatesPreReg`).

Restricted relative to the book: Clifford circuits; a qubit is not coupled after its last
location; the bath starts in a pure state; the Hamiltonian of the bath is bounded at each
time. -/
theorem exists_level_statDist_towerW_pre_reg (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesPreReg H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η ε := by
  have hq₀ : 0 ≤ 2 * η := by positivity
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohW_pos one_ne_zero hq₀
    (by rw [thresholdRate_cohW]; exact hlt) (Fintype.card C.L)
    (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀ + 1, fun L hL => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hL)
  refine hamSimulatesPreReg_towerW_succ C τ hC hτ hfull hη hlt.le k ?_
  have he := hL₀ (k + 1) (by omega)
  have he0 := one_add_pow_sub_one_nonneg
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohW_pos hq₀ (k + 1)) (Fintype.card C.L)
  refine (mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_
  linarith [he.trans_le (min_le_right _ _)]

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, with its
overhead, every qubit coupled from time `0`, with no regularity in time** (Gottesman,
Theorem 15.5, p. 309). As `QHam.exists_level_polylog_statDist_towerW_pre`, with the same level
and the same size, for every integrable Hamiltonian of the bath and every strongly measurable
coupling of each qubit of norm at most `η`. The restrictions are those of
`QHam.exists_level_statDist_towerW_pre_reg`. -/
theorem exists_level_polylog_statDist_towerW_pre_reg (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 < η) (hlt : 2 * η < 1 / cohW) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, HamSimulatesPreReg H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η (5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * (2 * η)))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  set q : ℝ := 2 * η with hqdef
  have hq : 0 < q := by positivity
  set c : ℝ := cohW with hcdef
  set T := Fintype.card C.L with hT
  have hc : 0 < c := cohW_pos
  have hcq : c * q < 1 := by
    calc c * q < c * (1 / c) := by gcongr
      _ = 1 := by field_simp
  have hcq0 : 0 < c * q := mul_pos hc hq
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L := ⌈Real.logb 2 x⌉₊ with hL
  have h2L : x ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ ≤ (2 : ℝ) ^ (((L + 1 : ℕ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Nat.le_succ L)
      _ = ((2 ^ (L + 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  refine ⟨L + 1, hamSimulatesPreReg_towerW_succ C τ hC hτ hfull hη.le hlt.le L ?_, ?_⟩
  · rw [CoherentTower.towerRate_eq_iterate cohW_pos le_rfl, iterate_sq_eq hc.ne']
    have hrate0 : 0 ≤ (c * q) ^ 2 ^ (L + 1) / c := by positivity
    have hbound : (1 + (c * q) ^ 2 ^ (L + 1) / c) ^ T - 1 ≤ δ := by
      rcases Nat.eq_zero_or_pos T with hT0 | hTpos
      · rw [hT0, pow_zero, sub_self]
        exact hδ.le
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
      have he := Real.exp_pos 1
      have hδ' : 0 < c * δ / (Real.exp 1 * T) := by positivity
      have hlog : Real.log (c * δ / (Real.exp 1 * T)) / Real.log (c * q) ≤
          ((2 ^ (L + 1) : ℕ) : ℝ) := by
        refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans h2L)
        have h1 : Real.log (c * δ / (Real.exp 1 * T)) = -Real.log (Real.exp 1 * T / (c * δ)) := by
          rw [← Real.log_inv, inv_div]
        have h2 : Real.log (c * q) = -Real.log (1 / (c * q)) := by
          rw [← Real.log_inv, one_div, inv_inv]
        rw [h1, h2, neg_div_neg_eq]
      have hpow := pow_le_of_log_div_log_le hcq0 hcq hδ' hlog
      have hp : (c * q) ^ 2 ^ (L + 1) / c ≤ δ / (Real.exp 1 * T) := by
        rw [div_le_iff₀ hc]
        calc (c * q) ^ 2 ^ (L + 1) ≤ c * δ / (Real.exp 1 * T) := hpow
          _ = δ / (Real.exp 1 * T) * c := by ring
      have hTp : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ δ / Real.exp 1 := by
        calc (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ T * (δ / (Real.exp 1 * T)) :=
              mul_le_mul_of_nonneg_left hp hT0.le
          _ = δ / Real.exp 1 := by field_simp
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hTp1 : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ 1 :=
        hTp.trans ((div_le_one he).mpr (hδ1.trans he1))
      refine (NonMarkovianOverhead.one_add_pow_sub_one_le hrate0 hTp1).trans ?_
      calc Real.exp 1 * (T * ((c * q) ^ 2 ^ (L + 1) / c)) ≤ Real.exp 1 * (δ / Real.exp 1) :=
            mul_le_mul_of_nonneg_left hTp he.le
        _ = δ := by field_simp
    have h0 := one_add_pow_sub_one_nonneg hrate0 T
    refine (mul_two_add_three_mul_le h0 (hbound.trans hδ1)).trans ?_
    linarith
  · have h1 : (Fintype.card (towerW C τ (L + 1)).L : ℝ) ≤ ((810000 ^ (L + 1) : ℕ) : ℝ) * T := by
      exact_mod_cast card_towerW_le C τ hτ hfull (L + 1)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 810000) hx1
    push_cast
    rw [pow_succ, mul_comm, _root_.sq, mul_assoc]
    gcongr

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2, for every Clifford circuit,
every qubit coupled from time `0`, with no regularity in time of the bath and of the coupling**
(Gottesman, Theorem 15.5, p. 309). As `QHam.exists_level_statDist_clifford_hamiltonian_pre`,
for every integrable Hamiltonian of the bath and every strongly measurable coupling of each
qubit of norm at most `η`. The restrictions are those of
`QHam.exists_level_statDist_towerW_pre_reg`. -/
theorem exists_level_statDist_clifford_hamiltonian_pre_reg (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesPreReg H (towerH C L) (timeH C L) (C.bornLaw 0) η ε := by
  have h := exists_level_statDist_towerW_pre_reg (H := H) (wfill C (seqTime C))
    (wtime C.prog (seqTime C)) (prepFirstH_wfill C _ (isSched_seqTime C) hC)
    (isSched_wprog (isSched_seqTime C)) (isFull_wprog _ _) hη hlt hε
  rw [bornLaw_wfill_zero C _ (isSched_seqTime C)] at h
  exact h

end Clifford

section Simulates

variable {Out : Type} [DecidableEq Out] [Fintype Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A level with its prewaits simulates `ideal` within statistical distance `ε` in the
Hamiltonian model with coupling strength `η`, with no regularity in time** (Gottesman,
Definition 15.2, p. 308). There is a Hamiltonian model with feed-forward of the level `lv` with
its prewaits along the schedule `τ` such that for every self-adjoint Hamiltonian of the bath
integrable over the computation and every strongly measurable self-adjoint coupling of each
qubit of norm at most `η`, the model carries this bath Hamiltonian and coupling terms whose sum
at every time is the sum of the couplings of the coupled qubits (`QHam.PreCoupled`), and from
the register state `φ₀` and every normalized state of the bath the distribution of the outcomes
is within statistical distance `ε` of `ideal`.

Restricted relative to Definition 15.2: as `QHam.FFSimulatesPre`. -/
def FFSimulatesPreReg {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
    (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : FFHamModel ((lv.pfillW τ).toI σ) H (Fintype.card (lv.pfillW τ).B.Q - 1),
    M.time = ptime lv.B.prog τ lv.preT ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
      (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc (lv.pfillW τ).B.L H (∅ : Finset (lv.pfillW τ).B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : (lv.pfillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (lv.pfillW τ).B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with PreCoupled lv τ j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 →
            statDist (outDistQ (fun p => A.C.readout (((lv.pfillW τ).toI σ).dec
              (regRec (lv.pfillW τ).B.prog p.1))) (N.evolution (vec 0 φ₀ h₀))) ideal ≤ ε

open scoped Classical in
variable (H) in
/-- **A level with its prewaits simulates `ideal` within statistical distance `ε` from every
mixed state of the bath, with no regularity in time**: `QHam.FFSimulatesPreReg` with the
outcome distribution from a mixed state `ρ` of the bath. The model, the bath Hamiltonian and
the coupling do not depend on `ρ`. -/
def FFSimulatesPreRegMixed {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
    (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : FFHamModel ((lv.pfillW τ).toI σ) H (Fintype.card (lv.pfillW τ).B.Q - 1),
    M.time = ptime lv.B.prog τ lv.preT ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
      (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc (lv.pfillW τ).B.L H (∅ : Finset (lv.pfillW τ).B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : (lv.pfillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (lv.pfillW τ).B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with PreCoupled lv τ j q, g q (j + s)) ∧
          ∀ {J : Type} (ρ : BathMixture H J),
            statDist (ρ.law fun h => outDistQ (fun p => A.C.readout (((lv.pfillW τ).toI σ).dec
              (regRec (lv.pfillW τ).B.prog p.1))) (N.evolution (vec 0 φ₀ h))) ideal ≤ ε

open scoped Classical in
variable (H) in
/-- **A level with its prewaits simulates `ideal` up to impossible outcomes of probability
`δ`, with no regularity in time**: as `QHam.FFSimulatesPreReg`, with the total probability of
the outcomes of `ideal`-probability zero at most `ε`, from every normalized state of the
bath. -/
def FFSimulatesWrongPreReg {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
    (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : FFHamModel ((lv.pfillW τ).toI σ) H (Fintype.card (lv.pfillW τ).B.Q - 1),
    M.time = ptime lv.B.prog τ lv.preT ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
      (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc (lv.pfillW τ).B.L H (∅ : Finset (lv.pfillW τ).B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : (lv.pfillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (lv.pfillW τ).B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with PreCoupled lv τ j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 →
            wrongProbFF ideal ((lv.pfillW τ).toI σ) (N.evolution (vec 0 φ₀ h₀)) ≤ ε

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] {lv : JLevel A R}
  {τ : lv.B.L → ℕ} {σ : Matrix (R → F2) (R → F2) ℂ} {φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ}
  {ideal ideal' : Out → ℝ} {η ε ε' δ : ℝ}

/-- **The pure form implies the mixed form** on a level with its prewaits, with no regularity
in time. -/
theorem FFSimulatesPreReg.mixed (h : FFSimulatesPreReg H lv τ σ φ₀ ideal η ε) :
    FFSimulatesPreRegMixed H lv τ σ φ₀ ideal η ε := by
  obtain ⟨M, h1, h⟩ := h
  refine ⟨M, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := h HB hB hBm hBi g hgs hgm hgi hgη
  exact ⟨N, h2, h3, fun ρ => ρ.statDist_law_le h4⟩

/-- **The target of a simulation on a level with its prewaits, with no regularity in time, may
be replaced by a close distribution**, with the same model and the same noise. -/
theorem FFSimulatesPreReg.triangle (h : FFSimulatesPreReg H lv τ σ φ₀ ideal η ε)
    (h' : statDist ideal ideal' ≤ ε') (hδ : ε + ε' ≤ δ) :
    FFSimulatesPreReg H lv τ σ φ₀ ideal' η δ := by
  obtain ⟨M, h1, h⟩ := h
  refine ⟨M, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := h HB hB hBm hBi g hgs hgm hgi hgη
  exact ⟨N, h2, h3, fun h₀ hh₀ => by
    linarith [h4 h₀ hh₀, statDist_triangle (outDistQ (fun p => A.C.readout
      (((lv.pfillW τ).toI σ).dec (regRec (lv.pfillW τ).B.prog p.1)))
      (N.evolution (vec 0 φ₀ h₀))) ideal ideal']⟩

end Simulates

universe u

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, every
qubit coupled before its first location and no regularity in time of the bath and of the
coupling** (Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2, p. 308). As
`QHam.thm155WordDistance_pre`, with the same threshold, the same levels and the same size
bound, for every Hamiltonian of the bath integrable over the computation and every strongly
measurable coupling of each qubit of norm at most `η`; the model of the level is chosen before
them.

Restrictions with respect to the book's statement: those of `QHam.thm155WordDistance_pre` other
than the continuity in time; the Hamiltonian of the bath is bounded at each time. -/
theorem thm155WordDistance_pre_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPreReg H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillP_le_rw.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, h⟩ := exists_rounds_level_word ha hb (by positivity : 0 ≤ 2 * η)
    (two_mul_lt_of_lt hηT) hδ gl
  obtain ⟨hs, h2η, haη, hN₀, -, -, he⟩ := h n le_rfl
  refine ⟨r, n, hs, ?_⟩
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  obtain ⟨Mh, h1, h4, hN⟩ := exists_ffHamModelP_noise (H := H) F isDensity_sigmaT n
  refine ⟨Mh, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨Nz, hNB, hNη, hNsum⟩ := hN HB hB hBm hBi g hgs hgm hgi hη0 hgη
  refine ⟨Nz, hNB, hNsum, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  exact Nz.evolution_mem_of_isClosed (S := {U | statDist (outDistQ _ (U (vec 0 _ h₀))) _ ≤ _})
    hNη (isClosed_le (by unfold statDist outDistQ; fun_prop) continuous_const)
    fun M' hst _ _ hcl hη' => (hab (ccirc gl.get) (cmag gl.get) r n M' hη'
      (fun l => by rw [hcl, hst]; exact h4 (Sum.inl l)) h2η haη hN₀ h₀ hh₀).trans he

/-- **Theorem 15.5 for words, with the statistical distance, a mixed initial state of the bath,
every qubit coupled before its first location and no regularity in time**:
`QHam.thm155WordDistance_pre_reg` with the outcome distribution from every mixed state of the
bath. -/
theorem thm155WordDistance_pre_mixed_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPreRegMixed H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_pre_reg.{u}
  refine ⟨pT, hpT, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, every
qubit coupled before its first location and no regularity in time of the bath and of the
coupling** (Gottesman, Theorem 15.5, p. 309, with Section 15.1.1). As
`QHam.thm155GateSetDistance_pre`, for every integrable Hamiltonian of the bath and every
strongly measurable coupling of each qubit of norm at most `η`. The restrictions are those of
`QHam.thm155GateSetDistance_pre` other than the continuity in time. -/
theorem thm155GateSetDistance_pre_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPreReg H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_pre_reg.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  exact ⟨gl, hlen, r, n, hsz, hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath, every qubit coupled before its first location and no regularity in
time**: `QHam.thm155GateSetDistance_pre_reg` with the outcome distribution from every mixed
state of the bath. -/
theorem thm155GateSetDistance_pre_mixed_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesPreRegMixed H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_pre_reg.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, r, n, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, hlen, r, n, hsz, hS.mixed⟩

end GateSet

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, every qubit
coupled before its first location, with no regularity in time of the bath and of the coupling**
(Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2). As
`QHam.exists_threshold_word_hamiltonian_pre`, with the same threshold and the same levels, for
every integrable Hamiltonian of the bath and every strongly measurable coupling of each qubit
of norm at most `η`: an outcome that the word never gives has probability at most `δ`.

Restrictions with respect to the book's statement: those of
`QHam.exists_threshold_word_hamiltonian_pre` other than the continuity in time; the Hamiltonian
of the bath is bounded at each time. -/
theorem exists_threshold_word_hamiltonian_pre_reg : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesWrongPreReg H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_wrongProbFF_distillP_le.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, h⟩ := exists_rounds_level_word ha hb (by positivity : 0 ≤ 2 * η)
    (two_mul_lt_of_lt hηT) hδ gl
  obtain ⟨hs, h2η, haη, hN₀, -, he, -⟩ := h n le_rfl
  refine ⟨r, n, hs, ?_⟩
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  obtain ⟨Mh, h1, h4, hN⟩ := exists_ffHamModelP_noise (H := H) F isDensity_sigmaT n
  refine ⟨Mh, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨Nz, hNB, hNη, hNsum⟩ := hN HB hB hBm hBi g hgs hgm hgi hη0 hgη
  refine ⟨Nz, hNB, hNsum, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  exact Nz.evolution_mem_of_isClosed (S := {U | wrongProbFF _ _ (U (vec 0 _ h₀)) ≤ _})
    hNη (isClosed_le (by unfold wrongProbFF; fun_prop) continuous_const)
    fun M' hst _ _ hcl hη' => (hab (ccirc gl.get) (cmag gl.get) r n M' hη'
      (fun l => by rw [hcl, hst]; exact h4 (Sum.inl l)) h2η haη hN₀ h₀).trans
        (by rwa [hh₀, mul_one])

end QHam
