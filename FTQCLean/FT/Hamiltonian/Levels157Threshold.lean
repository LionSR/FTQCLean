/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Levels157Family
import FTQCLean.FT.Hamiltonian.WaitThreshold

/-!
# Lemma 15.7 iterated: the threshold for families of fault-path operators

The conclusion of the iteration of Lemma 15.7 (Gottesman, eqs. (15.91)-(15.104)): the family of
fault-path operators of the level-`k` simulation of `C`, decoded by one decoder for all fault
paths, is a family of fault-path operators of `C` with the rate `p_k`,
`p_k / p_T = (p / p_T) ^ (2 ^ k)`, so that its total operator is the ideal circuit up to a term of
norm at most `(1 + p_k) ^ T - 1`, `T` the number of locations of `C`. This gives the threshold
theorem for every such family (`QHam.IsFaultFamily`), whether or not it comes from a Hamiltonian;
the Hamiltonian models of Definition 15.2 are the special case of Lemma 15.6
(`QHam.HamModel.isFaultFamily_fam`).

## Main definitions

* `QHam.HamModel.fam`: the fault-path operators of a Hamiltonian model, on the initial states of
  the bath.

## Main statements

* `QHam.towerW_add`: the levels above the level `j` are the tower over the level `j`, so that the
  theorems on `k` levels relate any two levels of the tower.
* `QHam.exists_uniformTowerReduction`: **Lemma 15.7 for `k` levels of concatenation of a
  Hamiltonian model, one decoder for all fault paths, all models and all rates.**
* `QHam.IsFaultFamily.statDist_le`: a family of rate `p` on `C` has an outcome distribution within
  `e (2 + 3 e)` of the ideal one, `e = (1 + p) ^ T - 1` (eqs. (15.97)-(15.104)).
* `QHam.IsFaultFamily.statDist_towerW_le`: the same after `k` levels, with the rate `p_k`.
* `QHam.exists_level_statDist_of_isFaultFamily`: **the threshold theorem for families of
  fault-path operators** with a rate `p < p_T = 1 / QHam.cohW`.
* `QHam.exists_level_polylog_statDist_of_isFaultFamily`: the same with the overhead,
  polylogarithmic in `T / ε`.
* `QHam.exists_level_statDist_clifford_of_isFaultFamily`: the threshold theorem for every
  Clifford circuit, with the schedule constructed.

Restricted relative to the book: Clifford circuits, the gadgets of the Steane code, circuits
scheduled with their waiting steps as locations (`CSSTower.IsSched`, `CSSTower.IsFull`; the
schedule is constructed in the last theorem), and the rate of `QHam.HamModel.levelReduction` in
place of that of eq. (15.66).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3: Theorem 15.5, Lemmas 15.6 and 15.7 (p. 312), eqs. (15.91)-(15.104).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The levels of the tower -/

/-- **The tower with its schedules above the level `j`** is the tower over the level `j`. -/
theorem towerWT_add (C : STower.Circuit Out) (τ : C.L → ℕ) (j : ℕ) :
    ∀ i : ℕ, towerWT C τ (j + i) = towerWT (towerW C τ j) (timeW C τ j) i
  | 0 => rfl
  | i + 1 => by
    have h := towerWT_add C τ j i
    change (⟨wfill (sft (towerWT C τ (j + i)).circ.fixC)
        (sftTime (towerWT C τ (j + i)).circ.fixC (towerWT C τ (j + i)).time),
      wtime (sft (towerWT C τ (j + i)).circ.fixC).prog
        (sftTime (towerWT C τ (j + i)).circ.fixC (towerWT C τ (j + i)).time)⟩ : Timed Out) = _
    rw [h]
    rfl

/-- **The levels above the level `j` of the tower are the tower over the level `j`**: the theorems
on `k` levels apply between any two levels (eq. (15.94)). -/
theorem towerW_add (C : STower.Circuit Out) (τ : C.L → ℕ) (j i : ℕ) :
    towerW C τ (j + i) = towerW (towerW C τ j) (timeW C τ j) i :=
  congrArg Timed.circ (towerWT_add C τ j i)

/-- The rate of the level `k` (eqs. (15.95) and (15.96)): `p_k = p_T (p / p_T) ^ (2 ^ k)` with
`p_T = 1 / c`. -/
theorem towerRate_cohW_eq (p : ℝ) (k : ℕ) :
    NonMarkovianLevel.towerRate cohW 1 p k = (cohW * p) ^ 2 ^ k / cohW := by
  rw [CoherentTower.towerRate_eq_iterate cohW_pos le_rfl, iterate_sq_eq cohW_pos.ne']

/-! ### Hamiltonian models -/

section Ham

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The initial states**: a state of the bath with the clear register and the qubits in `|0…0⟩`,
as an isometry. -/
noncomputable def initI (L Q : Type) [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →ₗᵢ[ℂ] StateSp (Cfg L Q) H where
  toFun := initVec L Q
  map_add' h h' := by
    ext p
    simp [initVec_eq_tensV, tensV_apply]
  map_smul' c h := by
    rw [initVec_eq_tensV, initVec_eq_tensV, ← smul_tensV]
    rfl
  norm_map' := norm_initVec L Q

variable [CompleteSpace H]

/-- **The fault-path operators of a Hamiltonian model** on the initial states of the bath. -/
noncomputable def HamModel.fam {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)
    (Φ : Finset D.L) : H →L[ℂ] StateSp (Cfg D.L D.Q) H :=
  M.W Φ ∘L (initI D.L D.Q H).toContinuousLinearMap

/-- The total operator of a Hamiltonian model is its evolution. -/
theorem HamModel.sum_fam_apply {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r) (h₀ : H) :
    (∑ Φ, M.fam Φ) h₀ = M.evolution (initVec _ _ h₀) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact PiLp.ext fun _ => Subsingleton.elim _ _
  · rw [← M.sum_W, _root_.sum_apply, _root_.sum_apply]
    rfl

/-- **A Hamiltonian model gives a locally bounded family of fault-path operators** (Lemma 15.6):
with coupling terms of norm at most `η`, at most `m` of them at each location, the rate is
`m η`. -/
theorem HamModel.isFaultFamily_fam {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r) {η : ℝ}
    {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) : IsFaultFamily D M.fam (m * η) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  refine ⟨fun Φ h₀ => M.W_mem_runSpan Φ h₀, fun S => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (prod_nonneg fun _ _ => by positivity)
    fun h₀ => ?_
  rcases subsingleton_or_nontrivial H with hH | hH
  · have e : (∑ Φ with S ⊆ Φ, M.fam Φ) h₀ = 0 := PiLp.ext fun _ => Subsingleton.elim _ _
    rw [e, norm_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => by positivity) (norm_nonneg _)
  · calc ‖(∑ Φ with S ⊆ Φ, M.fam Φ) h₀‖
        = ‖(∑ Φ with S ⊆ Φ, M.W Φ) (initVec D.L D.Q h₀)‖ := by
          rw [_root_.sum_apply, _root_.sum_apply]
          rfl
      _ ≤ ‖∑ Φ with S ⊆ Φ, M.W Φ‖ * ‖initVec D.L D.Q h₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (∏ l ∈ S, (m : ℝ) * η) * ‖h₀‖ := by
          rw [norm_initVec]
          gcongr
          refine (M.isLocallyBounded_W hη S).trans
            (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
          gcongr
          exact_mod_cast hm l

/-- **Lemma 15.7 for `k` levels of concatenation, with one decoder for all fault paths**
(Gottesman, p. 312, eqs. (15.59)-(15.67), iterated as in eqs. (15.91)-(15.96)). Let `C` be a
scheduled Clifford circuit whose gates and measurements act on prepared qubits and in which no
alive qubit waits. For every level `k` there is a decoder from the level-`k` simulation to `C`
which depends on `C`, the schedule and `k` only, such that for every Hamiltonian model
(Definition 15.2) of the simulation with coupling terms of norm at most `η`, at most `m` of them
at each location, and `m η ≤ p_T`, `p_T = 1 / QHam.cohW`, the decoded operators `W' Ω` satisfy:

* `W' Ω` performs `C` ideally outside `Ω`, for every set `Ω` of locations of `C`, and
  `‖∑ Ξ ⊇ Ω, W' Ξ‖ ≤ p_k ^ |Ω|` with `p_k / p_T = (m η / p_T) ^ (2 ^ k)`;
* from every state `h₀` of the bath, `(∑ Ω, W' Ω) h₀` has the norm of `h₀` and the outcome
  distribution of the simulation.

**Book erratum:** the rate of one level is that of `QHam.HamModel.levelReduction`. -/
theorem exists_uniformTowerReduction [DecidableEq Out] (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (towerW C τ k).L (towerW C τ k).Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J → ℂ))
      (hDec : IsCircuitDecoder (towerW C τ k) C (cbadW C τ k) (towerRec C τ k) J Dec),
      ∀ {r : ℕ} (M : HamModel (towerW C τ k) H r) {η : ℝ} {m : ℕ},
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → m * η ≤ 1 / cohW →
        IsFaultFamily C (decFam hDec M.fam) (NonMarkovianLevel.towerRate cohW 1 (m * η) k) ∧
          ∀ h₀ : H, ‖(∑ Ω, decFam hDec M.fam Ω) h₀‖ = ‖h₀‖ ∧
            ∀ o, outDistQ (readQ C) ((∑ Ω, decFam hDec M.fam Ω) h₀) o =
              outDistQ (readQ (towerW C τ k)) (M.evolution (initVec _ _ h₀)) o := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towerDecoder C τ hC hτ k
  refine ⟨J, hJ, Dec, hDec, fun M η m hη hm hth => ?_⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hW := M.isFaultFamily_fam hη hm
  refine ⟨hW.tower hτ hfull hDec (by positivity) hth, fun h₀ => ⟨?_, fun o => ?_⟩⟩
  · rw [hDec.norm_sum_decFam, M.sum_fam_apply, M.norm_evolution, norm_initVec]
  · rw [hDec.outDistQ_sum_decFam hW.mem, M.sum_fam_apply]

end Ham

/-! ### The threshold for families of fault-path operators -/

section Threshold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
variable [Fintype Out] [DecidableEq Out]

/-- **The bad part is small, the good part is ideal** (Gottesman, eqs. (15.97)-(15.104)): for a
locally bounded family of fault-path operators of the circuit `C` with the rate `p` and an initial
state `h₀` of norm at most `1` on which the total operator has a normalized value, the outcome
distribution is within statistical distance `e (2 + 3 e)` of the ideal one,
`e = (1 + p) ^ T - 1`, `T` the number of locations of `C`. -/
theorem IsFaultFamily.statDist_le {C : STower.Circuit Out} (hC : PrepFirstH C.gates ∅ C.prog)
    {W : Finset C.L → H₀ →L[ℂ] StateSp (Cfg C.L C.Q) H} {p : ℝ} (hW : IsFaultFamily C W p)
    {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1) (hn : ‖(∑ Φ, W Φ) h₀‖ = 1) :
    statDist (outDistQ (readQ C) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤
      ((1 + p) ^ Fintype.card C.L - 1) * (2 + 3 * ((1 + p) ^ Fintype.card C.L - 1)) := by
  have hSG : ∀ ξ ∈ (fun M => runC C.prog M) '' Frames C ∅,
      ∀ ξ' ∈ (fun M => runC C.prog M) '' Frames C ∅,
        ∃ c : ℂ, ∀ o, gramQ (readQ C) ξ ξ' o = c * C.bornLaw 0 o := by
    rintro _ ⟨M, hM, rfl⟩ _ ⟨M', hM', rfl⟩
    exact gramDecodes_towerW C (seqTime C) hC (isSched_seqTime C) 0 rfl rfl hM hM'
  obtain ⟨κ, hκ⟩ := factor_of_gram (readQ C) hSG (hW.mem ∅ h₀)
  have hB := NonMarkovianThreshold.norm_sum_nonempty_le hW.bound
  rw [prod_const, card_univ] at hB
  have hB' : ‖(∑ Φ with Φ.Nonempty, W Φ) h₀‖ ≤ (1 + p) ^ Fintype.card C.L - 1 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hB)
  have hsplit : (∑ Φ, W Φ) h₀ = W ∅ h₀ + (∑ Φ with Φ.Nonempty, W Φ) h₀ := by
    have hempty : (univ.filter fun Φ : Finset C.L => ¬ Φ.Nonempty) = {∅} := by
      ext Φ
      simp [not_nonempty_iff_eq_empty]
    rw [← sum_filter_add_sum_filter_not univ (fun Φ : Finset C.L => Φ.Nonempty) W, hempty,
      sum_singleton, _root_.add_apply, add_comm]
  rw [hsplit] at hn ⊢
  exact statDist_outDistQ_le_of_factor _ hn hB' (C.isProbDist_bornLaw 0) hκ

/-- **The outcome distribution after `k` levels of concatenation** (Gottesman, Theorem 15.5,
eqs. (15.91)-(15.104)), for a family of fault-path operators of the level-`k` simulation with the
rate `p ≤ p_T`, `p_T = 1 / QHam.cohW`: it is within statistical distance `e (2 + 3 e)` of the ideal
outcome distribution of `C`, `e = (1 + p_k) ^ T - 1`, `p_k / p_T = (p / p_T) ^ (2 ^ k)`. The proof
is that of the book: the family is decoded to a family for `C` (`QHam.IsFaultFamily.tower`), and
the estimate is applied to `C`. -/
theorem IsFaultFamily.statDist_towerW_le {C : STower.Circuit Out} {τ : C.L → ℕ}
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) {k : ℕ}
    {W : Finset (towerW C τ k).L → H₀ →L[ℂ] StateSp (Cfg (towerW C τ k).L (towerW C τ k).Q) H}
    {p : ℝ} (hW : IsFaultFamily (towerW C τ k) W p) (hp : 0 ≤ p) (hth : p ≤ 1 / cohW) {h₀ : H₀}
    (h1 : ‖h₀‖ ≤ 1) (hn : ‖(∑ Φ, W Φ) h₀‖ = 1) :
    statDist (outDistQ (readQ (towerW C τ k)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohW 1 p k) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohW 1 p k) ^ Fintype.card C.L - 1)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towerDecoder C τ hC hτ k
  have h := (hW.tower hτ hfull hDec hp hth).statDist_le hC h1
    ((hDec.norm_sum_decFam W h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_decFam hW.mem h₀)] at h

/-- **The threshold theorem for families of fault-path operators** (Gottesman, Theorem 15.5, in the
form given by Lemma 15.7). Let `C` be a scheduled Clifford circuit whose gates and measurements act
on prepared qubits and in which no alive qubit waits, and `0 ≤ p < p_T`, `p_T = 1 / QHam.cohW`. For
every `ε > 0`, from some level on, every locally bounded family of fault-path operators of the
simulation of `C` with the rate `p`, for every bath, gives an outcome distribution within
statistical distance `ε` of the ideal one, from every initial state of the bath on which its total
operator is normalized. No Hamiltonian is assumed. -/
theorem exists_level_statDist_of_isFaultFamily (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1 / cohW) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 → ‖(∑ Φ, W Φ) h₀‖ = 1 →
        statDist (outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤ ε := by
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohW_pos one_ne_zero hp
    (by rw [thresholdRate_cohW]; exact hlt) (Fintype.card C.L)
    (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ W hW h₀ h1 hn => ?_⟩
  have he := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohW_pos hp L) (Fintype.card C.L)
  refine (hW.statDist_towerW_le hC hτ hfull hp hlt.le h1 hn).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  linarith [he.trans_le (min_le_right _ _)]

/-- **The level that reaches a given accuracy, and its overhead** (Gottesman, Theorem 15.5): for
`0 < q < p_T`, `p_T = 1 / c`, `c = QHam.cohW`, and `0 < δ ≤ 1` there is a level `L` with
`(1 + p_L) ^ T - 1 ≤ δ`, `p_L / p_T = (q / p_T) ^ (2 ^ L)`, at which the factor `810000 ^ L` in the
number of locations is at most `810000² x ^ (log₂ 810000)`,
`x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`: polylogarithmic in `T / δ`. -/
theorem exists_level_towerRate_polylog (T : ℕ) {q : ℝ} (hq : 0 < q) (hlt : q < 1 / cohW) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (1 + NonMarkovianLevel.towerRate cohW 1 q L) ^ T - 1 ≤ δ ∧
      (810000 : ℝ) ^ L ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * T / (cohW * δ)) / Real.log (1 / (cohW * q))) ^
          Real.logb 2 810000 := by
  set c : ℝ := cohW with hcdef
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
  refine ⟨L + 1, ?_, ?_⟩
  · rw [towerRate_cohW_eq]
    have hrate0 : 0 ≤ (c * q) ^ 2 ^ (L + 1) / c := by positivity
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
  · have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 810000) hx1
    rw [pow_succ, mul_comm, _root_.sq, mul_assoc]
    gcongr

/-- **The threshold theorem for families of fault-path operators, with its overhead** (Gottesman,
Theorem 15.5): for `C` as in `QHam.exists_level_statDist_of_isFaultFamily` with `T` locations,
`0 < p < p_T`, `p_T = 1 / c`, `c = QHam.cohW`, and `0 < δ ≤ 1` there is a level `L` at which every
locally bounded family of fault-path operators with the rate `p` gives an outcome distribution
within statistical distance `5 δ` of the ideal one, and the level-`L` circuit has at most
`810000² x ^ (log₂ 810000) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c p)))`:
polylogarithmic in `T / δ`. -/
theorem exists_level_polylog_statDist_of_isFaultFamily (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {p : ℝ} (hp : 0 < p) (hlt : p < 1 / cohW) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 → ‖(∑ Φ, W Φ) h₀‖ = 1 →
        statDist (outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * p))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  obtain ⟨L, h1, h2⟩ := exists_level_towerRate_polylog (Fintype.card C.L) hp hlt hδ hδ1
  refine ⟨L, fun H₀ _ _ H _ _ W hW h₀ hh hn => ?_, ?_⟩
  · have he0 := one_add_pow_sub_one_nonneg
      (NonMarkovianLevel.towerRate_nonneg (t := 1) cohW_pos hp.le L) (Fintype.card C.L)
    refine (hW.statDist_towerW_le hC hτ hfull hp.le hlt.le hh hn).trans
      ((mul_two_add_three_mul_le he0 (h1.trans hδ1)).trans ?_)
    linarith
  · have h3 : (Fintype.card (towerW C τ L).L : ℝ) ≤ ((810000 ^ L : ℕ) : ℝ) * Fintype.card C.L := by
      exact_mod_cast card_towerW_le C τ hτ hfull L
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    push_cast
    exact h2

/-- **The threshold theorem for families of fault-path operators, for every Clifford circuit, with
the schedule constructed**: `QHam.exists_level_statDist_of_isFaultFamily` for the simulation
`QHam.towerH` of an arbitrary Clifford circuit whose gates and measurements act on prepared
qubits. -/
theorem exists_level_statDist_clifford_of_isFaultFamily (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerH C L).L → H₀ →L[ℂ] StateSp (Cfg (towerH C L).L (towerH C L).Q) H),
      IsFaultFamily (towerH C L) W p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 → ‖(∑ Φ, W Φ) h₀‖ = 1 →
        statDist (outDistQ (readQ (towerH C L)) ((∑ Φ, W Φ) h₀)) (C.bornLaw 0) ≤ ε := by
  have h := exists_level_statDist_of_isFaultFamily (wfill C (seqTime C))
    (wtime C.prog (seqTime C)) (prepFirstH_wfill C _ (isSched_seqTime C) hC)
    (isSched_wprog (isSched_seqTime C)) (isFull_wprog _ _) hp hlt hε
  rw [bornLaw_wfill_zero C _ (isSched_seqTime C)] at h
  exact h

end Threshold

end QHam
