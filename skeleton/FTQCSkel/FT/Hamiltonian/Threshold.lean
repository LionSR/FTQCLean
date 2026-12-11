/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordAKP
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCSkel.FT.Hamiltonian.Support

/-!
# Theorem 15.5 in the Hamiltonian model, for the Clifford tower

Theorem 15.5 states a threshold for the Hamiltonian noise of Definition 15.2: if the coupling of
every qubit to the bath has norm at most `η` below a threshold, a fault-tolerant simulation of
polylogarithmic overhead produces an outcome distribution close to the ideal one, for any bath.
This file proves it for the Steane tower of Clifford circuits on prepared qubits
(`STower.towerS`) with a schedule given as data (`QHam.HamModel`), for the outcomes of ideal
probability zero: the fault-path operators of the model sum to the evolution
(`NonMarkovianLimit.sum_limitW_of_stepwise`), are locally bounded by `m η` per location, `m` the
number of coupling terms of a location (`NonMarkovianLimit.isLocallyBounded_limitW_of_stepwise`),
and have the support property (`QHam.HamModel.bornLaw_pos_of_W`), so
`QCohAKP.wrongProbQ_le_of_cover` applies.

## Main statements

* `QHam.HamModel.sum_W`, `QHam.HamModel.isLocallyBounded_W`: the fault-path expansion of the
  evolution and its bound.
* `QHam.HamModel.evolution_mem_unitary`: the evolution is unitary.
* `QHam.wrongProbQ_tower_le_of_hamModel`: the bound at every level.
* `QHam.exists_level_wrongProbQ_of_hamModel`: the threshold `m η < 1 / 10484640`.
* `QHam.exists_level_polylog_of_hamModel`: the threshold with polylogarithmic overhead.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh QCohAKP CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- Over the finite sets of `Option α`, a function vanishing on the sets that contain `none` has
the same sum over the sets satisfying `p` as over the images `Φ.map some` of the sets `Φ` of `α`
satisfying `p`. -/
theorem sum_filter_eq_sum_map_some {α E : Type*} [Fintype α] [AddCommMonoid E]
    (p : Finset (Option α) → Prop) [DecidablePred p] (f : Finset (Option α) → E)
    (hf : ∀ Φ, none ∈ Φ → f Φ = 0) :
    ∑ Φ with p Φ, f Φ = ∑ Φ : Finset α with p (Φ.map Function.Embedding.some),
      f (Φ.map Function.Embedding.some) := by
  classical
  calc ∑ Φ with p Φ, f Φ = ∑ Φ with p Φ ∧ none ∉ Φ, f Φ := by
        rw [← filter_filter]
        exact (sum_filter_of_ne (p := fun Φ => none ∉ Φ) fun Φ _ hne hn => hne (hf Φ hn)).symm
    _ = _ := by
        refine sum_nbij' (fun Φ => Finset.eraseNone Φ) (fun Φ => Φ.map Function.Embedding.some)
          ?_ ?_ ?_ ?_ ?_
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
          rw [Finset.map_some_eraseNone, erase_eq_of_notMem hΦ.2]
          exact hΦ.1
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
          exact ⟨hΦ, by simp⟩
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ
          rw [Finset.map_some_eraseNone, erase_eq_of_notMem hΦ.2]
        · intro Φ _
          exact Finset.eraseNone_map_some Φ
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ
          rw [Finset.map_some_eraseNone, erase_eq_of_notMem hΦ.2]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

omit [Nontrivial H] in
/-- Adding the coupling terms without location to the switched-on terms does not change the
evolution: these terms vanish during every time step. -/
theorem switchedEvolution_insert_none (Ξ : Finset (Option D.L)) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps (insert none Ξ) =
      switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ := by
  refine tprod_congr fun j hj => timeOrderedExp_congr_Ico fun s hs => ?_
  simp only [blockTerms, sum_fullTerms]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : M.cloc j a = none
  · rw [M.cloc_none j hj a ha s hs]
    simp
  · simp [mem_insert, ha]

omit [Nontrivial H] in
/-- A fault path through the coupling terms without location vanishes. -/
theorem limitW_eq_zero_of_none_mem {Ω : Finset (Option D.L)} (h : none ∈ Ω) :
    limitW M.HS M.HB M.hSB M.cloc M.steps Ω = 0 := by
  rw [limitW, ← insert_erase h, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have ht' := mem_powerset.mp ht
  have hn : none ∉ t := fun h' => notMem_erase none Ω (ht' h')
  rw [card_insert_of_notMem (notMem_erase _ _), card_insert_of_notMem hn,
    switchedEvolution_insert_none, Nat.add_sub_add_right, Nat.sub_add_comm (card_le_card ht'),
    pow_succ]
  simp

/-- **The fault-path expansion of the evolution** (eq. (15.33)): the fault-path operators sum to
the evolution of the model. -/
theorem sum_W : ∑ Ω, M.W Ω = M.evolution := by
  have h := sum_filter_eq_sum_map_some (fun _ => True)
    (limitW M.HS M.HB M.hSB M.cloc M.steps) fun _ => M.limitW_eq_zero_of_none_mem
  simp only [filter_true] at h
  rw [evolution, ← sum_limitW_of_stepwise (cloc := M.cloc) M.one_le_steps M.HS_stepwise
    M.HB_stepwise M.hSB_stepwise, h]
  rfl

/-- **The fault-path operators are locally bounded** (the hypothesis of Lemma 15.6): the sum of
the fault paths through the locations of `S` has norm at most the product over `S` of `η` times
the number of coupling terms of the location. -/
theorem isLocallyBounded_W {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded M.W fun l => locCount M.cloc M.steps (some l) * η := by
  intro S
  have h := isLocallyBounded_limitW_of_stepwise (cloc := M.cloc) M.one_le_steps
    M.HS_isSelfAdjoint M.HB_isSelfAdjoint M.hSB_isSelfAdjoint M.HS_stepwise M.HB_stepwise
    M.hSB_stepwise hη (S.map Function.Embedding.some)
  rw [sum_filter_eq_sum_map_some _ _ fun _ => M.limitW_eq_zero_of_none_mem, prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg D.L D.Q) H) := by
  have key : ∀ j < M.steps, timeOrderedExp
      (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1 ∈
        unitary (CoherentTower.Op (Cfg D.L D.Q) H) := by
    intro j hj
    obtain ⟨gS, hgS, hS⟩ := M.HS_stepwise j hj
    obtain ⟨gB, hgB, hB⟩ := M.HB_stepwise j hj
    choose g hg hh using fun a => M.hSB_stepwise a j hj
    have heq : Set.EqOn (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s))
        (fun s => gS s + gB s + ∑ a, g a s) (Set.Ico 0 1) := fun s hs => by
      simp only [hS hs, hB hs, fun a => hh a hs]
    rw [timeOrderedExp_congr_Ico heq]
    refine timeOrderedExp_mem_unitary zero_le_one
      ((hgS.add hgB).add (continuousOn_finsetSum _ fun a _ => hg a)) fun s hs => ?_
    have hs' := heq hs
    simp only at hs'
    rw [← hs']
    exact ((M.HS_isSelfAdjoint _).add (M.HB_isSelfAdjoint _)).add
      (isSelfAdjoint_sum _ fun a _ => M.hSB_isSelfAdjoint a _)
  have : ∀ N ≤ M.steps, tprod (fun j : ℕ => timeOrderedExp
      (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1) N ∈
        unitary (CoherentTower.Op (Cfg D.L D.Q) H) := by
    intro N
    induction N with
    | zero => exact fun _ => one_mem _
    | succ N ih =>
      intro hN
      rw [tprod_succ]
      exact mul_mem (key N (by omega)) (ih (by omega))
  exact this M.steps le_rfl

end HamModel

variable [DecidableEq Out]

/-- **The Hamiltonian model on the Clifford tower at every level.** For a Hamiltonian model of
the level-`L` simulation of `C` with coupling terms of norm at most `η`, at most `m` of them at
each location, and `m η` below the threshold, an impossible outcome has probability at most
`(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`, `p_L = p_th (m η / p_th) ^ (2 ^ L)`. -/
theorem wrongProbQ_tower_le_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {r : ℕ} (M : HamModel (towerS C L) H r)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m)
    (hsmall : (1 + 4 * (m * η)) ^ 810 ≤ 2) (hth : m * η ≤ thresholdRate cohS 1) (h₀ : H) :
    wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  refine wrongProbQ_le_of_cover C hC L (by positivity) hsmall hth M.W M.evolution M.sum_W
    (fun S => (M.isLocallyBounded_W hη S).trans
      (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)) h₀
    fun Φ p hp => M.bornLaw_pos_of_W Φ h₀ p hp
  gcongr
  exact_mod_cast hm l

/-- **Theorem 15.5 in the Hamiltonian model, for the Clifford tower**: a coupling with
`m η < 1 / 10484640` is below threshold. For every `ε > 0`, from some level on, every Hamiltonian
model of the simulation of `C` with coupling terms of norm at most `η`, at most `m` at each
location, and any bath gives an impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (r : ℕ) (M : HamModel (towerS C L) H r),
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
      (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H,
      wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  have hq₀ : 0 ≤ (m : ℝ) * η := by positivity
  have hth : (m : ℝ) * η < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀
    hth (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL r M hη hm h₀ => ?_⟩
  refine (wrongProbQ_tower_le_of_hamModel C hC L M hη hm (small_cohS hq₀ hlt.le) hth.le
    h₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

-- SKEL unit=g15.ham_thm155 size=M route=the proof of QCoh.exists_level_polylog with q = m η and
--   wrongProbQ_tower_le_of_hamModel in place of wrongProbQ_tower_le: the level is
--   ⌈logb 2 x⌉₊, the size bound is card_towerS_le; the estimate of towerRate at this level is
--   repeated from that proof
/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2, with its overhead, for the
Clifford tower** (Gottesman, Theorem 15.5, p. 309, with Definition 15.2, p. 308). Let the
coupling of system and bath be a sum of terms of norm at most `η`, each acting during a time step
on the qubits of one location of the step and the bath, at most `m` of them at each location,
with `0 < m η < 1 / 10484640`. For every accuracy `0 < δ ≤ 1` there is a level `L` such that for
every Hamiltonian model of the level-`L` simulation of `C`, with any bath and any Hamiltonian of
the bath, the final state gives an outcome that the ideal circuit never gives with probability at
most `(δ ‖h₀‖) ^ 2`, and the level-`L` circuit has at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (c m η)))`, `c = 10484640`: polylogarithmic in `T / δ`.
The evolution is unitary (`QHam.HamModel.evolution_mem_unitary`), so for a unit vector `h₀` of
the bath the bound is a probability.

**Scope restriction (relative to Theorem 15.5):**
* the fault-tolerant simulation is the Steane tower `STower.towerS` of a circuit of preparations,
  CNOT, Hadamard and phase gates and measurements; there are no magic states, so the circuits are
  not universal;
* the schedule is given as data (`QHam.HamModel`: a time step for every location, in the order of
  the program, locations of one step on disjoint qubits), and the coupling acts on a qubit only
  during the steps in which a location acts on it: a waiting qubit is coupled to the bath only
  where the circuit has a wait location. Theorem 15.5 lets every qubit couple at all times; this
  needs a tower whose idle steps are wait locations;
* the conclusion bounds the probability of the outcomes of ideal probability zero, not the
  statistical distance to the ideal distribution;
* the bath is any complete inner product space with a pure initial state `h₀`, the Hamiltonian of
  the bath and the coupling terms are bounded, self-adjoint and continuous in time during each
  time step, with no bound on the Hamiltonian of the bath; the cells of the record are noiseless,
  as in Definition 15.2;
* the threshold is `η < 1 / (10484640 m)`, explicit and not optimized; a coupling term on one
  qubit at each of the at most two qubits of a location gives `m = 2`. -/
theorem exists_level_polylog_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModel (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H,
        wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  set q : ℝ := m * η with hqdef
  have hq : 0 < q := mul_pos (by exact_mod_cast hm0) hη0
  set c : ℝ := 10484640 with hcdef
  set T := Fintype.card C.L with hT
  have hc : 0 < c := by norm_num [hcdef]
  have hcq : c * q < 1 := by
    calc c * q < c * (1 / 10484640) := by gcongr
      _ = 1 := by norm_num [hcdef]
  have hcq0 : 0 < c * q := mul_pos hc hq
  have hth : q ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt.le
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L := ⌈Real.logb 2 x⌉₊ with hL
  have h2L : x ≤ ((2 ^ L : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = ((2 ^ L : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  refine ⟨L, fun r M hη hm h₀ => ?_, ?_⟩
  · refine (wrongProbQ_tower_le_of_hamModel C hC L M hη hm (small_cohS hq.le hlt.le) hth
      h₀).trans ?_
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

end QHam
