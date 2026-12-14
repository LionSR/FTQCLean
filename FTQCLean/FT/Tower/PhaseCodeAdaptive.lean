/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCodeSGadget

/-!
# The phase code with feed-forward gadgets: a universal threshold under biased noise

Gottesman's Section 15.7.2 builds the phase-code protocol for dominant phase errors from CSS
gadgets, completed by magic states: `R_{π/4}` by `|0⟩ + i|1⟩` (a Pauli correction) and
`R_{π/8}` by `|0⟩ + e^{iπ/4}|1⟩` (a Clifford correction, chosen on the measured outcome), and
concatenates the phase code with a general code. `FTQCLean.FT.Tower.PhaseCodeInput` proved the
threshold of the phase code under the Steane tower for CSS circuits only. This file adds the phase
gates, with and without feed-forward:

* the phase gates `S`, `S†` of the levels of the Steane tower become the `|Y⟩` gadgets of
  `FTQCLean.FT.Tower.PhaseCodeSGadget` on the phase code (`R_{π/4}`, Pauli correction in the
  decoder);
* a `T` gate of the logical circuit is an injection of `|A⟩` with an `S` correction chosen on the
  outcome (`MTower.tInj`); at every level of the tower the controller chooses the transversal
  phase gates on the decoded logical record (`MTower.ILevel`), and on the phase code the choice is
  that of the basis of the ancilla measurement of each `|Y⟩` gadget (`Z` for `S̄`, `X` for the
  identity). The phase-code program, its locations and its extended rectangles do not depend on
  the choice, so the bad locations of a fault path do not either.

## The model

* `PhaseAdaptive.coarsen`: a level reduction whose bad locations are those of another one (here
  `PhaseTower.phaseReduction` of the compiled circuit) mapped by the owners of the blocks; a
  location has the malignant sets of the three locations of its block
  (`PhaseAdaptive.rate_coarsen_le_mul`: rate at most `3 p_b`, `p_b = C(51, 2) p_Z² + 51 p_X`).
* **Without feed-forward**: `PhaseAdaptive.sTowerI C l` is `PFT` of the compiled level `l` of the
  Steane tower (`MTower.towerI`) of a circuit `C` without Hadamard gates, run on
  `PhaseAdaptive.sInputI C ρ l` (the input encoded `l` times, `|Y⟩` ancillas, encoded in the phase
  code), under the biased noise of `PhaseInput.ibiased`.
* **With feed-forward**: for a level `lv` of the tower of a circuit `A` with causal feed-forward
  (`MTower.ilevel`), the bottom slice on the logical record `κ` is
  `PhaseAdaptive.pslice lv κ = PFT(cmp (lv.slice κ))`. `PhaseAdaptive.pnoisy` is its noisy
  circuit: biased fault patterns confined to the fault path that may depend on the logical record,
  with the outcome distribution `PhaseAdaptive.plaw` (the slice on `κ` decodes to `κ`, outcome the
  readout of `κ`), normalized, as `MTower.anoisyI` one level up.

## Main statements

* `PhaseAdaptive.sReduction`, `PhaseAdaptive.rate_sReduction_le`: biased noise on the phase code
  with the `S̄` gadgets reduces to Pauli noise on the circuit, rate at most `3 p_b`.
* `PhaseAdaptive.sTower_statDist_le` (**Theorem 14.7 for the phase code with phase gates, any
  input**): for `C` without Hadamard gates with `T` locations on `ρ` and `3 p_b ≤ p_th`, every
  adversarial local stochastic biased noise on the bottom of the level `l` leaves the Born-rule
  outcome distribution within `T p_th (3 p_b / p_th) ^ (2 ^ l)` of that of `C` on `ρ`;
  `PhaseAdaptive.sTower_toleratesRate` (Theorem 10.4).
* `PhaseAdaptive.aReduction`, `PhaseAdaptive.rate_aReduction_le` (**Lemma 14.5 and Theorem 14.6
  for the phase code with feed-forward gadgets**): the bottom and the level form a
  `LevelReduction`; on every logical record `κ`, `PhaseS.bornLawI_pftS` applies to the slice on
  `κ`.
* `PhaseAdaptive.adaptive_statDist_le` (**Theorem 14.7 for Clifford + `T` circuits with
  feed-forward on the phase code under biased noise, encoded magic states**): for `A` with causal
  feed-forward and no Hadamard gate, `3 p_b ≤ p_th`, the outcome distribution of the bottom of
  the level `l` is within `|L| p_th (3 p_b / p_th) ^ (2 ^ l)` of the adaptive Born law of `A` on
  `ρ`; `PhaseAdaptive.adaptive_toleratesRate` (Theorem 10.4).
* Instances, at phase rate `p_Z = 10⁻⁵`, above the Steane threshold (`rate_above_steane`), with
  `3 p_b = 3 C(51, 2) 10⁻¹⁰ < p_th` (`three_failBound_lt`):
  `PhaseAdaptive.tC_phase_statDist_le` (two phase gates on a magic state, no feed-forward) and
  `PhaseAdaptive.tInj_phase_statDist_le` (**the `T` gate with its feed-forward**: the statistics
  `((2 + √2) / 4, (2 - √2) / 4)` of `T† |+⟩` in the `X` basis).

## What remains

* **`H̄`**: the circuits have no Hadamard gate. The Hadamard gate is `Z S Q S`
  (`PhaseCodeGates.hU_eq`), with `Q` by Figure 15.10 (`|0⟩ + i|1⟩`, a `CNOT`, an `X` measurement
  and a `Y` in the Pauli frame), which the Hadamard-free circuits with feed-forward run as a
  logical gadget (`|Y⟩ = S |+⟩`, the data moving into the ancilla, the `Y` correction tracked
  through the later feed-forward and the readout). A compiled `Q̄` location of the phase code (an
  in-place block choosing between `Q` and the identity by measurement bases) is not built, and the
  universality of the Hadamard-free class is not stated as a theorem.
* **Decoding in time order**: the feed-forward statements are in the adversarial form of
  `MTower.magic_statDist_le_of_advNoise` (fault patterns that may depend on the logical record,
  normalized realizations). The physical form of `MTower.magic_statDist_le` needs the decoder of
  the bottom (the phase-code decoder of a compiled slice whose ancilla bases depend on `κ`, and the
  frame corrections of the gadgets) to be causal, and the Born rule with gadgets chosen on the
  decoded record to sum to one; neither is proved. Without feed-forward the statement is physical
  (`sTower_statDist_le`).
* The magic states (`|A⟩`) and the `|Y⟩` ancillas are noiseless encoded inputs (as in `MTower`);
  their distillation on the phase code is not modelled.
* The noise model is that of `PhaseTower.phaseReduction` (rates of phase and other faults at every
  location); no physical bias-preserving `CNOT` is modelled.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304), Sections 13.2-13.3 (magic states, compressed gate teleportation),
Lemma 14.5, Theorems 14.6, 14.7 and 10.4.
-/

open Matrix Finset

open scoped ComplexOrder

namespace PhaseAdaptive

open CSSTower HTower STower ATower MTower PhaseS PhaseCodeThreshold

/-! ### Coarse-grained level reductions -/

section Coarsen

variable {Loc₁ Loc₀ Loc₀' Out Out' : Type} [Fintype Out] [Fintype Out'] [DecidableEq Loc₁]
  [DecidableEq Loc₀] [Fintype Loc₀']

/-- **A level reduction whose bad locations are coarse-grained**: the bad locations and the
witnesses of `R` (a reduction to `M₀`), mapped to `Loc₀` by `own`; a location of `Loc₀` is bad if
one of its preimages is, and its malignant sets are those of its preimages. The simulation is
supplied separately. -/
noncomputable def coarsen {M₁ : NoisyCircuit Loc₁ Out'} {M₀ : NoisyCircuit Loc₀' Out'}
    (R : LevelReduction M₁ M₀) {N₁ : NoisyCircuit Loc₁ Out} (N₀ : NoisyCircuit Loc₀ Out)
    (own : Loc₀' → Loc₀)
    (sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r' : N₀.Real ((R.bad Φ).image own),
      N₀.out r' = N₁.out r) : LevelReduction N₁ N₀ where
  bad Φ := (R.bad Φ).image own
  malignant j := (univ.filter fun j' => own j' = j).biUnion R.malignant
  sim := sim
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg1, hg2⟩ := R.exists_disjoint_witness Φ
    classical
    refine ⟨fun j => if h : ∃ j' ∈ R.bad Φ, own j' = j then g h.choose else ∅,
      fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
    · have h : ∃ j' ∈ R.bad Φ, own j' = j := Finset.mem_image.mp hj
      simp only [h, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := h.choose_spec
      exact ⟨Finset.mem_biUnion.mpr ⟨h.choose, Finset.mem_filter.mpr ⟨mem_univ _, h2⟩,
        (hg1 _ h1).1⟩, (hg1 _ h1).2⟩
    · have h : ∃ j' ∈ R.bad Φ, own j' = j := Finset.mem_image.mp hj
      have h' : ∃ x ∈ R.bad Φ, own x = j' := Finset.mem_image.mp hj'
      simp only [h, h', ↓reduceDIte]
      refine hg2 _ h.choose_spec.1 _ h'.choose_spec.1 fun e => hne ?_
      rw [← h.choose_spec.2, ← h'.choose_spec.2, e]

theorem sum_biUnion_le_of_nonneg {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)

/-- **The rate of a coarse-grained location** is at most the sum of the rates of its preimages. -/
theorem rate_coarsen_le {M₁ : NoisyCircuit Loc₁ Out'} {M₀ : NoisyCircuit Loc₀' Out'}
    (R : LevelReduction M₁ M₀) {N₁ : NoisyCircuit Loc₁ Out} (N₀ : NoisyCircuit Loc₀ Out)
    (own : Loc₀' → Loc₀)
    (sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r' : N₀.Real ((R.bad Φ).image own),
      N₀.out r' = N₁.out r) {p : Loc₁ → ℝ} (hp : ∀ x, 0 ≤ p x) (j : Loc₀) :
    (coarsen R N₀ own sim).rate p j ≤ ∑ j' ∈ univ.filter fun j' => own j' = j, R.rate p j' :=
  sum_biUnion_le_of_nonneg _ _ _ fun _ => prod_nonneg fun x _ => hp x

/-- **The rate of a coarse-grained location** with at most `n` preimages of rate at most `c`. -/
theorem rate_coarsen_le_mul {M₁ : NoisyCircuit Loc₁ Out'} {M₀ : NoisyCircuit Loc₀' Out'}
    (R : LevelReduction M₁ M₀) {N₁ : NoisyCircuit Loc₁ Out} (N₀ : NoisyCircuit Loc₀ Out)
    (own : Loc₀' → Loc₀)
    (sim : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r' : N₀.Real ((R.bad Φ).image own),
      N₀.out r' = N₁.out r) {p : Loc₁ → ℝ} (hp : ∀ x, 0 ≤ p x) {c : ℝ} (hc : 0 ≤ c)
    (hR : ∀ j', R.rate p j' ≤ c) {n : ℕ} {j : Loc₀}
    (hn : #(univ.filter fun j' => own j' = j) ≤ n) :
    (coarsen R N₀ own sim).rate p j ≤ n * c := by
  refine (rate_coarsen_le R N₀ own sim hp j).trans ((sum_le_sum fun j' _ => hR j').trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc

end Coarsen

/-! ### One level: the phase code with the phase-gate gadgets -/

section OneLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- The owners of the blocks of the compiled circuit: at most three locations per location. -/
theorem card_own_le {L : Type} [Fintype L] [DecidableEq L] (j : L) :
    #(univ.filter fun j' : L ⊕ L × Bool => own j' = j) ≤ 3 := by
  refine le_trans (card_le_card fun j' hj' => ?_) (card_le_three (a := .inl j)
    (b := .inr (j, false)) (c := .inr (j, true)))
  simp only [mem_filter, mem_univ, true_and] at hj'
  rcases j' with j' | ⟨j', b⟩
  · simp only [own] at hj'
    subst hj'
    simp
  · simp only [own] at hj'
    subst hj'
    cases b <;> simp

/-- The rate of a location after the phase reduction. -/
theorem rate_phaseReduction_le (C : CSSTower.Circuit Out) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (j : C.L) :
    (PhaseTower.phaseReduction C).rate (biasedRate pZ pX) j ≤ failBound 51 1 pZ pX := by
  rw [LevelReduction.rate, PhaseTower.malignant_phaseReduction]
  exact PhaseCodeTower.sum_exMal_le _ 1 hZ hX (PhaseTower.card_exRec_le C j _)

theorem biasedRate_nonneg {L : Type} {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (x : L ⊕ L) :
    0 ≤ biasedRate pZ pX x := by
  cases x <;> simp [biasedRate, hZ, hX]

/-- The simulation of one level: `bornLawI_pftS` with the good extended rectangles of the
phase reduction. -/
theorem sReduction_sim (D : STower.Circuit Out) (hH : ∀ l, D.had l = false)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : IsDensity ρ)
    {Φ : Finset ((PhaseInput.spft (cmp D)).L ⊕ (PhaseInput.spft (cmp D)).L)}
    (F : (PhaseInput.ibiased (PhaseInput.spft (cmp D)) (PhaseInput.encIn (cmp D) (yIn ρ))
      (PhaseInput.isDensity_encIn _ (isDensity_yIn hρ))).Real Φ) :
    ∃ r' : (MTower.inoisy D ρ hρ).Real
      (((PhaseTower.phaseReduction (cmp D).toHCircuit.toCircuit).bad Φ).image own),
      (MTower.inoisy D ρ hρ).out r' = (PhaseInput.ibiased (PhaseInput.spft (cmp D))
        (PhaseInput.encIn (cmp D) (yIn ρ)) (PhaseInput.isDensity_encIn _ (isDensity_yIn hρ))).out F
    := by
  obtain ⟨G, hG, h⟩ := bornLawI_pftS D hH hρ
    (PhaseTower.goodZ_of (cmp D).toHCircuit.toCircuit F)
    (PhaseTower.goodX_of (cmp D).toHCircuit.toCircuit F)
  exact ⟨⟨G, hG⟩, h⟩

/-- **Biased noise on the phase code with the phase-gate gadgets reduces to Pauli noise**
(Lemma 14.5 and Theorem 14.6 for the phase code with `S̄`, `S̄†` locations, Born rule, any
input): for a circuit `D` without Hadamard gates on the input `ρ`, the phase-code simulation of
the compiled circuit on the encoded `ρ ⊗ |Y⟩⟨Y|^{⊗ L}` under biased noise, and `D` on `ρ` under
Pauli noise, form a `LevelReduction`. A location of `D` is bad if one of the three locations of
its block is bad for the phase code. -/
noncomputable def sReduction (D : STower.Circuit Out) (hH : ∀ l, D.had l = false)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : IsDensity ρ) :
    LevelReduction (PhaseInput.ibiased (PhaseInput.spft (cmp D))
      (PhaseInput.encIn (cmp D) (yIn ρ)) (PhaseInput.isDensity_encIn _ (isDensity_yIn hρ)))
      (MTower.inoisy D ρ hρ) :=
  coarsen (PhaseTower.phaseReduction (cmp D).toHCircuit.toCircuit) (MTower.inoisy D ρ hρ) own
    (sReduction_sim D hH hρ)

/-- **The rate of a location of `D` after the reduction** is at most
`3 p_b = 3 (C(51, 2) p_Z² + 51 p_X)`. -/
theorem rate_sReduction_le (D : STower.Circuit Out) (hH : ∀ l, D.had l = false)
    {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ} (hρ : IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (j : D.L) :
    (sReduction D hH hρ).rate (biasedRate pZ pX) j ≤ 3 * failBound 51 1 pZ pX := by
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have h := rate_coarsen_le_mul (PhaseTower.phaseReduction (cmp D).toHCircuit.toCircuit)
    (MTower.inoisy D ρ hρ) own (sReduction_sim D hH hρ) (biasedRate_nonneg hZ hX) hf
    (fun j' => rate_phaseReduction_le _ hZ hX j') (card_own_le j)
  rw [Nat.cast_ofNat] at h
  exact h

end OneLevel

/-! ### Clifford circuits with phase gates under the Steane tower and the phase code -/

section Static

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

omit [Fintype Out] [DecidableEq Out] in
/-- **The levels of the tower of a circuit without Hadamard gates have no Hadamard gate.** -/
theorem had_towerI (C : STower.Circuit Out) (hH : ∀ l, C.had l = false) :
    ∀ k l, (towerI C k).had l = false
  | 0 => hH
  | k + 1 => PhaseInput.ftHad_false (towerI C k).prog (had_towerI C hH k)

omit [Fintype Out] [DecidableEq Out] in
/-- **The bottom of the tower**: the phase-code simulation of the level `l` of the Steane tower
of `C`, with the phase gates compiled into `|Y⟩` gadgets. -/
noncomputable abbrev sTowerI (C : STower.Circuit Out) (l : ℕ) : STower.Circuit Out :=
  PhaseInput.spft (cmp (towerI C l))

omit [Fintype Out] [DecidableEq Out] in
/-- **The input of the bottom of the tower**: the input of `C` encoded `l` times in the Steane
code, with a `|Y⟩` ancilla per location of the level `l`, encoded once in the phase code. -/
noncomputable abbrev sInputI (C : STower.Circuit Out) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ)
    (l : ℕ) : Matrix ((sTowerI C l).Q → F2) ((sTowerI C l).Q → F2) ℂ :=
  PhaseInput.encIn (cmp (towerI C l)) (yIn (inputI C ρ l))

omit [Fintype Out] [DecidableEq Out] in
theorem isDensity_sInputI (C : STower.Circuit Out) {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ}
    (hρ : IsDensity ρ) (l : ℕ) : IsDensity (sInputI C ρ l) :=
  PhaseInput.isDensity_encIn _ (isDensity_yIn (isDensity_inputI C hρ l))

/-- **Theorem 14.7 for the phase code with phase gates under the Steane tower, any input**
(Gottesman, Section 15.7.2 with Theorems 14.6 and 14.7, Born rule). Let `C` be a circuit
without Hadamard gates (preparations and measurements in the `Z` and `X` bases, `CNOT`s, waits,
phase gates `S`, `S†`) with `T` locations, run on an input `ρ` (for example magic states), and
`p_Z, p_X ≥ 0` with `3 p_b = 3 (C(51, 2) p_Z² + 51 p_X) ≤ p_th = 1 / 327645`. Under every
adversarial local stochastic biased noise of rates `p_Z` (phase faults) and `p_X` (other faults)
on the phase-code simulation of the level `l` of the Steane tower of `C`, its phase gates
compiled into `R_{π/4}` gadgets on encoded `|Y⟩` ancillas (Pauli corrections in the decoder), run
on the input encoded `l` times in the Steane code and once in the phase code, the Born-rule
outcome distribution is within `T p_th (3 p_b / p_th) ^ (2 ^ l)` of that of `C` on `ρ`. -/
theorem sTower_statDist_le (C : STower.Circuit Out) (hH : ∀ l, C.had l = false)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (hreg : 3 * failBound 51 1 pZ pX ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (PhaseInput.ibiased (sTowerI C l) (sInputI C ρ l) (isDensity_sInputI C hρ l))
      I) (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out (bornLawI C ρ 0) ≤ Fintype.card C.L *
      (towerThreshold * (3 * failBound 51 1 pZ pX / towerThreshold) ^ (2 ^ l)) := by
  set R := sReduction (towerI C l) (had_towerI C hH l) (isDensity_inputI C hρ l)
  have hf : 0 ≤ 3 * failBound 51 1 pZ pX := by unfold failBound; positivity
  have hrate : ∀ j, (R.reduce ν).rate j ≤ 3 * failBound 51 1 pZ pX := fun j => by
    rw [LevelReduction.reduce_rate]
    exact le_trans (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x)
      fun x _ => hν x) (rate_sReduction_le _ _ _ hZ hX j)
  rw [← R.reduce_out ν]
  exact MTower.towerI_statDist_le C hρ hf hreg l (R.reduce ν) hrate

/-- **Theorem 10.4 for the phase code with phase gates under the Steane tower**: if
`3 (C(51, 2) p_Z² + 51 p_X) < 1 / 327645`, every accuracy is reached. -/
theorem sTower_toleratesRate (C : STower.Circuit Out) (hH : ∀ l, C.had l = false)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (hreg : 3 * failBound 51 1 pZ pX < towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (PhaseInput.ibiased (sTowerI C l) (sInputI C ρ l)
        (isDensity_sInputI C hρ l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (bornLawI C ρ 0) ≤ ε :=
            by
  have hf : 0 ≤ 3 * failBound 51 1 pZ pX := by unfold failBound; positivity
  exact toleratesRate_of_bottom (Loc := fun k => (towerI C k).L) (I := I)
    (fun k => MTower.inoisy (towerI C k) (inputI C ρ k) (isDensity_inputI C hρ k))
    (fun k => PhaseInput.ibiased (sTowerI C k) (sInputI C ρ k) (isDensity_sInputI C hρ k))
    (fun k => sReduction (towerI C k) (had_towerI C hH k) (isDensity_inputI C hρ k))
    (fun _ => biasedRate pZ pX) (fun k j => rate_sReduction_le _ _ _ hZ hX j)
    (MTower.towerI_toleratesRate C hρ hf hreg)

end Static

/-! ### Feed-forward: the adaptive tower over the phase code -/

section Adaptive

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {I : Type} [Fintype I]

omit [Fintype Out] [DecidableEq Out] in
/-- **A circuit with feed-forward without Hadamard gates**: on every record, no location is a
Hadamard gate (the phase flags `S`, `S†` may depend on the record). -/
def HFree (A : FCircuit Out) : Prop := ∀ κ l, A.had κ l = false

omit [Fintype Out] [DecidableEq Out] in
/-- **The levels of the tower of a circuit without Hadamard gates have no Hadamard gate**, on
every logical record. -/
theorem hadK_ilevel (hA : HFree A) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) :
    ∀ k κ s, (ilevel A ρ k).hadK κ s = false
  | 0 => hA
  | k + 1 => fun κ => PhaseInput.ftHad_false _ (hadK_ilevel hA ρ k κ)

omit [Fintype Out] [DecidableEq Out] in
/-- **The bottom slice on the logical record `κ`**: the phase-code simulation of the compiled
slice of the level on `κ`. Only the bases of the measurements of the `|Y⟩` ancillas depend on
`κ` (`Z` for a phase gate chosen on `κ`, `X` otherwise). -/
noncomputable abbrev pslice (lv : ILevel A) (κ : A.C.L → Bool) : STower.Circuit (A.C.L → Bool) :=
  PhaseInput.spft (cmp (lv.slice κ))

omit [Fintype Out] [DecidableEq Out] in
/-- **The input of the bottom**: the input of the level with a `|Y⟩` ancilla per location,
encoded in the phase code (the same matrix on every slice). -/
noncomputable abbrev pinp (lv : ILevel A) (κ : A.C.L → Bool) :
    Matrix ((pslice lv κ).Q → F2) ((pslice lv κ).Q → F2) ℂ :=
  PhaseInput.encIn (cmp (lv.slice κ)) (yIn lv.inp)

omit [Fintype Out] [DecidableEq Out] in
/-- The locations of the bottom (those of every slice). -/
abbrev PL (lv : ILevel A) : Type := PhaseTower.PSite (lv.B.prog.flatMap blk)

/-- **The outcome distribution of the bottom** with biased fault patterns `G κ` that may depend
on the logical record: the slice on `κ` decodes to `κ` (the controller applies the gadgets
chosen on `κ`), and the outcome is the readout of `κ`. -/
noncomputable def plaw (lv : ILevel A) (G : (A.C.L → Bool) → PL lv → Fault) (x : Out) : ℝ :=
  ∑ κ, if A.C.readout κ = x then bornLawI (pslice lv κ) (pinp lv κ) (G κ) κ else 0

/-- A fault pattern of the biased model confined to `Φ`: a phase fault at `l` only if `inl l` is
in `Φ`, another fault only if `inr l` is. -/
def BConf {S : Type} (Φ : Finset (S ⊕ S)) (F : S → Fault) : Prop :=
  ∀ l, (Sum.inr l ∉ Φ → (F l).1 = 0) ∧ (Sum.inl l ∉ Φ → Sum.inr l ∉ Φ → F l = 0)

omit [Fintype Out] in
theorem plaw_zero (lv : ILevel A) (hg : IGood A lv) (hH : ∀ κ s, lv.hadK κ s = false) :
    plaw lv (fun _ => 0) = lv.lawG fun _ => 0 := by
  funext x
  unfold plaw ILevel.lawG
  refine sum_congr rfl fun κ _ => ?_
  split_ifs
  · exact congrFun (bornLawI_pftS_zero (lv.slice κ) (hH κ) hg.inp) κ
  · rfl

/-- **The noisy bottom of the tower with feed-forward**: biased fault patterns confined to `Φ`
that may depend on the logical record, with a normalized outcome distribution. -/
noncomputable def pnoisy (lv : ILevel A) (hg : IGood A lv) (hH : ∀ κ s, lv.hadK κ s = false) :
    NoisyCircuit (PL lv ⊕ PL lv) Out where
  Real Φ := {G : (A.C.L → Bool) → PL lv → Fault //
    (∀ κ, BConf Φ (G κ)) ∧ IsProbDist (plaw lv G)}
  out G := plaw lv G.val
  ideal := lv.lawG fun _ => 0
  isProbDist_out G := G.property.2
  isProbDist_ideal := by
    rw [ILevel.lawG_const hg]
    exact ILevel.isProbDist_physLaw hg 0
  out_empty G := by
    have : G.val = fun _ => 0 := funext fun κ => funext fun l =>
      (G.property.1 κ l).2 (notMem_empty _) (notMem_empty _)
    change plaw lv G.val = _
    rw [this, plaw_zero lv hg hH]

/-- The simulation of the bottom by the level, slice by slice. -/
theorem aReduction_sim (lv : ILevel A) (hg : IGood A lv) (hH : ∀ κ s, lv.hadK κ s = false)
    {Φ : Finset (PL lv ⊕ PL lv)} (G : (pnoisy lv hg hH).Real Φ) :
    ∃ r' : (anoisyI lv hg).Real
      (((PhaseTower.phaseReduction (cmp (lv.slice 0)).toHCircuit.toCircuit).bad Φ).image own),
      (anoisyI lv hg).out r' = (pnoisy lv hg hH).out G := by
  have hS : ∀ κ, ∃ G' : lv.B.L → Fault, (∀ l, l ∉
      ((PhaseTower.phaseReduction (cmp (lv.slice 0)).toHCircuit.toCircuit).bad Φ).image own →
        G' l = 0) ∧
        bornLawI (lv.slice κ) lv.inp G' = bornLawI (pslice lv κ) (pinp lv κ) (G.val κ) :=
    fun κ => bornLawI_pftS (lv.slice κ) (hH κ) hg.inp
      (PhaseTower.goodZ_of (cmp (lv.slice κ)).toHCircuit.toCircuit ⟨G.val κ, G.property.1 κ⟩)
      (PhaseTower.goodX_of (cmp (lv.slice κ)).toHCircuit.toCircuit ⟨G.val κ, G.property.1 κ⟩)
  choose G' hG' hlaw using hS
  have he : lv.lawG G' = plaw lv G.val := by
    funext x
    simp only [ILevel.lawG, plaw, hlaw]
  exact ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, he⟩

/-- **Level reduction for the phase code with feed-forward gadgets** (Lemma 14.5 and Theorem
14.6 for the phase code with `S̄`, `S̄†` locations chosen on the logical record): biased noise on
the bottom and Pauli noise on the level `lv` of the tower with feed-forward form a
`LevelReduction`. On every logical record `κ` the gadgets are those chosen on `κ`, and
`bornLawI_pftS` applies to the slice on `κ`; the bad locations do not depend on `κ`. -/
noncomputable def aReduction (lv : ILevel A) (hg : IGood A lv)
    (hH : ∀ κ s, lv.hadK κ s = false) : LevelReduction (pnoisy lv hg hH) (anoisyI lv hg) :=
  coarsen (PhaseTower.phaseReduction (cmp (lv.slice 0)).toHCircuit.toCircuit) (anoisyI lv hg) own
    (aReduction_sim lv hg hH)

/-- **The rate of a location of the level after the reduction** is at most `3 p_b`. -/
theorem rate_aReduction_le (lv : ILevel A) (hg : IGood A lv) (hH : ∀ κ s, lv.hadK κ s = false)
    {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX) (j : lv.B.L) :
    (aReduction lv hg hH).rate (biasedRate pZ pX) j ≤ 3 * failBound 51 1 pZ pX := by
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have h := rate_coarsen_le_mul (PhaseTower.phaseReduction (cmp (lv.slice 0)).toHCircuit.toCircuit)
    (anoisyI lv hg) own (aReduction_sim lv hg hH) (biasedRate_nonneg hZ hX) hf
    (fun j' => rate_phaseReduction_le _ hZ hX j') (card_own_le j)
  rw [Nat.cast_ofNat] at h
  exact h

/-- **Theorem 14.7 for Clifford + `T` circuits with feed-forward on the phase code under biased
noise** (Gottesman, Section 15.7.2, with Theorems 14.6, 14.7; adversarial form). Let `A` be a
circuit with causal feed-forward and no Hadamard gate (its `T` gates injections of magic states
with outcome-controlled `S` corrections), run on `ρ` (magic states on the magic qubits), and
`3 p_b = 3 (C(51, 2) p_Z² + 51 p_X) ≤ p_th = 1 / 327645`. Under every adversarial local stochastic
biased noise of rates `p_Z`, `p_X` on the bottom of the level `l` (the phase-code simulation of
the level `l` of the Steane tower with the phase gates chosen on the logical record compiled into
`|Y⟩` gadgets), with fault patterns that may depend on the logical record, the outcome
distribution is within `|L| p_th (3 p_b / p_th) ^ (2 ^ l)` of the adaptive Born law of `A` on
`ρ`. -/
theorem adaptive_statDist_le (hA : HFree A) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : 3 * failBound 51 1 pZ pX ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (pnoisy (ilevel A ρ l) (igood_level hρ l) (hadK_ilevel hA ρ l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    totalVariationDistance ν.out (A.adaptLaw ρ) ≤ Fintype.card A.C.L *
      (towerThreshold * (3 * failBound 51 1 pZ pX / towerThreshold) ^ (2 ^ l)) := by
  set R := aReduction (ilevel A ρ l) (igood_level hρ l) (hadK_ilevel hA ρ l)
  have hf : 0 ≤ 3 * failBound 51 1 pZ pX := by unfold failBound; positivity
  have hrate : ∀ j, (R.reduce ν).rate j ≤ 3 * failBound 51 1 pZ pX := fun j => by
    rw [LevelReduction.reduce_rate]
    exact le_trans (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x)
      fun x _ => hν x) (rate_aReduction_le _ _ _ hZ hX j)
  rw [← R.reduce_out ν]
  exact magic_statDist_le_of_advNoise hρ hf hreg l (R.reduce ν) hrate

/-- **Theorem 10.4 for Clifford + `T` circuits with feed-forward on the phase code**: if
`3 (C(51, 2) p_Z² + 51 p_X) < 1 / 327645`, every accuracy is reached. -/
theorem adaptive_toleratesRate (hA : HFree A) {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ}
    (hρ : IsDensity ρ) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : 3 * failBound 51 1 pZ pX < towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (pnoisy (ilevel A ρ l) (igood_level hρ l) (hadK_ilevel hA ρ l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → totalVariationDistance ν.out (A.adaptLaw ρ) ≤ ε := by
  have hf : 0 ≤ 3 * failBound 51 1 pZ pX := by unfold failBound; positivity
  have h := toleratesRate_of_bottom (Loc := fun k => (ilevel A ρ k).B.L) (I := I)
    (fun k => anoisyI (ilevel A ρ k) (igood_level hρ k))
    (fun k => pnoisy (ilevel A ρ k) (igood_level hρ k) (hadK_ilevel hA ρ k))
    (fun k => aReduction (ilevel A ρ k) (igood_level hρ k) (hadK_ilevel hA ρ k))
    (fun _ => biasedRate pZ pX) (fun k j => rate_aReduction_le _ _ _ hZ hX j)
    (magic_toleratesRate hρ hf hreg)
  rwa [anoisyI_level_zero_ideal hρ] at h

end Adaptive

/-! ### Examples: a magic state under the phase gadgets, and the `T` gate with feed-forward -/

section Example

variable {I : Type} [Fintype I]

/-- The rate of the instances: `3 (C(51, 2) (10⁻⁵)²) < p_th`, while `p_Z = 10⁻⁵ > p_th`. -/
theorem three_failBound_lt : 3 * failBound 51 1 (1 / 100000) 0 < towerThreshold := by
  rw [CSSTower.towerThreshold_eq]
  simp only [failBound]
  norm_num [Nat.choose_two_right]

/-- **The static circuit `tC true`** (prepare `|+⟩`, `CNOT` into the magic qubit, measure it, `S`
then `S†`, measure in the `X` basis) on `|0⟩ ⊗ |A⟩`: the outcome is `0` with probability
`(2 + √2) / 4`. -/
theorem bornLawI_tC_true : bornLawI (MTower.tC true) MTower.rhoA 0 = fun x =>
    if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := by
  funext x
  rw [bornLawI_eq]
  have e : ∀ r : Fin 6 → Bool, (if (MTower.tC true).readout r = x then
      recDistI (MTower.tC true) MTower.rhoA 0 r else 0) =
      ∑ b, if r 2 = b ∧ r 5 = x then recDistI (MTower.tC true) MTower.rhoA 0 r else 0 := by
    intro r
    change (if r 5 = x then _ else 0) = _
    rw [Fintype.sum_bool]
    generalize r 2 = u
    cases u <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Fintype.sum_bool, MTower.sum_ind,
    MTower.sum_ind]
  rw [MTower.fhat_tC, MTower.fhat_tC, MTower.fhat_tC, MTower.fhat_tC]
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  cases x <;> norm_num [MTower.sgnB, hs] <;> ring

/-- **Phase gates on the phase code, without feed-forward, under biased noise above the Steane
threshold**: the static circuit `tC true` (two phase gates) on `|0⟩ ⊗ |A⟩`, with `p_Z = 10⁻⁵`
and no other fault: every level `l` of the bottom of the tower (its phase gates compiled into
`|Y⟩` gadgets on the phase code) is within `6 p_th (3 p_b / p_th) ^ (2 ^ l)` of
`((2 + √2) / 4, (2 - √2) / 4)`. -/
theorem tC_phase_statDist_le (l : ℕ)
    (ν : AdvNoise (PhaseInput.ibiased (sTowerI (MTower.tC true) l)
      (sInputI (MTower.tC true) MTower.rhoA l)
      (isDensity_sInputI (MTower.tC true) MTower.isDensity_rhoA l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate (1 / 100000) 0 x) :
    totalVariationDistance ν.out (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) /
        4) ≤
      6 * (towerThreshold * (3 * failBound 51 1 (1 / 100000) 0 / towerThreshold) ^ (2 ^ l)) := by
  have h := sTower_statDist_le (MTower.tC true) (fun _ => rfl) MTower.isDensity_rhoA
    (by norm_num) le_rfl three_failBound_lt.le l ν hν
  rwa [bornLawI_tC_true, show Fintype.card (MTower.tC true).L = 6 from rfl, Nat.cast_ofNat] at h

/-- The `T` injection has no Hadamard gate. -/
theorem hFree_tInj : HFree MTower.tInj := fun _ _ => rfl

/-- **The `T` gate with its feed-forward on the phase code, under biased noise above the Steane
threshold.** The `T` injection `MTower.tInj` (its `S` correction chosen on the outcome of the
magic qubit, realized on the phase code by measuring the `|Y⟩` ancilla of the gadget in the `Z`
or `X` basis) on `|0⟩ ⊗ |A⟩`, with phase rate `p_Z = 10⁻⁵ > p_th` and no other fault: every level
`l` of the bottom of the tower is within `6 p_th (3 p_b / p_th) ^ (2 ^ l)` of
`((2 + √2) / 4, (2 - √2) / 4)`, the statistics of `T† |+⟩` in the `X` basis, which no Clifford
circuit on stabilizer inputs produces. -/
theorem tInj_phase_statDist_le (l : ℕ)
    (ν : AdvNoise (pnoisy (ilevel MTower.tInj MTower.rhoA l)
      (igood_level MTower.isDensity_rhoA l) (hadK_ilevel hFree_tInj MTower.rhoA l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate (1 / 100000) 0 x) :
    totalVariationDistance ν.out (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) /
        4) ≤
      6 * (towerThreshold * (3 * failBound 51 1 (1 / 100000) 0 / towerThreshold) ^ (2 ^ l)) := by
  have h := adaptive_statDist_le hFree_tInj MTower.isDensity_rhoA (by norm_num) le_rfl
    three_failBound_lt.le l ν hν
  rwa [MTower.tInj_adaptLaw, show Fintype.card MTower.tInj.C.L = 6 from rfl,
    Nat.cast_ofNat] at h

/-- The phase rate of the instances is above the threshold of the Steane tower. -/
theorem rate_above_steane : towerThreshold < (1 / 100000 : ℝ) :=
  PhaseTower.exists_rate_above_steane.1

end Example

end PhaseAdaptive
