/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.PhaseCode.Causal
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Compile

/-!
# Every Clifford + `T` circuit on the phase code under biased noise, in time order

Gottesman's Section 15.7.2 protects against dominant phase errors by the three-qubit phase code
concatenated with a general code, and makes the protocol universal with magic states: `S` from
`|0⟩ + i|1⟩`, `T` from `|0⟩ + e^{iπ/4}|1⟩` with an `S` correction chosen on the outcome, and the
Hadamard gate from the Clifford gates available. This file proves the resulting threshold
theorem **for every Clifford + `T` circuit, with the controller of the physical circuit decoding
and choosing its gadgets in time order**, the general code being the `[[25, 1, 5]]` Bacon–Shor
code (`BS5Tower.ulevel`).

## The circuit class and the Hadamard gate

The class is `BS5Tower.UCirc`: CSS circuits whose bases are chosen by causal classical
feed-forward, on an input density matrix (magic states `|A⟩`, `|Y⟩` on their qubits).
`BS5Compile.bornLaw_ucirc` compiles every word of `H`, `S`, `T`, `CNOT` into it. The Hadamard gate
is compiled **without a Hadamard location**: `H = - X Z · S V S` (`BS5Compile.svs_fr`), each of
`S` and `V = (1 + iX)/√2` an in-place `|Y⟩` gadget (a `CNOT` between the data and a `|Y⟩` ancilla,
a measurement of the ancilla; Pauli frames tracked classically). The book's `Q` of Figure 15.10
(`PhaseCodeGates.fig1510`) is the same kind of gadget but teleports the data into its ancilla;
the in-place `V` gadget avoids the move. All the locations of the class are CSS locations, which
the phase code simulates (`PhaseTower.pft`), so **every Clifford + `T` circuit runs on the phase
code**, its gates being phase-code gadgets of `CNOT`s, preparations and measurements on encoded
`|Y⟩` and `|A⟩` ancillas.

## The bottom of the tower

`PhaseUniv.bot lv`: for a level `lv` of the `[[25, 1, 5]]` tower of a universal circuit, the
bottom on the logical record `κ` is `PFT` of the slice of `lv` on `κ` (its bases, hence its
gadgets, chosen on `κ`), on the input of `lv` encoded in the phase code. The controller decodes
the logical record from the physical record in time order (`PhaseCausal.PBot.dec`, causal by
`PhaseCausal.decR_causal`); the Born rule with gadgets chosen on the decoded record is
normalized (`PhaseCausal.PBot.isProbDist_physLaw`).

## Main statements

* `PhaseUniv.reduction` (**Lemma 14.5 and Theorem 14.6 for the phase code under the
  `[[25, 1, 5]]` tower with feed-forward**): biased noise on the bottom and Pauli noise on the
  level form a `LevelReduction`, with the bad locations and malignant sets of
  `PhaseTower.phaseReduction` (two phase faults or one other fault in an extended rectangle of at
  most `51` locations); `PhaseUniv.rate_reduction_le`: rate at most
  `p_b = C(51, 2) p_Z² + 51 p_X`.
* `PhaseUniv.statDist_le_of_advNoise` and **`PhaseUniv.statDist_le` (physical form)**: for a
  universal circuit `A` and `p_b ≤ p_th = C(5785, 3) ^ (-1/2)`, every local stochastic biased
  noise of rates `p_Z`, `p_X` on the bottom of the level `l`, the controller decoding in time
  order and choosing the gadgets on the decoded record, leaves the outcome distribution within
  `|L| p_th (p_b / p_th) ^ (3 ^ l)` of the ideal adaptive Born law of `A`.
* `PhaseUniv.toleratesRate`, `PhaseUniv.toleratesRate_phys` (Theorem 10.4).
* **`PhaseUniv.word_statDist_le`, `PhaseUniv.word_toleratesRate` (every Clifford + `T` circuit on
  the phase code)**: a word `g` of `H`, `S`, `T`, `CNOT` on `ψ`, compiled by `BS5Compile.ucirc`,
  run on the phase code below the `[[25, 1, 5]]` tower under physical biased noise: the outcome
  distribution of the level `l` is within `|L| p_th (p_b / p_th) ^ (3 ^ l)` of
  `|(g_k ⋯ g_1 ψ)(y)|²`, and every accuracy is reached.
* `PhaseUniv.rate_above` and `PhaseUniv.exW_statDist_le` (instance): at phase rate
  `p_Z = 10⁻⁵`, above the threshold of the `[[25, 1, 5]]` tower alone, the word `H, T, S, H` on
  `|0⟩` (with its feed-forward) gives `0` with probability within
  `25 p_th (p_b / p_th) ^ (3 ^ l)` of `(2 - √2) / 4`, at every level.

## Restrictions

* The magic states `|A⟩`, `|Y⟩` are a noiseless input encoded `l` times in the `[[25, 1, 5]]`
  code and once in the phase code (as in `BS5Tower.ulevel`); their injection and distillation on
  the phase code are not modelled.
* The noise model is that of `PhaseTower.phaseReduction`: Pauli faults, phase faults at rate
  `p_Z` and other faults at rate `p_X` at every location (no physical bias-preserving `CNOT`).
* The general code is the `[[25, 1, 5]]` tower; the Steane tower of
  `FTQCLean.FT.Tower.Codes.PhaseCode.Adaptive` has no Hadamard gadget on the phase code
  (`FTQCLean.FT.Tower.Codes.PhaseCode.Physical` gives its physical form for Hadamard-free circuits).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (pp. 301-304, Figure 15.9, Figure 15.10), Section 13.2 (magic states, injection,
classically controlled corrections), Section 15.2.2 (the `[[25, 1, 5]]` code), Lemma 14.5,
Theorems 14.6, 14.7 and 10.4.
-/

open Matrix Finset

open scoped ComplexOrder

namespace PhaseUniv

open CSSTower PhaseCausal BS5Tower
open PhaseTower (pft PSite)

/-! ### The bottom of a level -/

section Bottom

variable {Out : Type} {A : UCirc Out}

/-- **The bottom of a level of the universal tower**: `PFT` of the slices of the level, on the
input of the level encoded in the phase code. -/
noncomputable def bot (lv : ULevel A) : PBot A.C.L where
  C := lv.slice 0
  β := lv.basK
  Ro := lv.roK
  own := lv.own
  inp := PhaseInput.encode lv.B.prog lv.inp

/-- The slices of the bottom are `PFT` of the slices of the level. -/
theorem bot_slice (lv : ULevel A) (κ : A.C.L → Bool) : (bot lv).slice κ = pft (lv.slice κ) :=
  rfl

/-- **The invariants of the bottom** follow from those of the level. -/
theorem bot_good {lv : ULevel A} (hg : UGood A lv) : (bot lv).Good A.rk where
  β := hg.bas
  sorted := hg.sorted
  ro := hg.ro
  inp := PhaseInput.isDensity_encode hg.inp

theorem bgood (l : ℕ) : (bot (ulevel A l)).Good A.rk := bot_good (ugood_level l)

/-- **Lemma 14.5 for the phase code on a slice, Born rule of `CSSInput`**: if the biased faults of
`PFT(D)` leave the good extended rectangles with at most one phase fault and no other fault, the
Born law of `PFT(D)` on the encoded input is that of `D` with faults at the bad locations. -/
theorem bornLawI_pft (D : Circuit (A.C.L → Bool)) {ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hρ : MTower.IsDensity ρ) {Φ : Finset (PSite D.prog ⊕ PSite D.prog)}
    (F : (biased (pft D)).Real Φ) :
    ∃ G : D.L → Fault, (∀ l, l ∉ PhaseTower.badB D Φ → G l = 0) ∧
      CSSInput.bornLawI D ρ G = CSSInput.bornLawI (pft D) (PhaseInput.encode D.prog ρ) F.val := by
  let S : STower.Circuit (A.C.L → Bool) :=
    { toHCircuit := { toCircuit := D, had := fun _ => false }, ph := fun _ => false,
      dg := fun _ => false }
  have hS : PhaseInput.IsCSS S := fun _ => ⟨rfl, rfl⟩
  obtain ⟨G, hG, h⟩ := PhaseInput.bornLawI_pft S hS hρ (PhaseTower.goodZ_of D F)
    (PhaseTower.goodX_of D F)
  refine ⟨G, hG, ?_⟩
  rw [bornLawI_css S hS] at h
  exact h.trans (bornLawI_css (PhaseInput.spft S) (PhaseInput.isCSS_spft S)
    (PhaseInput.encIn S ρ) F.val)

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for the phase code under the `[[25, 1, 5]]` tower with feed-forward**
(Lemma 14.5 and Theorem 14.6, Born rule): biased noise on the bottom of a level, with fault
patterns that may depend on the logical record, and Pauli noise on the level form a
`LevelReduction`. On every logical record `κ` the phase-code simulation theorem applies to the
slice on `κ`; the bad locations of `PhaseTower.phaseReduction` do not depend on `κ`. -/
noncomputable def reduction (lv : ULevel A) (hg : UGood A lv) :
    LevelReduction ((bot lv).anoisy A.C.readout (bot_good hg)) (unoisy lv hg) where
  bad Φ := (PhaseTower.phaseReduction (lv.slice 0)).bad Φ
  malignant := (PhaseTower.phaseReduction (lv.slice 0)).malignant
  sim {Φ} G := by
    have hS : ∀ κ, ∃ G' : lv.B.L → Fault,
        (∀ l, l ∉ (PhaseTower.phaseReduction (lv.slice 0)).bad Φ → G' l = 0) ∧
        CSSInput.bornLawI (lv.slice κ) lv.inp G' =
          CSSInput.bornLawI ((bot lv).slice κ) (bot lv).inp (G.val κ) :=
      fun κ => bornLawI_pft (lv.slice κ) hg.inp ⟨G.val κ, G.property.1 κ⟩
    choose G' hG' hlaw using hS
    have he : lv.lawG G' = (bot lv).lawG A.C.readout G.val := by
      funext x
      simp only [ULevel.lawG, PBot.lawG, hlaw]
    exact ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, he⟩
  exists_disjoint_witness :=
    (PhaseTower.phaseReduction (lv.slice 0)).exists_disjoint_witness

/-- **The rate of a location of the level after the reduction** is at most
`p_b = C(51, 2) p_Z² + 51 p_X`. -/
theorem rate_reduction_le (lv : ULevel A) (hg : UGood A lv) {pZ pX : ℝ} (hZ : 0 ≤ pZ)
    (hX : 0 ≤ pX) (j : lv.B.L) :
    (reduction lv hg).rate (PhaseCodeThreshold.biasedRate pZ pX) j ≤
      PhaseCodeThreshold.failBound 51 1 pZ pX :=
  PhaseAdaptive.rate_phaseReduction_le (lv.slice 0) hZ hX j

end Bottom

/-! ### The threshold theorem -/

section Threshold

open PhaseCodeThreshold

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} {I : Type} [Fintype I]

/-- **Theorem 14.7 for universal circuits on the phase code under the `[[25, 1, 5]]` tower,
adversarial form**: for `p_b = C(51, 2) p_Z² + 51 p_X ≤ p_th = C(5785, 3) ^ (-1/2)` and every
adversarial local stochastic biased noise of rates `p_Z`, `p_X` on the bottom of the level `l`
(fault patterns that may depend on the logical record), the outcome distribution is within
`|L| p_th (p_b / p_th) ^ (3 ^ l)` of the ideal adaptive Born law of the circuit. -/
theorem statDist_le_of_advNoise {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX ≤ BS5Tower.towerThreshold) (l : ℕ)
    (ν : AdvNoise ((bot (ulevel A l)).anoisy A.C.readout (bgood l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    statDist ν.out A.bornLaw ≤ Fintype.card A.C.L * (BS5Tower.towerThreshold *
      (failBound 51 1 pZ pX / BS5Tower.towerThreshold) ^ (3 ^ l)) := by
  set R := reduction (ulevel A l) (ugood_level l)
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have hrate : ∀ j, (R.reduce ν).rate j ≤ failBound 51 1 pZ pX := fun j => by
    rw [LevelReduction.reduce_rate]
    exact le_trans (sum_le_sum fun S _ => prod_le_prod₀ (fun x _ => ν.rate_nonneg x)
      fun x _ => hν x) (rate_reduction_le _ _ hZ hX j)
  rw [← R.reduce_out ν]
  exact universal_statDist_le_of_advNoise hf hreg l (R.reduce ν) hrate

/-- **Theorem 14.7 for universal circuits on the phase code under the `[[25, 1, 5]]` tower,
physical form.** Let `A` be a CSS circuit with causal feed-forward on an input density matrix
(for example a compiled Clifford + `T` circuit with its magic states) and
`p_b = C(51, 2) p_Z² + 51 p_X ≤ p_th = C(5785, 3) ^ (-1/2)`. Let the biased faults on the bottom
of the level `l` be local stochastic with rates `p_Z` (phase faults) and `p_X` (other faults),
fixed in advance. The controller decodes the logical record from the physical outcomes in time
order (through the phase-code decoders and the decoders of the `[[25, 1, 5]]` levels) and
chooses the gadgets of the phase code on it. Then the outcome distribution
(`∑ w_i physLaw F_i`) is within `|L| p_th (p_b / p_th) ^ (3 ^ l)` of the ideal adaptive Born law
of `A`. No hypothesis on the levels. -/
theorem statDist_le {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX ≤ BS5Tower.towerThreshold) (l : ℕ)
    (ν : AdvNoise ((bot (ulevel A l)).pnoisy A.C.readout (bgood l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    statDist (fun x => ∑ i, ν.w i * (bot (ulevel A l)).physLaw A.C.readout (ν.real i).val x)
      A.bornLaw ≤ Fintype.card A.C.L * (BS5Tower.towerThreshold *
        (failBound 51 1 pZ pX / BS5Tower.towerThreshold) ^ (3 ^ l)) :=
  (PBot.pnoisy_realizedIn_anoisy _ (bgood l)).statDist_le
    (statDist_le_of_advNoise hZ hX hreg l) ν hν

/-- **Theorem 10.4 for universal circuits on the phase code** (adversarial form): if
`C(51, 2) p_Z² + 51 p_X < C(5785, 3) ^ (-1/2)`, every accuracy is reached. -/
theorem toleratesRate {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX < BS5Tower.towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise ((bot (ulevel A l)).anoisy A.C.readout (bgood l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → statDist ν.out A.bornLaw ≤ ε := by
  have hf : 0 ≤ failBound 51 1 pZ pX := by unfold failBound; positivity
  have h := toleratesRate_of_bottom (Loc := fun k => (ulevel A k).B.L) (I := I)
    (fun k => unoisy (ulevel A k) (ugood_level k))
    (fun k => (bot (ulevel A k)).anoisy A.C.readout (bgood k))
    (fun k => reduction (ulevel A k) (ugood_level k))
    (fun _ => biasedRate pZ pX) (fun k j => rate_reduction_le _ _ hZ hX j)
    (universal_toleratesRate hf hreg)
  rwa [unoisy_level_zero_ideal] at h

/-- **Theorem 10.4 for universal circuits on the phase code, physical form.** -/
theorem toleratesRate_phys {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX < BS5Tower.towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise ((bot (ulevel A l)).pnoisy A.C.readout (bgood l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) → statDist ν.out A.bornLaw ≤ ε := by
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := toleratesRate (I := I) (A := A) hZ hX hreg ε hε
  exact ⟨l₀, fun l hl => (PBot.pnoisy_realizedIn_anoisy _ (bgood l)).statDist_le (hl₀ l hl)⟩

end Threshold

/-! ### Every Clifford + `T` circuit on the phase code -/

section Words

open PhaseCodeThreshold BS5Compile

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {I : Type} [Fintype I]

/-- **Every Clifford + `T` circuit on the phase code under biased noise** (Gottesman, Section
15.7.2, physical form): a word `g` of `H`, `S`, `T`, `CNOT` gates on the register `ι` applied to
`ψ` and measured in the `Z` basis, compiled into the universal class (`BS5Compile.ucirc`: `S`, `H`
and the `T` correction by `|Y⟩` gadgets, `T` by `|A⟩` injection, no Hadamard location), run on the
phase code below the level `l` of the `[[25, 1, 5]]` tower under local stochastic biased noise of
rates `p_Z`, `p_X` with `C(51, 2) p_Z² + 51 p_X ≤ p_th`, the controller decoding in time order:
the outcome distribution is within `|L| p_th (p_b / p_th) ^ (3 ^ l)` of `|(g_k ⋯ g_1 ψ)(y)|²`. -/
theorem word_statDist_le (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ)
    (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX ≤ BS5Tower.towerThreshold) (l : ℕ)
    (ν : AdvNoise ((bot (ulevel (ucirc g ψ hψ) l)).pnoisy (ucirc g ψ hψ).C.readout (bgood l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate pZ pX x) :
    statDist ν.out (fun y => ‖word g ψ y‖ ^ 2) ≤
      Fintype.card (ucirc g ψ hψ).C.L * (BS5Tower.towerThreshold *
        (failBound 51 1 pZ pX / BS5Tower.towerThreshold) ^ (3 ^ l)) := by
  rw [← bornLaw_ucirc g ψ hψ]
  exact statDist_le hZ hX hreg l ν hν

/-- **Theorem 10.4 for every Clifford + `T` circuit on the phase code** (physical form): if
`C(51, 2) p_Z² + 51 p_X < C(5785, 3) ^ (-1/2)`, the high levels reproduce `|(g_k ⋯ g_1 ψ)(y)|²`
within every `ε > 0`. -/
theorem word_toleratesRate (g : Fin k → CTGate ι) (ψ : (ι → F2) → ℂ)
    (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) {pZ pX : ℝ} (hZ : 0 ≤ pZ) (hX : 0 ≤ pX)
    (hreg : failBound 51 1 pZ pX < BS5Tower.towerThreshold) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise ((bot (ulevel (ucirc g ψ hψ) l)).pnoisy (ucirc g ψ hψ).C.readout
        (bgood l)) I,
        (∀ x, ν.rate x ≤ biasedRate pZ pX x) →
          statDist ν.out (fun y => ‖word g ψ y‖ ^ 2) ≤ ε := by
  rw [← bornLaw_ucirc g ψ hψ]
  exact toleratesRate_phys hZ hX hreg

end Words

/-! ### An instance above the threshold of the `[[25, 1, 5]]` tower -/

section Example

open PhaseCodeThreshold BS5Compile

variable {I : Type} [Fintype I]

/-- **The phase rate `10⁻⁵` is above the threshold of the `[[25, 1, 5]]` tower**, while
`C(51, 2) (10⁻⁵)²` is below it. -/
theorem rate_above : BS5Tower.towerThreshold < (1 / 100000 : ℝ) ∧
    failBound 51 1 (1 / 100000) 0 < BS5Tower.towerThreshold := by
  have hc : (0 : ℝ) < ((5785 : ℕ).choose 3 : ℕ) := by rw [choose_5785]; norm_num
  refine ⟨lt_of_not_ge fun h => ?_, lt_trans ?_ lt_towerThreshold⟩
  · rw [BS5Tower.towerThreshold, le_thresholdRate_iff hc two_ne_zero (by norm_num),
      choose_5785] at h
    norm_num at h
  · simp only [failBound]
    norm_num [Nat.choose_two_right]

/-- **`H T S H |0⟩` on the phase code with phase rate `10⁻⁵`**: the word `H, T, S, H` (the `T`
gate with its feed-forward `S` correction) on `|0⟩`, compiled into the universal class and run on
the phase code below the level `l` of the `[[25, 1, 5]]` tower with phase faults at rate `10⁻⁵`
(above the threshold of the `[[25, 1, 5]]` tower alone) and no other fault, gives `0` with
probability within `25 p_th (p_b / p_th) ^ (3 ^ l)` of `(2 - √2) / 4` (`25` locations). -/
theorem exW_statDist_le (l : ℕ)
    (ν : AdvNoise ((bot (ulevel (ucirc exW MagicRealize.e0 MagicRealize.sum_norm_e0) l)).pnoisy
      (ucirc exW MagicRealize.e0 MagicRealize.sum_norm_e0).C.readout (bgood l)) I)
    (hν : ∀ x, ν.rate x ≤ biasedRate (1 / 100000) 0 x) :
    |ν.out 0 - (2 - Real.sqrt 2) / 4| ≤ 25 * (BS5Tower.towerThreshold *
        (failBound 51 1 (1 / 100000) 0 / BS5Tower.towerThreshold) ^ (3 ^ l)) := by
  have h := statDist_le (A := ucirc exW MagicRealize.e0 MagicRealize.sum_norm_e0) (by norm_num)
      le_rfl
    rate_above.2.le l ν hν
  have hL : Fintype.card (ucirc exW MagicRealize.e0 MagicRealize.sum_norm_e0).C.L = 25 := by
    change Fintype.card (Fin 4 × Fin 6 ⊕ Fin 1) = 25
    simp
  rw [hL, Nat.cast_ofNat] at h
  have hP : IsProbDist (ucirc exW MagicRealize.e0 MagicRealize.sum_norm_e0).bornLaw := by
    rw [← unoisy_level_zero_ideal]
    exact NoisyCircuit.isProbDist_ideal _
  have hs : ∑ x, ν.out x = ∑ x, (ucirc exW MagicRealize.e0 MagicRealize.sum_norm_e0).bornLaw x := by
    rw [ν.isProbDist_out.sum_eq_one, hP.sum_eq_one]
  have h1 := abs_sum_sub_le_statDist hs {0}
  simp only [Finset.sum_singleton] at h1
  rw [← bornLaw_exW]
  exact h1.trans h

end Example

end PhaseUniv
