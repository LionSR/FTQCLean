/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.General157Purify
import FTQCLean.FT.Hamiltonian.Universal.Threshold
import FTQCLean.FT.Hamiltonian.Universal.Tower

/-!
# Lemma 15.7 and the threshold for families of fault-path operators, from a mixed bath

The noise of Lemma 15.7 (Gottesman, p. 312) is any noise that has a fault-path expansion after it
is purified, so the bath may start in a mixed state (Definition 15.2). This file states the
iterated Lemma 15.7 and the threshold theorems for families of fault-path operators from a mixed
state `ρ` of the bath, an ensemble of unit vectors with any index type (`QHam.BathMixture`). The
threshold theorems follow from those for a pure state, applied to the bath with a purifying system
on which nothing acts (`QHam.ampl`, `QHam.BathMixture.purify`): the enlarged family has the same
rate and the same ideal operation. The total operator has to be normalized on the mixed state only,
that is on the average over the ensemble.

## Main statements

* `QHam.exists_uniformTowerReduction_mixed`, `QHam.exists_uniformTowerReduction_univ_ham_mixed`:
  **Lemma 15.7 for `k` levels of concatenation from a mixed state of the bath**, one decoder for
  all fault paths, for Clifford and for universal circuits: the decoded family gives the outcome
  distribution of the simulation.
* `QHam.exists_level_statDist_of_isFaultFamily_mixed`,
  `QHam.exists_level_polylog_statDist_of_isFaultFamily_mixed`,
  `QHam.exists_level_statDist_clifford_of_isFaultFamily_mixed`: **the threshold theorem for
  families of fault-path operators of Clifford circuits from a mixed state of the bath**, with the
  overhead, and with the schedule constructed.
* `QHam.exists_level_statDist_word_of_isFFFaultFamily_mixed`,
  `QHam.exists_level_statDist_gateSet_of_isFFFaultFamily_mixed`: **the same for words of Clifford
  and `T` gates and for circuits over a finite gate set.**

Restricted relative to the book: the gadgets of the Steane code, and the rate `QHam.levelRateW` in
place of that of eq. (15.66).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3: Definition 15.2 (p. 308), Theorem 15.5 (p. 309), Lemma 15.7 (p. 312),
eqs. (15.59)-(15.67) and (15.91)-(15.104).
-/

open Matrix Finset

open scoped ComplexOrder

universe u

namespace QHam

open QCoh QIn QRead CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

/-! ### Clifford circuits -/

section Clifford

variable {Out : Type} [DecidableEq Out]

/-- **Lemma 15.7 for `k` levels of concatenation from a mixed state of the bath**
(`QHam.exists_uniformTowerReduction`): the decoder and the decoded operators do not depend on the
state of the bath, and for every mixed state `ρ` of the bath the decoded operators give the outcome
distribution of the simulation, a probability distribution. The first part is for integrable terms,
the second for any unitary dynamics `U` of the bath by itself, whatever its Hamiltonian, and a
coupling integrable in its interaction picture. -/
theorem exists_uniformTowerReduction_mixed [Fintype Out] (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (Cfg (towerW C τ k).L (towerW C τ k).Q → ℂ) →ₗ[ℂ] (Cfg C.L C.Q × J → ℂ))
      (hDec : IsCircuitDecoder (towerW C τ k) C (cbadW C τ k) (towerRec C τ k) J Dec),
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (M : HamNoise.HamModel (HamNoise.cliffordData (towerW C τ k)) H r) {η : ℝ} {m : ℕ},
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → m * η ≤ 1 / cohW →
        (M.IsRegular →
          IsFaultFamily C (decFam hDec (onInit M.W))
              (NonMarkovianLevel.towerRate cohW 1 (m * η) k) ∧
            ∀ {ι : Type} (ρ : BathMixture H ι),
              IsProbDist (ρ.law fun h =>
                outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit M.W) Ω) h)) ∧
              (ρ.law fun h => outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit M.W) Ω) h)) =
                ρ.law fun h => outDistQ (readQ (towerW C τ k)) (M.evolution (initVec _ _ h))) ∧
        ∀ U : ℝ → H →L[ℂ] H, (∀ s, U s ∈ unitary (H →L[ℂ] H)) →
          (M.interactionPicture U).IsRegular →
          IsFaultFamily C (decFam hDec (onInit (M.bathW U)))
              (NonMarkovianLevel.towerRate cohW 1 (m * η) k) ∧
            ∀ {ι : Type} (ρ : BathMixture H ι),
              IsProbDist (ρ.law fun h =>
                outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit (M.bathW U)) Ω) h)) ∧
              (ρ.law fun h =>
                  outDistQ (readQ C) ((∑ Ω, decFam hDec (onInit (M.bathW U)) Ω) h)) =
                ρ.law fun h =>
                  outDistQ (readQ (towerW C τ k)) (M.bathEvolution U (initVec _ _ h)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towerDecoder C τ hC hτ k
  refine ⟨J, hJ, Dec, hDec, fun {H} _ _ _ {r} M {η m} hη hm hth => ?_⟩
  have hp : 0 ≤ (m : ℝ) * η := HamNoise.HamModel.rate_nonneg hη
  refine ⟨fun hM => ?_, fun U hU hM => ?_⟩
  · have hW := hM.isFaultFamily hη hm
    refine ⟨hW.tower hτ hfull hDec hp hth, fun ρ => ⟨ρ.isProbDist_law fun h hh => ?_, ?_⟩⟩
    · refine isProbDist_outDistQ _ ?_
      rw [hDec.norm_sum_decFam, M.sum_onInit_W, hM.norm_evolution, norm_initVec, hh]
    · refine congrArg ρ.law (funext fun h => funext fun o => ?_)
      rw [hDec.outDistQ_sum_decFam hW.mem, M.sum_onInit_W]
  · have hW := HamNoise.HamModel.isFaultFamily_bathEvolution hU hM hη hm
    refine ⟨hW.tower hτ hfull hDec hp hth, fun ρ => ⟨ρ.isProbDist_law fun h hh => ?_, ?_⟩⟩
    · refine isProbDist_outDistQ _ ?_
      rw [hDec.norm_sum_decFam, M.sum_onInit_bathW, HamNoise.HamModel.norm_bathEvolution hU hM,
        norm_initVec, hh]
    · refine congrArg ρ.law (funext fun h => funext fun o => ?_)
      rw [hDec.outDistQ_sum_decFam hW.mem, M.sum_onInit_bathW]

variable [Fintype Out]

/-- **The threshold theorem for families of fault-path operators from a mixed state of the bath**
(Gottesman, Theorem 15.5, in the form given by Lemma 15.7): as
`QHam.exists_level_statDist_of_isFaultFamily`, for every mixed state `ρ` of the bath on which the
total operator is normalized. -/
theorem exists_level_statDist_of_isFaultFamily_mixed (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1 / cohW) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, W Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h)) (C.bornLaw 0) ≤
          ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_of_isFaultFamily C τ hC hτ hfull hp hlt hε
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ W hW ι ρ hn => ?_⟩
  have h1 := h L hL (PureBath ι H₀) (PureBath ι H) _ hW.ampl ρ.purify ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

/-- **The threshold theorem for families of fault-path operators from a mixed state of the bath,
with its overhead**: as `QHam.exists_level_polylog_statDist_of_isFaultFamily`, for every mixed
state `ρ` of the bath on which the total operator is normalized. -/
theorem exists_level_polylog_statDist_of_isFaultFamily_mixed (C : STower.Circuit Out)
    (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {p : ℝ} (hp : 0 < p) (hlt : p < 1 / cohW) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerW C τ L).L →
        H₀ →L[ℂ] StateSp (Cfg (towerW C τ L).L (towerW C τ L).Q) H),
      IsFaultFamily (towerW C τ L) W p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, W Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (readQ (towerW C τ L)) ((∑ Φ, W Φ) h)) (C.bornLaw 0) ≤
          5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * p))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  obtain ⟨L, h, hL⟩ :=
    exists_level_polylog_statDist_of_isFaultFamily C τ hC hτ hfull hp hlt hδ hδ1
  refine ⟨L, fun H₀ _ _ H _ _ W hW ι ρ hn => ?_, hL⟩
  have h1 := h (PureBath ι H₀) (PureBath ι H) _ hW.ampl ρ.purify ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

/-- **The threshold theorem for families of fault-path operators from a mixed state of the bath,
for every Clifford circuit, with the schedule constructed**: as
`QHam.exists_level_statDist_clifford_of_isFaultFamily`. -/
theorem exists_level_statDist_clifford_of_isFaultFamily_mixed (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (W : Finset (towerH C L).L → H₀ →L[ℂ] StateSp (Cfg (towerH C L).L (towerH C L).Q) H),
      IsFaultFamily (towerH C L) W p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, W Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (readQ (towerH C L)) ((∑ Φ, W Φ) h)) (C.bornLaw 0) ≤
          ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_clifford_of_isFaultFamily C hC hp hlt hε
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ W hW ι ρ hn => ?_⟩
  have h1 := h L hL (PureBath ι H₀) (PureBath ι H) _ hW.ampl ρ.purify ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

end Clifford

/-! ### Universal circuits -/

section Enlarged

variable {κ : Type} {Out : Type} {A : FCircuit Out} (lv : ILevel A)
  (g : (A.C.L → Bool) → A.C.L → Bool) {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (W : (A.C.L → Bool) → Finset lv.B.L → H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) H)
  (ρ : BathMixture H₀ κ)

/-- The total operator with feed-forward of the enlarged family is normalized at the purification
of a mixed state on which the total operator of the family is normalized. -/
theorem norm_sum_ffFam_ampl_purify
    (h : (ρ.avg fun h => ‖(∑ Φ, ffFam lv g W Φ) h‖ ^ 2) = 1) :
    ‖(∑ Φ, ffFam lv g (fun κ' Φ => ampl κ (W κ' Φ)) Φ) ρ.purify‖ = 1 := by
  rw [sum_ffFam_ampl]
  exact ρ.norm_ampl_purify_eq_one h

/-- The total operator with feed-forward of the enlarged family gives at the purification of a
mixed state the outcome distribution from the mixed state. -/
theorem outDistQ_sum_ffFam_ampl_purify {Rc : Type} [DecidableEq Rc]
    (f : Cfg lv.B.L lv.B.Q → Rc) :
    outDistQ f ((∑ Φ, ffFam lv g (fun κ' Φ => ampl κ (W κ' Φ)) Φ) ρ.purify) =
      ρ.law fun h => outDistQ f ((∑ Φ, ffFam lv g W Φ) h) := by
  rw [sum_ffFam_ampl]
  exact ρ.outDistQ_ampl_purify f _

/-- **From the pure states of all baths to the mixed states**: a bound on the statistical distance
for the families of fault-path operators on the bath with a purifying system, at the states where
the total operators are normalized, gives the bound for a mixed state of the bath. -/
theorem statDist_law_ffFam_le {Rc : Type} [Fintype Rc] [DecidableEq Rc]
    (f : Cfg lv.B.L lv.B.Q → Rc) {Q : Rc → ℝ} {ε : ℝ} {φ : (lv.B.Q → F2) → ℂ} {p : lv.B.L → ℝ}
    (h : ∀ W' : (A.C.L → Bool) → Finset lv.B.L →
        PureBath κ H₀ →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) (PureBath κ H),
      IsFFFaultFamily lv φ W' p → ∀ h₀, ‖h₀‖ ≤ 1 →
        (∀ g, IsCausalMap A g → ‖(∑ Φ, ffFam lv g W' Φ) h₀‖ = 1) →
          statDist (outDistQ f ((∑ Φ, ffFam lv id W' Φ) h₀)) Q ≤ ε)
    (hW : IsFFFaultFamily lv φ W p)
    (hn : ∀ g, IsCausalMap A g → (ρ.avg fun h => ‖(∑ Φ, ffFam lv g W Φ) h‖ ^ 2) = 1) :
    statDist (ρ.law fun h => outDistQ f ((∑ Φ, ffFam lv id W Φ) h)) Q ≤ ε := by
  have h1 := h _ hW.ampl ρ.purify ρ.norm_purify.le fun g hc =>
    norm_sum_ffFam_ampl_purify lv g W ρ (hn g hc)
  rwa [outDistQ_sum_ffFam_ampl_purify] at h1

end Enlarged

/-- **Lemma 15.7 for `n` levels of concatenation of a universal circuit from a mixed state of the
bath** (`QHam.exists_uniformTowerReduction_univ_ham`): the decoder and the decoded operators do not
depend on the state of the bath, and for every mixed state `ρ` of the bath and every causal
controller they give the distribution of the logical record of the simulation, a probability
distribution. The first part is for integrable terms, the second for any unitary dynamics `U` of the
bath by itself, whatever its Hamiltonian, and a coupling integrable in its interaction picture. -/
theorem exists_uniformTowerReduction_univ_ham_mixed : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      (n : ℕ), ∃ (J : Type) (_ : Fintype J)
        (Dec : (A.C.L → Bool) → ((Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
          (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ))),
        ∀ {ψ : (R → F2) → ℂ}, ∑ τ, ‖ψ τ‖ ^ 2 = 1 →
        ∃ hDec : IsFFDecoder ((jlevelW M n).toI (vecMulVec ψ (star ψ)))
          ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevelW M n).ι)
          (inpR (jlevel M 0).ι) (jbadToW M n) (fun κ => towerRecW M κ n) J Dec,
        ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
          (Mh : HamNoise.HamModel (HamNoise.levelData
            ((jlevelW M n).toI (vecMulVec ψ (star ψ)))) H r) {η : ℝ} {m : ℕ},
          (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
          (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) → m * η ≤ 1 → a * (m * η) ≤ 1 →
          (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n ≤ 1 →
          (Mh.IsRegular →
            IsFFFaultFamily ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevel M 0).ι ψ)
                (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ)))
                (rate2 (jlevel M 0)
                  ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n)
                  (b * (2 * (m * η) +
                    (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n))) ∧
              ∀ g (hc : IsCausalMap A g) {ι : Type} (ρ : BathMixture H ι),
                IsProbDist (ρ.law fun h => outDistQ (fun y =>
                    (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                      (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h)) ∧
                (ρ.law fun h => outDistQ (fun y =>
                    (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                      (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h)) =
                  ρ.law fun h => outDistQ (fun y =>
                    (((jlevelW M n).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevelW M n).B.prog y.1))
                    ((Mh.withCtrl g hc).evolution (vec 0 (inpR (jlevelW M n).ι ψ) h))) ∧
          ∀ U : ℝ → H →L[ℂ] H, (∀ s, U s ∈ unitary (H →L[ℂ] H)) →
            (Mh.interactionPicture U).IsRegular →
            IsFFFaultFamily ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevel M 0).ι ψ)
                (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ)))
                (rate2 (jlevel M 0)
                  ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n)
                  (b * (2 * (m * η) +
                    (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n))) ∧
              ∀ g (hc : IsCausalMap A g) {ι : Type} (ρ : BathMixture H ι),
                IsProbDist (ρ.law fun h => outDistQ (fun y =>
                    (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                      (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ))) Ω) h)) ∧
                (ρ.law fun h => outDistQ (fun y =>
                    (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                      (hDec.fam (Mh.bathFam U (inpR (jlevelW M n).ι ψ))) Ω) h)) =
                  ρ.law fun h => outDistQ (fun y =>
                    (((jlevelW M n).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevelW M n).B.prog y.1))
                    ((Mh.withCtrl g hc).bathEvolution U (vec 0 (inpR (jlevelW M n).ι ψ) h)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_uniformTowerReduction_univ_ham.{u}
  refine ⟨a, b, ha, hb, fun {Out A R} _ _ M n => ?_⟩
  obtain ⟨J, hJ, Dec, hD⟩ := hab M n
  refine ⟨J, hJ, Dec, fun {ψ} hψ => ?_⟩
  obtain ⟨hDec, h⟩ := hD hψ
  refine ⟨hDec, fun {H} _ _ _ {r} Mh {η m} hη hm h1 hap hN => ?_⟩
  obtain ⟨h2, h2'⟩ := h Mh hη hm h1 hap hN
  refine ⟨fun hM => ?_, fun U hU hM => ?_⟩
  · obtain ⟨h3, h4⟩ := h2 hM
    exact ⟨h3, fun g hc ι ρ => ⟨ρ.isProbDist_law fun h₀ hh =>
      isProbDist_outDistQ _ (((h4 g hc h₀).1).trans hh),
      congrArg ρ.law (funext fun h₀ => funext fun κ => (h4 g hc h₀).2 κ)⟩⟩
  · obtain ⟨h3, h4⟩ := h2' U hU hM
    exact ⟨h3, fun g hc ι ρ => ⟨ρ.isProbDist_law fun h₀ hh =>
      isProbDist_outDistQ _ (((h4 g hc h₀).1).trans hh),
      congrArg ρ.law (funext fun h₀ => funext fun κ => (h4 g hc h₀).2 κ)⟩⟩

/-- **The threshold theorem for families of fault-path operators from a mixed state of the bath,
for words of Clifford and `T` gates, with the schedule constructed** (Gottesman, Theorem 15.5,
p. 309, in the form given by Lemma 15.7, p. 312): as
`QHam.exists_level_statDist_word_of_isFFFaultFamily`, for every mixed state `ρ` of the bath on
which the total operators are normalized. -/
theorem exists_level_statDist_word_of_isFFFaultFamily_mixed : ∃ pT : ℝ, 0 < pT ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {p : ℝ}, 0 ≤ p → p < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n₀ : ℕ, ∀ n ≥ n₀,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
          [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
            Finset (wlev gl r n).B.L →
              H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
          IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
            (fun _ => p) →
          ∀ {κ : Type} (ρ : BathMixture H₀ κ),
            (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
              (ρ.avg fun h => ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h‖ ^ 2) = 1) →
            statDist (ρ.law fun h => outDistQ (fun q =>
                (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                  (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
                ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h))
              (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
                ε := by
  obtain ⟨pT, hpT, h⟩ := exists_level_statDist_word_of_isFFFaultFamily.{u}
  refine ⟨pT, hpT, fun gl p hp hlt ε hε => ?_⟩
  obtain ⟨r, n₀, h⟩ := h gl hp hlt hε
  refine ⟨r, n₀, fun n hn => ⟨(h n hn).1, fun H₀ _ _ H _ _ W hW κ ρ hnorm => ?_⟩⟩
  exact statDist_law_ffFam_le ((wlev gl r n).toI sigmaT) W ρ _
    ((h n hn).2 (PureBath κ H₀) (PureBath κ H)) hW hnorm

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **The threshold theorem for families of fault-path operators from a mixed state of the bath,
for circuits over a finite gate set** (Gottesman, Theorem 15.5, p. 309, in the form given by
Lemma 15.7, p. 312, with Section 15.1.1): as
`QHam.exists_level_statDist_gateSet_of_isFFFaultFamily`, for every mixed state `ρ` of the bath on
which the total operators are normalized. -/
theorem exists_level_statDist_gateSet_of_isFFFaultFamily_mixed : ∃ pT : ℝ, 0 < pT ∧
    ∀ [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {p : ℝ}, 0 ≤ p → p < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n₀ : ℕ, ∀ n ≥ n₀,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ (H₀ : Type u) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] (H : Type u)
          [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (W : ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L → Bool) →
            Finset (wlev gl r n).B.L →
              H₀ →L[ℂ] StateSp (Cfg (wlev gl r n).B.L (wlev gl r n).B.Q) H),
          IsFFFaultFamily ((wlev gl r n).toI sigmaT) (isoM (wlev gl r n).ι *ᵥ tT) W
            (fun _ => p) →
          ∀ {κ : Type} (ρ : BathMixture H₀ κ),
            (∀ g, IsCausalMap (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) g →
              (ρ.avg fun h => ‖(∑ Φ, ffFam ((wlev gl r n).toI sigmaT) g W Φ) h‖ ^ 2) = 1) →
            statDist (ρ.law fun h => outDistQ (fun q =>
                (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.readout
                  (((wlev gl r n).toI sigmaT).dec (regRec (wlev gl r n).B.prog q.1)))
                ((∑ Φ, ffFam ((wlev gl r n).toI sigmaT) id W Φ) h))
              (FProg.gateSetLaw U c) ≤ ε := by
  obtain ⟨pT, hpT, h⟩ := exists_level_statDist_gateSet_of_isFFFaultFamily.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun U => ?_⟩
  obtain ⟨K, hK, h⟩ := h U
  refine ⟨K, hK, fun c p hp hlt ε hε => ?_⟩
  obtain ⟨gl, hgl, r, n₀, h⟩ := h c hp hlt hε
  refine ⟨gl, hgl, r, n₀, fun n hn => ⟨(h n hn).1, fun H₀ _ _ H _ _ W hW κ ρ hnorm => ?_⟩⟩
  exact statDist_law_ffFam_le ((wlev gl r n).toI sigmaT) W ρ _
    ((h n hn).2 (PureBath κ H₀) (PureBath κ H)) hW hnorm

end GateSet

end QHam
