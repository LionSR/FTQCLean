/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistFactor

/-!
# Theorem 15.5 for Clifford + `T` words with the statistical distance

This file states Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2
(p. 308), for words of Clifford and `T` gates, with the statistical distance as the measure of
the error: `QHam.Thm155WordDistance`.

The bad part of the model, and of every model obtained from it by reading the record through a
causal map, is bounded by Lemma 15.6 and the distillation bound (`QHam.exists_bad_le`). The good
slices factor through the consumer's law (`QHam.exists_qlaw_factor_rw`). The gluing lemma
`QHam.statDist_le_of_qlaw` turns these into a statistical distance `e (2 + 2 e)`. The choice of
the number of rounds and of the level is that of `QHam.exists_threshold_word_hamiltonian`.

## Main statements

* `QHam.exists_bad_le`: the bound on the bad part.
* The theorem itself, `QHam.thm155WordDistance_rw`, is in `FTQCLean.FT.Hamiltonian.RwThreshold`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312); Sections 13.2 and 13.4-13.5 for magic states.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

universe u

/-- **The bad part of the model and of its read models** (Lemma 15.6 with the distillation
bound). There are constants `a, b ≥ 1` with the following property. Take a model with
feed-forward of the level `n` of the scheduled tower of the composite circuit. Assume:
* its coupling terms have norm at most `η`;
* there are at most two of them at every location;
* `2 a η ≤ 1` and `N₀ (2 a η) ^ (2 ^ n) ≤ 1`.
Then the sum of its fault-path operators on the fault paths that are not good has norm at most
`(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, with `c` and `ω` as in
`QHam.exists_wrongProbFF_distillW_le`. The same bound holds for every model obtained by reading
the record through a causal map. -/
theorem exists_bad_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ)
      {k : ℕ} (Mh : FFHamModel (lvn A M (Fac.depth r) n) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      (‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, Mh.W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) ∧
      ∀ (g : ((compW A M (Fac.depth r)).C.L → Bool) → (compW A M (Fac.depth r)).C.L → Bool)
        (hc : IsCausalMap (compW A M (Fac.depth r)) g),
        ‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, (Mh.withCtrl g hc).W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have h2η0 : 0 ≤ 2 * η := by positivity
  have hg : IGood (compW A M (Fac.depth r)) (lvn A M (Fac.depth r) n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  have key : ∀ Wt : Finset (lvn A M (Fac.depth r) n).B.L →
      CoherentTower.Op (Cfg (lvn A M (Fac.depth r) n).B.L (lvn A M (Fac.depth r) n).B.Q) H,
      IsLocallyBounded Wt (fun l => locCount Mh.cloc Mh.steps (some l) * η) →
      ‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, Wt Ω‖ ≤
        (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
          (1 + malCost r (b * (4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm -
            1 := by
    intro Wt hWt
    have hW : IsLocallyBounded Wt
        (rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η)) := by
      refine isLocallyBounded_of_le hWt (fun l => by positivity) fun l => ?_
      have e : rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η) l = 2 * η := by
        unfold rate2; split_ifs <;> rfl
      rw [e]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0
    have hP := hab (compMagic A M (Fac.depth r)) n Wt h2η0 h2η0 h2η ha2 hN hW
    have hc : 0 ≤ N₀ * (a * (2 * η)) ^ 2 ^ n := by positivity
    have hω : 0 ≤ b * (2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n) := by positivity
    have hB := norm_sum_malSet_le A M r hc hω hP
    have e : 2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n =
        4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n := by ring
    rw [e] at hB
    refine (congrArg norm ?_).trans_le hB
    let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r)).C.L =>
        ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ := fun Φ => inferInstance
    refine Eq.trans ?_ (@sum_jpushW _ _ _ _ _ _ _ (compMagic A M (Fac.depth r)) n Wt
      (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
      dec).symm
    exact sum_congr (@filter_congr _ (fun Ω => ¬ goodW A M (Fac.depth r) n Ω)
      (fun Φ => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ jbadToW (compMagic A M (Fac.depth r)) n Φ) _
      (fun Φ => dec (jbadToW (compMagic A M (Fac.depth r)) n Φ)) _ fun Ω _ => not_not)
      fun _ _ => rfl
  exact ⟨key Mh.W (Mh.isLocallyBounded_W hg hη), fun g hc =>
    key _ ((Mh.withCtrl g hc).isLocallyBounded_W (igood_withCtrl hg hc) hη)⟩

end QHam
