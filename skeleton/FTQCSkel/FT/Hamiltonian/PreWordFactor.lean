/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Hamiltonian.PreUnivThreshold
import FTQCSkel.FT.Hamiltonian.PreWordGram

/-!
# The statistical distance on the scheduled tower with its prewaits

This file carries the bound of `QHam.exists_statDist_distillW_le_rw` (Theorem 15.5, p. 309, for
Clifford + `T` words with the statistical distance) to the levels with their prewaits
`QHam.jlevelP`, in which every qubit but the register qubits of the raw magic states is coupled
to the bath from time `0` (Definition 15.2, p. 308).

A fault path of the level with its prewaits is good when its part at the locations of the level
is good (`QHam.goodP`).
* The bad part is bounded by grouping the fault paths by that part (`QHam.exists_bad_leP`), as
  in `QHam.exists_wrongProbFF_distillP_le`: no rate is needed at the prewaits.
* The Gram form of two good fault runs with prewaits is a combination of Gram forms of good
  fault runs of the level (`QHam.exists_gram_pfill`), each of which is the consumer's law times
  a constant on the records with the factory part of the slice (`QHam.gram_pair_rw`). So the
  good slices factor through the consumer's law (`QHam.exists_qlaw_factor_rwP`).
The gluing lemma `QHam.statDist_le_of_qlaw` holds on every level of the composite circuit.

## Main definitions

* `QHam.lvnP`: the level `n` with its prewaits, on perfect `|T⟩` states.
* `QHam.goodP`: the good fault paths of the level with its prewaits.

## Main statements

* `QHam.gram_pair_rw`: the Gram form of two good fault runs of the level.
* `QHam.gram_pair_rwP`: the Gram form of two good fault runs of the level with its prewaits.
* `QHam.exists_qlaw_factor_rwP`: the good slices factor through the consumer's law.
* `QHam.exists_bad_leP`: the bound on the bad part.
* `QHam.exists_statDist_distillP_le_rw`: the statistical distance at every number of rounds and
  every level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation

section Factor

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The Gram form of two good fault runs of the level `n`** (Lemma 15.7 for the factories).
Let the factories be record-conditionally correct. For two fault runs of the slice `κ'` of the
level `n` from perfect `|T⟩` states, on good fault paths, the Gram form on the logical records
with the factory part of `κ'` is the consumer's law under the flags of `κ'` times a constant. -/
theorem gram_pair_rw (hF : F.OutputPair) (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Ω Ω' : Finset (lvn A M F n).B.L} (hΩ : goodW A M F n Ω) (hΩ' : goodW A M F n Ω')
    {N N' : (lvn A M F n).B.L → Bool →
      Matrix ((lvn A M F n).B.Q → F2) ((lvn A M F n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Ω) (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Ω') :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      gramQ (readQ ((lvn A M F n).slice κ'))
          (QRead.runF (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT))
            ((lvn A M F n).slice κ').prog N)
          (QRead.runF (QRead.cfgOf (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT))
            ((lvn A M F n).slice κ').prog N') κ =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  classical
  by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F n Ω)
      fun l => fac A M F κ' (.inr (r, l))
  · obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_coarse_rw A M F κ' n
      (jbadToW_subset_leafW A M F hΩ) (jbadToW_subset_leafW A M F hΩ') hN hN'
    choose c hc using fun i => leaf_factor_pair A M F hF κ' (noMal_leafBad A M F hΩ)
      (noMal_leafBad A M F hΩ') (hX i) (hY i) hR
    refine ⟨∑ i, c i, fun κ hκ => ?_⟩
    rw [sum_mul]
    exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
  · refine ⟨0, fun κ hκ => ?_⟩
    rw [zero_mul]
    unfold gramQ
    refine sum_eq_zero fun p hp => ?_
    refine mul_eq_zero_of_left (star_eq_zero.mpr ?_) _
    by_contra hne
    exact hR fun r => reach_of_runW_ne_zero A M F κ' n (jbadToW_subset_leafW A M F hΩ) hN
      p hne (by rw [(mem_filter.mp hp).2]; exact hκ) r

/-- **The level `n` of the scheduled tower of the composite circuit with its prewaits**, on
perfect `|T⟩` states. -/
noncomputable abbrev lvnP (n : ℕ) : ILevel (compW A M F) :=
  (jlevelP (compMagic A M F) n).toI sigmaT

/-- **The good fault paths of the level `n` with its prewaits**: those whose part at the
locations of the level is good; the faults at the prewaits are not counted. -/
def goodP (n : ℕ) (Ω : Finset (lvnP A M F n).B.L) : Prop :=
  goodW A M F n Ω.toLeft

noncomputable instance (n : ℕ) : DecidablePred (goodP A M F n) := Classical.decPred _

/-- **The Gram form of two good fault runs of the level `n` with its prewaits** (Lemma 15.7 for
the factories, every qubit coupled before its first location). As `QHam.gram_pair_rw`, for two
fault runs of the slice `κ'` of the level with its prewaits on fault paths whose parts at the
locations of the level are good. -/
theorem gram_pair_rwP (hF : F.OutputPair) (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Ω Ω' : Finset (lvnP A M F n).B.L} (hΩ : goodP A M F n Ω) (hΩ' : goodP A M F n Ω')
    {N N' : (lvnP A M F n).B.L → Bool →
      Matrix ((lvnP A M F n).B.Q → F2) ((lvnP A M F n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvnP A M F n).slice κ') Ω)
    (hN' : N' ∈ Frames ((lvnP A M F n).slice κ') Ω') :
    ∃ c : ℂ, ∀ κ, fac A M F κ = fac A M F κ' →
      gramQ (readQ ((lvnP A M F n).slice κ'))
          (QRead.runF (QRead.cfgOf (isoM (jlevelP (compMagic A M F) n).ι *ᵥ tT))
            ((lvnP A M F n).slice κ').prog N)
          (QRead.runF (QRead.cfgOf (isoM (jlevelP (compMagic A M F) n).ι *ᵥ tT))
            ((lvnP A M F n).slice κ').prog N') κ =
        c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
  classical
  have hg := jgood_levelW (compMagic A M F) n
  set D := (lvn A M F n).slice κ' with hD
  set φ := isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT with hφ
  obtain ⟨m, c, N₁, N₂, h1, h2, h3⟩ := exists_gram_pfill D (jtimeW (compMagic A M F) n)
    (jlevelW (compMagic A M F) n).preT (isSched_jtimeW (compMagic A M F) n)
    (jlevelW (compMagic A M F) n).range_subset_preT
    (hg.pf κ') φ (fun q hq => zeroAt_isoM hg.inj _ fun h => hq (Or.inl h)) hN hN'
  choose d hd using fun i => gram_pair_rw A M F hF κ' n hΩ hΩ' (h1 i) (h2 i)
  refine ⟨∑ i, c i * d i, fun κ hκ => ?_⟩
  have e : readQ ((lvnP A M F n).slice κ') = fun p : Cfg ((lvnP A M F n).slice κ').L D.Q =>
      D.readout (regRec D.prog fun l => p.1 (Sum.inl l)) := funext fun p =>
    congrArg D.readout (funext fun l => regRec_pfill D _ _ p.1 l)
  have e' : ∀ i, gramQ (readQ D) (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i))
      (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) κ = ∑ r, if D.readout r = κ then
        gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1) (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i))
          (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) r else 0 := fun i =>
    QIn.gramQ_comp (fun p : Cfg D.L D.Q => regRec D.prog p.1) D.readout _ _ κ
  refine (congrArg (fun f => gramQ f _ _ κ) e).trans ?_
  refine (QIn.gramQ_comp (fun p : Cfg ((lvnP A M F n).slice κ').L D.Q =>
    regRec D.prog fun l => p.1 (Sum.inl l)) D.readout _ _ κ).trans ?_
  rw [sum_mul]
  have e3 : ∀ r, (if D.readout r = κ then ∑ i, c i * gramQ (fun p : Cfg D.L D.Q =>
      regRec D.prog p.1) (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i))
        (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) r else 0) = ∑ i, c i *
      if D.readout r = κ then gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
        (QRead.runF (QRead.cfgOf φ) D.prog (N₁ i)) (QRead.runF (QRead.cfgOf φ) D.prog (N₂ i)) r
      else 0 := fun r => by
    split_ifs
    · rfl
    · simp
  refine (sum_congr rfl fun r _ => (congrArg (fun z => if D.readout r = κ then z else 0)
    (h3 r)).trans (e3 r)).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, ← e' i, mul_assoc]
  exact congrArg (c i * ·) (hd i κ hκ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 15.7 for the factories on the level with its prewaits: the good slices factor
through the consumer's law.** As `QHam.exists_qlaw_factor_rw`, for a Hamiltonian model with
feed-forward of the level `n` with its prewaits and the fault paths whose parts at the locations
of the level are good. -/
theorem exists_qlaw_factor_rwP (hF : F.OutputPair) (n : ℕ) {k : ℕ}
    (Mh : FFHamModel (lvnP A M F n) H k) (h₀ : H) (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlaw Mh (goodP A M F n) (vec 0 (isoM (jlevelP (compMagic A M F) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  classical
  set D := (lvnP A M F n).slice κ'
  set φ := isoM (jlevelP (compMagic A M F) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodP A M F n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodP A M F n Ω, (Mh.slice κ').W Ω) (vec 0 φ h₀) ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_
      (HamModel.W_mem_runSpanF (Mh.slice κ') Ω φ h₀)
    rintro w ⟨ξ, ⟨N, hN, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N, hN, rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ D) ξ ξ' κ = c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N, hN, rfl⟩ ξ' ⟨Ω', hΩ', N', hN', rfl⟩
    exact gram_pair_rwP A M F hF κ' n hΩ hΩ' hN hN'
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end Factor

universe u

/-- **The bad part of the model on the level with its prewaits and of its read models**
(Lemma 15.6 with the distillation bound). As `QHam.exists_bad_le`, with the same constants, for
a model with feed-forward of the level `n` with its prewaits: at most two coupling terms at
every location of the level and any number at the prewaits; the bad fault paths are those
whose part at the locations of the level is not good. -/
theorem exists_bad_leP : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ)
      {k : ℕ} (Mh : FFHamModel (lvnP A M (Fac.depth r) n) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l : (jlevelW (compMagic A M (Fac.depth r)) n).B.L,
        locCount Mh.cloc Mh.steps (some (Sum.inl l)) ≤ 2) →
      2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      (‖∑ Ω with ¬ goodP A M (Fac.depth r) n Ω, Mh.W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) ∧
      ∀ (g : ((compW A M (Fac.depth r)).C.L → Bool) → (compW A M (Fac.depth r)).C.L → Bool)
        (hc : IsCausalMap (compW A M (Fac.depth r)) g),
        ‖∑ Ω with ¬ goodP A M (Fac.depth r) n Ω, (Mh.withCtrl g hc).W Ω‖ ≤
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
  have hg : IGood (compW A M (Fac.depth r)) (lvnP A M (Fac.depth r) n) :=
    (jgood_levelP _ n).igood isDensity_sigmaT
  have key : ∀ Wt : Finset (lvnP A M (Fac.depth r) n).B.L →
      CoherentTower.Op (Cfg (lvnP A M (Fac.depth r) n).B.L (lvnP A M (Fac.depth r) n).B.Q) H,
      IsLocallyBounded Wt (fun l => locCount Mh.cloc Mh.steps (some l) * η) →
      ‖∑ Ω with ¬ goodP A M (Fac.depth r) n Ω, Wt Ω‖ ≤
        (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
          (1 + malCost r (b * (4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm -
            1 := by
    intro Wt hWt
    have hW : IsLocallyBounded (preW Wt)
        (rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η)) := by
      refine isLocallyBounded_of_le (isLocallyBounded_preW hWt) (fun l => by positivity)
        fun l => ?_
      have e : rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η) l = 2 * η := by
        unfold rate2; split_ifs <;> rfl
      rw [e]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0
    have hP := hab (compMagic A M (Fac.depth r)) n (preW Wt) h2η0 h2η0 h2η ha2 hN hW
    have hc : 0 ≤ N₀ * (a * (2 * η)) ^ 2 ^ n := by positivity
    have hω : 0 ≤ b * (2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n) := by positivity
    have hB := norm_sum_malSet_le A M r hc hω hP
    have e : 2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n =
        4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n := by ring
    rw [e] at hB
    refine (congrArg norm ?_).trans_le hB
    let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r)).C.L =>
        ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ := fun Φ => inferInstance
    refine Eq.trans ?_ (@sum_jpushW _ _ _ _ _ _ _ (compMagic A M (Fac.depth r)) n (preW Wt)
      (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
      dec).symm
    let dec' : DecidablePred fun Φ₀ : Finset (jlevelW (compMagic A M (Fac.depth r)) n).B.L =>
        ∃ S ∈ malSet A M (Fac.depth r), S ⊆ jbadToW (compMagic A M (Fac.depth r)) n Φ₀ :=
      fun Φ₀ => dec (jbadToW (compMagic A M (Fac.depth r)) n Φ₀)
    refine Eq.trans ?_ (sum_preW Wt fun Φ₀ => ∃ S ∈ malSet A M (Fac.depth r),
      S ⊆ jbadToW (compMagic A M (Fac.depth r)) n Φ₀).symm
    exact sum_congr (@filter_congr _ (fun Ω => ¬ goodP A M (Fac.depth r) n Ω)
      (fun Φ => ∃ S ∈ malSet A M (Fac.depth r),
        S ⊆ jbadToW (compMagic A M (Fac.depth r)) n Φ.toLeft) _
      (fun Φ => dec (jbadToW (compMagic A M (Fac.depth r)) n Φ.toLeft)) _ fun Ω _ => not_not)
      fun _ _ => rfl
  exact ⟨key Mh.W (Mh.isLocallyBounded_W hg hη), fun g hc =>
    key _ ((Mh.withCtrl g hc).isLocallyBounded_W (igood_withCtrl hg hc) hη)⟩

/-- **The Hamiltonian model on the scheduled tower with its prewaits, with the statistical
distance, at every number of rounds and every level.** As
`QHam.exists_statDist_distillW_le_rw`, on the level `n` with its prewaits, with at most two
coupling terms at every location of the level and none required at the prewaits; the bound is
the same, with the constants of `QHam.exists_bad_leP`. -/
theorem exists_statDist_distillP_le_rw : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModel ((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l : (jlevelW (compMagic A M (Fac.depth r)) n).B.L,
        locCount Mh.cloc Mh.steps (some (Sum.inl l)) ≤ 2) →
      2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (fun p => (compW A M (Fac.depth r)).C.readout
            (((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT).dec
              (regRec (jlevelP (compMagic A M (Fac.depth r)) n).B.prog p.1)))
            (Mh.evolution
              (vec 0 (isoM (jlevelP (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)))
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) *
            (2 + 2 * ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bad_leP.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN h₀ hh₀
  obtain ⟨hB, hBF⟩ := hab A M r n Mh hη hm h2η ha2 hN
  have hg : IGood (compW A M (Fac.depth r)) (lvnP A M (Fac.depth r) n) :=
    (jgood_levelP _ n).igood isDensity_sigmaT
  have hΨ : ‖(vec 0 (isoM (jlevelP (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀ :
      StateSp (Cfg (lvnP A M (Fac.depth r) n).B.L (lvnP A M (Fac.depth r) n).B.Q) H)‖ = 1 := by
    have h1 := QRead.norm_vec_zero (L := (lvnP A M (Fac.depth r) n).B.L)
      (isoM (jlevelP (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀
    have h2 : ∑ y, ‖(isoM (jlevelP (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) y‖ ^ 2 = 1 := by
      have h3 := (isDensity_embed (jgood_levelP (compMagic A M (Fac.depth r)) n).inj
        isDensity_sigmaT).trace_eq
      rw [sigmaT, embed_vecMulVec, Matrix.trace_vecMulVec] at h3
      rw [← re_dotProduct_star', h3, Complex.one_re]
    rw [h2, one_mul, hh₀] at h1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  exact statDist_le_of_qlaw hg Mh (goodP A M (Fac.depth r) n) hΨ hB
    (fun f => hBF _ (isCausalMap_freeze _ _ _ f))
    (fun κ' => exists_qlaw_factor_rwP A M (Fac.depth r) (Fac.outputPair_depth r) n Mh h₀ κ')

end QHam
