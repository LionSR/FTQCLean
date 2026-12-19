/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.InjectThreshold
import FTQCSkel.FT.LateMagic.Factor

/-!
# The injected coherent threshold on the composite along a schedule

The coherent-noise form of Theorem 15.5 with injected magic states (Gottesman, Section 15.4;
Theorem 14.7), for the tower `LateMagic.jlevelW` of the composite listed along a schedule: the
statements of `QCohU.exists_bad_le_ff`, `QCohU.exists_qlawF_factor` and
`QCohU.exists_statDist_inject_le`.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation QHam HilbertMB.MemTower
open QCohU QHam MInj

universe u

section


/-- **The bad part of a coherent noise with feed-forward and of its read noises** (Lemma 15.6
with the distillation bound). There are constants `a, b ≥ 1` with the following property. Take
a coherent noise with feed-forward of amplitude `q` on the level `n` of the scheduled tower of
the composite circuit, with `q ≤ 1`, `a q ≤ 1` and `N₀ (a q) ^ (2 ^ n) ≤ 1`. Then the sum of its
fault-path operators on the fault paths that are not good has norm at most
`(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, with `c = N₀ (a q) ^ (2 ^ n)` and `ω = b (2 q + c)`.
The same bound holds for every noise obtained by reading the record through a causal map. -/
theorem exists_bad_le_ff : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm) (r n : ℕ)
      (Ts : Sched (DistillTower.compW A M (Fac.depth r)))
      {q : ℝ} (N : FFNoise (lvn A M (Fac.depth r) Ts n) H q),
      0 ≤ q → q ≤ 1 → a * q ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) * (a * q) ^ 2 ^ n ≤ 1 →
      (‖∑ Ω with ¬ goodW A M (Fac.depth r) Ts n Ω, N.pathOp Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1) ∧
      ∀ (g : ((compW A M (Fac.depth r) Ts).C.L → Bool) → (compW A M (Fac.depth r) Ts).C.L → Bool)
        (hc : IsCausalMap (compW A M (Fac.depth r) Ts) g),
        ‖∑ Ω with ¬ goodW A M (Fac.depth r) Ts n Ω, (N.withCtrl g hc).pathOp Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out H _ _ _ Rm _ _ A M r n Ts q N hq hq1 haq hN
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ)
  have hg : IGood (compW A M (Fac.depth r) Ts) (lvn A M (Fac.depth r) Ts n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  have key : ∀ Wt : Finset (lvn A M (Fac.depth r) Ts n).B.L →
      CoherentTower.Op (Cfg (lvn A M (Fac.depth r) Ts n).B.L (lvn A M (Fac.depth r) Ts n).B.Q) H,
      IsLocallyBounded Wt (fun _ => q) →
      ‖∑ Ω with ¬ goodW A M (Fac.depth r) Ts n Ω, Wt Ω‖ ≤
        (1 + N₀ * (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
          (1 + malCost r (b * (2 * q + N₀ * (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
    intro Wt hWt
    have hW : IsLocallyBounded Wt (rate2 (jlevelW (compMagic A M (Fac.depth r) Ts) n) q q) := by
      refine isLocallyBounded_of_le hWt (fun _ => hq) fun l => ?_
      unfold rate2; split_ifs <;> exact le_rfl
    have hP := hab (compMagic A M (Fac.depth r) Ts) n Wt hq hq hq1 haq hN hW
    have hc : 0 ≤ N₀ * (a * q) ^ 2 ^ n := by positivity
    have hω : 0 ≤ b * (q + q + N₀ * (a * q) ^ 2 ^ n) := by positivity
    have hB := norm_sum_malSet_le A M r Ts hc hω hP
    have e : q + q + N₀ * (a * q) ^ 2 ^ n = 2 * q + N₀ * (a * q) ^ 2 ^ n := by ring
    rw [e] at hB
    refine (congrArg norm ?_).trans_le hB
    let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r) Ts).C.L =>
        ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ := fun Φ => inferInstance
    refine Eq.trans ?_ (@sum_jpushW _ _ _ _ _ _ _ (compMagic A M (Fac.depth r) Ts) n Wt
      (fun Φ : Finset (compW A M (Fac.depth r) Ts).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
      dec).symm
    exact sum_congr (@filter_congr _ (fun Ω => ¬ goodW A M (Fac.depth r) Ts n Ω)
      (fun Φ => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ jbadToW (compMagic A M (Fac.depth r) Ts) n Φ) _
      (fun Φ => dec (jbadToW (compMagic A M (Fac.depth r) Ts) n Φ)) _ fun Ω _ => not_not)
      fun _ _ => rfl
  exact ⟨key N.pathOp (N.sum_pathOp_and_isLocallyBounded hg).2, fun g hc =>
    key _ ((N.withCtrl g hc).sum_pathOp_and_isLocallyBounded (igood_withCtrl hg hc)).2⟩

end

section

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MInj.MagicIn A Rm)
  (F : Fac) (Ts : Sched (DistillTower.compW A M F)) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Lemma 15.7 for the factories under coherent noise: the good slices factor through the
consumer's law.** Let the factories be record-conditionally correct. For a coherent noise with
feed-forward of the level `n` whose ideal parts act on the bath independently of the outcome,
and a bath state `h₀`, consider the good part of every slice `κ'`, started from perfect `|T⟩`
states. On the logical records with the factory part of `κ'`, its decoded law is the consumer's
law under the flags of `κ'` times a weight. -/
theorem exists_qlawF_factor (hF : F.OutputPair) (n : ℕ) {q : ℝ}
    (N : FFNoise (lvn A M F Ts n) H q) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H)
    (κ' : (compW A M F Ts).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawF N (goodW A M F Ts n) (vec 0 (isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  classical
  set D := (lvn A M F Ts n).slice κ'
  set φ := isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodW A M F Ts n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodW A M F Ts n Ω, (N.N κ').pathOp Ω) (vec 0 φ h₀) ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    have e : (vec 0 φ h₀ : StateSp (Cfg D.L D.Q) H) = tensV (QRead.cfgOf φ) h₀ :=
      QRead.vec_eq_tensV φ h₀
    rw [_root_.sum_apply, e]
    refine Submodule.sum_mem _ fun Ω hΩ => Submodule.span_mono ?_
      (QRead.pathOp_mem_runSpanF (N.N κ') (hB κ') Ω (QRead.cfgOf φ) h₀)
    rintro w ⟨ξ, ⟨N', hN', rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Ω, (mem_filter.mp hΩ).2, N', hN', rfl⟩, h, rfl⟩
  have hS : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ κ ∈ {κ | fac A M F κ = fac A M F κ'},
      gramQ (readQ D) ξ ξ' κ = c * (pA A M (cons A M F κ') (cons A M F κ) : ℂ) := by
    rintro ξ ⟨Ω, hΩ, N₁, hN₁, rfl⟩ ξ' ⟨Ω', hΩ', N₂, hN₂, rfl⟩
    by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F Ts n Ω)
        fun l => fac A M F κ' (.inr (r, l))
    · obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_coarse_rw A M F Ts κ' n
        (jbadToW_subset_leafW A M F Ts hΩ) (jbadToW_subset_leafW A M F Ts hΩ') hN₁ hN₂
      choose c hc using fun i => leaf_factor_pair A M F Ts hF κ' (noMal_leafBad A M F Ts hΩ)
        (noMal_leafBad A M F Ts hΩ') (hX i) (hY i) hR
      refine ⟨∑ i, c i, fun κ hκ => ?_⟩
      rw [sum_mul]
      exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
    · refine ⟨0, fun κ hκ => ?_⟩
      rw [zero_mul]
      unfold gramQ
      refine sum_eq_zero fun p hp => ?_
      have h0 : QRead.runF (QRead.cfgOf φ) D.prog N₁ p = 0 := by
        by_contra hne
        exact hR fun r => reach_of_runW_ne_zero A M F Ts κ' n (jbadToW_subset_leafW A M F Ts hΩ) hN₁
          p hne (by rw [(mem_filter.mp hp).2]; exact hκ) r
      rw [h0, star_zero, zero_mul]
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end

section

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The outcome distribution of the level `n` of the scheduled tower** of the consumer `A` fed
by the factories `F`, under the coherent noise `N`, from perfect raw `|T⟩` states on the leaves
of the factories (physical qubits, not encoded) and the bath state `h₀`: the Born law of the
final state of computer and bath, read out by the decoded logical record. -/
noncomputable def injLaw (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)
    (Ts : Sched (DistillTower.compW A M F)) (n : ℕ) {q : ℝ}
    (N : FFNoise (lvn A M F Ts n) H q) (h₀ : H) : Out → ℝ :=
  outDistQ (fun p => (compW A M F Ts).C.readout
      ((lvn A M F Ts n).dec (regRec (lvn A M F Ts n).B.prog p.1)))
    (N.evolution (vec 0 (isoM (jlevelW (compMagic A M F Ts) n).ι *ᵥ tT) h₀))

end

section


/-- **Independent coherent noise on the scheduled tower with distillation factories, at every
number of rounds and every level.** There are constants `a, b ≥ 1` with the following property.
Take a circuit `A` consuming magic states, each fed by a factory of `r` rounds, and an
independent coherent noise of amplitude `q` on the level `n` of its scheduled tower, with
`q ≤ 1`, `a q ≤ 1` and `N₀ (a q) ^ (2 ^ n) ≤ 1`. Start from perfect raw magic states on the
leaves and a normalized bath state. Then the distribution of the outcomes is within statistical
distance `e (2 + 2 e)` of the law of `A` on perfect magic states, where
`e = (1 + c) ^ N (1 + malCost r ω) ^ K - 1`, `c = N₀ (a q) ^ (2 ^ n)`, `ω = b (2 q + c)`. -/
theorem exists_statDist_inject_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [Nontrivial H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MInj.MagicIn A Rm) (r n : ℕ)
      (Ts : Sched (DistillTower.compW A M (Fac.depth r))) {q : ℝ} (hq : 0 ≤ q)
      (N : UNoise (lvn A M (Fac.depth r) Ts n) q), q ≤ 1 → a * q ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) * (a * q) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw A M (Fac.depth r) Ts n
            (N.toFFNoise H hq ((jgood_levelW _ n).igood isDensity_sigmaT)) h₀)
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1) *
            (2 + 2 * ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r) Ts) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bad_le_ff.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n Ts q hq N hq1 haq hN h₀ hh₀
  have hg : IGood (compW A M (Fac.depth r) Ts) (lvn A M (Fac.depth r) Ts n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  obtain ⟨hB, hBF⟩ := hab A M r n Ts (N.toFFNoise H hq hg) hq hq1 haq hN
  have hΨ : ‖(vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r) Ts) n).ι *ᵥ tT) h₀ :
      StateSp (Cfg (lvn A M (Fac.depth r) Ts n).B.L (lvn A M (Fac.depth r) Ts n).B.Q) H)‖ = 1 := by
    have h1 := QRead.norm_vec_zero (L := (lvn A M (Fac.depth r) Ts n).B.L)
      (isoM (jlevelW (compMagic A M (Fac.depth r) Ts) n).ι *ᵥ tT) h₀
    have h2 : ∑ y, ‖(isoM (jlevelW (compMagic A M (Fac.depth r) Ts) n).ι *ᵥ tT) y‖ ^ 2 = 1 := by
      have h3 := (isDensity_embed (jgood_levelW (compMagic A M (Fac.depth r) Ts) n).inj
        isDensity_sigmaT).trace_eq
      rw [sigmaT, embed_vecMulVec, Matrix.trace_vecMulVec] at h3
      rw [← re_dotProduct_star', h3, Complex.one_re]
    rw [h2, one_mul, hh₀] at h1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  exact statDist_le_of_qlawF hg (N.toFFNoise H hq hg) (fun κ => N.toQNoise_isIsometric H hq κ)
    (goodW A M (Fac.depth r) Ts n) (QRead.vec_zero_clearOff _ _) hΨ hB
    (fun f => hBF _ (isCausalMap_freeze _ _ _ _ f))
    (fun κ' => exists_qlawF_factor A M (Fac.depth r) Ts (Fac.outputPair_depth r) n _
      (fun κ => N.toQNoise_bathIndep H hq κ) h₀ κ')

end

end LateMagic
