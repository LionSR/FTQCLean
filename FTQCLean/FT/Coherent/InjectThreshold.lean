/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.UnitaryThreshold
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Coherent.InjectGlue

/-!
# The threshold for independent coherent noise with magic states injected inside the tower

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering), eqs. (15.31)-(15.38): the threshold theorem for
independent coherent errors, whose faults add in amplitude. Here the raw magic states are
physical qubits in `|T⟩` at the leaves of the distillation factories; each is present from its
first location, a wait followed by its encoders, and these locations are noisy like all others.
No state enters the tower encoded noiselessly: this removes the restriction `encRaw` of
`FTQCLean.FT.Coherent.UnitaryThreshold`.

The level is the scheduled tower of the Hamiltonian route (`QHam.wlev`), and the proof is that
of `QHam.thm155WordDistance_rw` with the fault-path operators of the coherent noise
(`QFF.FFNoise.pathOp`) in place of those of the Hamiltonian model.

## Main definitions

* `QCohU.injLaw`: the outcome distribution of a level of the scheduled tower of a composite
  circuit, from perfect raw `|T⟩` states.

## Main statements

* `QCohU.exists_statDist_inject_le`: the statistical distance at every number of rounds and
  every level.
* `QCohU.threshold_word_inject`, `QCohU.threshold_word_rot_inject`,
  `QCohU.threshold_gateSet_inject`: Clifford + `T` words, the book's example of over-rotations,
  and circuits over a finite gate set.

## Restrictions

* Pure locations in the amplitude form (15.33) (`QCohU.UNoise`).
* The threshold is not given in closed form, and the size of the level is that of the scheduled
  tower (quadratic in the size of the circuit with its factories at the level `0`), not
  polylogarithmic.
* A noiseless classical controller.
-/

open Matrix Finset

namespace QCohU

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation QHam
  HilbertMB.MemTower

universe u

/-! ### The bad part and the good slices -/

section Parts

/-- **The bad part of a coherent noise with feed-forward and of its read noises** (Lemma 15.6
with the distillation bound). There are constants `a, b ≥ 1` with the following property. Take
a coherent noise with feed-forward of amplitude `q` on the level `n` of the scheduled tower of
the composite circuit, with `q ≤ 1`, `a q ≤ 1` and `N₀ (a q) ^ (2 ^ n) ≤ 1`. Then the sum of its
fault-path operators on the fault paths that are not good has norm at most
`(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, with `c = N₀ (a q) ^ (2 ^ n)` and `ω = b (2 q + c)`.
The same bound holds for every noise obtained by reading the record through a causal map. -/
theorem exists_bad_le_ff : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ)
      {q : ℝ} (N : FFNoise (lvn A M (Fac.depth r) n) H q),
      0 ≤ q → q ≤ 1 → a * q ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) * (a * q) ^ 2 ^ n ≤ 1 →
      (‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, N.pathOp Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1) ∧
      ∀ (g : ((compW A M (Fac.depth r)).C.L → Bool) → (compW A M (Fac.depth r)).C.L → Bool)
        (hc : IsCausalMap (compW A M (Fac.depth r)) g),
        ‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, (N.withCtrl g hc).pathOp Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out H _ _ _ Rm _ _ A M r n q N hq hq1 haq hN
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ)
  have hg : IGood (compW A M (Fac.depth r)) (lvn A M (Fac.depth r) n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  have key : ∀ Wt : Finset (lvn A M (Fac.depth r) n).B.L →
      CoherentTower.Op (Cfg (lvn A M (Fac.depth r) n).B.L (lvn A M (Fac.depth r) n).B.Q) H,
      IsLocallyBounded Wt (fun _ => q) →
      ‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, Wt Ω‖ ≤
        (1 + N₀ * (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
          (1 + malCost r (b * (2 * q + N₀ * (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
    intro Wt hWt
    have hW : IsLocallyBounded Wt (rate2 (jlevelW (compMagic A M (Fac.depth r)) n) q q) := by
      refine isLocallyBounded_of_le hWt (fun _ => hq) fun l => ?_
      unfold rate2; split_ifs <;> exact le_rfl
    have hP := hab (compMagic A M (Fac.depth r)) n Wt hq hq hq1 haq hN hW
    have hc : 0 ≤ N₀ * (a * q) ^ 2 ^ n := by positivity
    have hω : 0 ≤ b * (q + q + N₀ * (a * q) ^ 2 ^ n) := by positivity
    have hB := norm_sum_malSet_le A M r hc hω hP
    have e : q + q + N₀ * (a * q) ^ 2 ^ n = 2 * q + N₀ * (a * q) ^ 2 ^ n := by ring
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
  exact ⟨key N.pathOp (N.sum_pathOp_and_isLocallyBounded hg).2, fun g hc =>
    key _ ((N.withCtrl g hc).sum_pathOp_and_isLocallyBounded (igood_withCtrl hg hc)).2⟩

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Lemma 15.7 for the factories under coherent noise: the good slices factor through the
consumer's law.** Let the factories be record-conditionally correct. For a coherent noise with
feed-forward of the level `n` whose ideal parts act on the bath independently of the outcome,
and a bath state `h₀`, consider the good part of every slice `κ'`, started from perfect `|T⟩`
states. On the logical records with the factory part of `κ'`, its decoded law is the consumer's
law under the flags of `κ'` times a weight. -/
theorem exists_qlawF_factor (hF : F.OutputPair) (n : ℕ) {q : ℝ}
    (N : FFNoise (lvn A M F n) H q) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H)
    (κ' : (compW A M F).C.L → Bool) :
    ∃ a : ℝ, ∀ κ, fac A M F κ = fac A M F κ' →
      qlawF N (goodW A M F n) (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀) κ' κ =
        pA A M (cons A M F κ') (cons A M F κ) * a := by
  classical
  set D := (lvn A M F n).slice κ'
  set φ := isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT
  let S : Set (Cfg D.L D.Q → ℂ) := {ξ | ∃ Ω, goodW A M F n Ω ∧ ∃ N ∈ Frames D Ω,
    ξ = QRead.runF (QRead.cfgOf φ) D.prog N}
  have hv : (∑ Ω with goodW A M F n Ω, (N.N κ').pathOp Ω) (vec 0 φ h₀) ∈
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
    by_cases hR : ∀ r, F.Reach (univ.filter fun x => (r, x) ∈ leafBad A M F n Ω)
        fun l => fac A M F κ' (.inr (r, l))
    · obtain ⟨m, X, Y, hX, hY, hg⟩ := gram_coarse_rw A M F κ' n
        (jbadToW_subset_leafW A M F hΩ) (jbadToW_subset_leafW A M F hΩ') hN₁ hN₂
      choose c hc using fun i => leaf_factor_pair A M F hF κ' (noMal_leafBad A M F hΩ)
        (noMal_leafBad A M F hΩ') (hX i) (hY i) hR
      refine ⟨∑ i, c i, fun κ hκ => ?_⟩
      rw [sum_mul]
      exact (hg tT tT κ).trans (sum_congr rfl fun i _ => hc i κ hκ)
    · refine ⟨0, fun κ hκ => ?_⟩
      rw [zero_mul]
      unfold gramQ
      refine sum_eq_zero fun p hp => ?_
      have h0 : QRead.runF (QRead.cfgOf φ) D.prog N₁ p = 0 := by
        by_contra hne
        exact hR fun r => reach_of_runW_ne_zero A M F κ' n (jbadToW_subset_leafW A M F hΩ) hN₁
          p hne (by rw [(mem_filter.mp hp).2]; exact hκ) r
      rw [h0, star_zero, zero_mul]
  obtain ⟨a, ha⟩ := factor_of_gram_on (readQ D) {κ | fac A M F κ = fac A M F κ'} hS hv
  exact ⟨a, fun κ hκ => (ha κ hκ).trans (mul_comm _ _)⟩

end Parts

/-! ### The outcome distribution and the statistical distance -/

section Law

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The outcome distribution of the level `n` of the scheduled tower** of the consumer `A` fed
by the factories `F`, under the coherent noise `N`, from perfect raw `|T⟩` states on the leaves
of the factories (physical qubits, not encoded) and the bath state `h₀`: the Born law of the
final state of computer and bath, read out by the decoded logical record. -/
noncomputable def injLaw (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (n : ℕ) {q : ℝ}
    (N : FFNoise (lvn A M F n) H q) (h₀ : H) : Out → ℝ :=
  outDistQ (fun p => (compW A M F).C.readout
      ((lvn A M F n).dec (regRec (lvn A M F n).B.prog p.1)))
    (N.evolution (vec 0 (isoM (jlevelW (compMagic A M F) n).ι *ᵥ tT) h₀))

end Law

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
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {q : ℝ} (hq : 0 ≤ q)
      (N : UNoise (lvn A M (Fac.depth r) n) q), q ≤ 1 → a * q ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) * (a * q) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (injLaw A M (Fac.depth r) n
            (N.toFFNoise H hq ((jgood_levelW _ n).igood isDensity_sigmaT)) h₀)
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1) *
            (2 + 2 * ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * q) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (2 * q +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * q) ^ 2 ^ n))) ^ Fintype.card Rm - 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bad_le_ff.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n q hq N hq1 haq hN h₀ hh₀
  have hg : IGood (compW A M (Fac.depth r)) (lvn A M (Fac.depth r) n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  obtain ⟨hB, hBF⟩ := hab A M r n (N.toFFNoise H hq hg) hq hq1 haq hN
  have hΨ : ‖(vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀ :
      StateSp (Cfg (lvn A M (Fac.depth r) n).B.L (lvn A M (Fac.depth r) n).B.Q) H)‖ = 1 := by
    have h1 := QRead.norm_vec_zero (L := (lvn A M (Fac.depth r) n).B.L)
      (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀
    have h2 : ∑ y, ‖(isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) y‖ ^ 2 = 1 := by
      have h3 := (isDensity_embed (jgood_levelW (compMagic A M (Fac.depth r)) n).inj
        isDensity_sigmaT).trace_eq
      rw [sigmaT, embed_vecMulVec, Matrix.trace_vecMulVec] at h3
      rw [← re_dotProduct_star', h3, Complex.one_re]
    rw [h2, one_mul, hh₀] at h1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  exact statDist_le_of_qlawF hg (N.toFFNoise H hq hg) (fun κ => N.toQNoise_isIsometric H hq κ)
    (goodW A M (Fac.depth r) n) (QRead.vec_zero_clearOff _ _) hΨ hB
    (fun f => hBF _ (isCausalMap_freeze _ _ _ f))
    (fun κ' => exists_qlawF_factor A M (Fac.depth r) (Fac.outputPair_depth r) n _
      (fun κ => N.toQNoise_bathIndep H hq κ) h₀ κ')

/-! ### Clifford + `T` words -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The invariants of the level `n` of the scheduled tower of a word on perfect raw `|T⟩`
states. -/
theorem igood_wlev (gl : List (RGate ι)) (r n : ℕ) :
    IGood (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ((wlev gl r n).toI sigmaT) :=
  (jgood_levelW _ n).igood isDensity_sigmaT

end Word

/-- **The threshold for independent coherent noise, Clifford + `T` words, with the magic states
injected inside the tower** (Section 15.8.2). There is a threshold `qT > 0` with the following
property. Take any bath `H`, any word `gl` of Clifford gates and `T`, `T†` on the register
`|0…0⟩`, any amplitude `q₀ < qT` and any `δ > 0`. Then there are a number `r` of rounds of
distillation and a level `n` of the scheduled tower of the word, of the size stated, such that
under every independent coherent noise of amplitude `q₀` on the level (`QCohU.UNoise`), from
perfect raw `|T⟩` states on the leaves of the factories and every normalized state of the bath,
the outcome distribution is within statistical distance `δ` of the measurement distribution of
the word. The raw magic states are physical qubits, each present from a wait location followed
by its encoders; these locations are noisy, so a faulty preparation of the raw states is the
noise of their first location. -/
theorem threshold_word_inject : ∃ qT : ℝ, 0 < qT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {q₀ : ℝ} (hq₀ : 0 ≤ q₀),
      q₀ < qT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_inject_le.{u}
  refine ⟨1 / (6720 * a * b), by positivity, fun H _ _ _ ι _ _ gl q₀ hq₀ hqT δ hδ => ?_⟩
  have hqa : 2 * (a * q₀) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hqT
    nlinarith
  have hqb : 3360 * (b * (2 * q₀)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hqT
    nlinarith
  have hb0 : 0 < b := by linarith
  have hq1 : q₀ ≤ 1 := by nlinarith
  set ε : ℝ := min 1 δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith [min_le_left 1 δ]
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith [min_le_right 1 δ]
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 1 / 2) (a := 210) (by norm_num)
    (by norm_num) (Fintype.card (TIdx gl.get)) hε0
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hx0 : 0 ≤ a * q₀ := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => N₀ * (a * q₀) ^ 2 ^ n) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (a * q₀) ^ 2 ^ n) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 (by linarith)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    simpa using h1.const_mul N₀
  have hpow : Filter.Tendsto (fun n : ℕ => (1 + N₀ * (a * q₀) ^ 2 ^ n) ^ N)
      Filter.atTop (nhds 1) := by
    simpa using (hlim.const_add 1).pow N
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (((hpow.eventually (ge_mem_nhds (by linarith : 1 < 1 + ε))).and
    (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (840 * b))))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  refine ⟨r, n, ?_, fun Nz h₀ hh₀ => ?_⟩
  · refine (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
        locB r gl.length (Fintype.card ι) := by
      have := card_compW_ccirc_le gl.get r
      omega
    exact Nat.pow_le_pow_left h 2
  rw [← adaptLaw_cmag]
  refine (hab (ccirc gl.get) (cmag gl.get) r n hq₀ Nz hq1 (by linarith) hn3 h₀ hh₀).trans ?_
  set c := N₀ * (a * q₀) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  have hω0 : 0 ≤ b * (2 * q₀ + c) := by positivity
  have hω : 210 * (b * (2 * q₀ + c)) ≤ 1 / 2 := by nlinarith
  have hmal := malCost_le r hω0 (by linarith)
  have hmal0 := malCost_nonneg r hω0
  have hmal' : malCost r (b * (2 * q₀ + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    hmal.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _)
      (by norm_num))
  have hQ : (1 + malCost r (b * (2 * q₀ + c))) ^ Fintype.card (TIdx gl.get) ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (2 * q₀ + c))) ^ Fintype.card (TIdx gl.get) :=
    one_le_pow₀ (by linarith)
  have hPQ : (1 + c) ^ N * (1 + malCost r (b * (2 * q₀ + c))) ^ Fintype.card (TIdx gl.get) - 1
      ≤ 3 * ε := by
    have := mul_le_mul hn1 hQ (by linarith) (by linarith)
    nlinarith
  have hPQ0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (2 * q₀ + c))) ^
      Fintype.card (TIdx gl.get) - 1 := by nlinarith
  nlinarith

/-- **The book's example with the magic states injected inside the tower** (Section 15.8.2,
systematic over-rotations): there is `θT > 0` such that for every word, every `θ₀ < θT` and
every `δ > 0`, some level of the scheduled tower of the word, with every location `l` followed
by `exp (-i θ_l Z)` on its first qubit, `|θ_l| ≤ θ₀`, the first locations of the raw magic
states included, gives the measurement distribution of the word within `δ`. -/
theorem threshold_word_rot_inject : ∃ θT : ℝ, 0 < θT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀),
      θ₀ < θT → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ θ : ((wlev gl r n).toI sigmaT).B.L → ℝ, ∀ hθ : (∀ l, |θ l| ≤ θ₀),
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              ((UNoise.rot θ hθ).toFFNoise H hθ0 (igood_wlev gl r n)) h₀)
            (FProg.wordLaw gl) ≤ δ := by
  obtain ⟨qT, hqT, h⟩ := threshold_word_inject.{u}
  refine ⟨qT, hqT, fun H _ _ _ ι _ _ gl θ₀ hθ0 hθ₀ δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hN⟩ := h H gl hθ0 hθ₀ hδ
  exact ⟨r, n, hsz, fun θ hθ h₀ hn₀ => hN (UNoise.rot θ hθ) h₀ hn₀⟩

/-! ### Circuits over a finite gate set -/

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **The threshold for independent coherent noise in quantum circuits, with the magic states
injected inside the tower** (Section 15.8.2 with Section 15.1.1). There is a threshold
`qT > 0`, and for every finite gate set `U` a constant `K`, such that every circuit `c` of
gates of the set, every amplitude `q₀ < qT` and every `δ > 0` have a Clifford + `T` word of at
most `K n log (2 + 2 n / δ) ^ 4` gates (`n` the number of gates of `c`), a number `r` of rounds
of distillation and a level `n'` of the scheduled tower of the word, of the size stated, whose
outcome distribution under every independent coherent noise of amplitude `q₀`, from perfect raw
`|T⟩` states on the leaves of the factories, is within `δ` of that of `c` on `|0…0⟩`. -/
theorem threshold_gateSet_inject : ∃ qT : ℝ, 0 < qT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {q₀ : ℝ} (hq₀ : 0 ≤ q₀), q₀ < qT → ∀ {δ : ℝ}, 0 < δ → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (δ / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        ∀ N : UNoise ((wlev gl r n).toI sigmaT) q₀, ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
              (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀)
            (FProg.gateSetLaw U c) ≤ δ := by
  obtain ⟨qT, hqT, h⟩ := threshold_word_inject.{u}
  refine ⟨qT, hqT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c q₀ hq₀ hlt δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, n, hsz, hN⟩ := h H gl hq₀ hlt (half_pos hδ)
  refine ⟨gl, hlen, r, n, hsz, fun N h₀ hn₀ => ?_⟩
  have h1 := hN N h₀ hn₀
  linarith [statDist_triangle (injLaw (ccirc gl.get) (cmag gl.get) (Fac.depth r) n
    (N.toFFNoise H hq₀ (igood_wlev gl r n)) h₀) (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end GateSet

end QCohU
