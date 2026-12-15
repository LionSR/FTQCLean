/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLawMenu
import QICLean.Algebra.Hermitian.PositiveSemidefiniteNormalization

/-!
# The law of the engine fed by a menu of towers, compared for two families of outputs

Gottesman (`arXiv:1310.2984v3`, Section 7, line 573) describes the ancilla delivered by a tower
as "a small probability of complete failure of the ancilla, plus local stochastic noise". In the
failure event the output of a tower need not be a Pauli conjugate of the ideal state, and its
record law can be biased. This file bounds the effect of such a failure on the law of the
composite experiment (`SingleShotBlocks.Phys.Spec.towerLawM`) without any assumption on the
outputs in the failure event, beyond positivity and normalization.

A family of outputs of a tower (`FTQCLean.Tower.PairTower.IsOutput`) is positive semidefinite,
and its traces over the noisy records sum to `1`. Its output in the frame, normalized
(`FTQCLean.Tower.PairTower.normOut`), is the output conjugated by the Pauli frame of the noisy
record and divided by its trace; it is a density matrix. The law of the composite is then the
mixture, over the samples of the noise with the noisy records as last coordinate, of the law with
adaptively chosen branches on the tensor products of these normalized outputs, with the weight of
the fault set, of the adversary's choice and of the product of the traces of the outputs
(`SingleShotBlocks.Phys.Spec.towerLawM_eq_noisyMixture`). When the adversary's law of the tower
faults does not read the noisy records, the weights of the samples with a given fault set sum to
the probability of that fault set.

Two families of outputs of a tower agree up to `ψ` (`FTQCLean.Tower.PairTower.AgreeUpTo`) when,
for local stochastic fault paths of rate `p` below the threshold, the fault paths on which some
faults give different outputs have probability at most `ψ p`. Two menus of output families that
agree tower by tower give laws of the composite within `∑ t, ψ t p` in total variation
(`SingleShotBlocks.Phys.Spec.tvDist_towerLawM_le_of_agreeUpTo`).

## Main definitions

* `FTQCLean.Tower.PairTower.normOut`: the output in the frame, normalized.
* `FTQCLean.Tower.PairTower.AgreeUpTo`: two families of outputs agree outside an event of small
  probability.

## Main statements

* `ComposableFT.tvDist_mixture_le_of_agree`: two mixtures whose weights and components agree
  outside a bad event are within half the bad weights in total variation.
* `FTQCLean.Tower.PairTower.AgreeUpTo.of_fail`, `FTQCLean.Tower.PairTower.AgreeUpTo.refl`: two
  families agree up to the bound of an event outside which they agree; a family agrees with
  itself.
* `SingleShotBlocks.Phys.Spec.towerLawM_eq_noisyMixture`: the law of the composite is a mixture
  over the samples with noisy records.
* `SingleShotBlocks.Phys.Spec.tvDist_towerLawM_le_of_agreeUpTo`: the law of the composite is a
  probability law, and two families agreeing tower by tower up to `ψ t` give laws within
  `∑ t, ψ t p`.

**Scope restriction:** as in `FTQCLean/FT/HGPSingleShotTowerLawMenu.lean`
(`docs/paper-gaps/gottesman_unencoding.tex`). The comparison needs the adversary's law of the
tower faults not to read the noisy records of the towers.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower CircuitMemory SmallSetFlip
open scoped ComplexOrder

namespace ComposableFT

/-- **Two mixtures that agree outside a bad event** are within half the total weight of the bad
event in total variation: the weights `a ω`, `a' ω` are nonnegative, the components `μ ω`,
`ν ω` are probability laws, and outside the bad event the weights and the components agree. -/
theorem tvDist_mixture_le_of_agree {Ω α : Type*} [Fintype Ω] [Fintype α] {a a' : Ω → ℝ}
    (ha : ∀ ω, 0 ≤ a ω) (ha' : ∀ ω, 0 ≤ a' ω) {μ ν : Ω → α → ℝ} (hμ : ∀ ω, IsProbDist (μ ω))
    (hν : ∀ ω, IsProbDist (ν ω)) (bad : Ω → Prop) [DecidablePred bad]
    (hgood : ∀ ω, ¬ bad ω → a ω = a' ω ∧ μ ω = ν ω) :
    tvDist (fun x => ∑ ω, a ω * μ ω x) (fun x => ∑ ω, a' ω * ν ω x) ≤
      (∑ ω with bad ω, a ω + ∑ ω with bad ω, a' ω) / 2 := by
  have hdiff : ∀ x, ∑ ω, a ω * μ ω x - ∑ ω, a' ω * ν ω x =
      ∑ ω with bad ω, (a ω * μ ω x - a' ω * ν ω x) := by
    intro x
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : bad ω
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, (hgood ω h).1, (hgood ω h).2, sub_self]
  rw [tvDist_eq_half_mul]
  calc (1 / 2) * ∑ x, |∑ ω, a ω * μ ω x - ∑ ω, a' ω * ν ω x|
      ≤ (1 / 2) * ∑ x, ∑ ω with bad ω, (a ω * μ ω x + a' ω * ν ω x) := by
        gcongr with x
        rw [hdiff x]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
        have h1 := mul_nonneg (ha ω) ((hμ ω).nonneg x)
        have h2 := mul_nonneg (ha' ω) ((hν ω).nonneg x)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = (∑ ω with bad ω, a ω + ∑ ω with bad ω, a' ω) / 2 := by
        rw [sum_comm, ← sum_add_distrib]
        simp only [sum_add_distrib, ← mul_sum, (hμ _).sum_eq_one, (hν _).sum_eq_one, mul_one]
        ring

end ComposableFT

namespace FTQCLean.Tower.PairTower

variable {Out P : Type}

section NormOut

variable [Fintype P] [DecidableEq P]

/-- **The output in the frame, normalized**: the output `out F s'` at the noisy record `s'`,
conjugated by the Pauli operator of the frame `fr s'` of the tower and divided by its trace; the
maximally mixed state where the trace vanishes (`Matrix.normalizePosSemidef`). -/
noncomputable def normOut (Z : PairTower Out P)
    (out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ)
    (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2) (s' : Z.out.circ.Loc → F2) :
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ :=
  normalizePosSemidef 0 (Pauli.toMatrix (GenPauli.ofSymp (Z.fr s') : Pauli (P ⊕ P)) * out F s' *
    (Pauli.toMatrix (GenPauli.ofSymp (Z.fr s') : Pauli (P ⊕ P)))ᴴ)

variable {Z : PairTower Out P}
  {out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}

/-- **The normalized output in the frame is a density matrix** when the output is positive
semidefinite. -/
theorem isDensity_normOut {F : Z.out.circ.Loc → Symp Z.out.circ.Q F2} {s' : Z.out.circ.Loc → F2}
    (h : (out F s').PosSemidef) : MTower.IsDensity (Z.normOut out F s') where
  psd := normalizePosSemidef_posSemidef 0 (h.mul_mul_conjTranspose_same _)
  trace_eq := normalizePosSemidef_trace 0 (h.mul_mul_conjTranspose_same _)

/-- **The coefficients of a positive semidefinite output** are its trace times those of the
normalized output in the frame, shifted by the bits of the frame. -/
theorem ppCoef_eq_mul_normOut {F : Z.out.circ.Loc → Symp Z.out.circ.Q F2}
    {s' : Z.out.circ.Loc → F2} (h : (out F s').PosSemidef) (a b : P ⊕ P → Bool) :
    ppCoef (out F s') a b = ((out F s').trace.re : ℂ) *
      ppCoef (Z.normOut out F s') (a + ofF (Symp.x (Z.fr s'))) (b + ofF (Symp.z (Z.fr s'))) := by
  set U := Pauli.toMatrix (GenPauli.ofSymp (Z.fr s') : Pauli (P ⊕ P)) with hU
  have htr : (U * out F s' * Uᴴ).trace = (out F s').trace := by
    rw [trace_mul_cycle, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 (Pauli.toMatrix_mem_unitaryGroup _), Matrix.one_mul]
  have e := trace_re_smul_normalizePosSemidef 0 (h.mul_mul_conjTranspose_same U)
  rw [htr] at e
  rw [← ppCoef_smul, normOut, ← hU, e, hU, ppCoef_pauli_conj, add_add_cancel_bool,
    add_add_cancel_bool]

end NormOut

open scoped Classical in
/-- **Two families of outputs agree up to `ψ`** below the threshold `θ`: for every local
stochastic random fault path `Φ` of rate `0 ≤ p ≤ θ`, the fault paths on which some faults
admissible on them give different outputs at some noisy record have probability at most
`ψ p` (Gottesman `arXiv:1310.2984v3`, Section 7, line 573: a small probability of complete
failure of the ancilla). -/
structure AgreeUpTo (Z : PairTower Out P)
    (out out' : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ) (θ : ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- The fault paths on which the outputs differ have probability at most `ψ p`. -/
  fail_le : ∀ {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Φ : Ω → Finset Z.out.circ.Loc} {p : ℝ},
    (∀ ω, 0 ≤ μ ω) → 0 ≤ p → p ≤ θ → IsLocalStochasticSet μ Φ p →
      ∑ ω with ¬ ∀ F, Z.out.circ.frag.Adm (Φ ω) F → ∀ s', out F s' = out' F s', μ ω ≤ ψ p

variable {Z : PairTower Out P}
  {out out' : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} {θ : ℝ} {ψ : ℝ → ℝ}

/-- **Two families that agree outside a failure event agree up to its probability**: if the
outputs agree for every fault admissible on a fault path outside the event `fail`, and `fail`
has probability at most `ψ p` under local stochastic fault paths of rate `0 ≤ p ≤ θ`, the
families agree up to `ψ`. -/
theorem AgreeUpTo.of_fail {fail : Finset Z.out.circ.Loc → Prop} [DecidablePred fail]
    (heq : ∀ Φ F, Z.out.circ.frag.Adm Φ F → ¬ fail Φ → ∀ s', out F s' = out' F s')
    (hfail : ∀ {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Φ : Ω → Finset Z.out.circ.Loc} {p : ℝ},
      (∀ ω, 0 ≤ μ ω) → 0 ≤ p → p ≤ θ → IsLocalStochasticSet μ Φ p →
        ∑ ω with fail (Φ ω), μ ω ≤ ψ p) :
    Z.AgreeUpTo out out' θ ψ where
  fail_le {Ω} _ {μ Φ p} hμ hp hpθ hΦ := by
    classical
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hμ ω)
      (hfail hμ hp hpθ hΦ)
    rw [mem_filter] at hω ⊢
    exact ⟨hω.1, by_contra fun h => hω.2 fun F hF => heq _ F hF h⟩

/-- **A family of outputs agrees with itself** up to any bound nonnegative below the
threshold. -/
theorem AgreeUpTo.refl (hψ : ∀ p, 0 ≤ p → p ≤ θ → 0 ≤ ψ p) : Z.AgreeUpTo out out θ ψ where
  fail_le _ hp hpθ _ := by
    classical
    rw [filter_false_of_mem fun ω _ h => h fun _ _ _ => rfl, sum_empty]
    exact hψ _ hp hpθ

end FTQCLean.Tower.PairTower

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι))
  (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → ((Z t).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the composite as a mixture over the samples with noisy records** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§6–7, l.441). Let every output of every tower be positive
semidefinite and let the rule `χ` fix the branch `sel` chooses on every record. Then the law of
the composite, with any controllers `ctl` of the branches and any kernel `κN`, is the mixture,
over the samples `ω` of the joint noise with the noisy records as last coordinate, with the
weight of the fault set, of the adversary's choice given the noisy records and of the product of
the traces of the outputs of all towers, of the law with adaptively chosen branches whose
branch `b` has as input the tensor product of the normalized outputs in the frame
(`PairTower.normOut`) of the towers `pick b c`, and whose cell faults on a record are those the
strategy of `ω` chooses on it. -/
theorem towerLawM_eq_noisyMixture {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    {ctl : β → (E.Lab → Bool) → Out} {χ : Out → β} {sel : (E.Lab → Bool) → β}
    (hχ : IsRuleFix ctl χ sel) (basb : β → Fin B → Bool) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (hpsd : ∀ t F s', (outs t F s').PosSemidef)
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawM Z outs ctl basb sel pick w κN = fun o =>
      ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
        (w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 *
          ∏ t, ((outs t (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t)).trace).re) *
        E.adaptLawG ctl basb sel (fun b => outExt E.pairIn (sigmaTensor fun c =>
            (Z (pick b c)).normOut (outs (pick b c)) (towerFault ω.1.1 ω.1.2.2 (pick b c))
              (ω.2 (pick b c))))
          (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o := by
  funext o
  unfold towerLawM
  refine Finset.sum_congr rfl fun ω _ => ?_
  obtain ⟨⟨Ψ, S, tc⟩, s'⟩ := ω
  dsimp only
  rw [E.adaptLawG_eq hχ]
  -- only the branch `χ o` contributes
  have hb : ∀ b ∈ (univ : Finset β), b ≠ χ o →
      (∏ t ∈ (univ.map (pick b))ᶜ, (outs t (towerFault Ψ tc t) (s' t)).trace).re *
        ∑ r : E.labsJ → Bool,
          (if sel (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) s') = b ∧
              ctl b (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) s') = o then
            recDistI (rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val)
              (E.towerInM Z outs (pick b) Ψ tc s')
              (fun l => E.faultOf (E.cellFault Ψ (S.val (CSSLine.ext r +
                E.frameRecM Z (basb b) (pick b) s'))) 0 l.val) r
          else 0) = 0 := by
    intro b _ hb
    rw [Finset.sum_eq_zero, mul_zero]
    intro r _
    refine ite_eq_right_iff.2 fun h => (hb ?_).elim
    have h' := (hχ _ b).2 h.1.symm
    rw [h.2] at h'
    exact h'.symm
  rw [Finset.sum_eq_single (χ o) hb fun h => absurd (mem_univ _) h]
  have hcond : ∀ r : E.labsJ → Bool,
      (if sel (CSSLine.ext r + E.frameRecM Z (basb (χ o)) (pick (χ o)) s') = χ o ∧
          ctl (χ o) (CSSLine.ext r + E.frameRecM Z (basb (χ o)) (pick (χ o)) s') = o then
        recDistI (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val)
          (E.towerInM Z outs (pick (χ o)) Ψ tc s')
          (fun l => E.faultOf (E.cellFault Ψ (S.val (CSSLine.ext r +
            E.frameRecM Z (basb (χ o)) (pick (χ o)) s'))) 0 l.val) r
        else 0) =
      if ctl (χ o) (CSSLine.ext r + E.frameRecM Z (basb (χ o)) (pick (χ o)) s') = o then
        recDistI (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val)
          (E.towerInM Z outs (pick (χ o)) Ψ tc s')
          (fun l => E.faultOf (E.cellFault Ψ (S.val (CSSLine.ext r +
            E.frameRecM Z (basb (χ o)) (pick (χ o)) s'))) 0 l.val) r
        else 0 :=
    fun r => if_congr ⟨And.right, fun h => ⟨((hχ _ (χ o)).1 (by rw [h])).symm, h⟩⟩ rfl rfl
  rw [Finset.sum_congr rfl fun r _ => hcond r]
  erw [E.sum_recDistI_towerInM_of_coef Z outs (ctl (χ o)) (basb (χ o)) (pick (χ o)) Ψ tc s'
    (fun k => ((outs (pick (χ o) k) (towerFault Ψ tc (pick (χ o) k)) (s' (pick (χ o) k))).trace).re)
    (fun k => (Z (pick (χ o) k)).normOut (outs (pick (χ o) k)) (towerFault Ψ tc (pick (χ o) k))
      (s' (pick (χ o) k)))
    (fun k a b => PairTower.ppCoef_eq_mul_normOut (hpsd _ _ _) a b)
    (fun R l => E.faultOf (E.cellFault Ψ (S.val R)) 0 l.val) o]
  have hW : ∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re =
      (∏ k, ((outs (pick (χ o) k) (towerFault Ψ tc (pick (χ o) k))
        (s' (pick (χ o) k))).trace).re) *
        ∏ t ∈ (univ.map (pick (χ o)))ᶜ, ((outs t (towerFault Ψ tc t) (s' t)).trace).re := by
    rw [← Finset.prod_mul_prod_compl (univ.map (pick (χ o))), Finset.prod_map]
  have hU : (∏ t ∈ (univ.map (pick (χ o)))ᶜ, (outs t (towerFault Ψ tc t) (s' t)).trace).re =
      ∏ t ∈ (univ.map (pick (χ o)))ᶜ, ((outs t (towerFault Ψ tc t) (s' t)).trace).re := by
    have hreal : ∀ t, (outs t (towerFault Ψ tc t) (s' t)).trace =
        (((outs t (towerFault Ψ tc t) (s' t)).trace.re : ℝ) : ℂ) := fun t =>
      Complex.ext rfl (by
        simpa using (Complex.nonneg_iff.mp (hpsd t (towerFault Ψ tc t) (s' t)).trace_nonneg).2.symm)
    rw [Finset.prod_congr rfl fun t _ => hreal t, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [hU, hW]
  -- the two record sums differ by the projections of the sample
  exact (fun a A C X => by ring : ∀ a A C X : ℝ, a * (A * (C * X)) = a * (C * A) * X) _ _ _ _

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The weights of the noisy mixture with a property of the fault set** sum to its probability
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§6–7): for families of outputs of the towers and
a kernel `κN` that is a probability law for every noisy record and whose law of the tower faults
does not depend on the noisy records, the weights `w Ψ · κN Ψ s' x · ∏ t, tr (outs t …)` of the
samples whose fault set has the property `Pd` sum to the `w`-probability of `Pd`. The traces of
the outputs of each tower sum to `1` over its noisy records, and the law of the tower faults is
then read at any fixed record. -/
theorem sum_noisyWeight_filter (ho : ∀ t, (Z t).IsOutput (outs t))
    {w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ}
    {κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ} (hκ1 : ∀ Ψ s', ∑ x, κN Ψ s' x = 1)
    (hκT : ∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc))
    (Pd : Finset (JointLoc (towerCircs Z) E.Cells) → Prop) [DecidablePred Pd] :
    ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy with Pd ω.1.1,
        w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 *
          ∏ t, ((outs t (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t)).trace).re =
      ∑ Ψ with Pd Ψ, w Ψ := by
  -- the products of the traces sum to one over the noisy records
  have hT : ∀ (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z)),
      ∑ s' : TowerRec (towerCircs Z),
      ∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re = 1 := by
    intro Ψ tc
    have h := Fintype.prod_sum fun t (j : (Z t).out.circ.Loc → F2) =>
      ((outs t (towerFault Ψ tc t) j).trace).re
    rw [Finset.prod_eq_one fun t _ => ?_] at h
    · exact h.symm
    · rw [← Complex.re_sum, (ho t).sum_trace _ (adm_towerFault Ψ tc t).2, Complex.one_re]
  have hΨ : ∀ Ψ, ∑ x : E.Strategy × TowerChoice (towerCircs Z), ∑ s' : TowerRec (towerCircs Z),
      w Ψ * κN Ψ s' x * ∏ t, ((outs t (towerFault Ψ x.2 t) (s' t)).trace).re = w Ψ := by
    intro Ψ
    obtain ⟨s₀⟩ : Nonempty (TowerRec (towerCircs Z)) := ⟨fun _ _ => 0⟩
    rw [Fintype.sum_prod_type_right]
    calc ∑ tc, ∑ S, ∑ s' : TowerRec (towerCircs Z),
          w Ψ * κN Ψ s' (S, tc) * ∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re
        = ∑ tc, w Ψ * ∑ S, κN Ψ s₀ (S, tc) := by
          refine sum_congr rfl fun tc _ => ?_
          rw [sum_comm]
          calc ∑ s' : TowerRec (towerCircs Z), ∑ S,
                w Ψ * κN Ψ s' (S, tc) * ∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re
              = ∑ s' : TowerRec (towerCircs Z), w Ψ * (∑ S, κN Ψ s₀ (S, tc)) *
                  ∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re := by
                refine sum_congr rfl fun s' _ => ?_
                rw [← hκT Ψ s', mul_sum, sum_mul]
            _ = w Ψ * ∑ S, κN Ψ s₀ (S, tc) := by rw [← mul_sum, hT, mul_one]
      _ = w Ψ := by
          rw [← mul_sum, ← Fintype.sum_prod_type_right (f := κN Ψ s₀), hκ1, mul_one]
  rw [sum_filter, sum_filter]
  change ∑ ω : (Finset (JointLoc (towerCircs Z) E.Cells) ×
    (E.Strategy × TowerChoice (towerCircs Z))) × TowerRec (towerCircs Z), _ = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun Ψ _ => ?_
  by_cases h : Pd Ψ
  · simp only [h, ↓reduceIte]
    exact hΨ Ψ
  · simp only [h, ↓reduceIte, sum_const_zero]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The components of the noisy mixture are normalized** (Gottesman `arXiv:1310.2984v3`, §6,
l.441): with the history of frames chosen on a record as branch, causal frame maps, towers chosen
causally and cell faults chosen by a causal strategy, the law with adaptively chosen branches on
the tensor products of the normalized outputs in the frame of positive semidefinite outputs has
total mass `1` (`Spec.sum_adaptLawG_adaptFrames` with no Pauli conjugation). -/
theorem sum_adaptLawG_normOut
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [Fintype O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B))
    {Γb : (Fin Nt → O) → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2} (hΓ : CausalSteps Γb)
    {pick : (Fin Nt → O) → Fin (Nt + Ni) ↪ Fin N}
    (hpick : CausalSteps fun h k => pick h (Fin.castAdd Ni k))
    (hpick0 : ∀ h h' j, pick h (Fin.natAdd Nt j) = pick h' (Fin.natAdd Nt j))
    (hpsd : ∀ t F s', (outs t F s').PosSemidef) (Ψ : Finset (JointLoc (towerCircs Z) E.Cells))
    (tc : TowerChoice (towerCircs Z)) (s' : TowerRec (towerCircs Z))
    {F : (E.Lab → Bool) → E.labsJ → Fault}
    (hF : ∀ r r' l, (∀ j, E.timeRank j < E.timeRank l.val → r j = r' j) → F r l = F r' l) :
    ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb)
      (fun _ => E.finalBasis) (E.adaptFrames decS decS₁ rd Γb)
      (fun h => outExt E.pairIn (sigmaTensor fun c =>
        (Z (pick h c)).normOut (outs (pick h c)) (towerFault Ψ tc (pick h c)) (s' (pick h c))))
      F o = 1 := by
  have key := E.sum_adaptLawG_adaptFrames decS decS₁ rd fin hΓ
    (ρb := fun h c =>
      (Z (pick h c)).normOut (outs (pick h c)) (towerFault Ψ tc (pick h c)) (s' (pick h c)))
    (fun h c => PairTower.isDensity_normOut (hpsd _ _ _))
    (fun h h' k hk => congrArg (fun t => (Z t).normOut (outs t) (towerFault Ψ tc t) (s' t))
      (hpick h h' k hk))
    (fun h h' j => congrArg (fun t => (Z t).normOut (outs t) (towerFault Ψ tc t) (s' t))
      (hpick0 h h' j)) 0 hF
  simp only [conjSigma, Pi.zero_apply, map_zero, QCoh.pmat_zero_zero, conjTranspose_one, one_mul,
    mul_one] at key
  exact key

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the composite is a probability law, and two families of outputs that agree up to
a small failure probability give close laws** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
§§6–7, l.441 and l.573). Let the branch be the history of frames chosen on a record with causal
frame maps, the towers be chosen causally, `outs t` and `outs' t` be families of outputs of every
tower `t` of the menu (positive semidefinite, with traces summing to `1` over the noisy records)
that agree up to `ψ t` below the threshold `θ`, `w` a local stochastic law of the fault set of
rate `0 ≤ p ≤ θ`, and `κN` a kernel of the adversary's choices that is nonnegative, a probability
law for every noisy record, and whose law of the tower faults does not depend on the noisy
records. Then the law of the composite on the outputs `outs` is a probability law, and it is
within `∑ t, ψ t p` in total variation of the law on the outputs `outs'`. No assumption is made
on the outputs where they disagree: the outputs of a failed tower may have a biased record law
and need not be Pauli conjugates of a fixed state. -/
theorem tvDist_towerLawM_le_of_agreeUpTo
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [Fintype O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B))
    {Γb : (Fin Nt → O) → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2} (hΓ : CausalSteps Γb)
    {pick : (Fin Nt → O) → Fin (Nt + Ni) ↪ Fin N}
    (hpick : CausalSteps fun h k => pick h (Fin.castAdd Ni k))
    (hpick0 : ∀ h h' j, pick h (Fin.natAdd Nt j) = pick h' (Fin.natAdd Nt j))
    {outs' : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → ((Z t).out.circ.Loc → F2) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (ho : ∀ t, (Z t).IsOutput (outs t)) (ho' : ∀ t, (Z t).IsOutput (outs' t))
    {θ p : ℝ} {ψ : Fin N → ℝ → ℝ} (hA : ∀ t, (Z t).AgreeUpTo (outs t) (outs' t) θ (ψ t))
    (hp0 : 0 ≤ p) (hpθ : p ≤ θ) {w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ}
    (hκ0 : ∀ Ψ s' x, 0 ≤ κN Ψ s' x) (hκ1 : ∀ Ψ s', ∑ x, κN Ψ s' x = 1)
    (hκT : ∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) :
    IsProbDist (E.towerLawM Z outs (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb)
        (fun _ => E.finalBasis) (E.adaptFrames decS decS₁ rd Γb) pick w κN) ∧
      tvDist (E.towerLawM Z outs (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb)
          (fun _ => E.finalBasis) (E.adaptFrames decS decS₁ rd Γb) pick w κN)
        (E.towerLawM Z outs' (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb)
          (fun _ => E.finalBasis) (E.adaptFrames decS decS₁ rd Γb) pick w κN) ≤
        ∑ t, ψ t p := by
  classical
  have hχ := E.isRuleFix_adaptFrames decS decS₁ rd (fin := fin) hΓ
  -- the weights of the samples are nonnegative
  have hwt : ∀ (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) →
      ((Z t).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ),
      (∀ t, (Z t).IsOutput (outs t)) → ∀ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
      0 ≤ w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 *
        ∏ t, ((outs t (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t)).trace).re := fun outs ho ω =>
    mul_nonneg (mul_nonneg (hw.nonneg _) (hκ0 _ _ _)) (prod_nonneg fun t _ =>
      (Complex.nonneg_iff.mp ((ho t).psd _ _).trace_nonneg).1)
  -- the components of the mixture are probability laws
  have hL : ∀ (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) →
      ((Z t).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ),
      (∀ t, (Z t).IsOutput (outs t)) → ∀ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
      IsProbDist (E.adaptLawG (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb)
        (fun _ => E.finalBasis) (E.adaptFrames decS decS₁ rd Γb)
        (fun b => outExt E.pairIn (sigmaTensor fun c =>
          (Z (pick b c)).normOut (outs (pick b c)) (towerFault ω.1.1 ω.1.2.2 (pick b c))
            (ω.2 (pick b c))))
        (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val)) :=
    fun outs ho ω =>
      ⟨E.adaptLawG_nonneg _ _ _ (fun b => (isDensity_outExt E.pairIn (isDensity_sigmaTensor
        fun c => PairTower.isDensity_normOut ((ho _).psd _ _))).psd) _,
      E.sum_adaptLawG_normOut Z outs decS decS₁ rd fin hΓ hpick hpick0 (fun t => (ho t).psd)
        ω.1.1 ω.1.2.2 ω.2 fun _ _ l h =>
          E.faultOf_cellFault_congr ω.1.1 ω.1.2.1.property l.val h⟩
  rw [E.towerLawM_eq_noisyMixture Z outs hχ _ pick (fun t => (ho t).psd),
    E.towerLawM_eq_noisyMixture Z outs' hχ _ pick (fun t => (ho' t).psd)]
  refine ⟨isProbDist_mixture ⟨hwt outs ho, ?_⟩ (hL outs ho), ?_⟩
  · have h := E.sum_noisyWeight_filter Z outs ho (w := w) hκ1 hκT fun _ => True
    rw [filter_true, filter_true] at h
    rw [h, hw.sum_eq_one]
  -- the fault sets on which some tower gives different outputs
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset (JointLoc (towerCircs Z) E.Cells) → Prop, bad = fun Ψ =>
      ∃ t, ¬ ∀ F, (Z t).out.circ.frag.Adm (towerPath Ψ t) F → ∀ s', outs t F s' = outs' t F s' :=
    ⟨_, rfl⟩
  refine (tvDist_mixture_le_of_agree (hwt outs ho) (hwt outs' ho') (hL outs ho) (hL outs' ho')
    (fun ω => bad ω.1.1) fun ω hω => ?_).trans ?_
  · have hall : ∀ t, ∀ F, (Z t).out.circ.frag.Adm (towerPath ω.1.1 t) F →
        ∀ s', outs t F s' = outs' t F s' := by
      intro t
      by_contra h
      exact hω (by rw [hbad]; exact ⟨t, h⟩)
    have he : ∀ t s, outs t (towerFault ω.1.1 ω.1.2.2 t) s =
        outs' t (towerFault ω.1.1 ω.1.2.2 t) s := fun t s =>
      hall t _ (adm_towerFault ω.1.1 ω.1.2.2 t) s
    exact ⟨by simp only [he], by simp only [he, PairTower.normOut]⟩
  rw [E.sum_noisyWeight_filter Z outs ho (w := w) hκ1 hκT bad,
    E.sum_noisyWeight_filter Z outs' ho' (w := w) hκ1 hκT bad, add_self_div_two]
  -- a union bound over the towers
  calc ∑ Ψ with bad Ψ, w Ψ
      ≤ ∑ t, ∑ Ψ with ¬ ∀ F, (Z t).out.circ.frag.Adm (towerPath Ψ t) F →
          ∀ s', outs t F s' = outs' t F s', w Ψ := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun Ψ _ => ?_
        split_ifs with h
        · obtain ⟨t, ht⟩ := hbad ▸ h
          refine le_trans ?_ (single_le_sum (f := fun t => if ¬ ∀ F,
            (Z t).out.circ.frag.Adm (towerPath Ψ t) F → ∀ s', outs t F s' = outs' t F s'
              then w Ψ else 0) (fun t _ => ?_) (mem_univ t))
          · exact (ite_eq_left_of_eq_true _ _ (eq_true ht)).ge
          · split_ifs
            · exact le_rfl
            · exact hw.nonneg _
        · exact sum_nonneg fun t _ => by
            split_ifs
            · exact le_rfl
            · exact hw.nonneg _
    _ ≤ ∑ t, ψ t p := sum_le_sum fun t _ => by
        -- the two decision procedures of the event agree
        convert (hA t).fail_le hw.nonneg hp0 hpθ (isLocalStochasticSet_towerPath hw t)

end SingleShotBlocks.Phys.Spec
