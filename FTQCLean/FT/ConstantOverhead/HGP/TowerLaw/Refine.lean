/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.UpTo

/-!
# Refining the records of the towers in the law of the composite

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) feeds the engine with ancillas
prepared by towers, and the adversary of Theorem 1 sees the classical outcomes of the towers
(Section 2, line 95). A tower may record more outcomes than the ideal model of its output keeps:
a family of outputs may be finer than another. Here a family `out` refines a family `out₀`
(`FTQCLean.Tower.PairTower.Refines`) when there is a map `coarse` on the records, idempotent,
such that every output `out F s'` is a nonnegative weight `q F s'` times the output
`out₀ F (coarse s')`, the weights summing to `1` on every fibre of `coarse`, the family `out₀`
vanishing off the image of `coarse`, and the Pauli frame of the tower being blind to the
refinement. A family of outputs refined in this way is again a family of outputs.

The law of the composite with the finer families and a kernel `κN` of the adversary's choices
is the law with the coarse families and the pushed kernel
(`SingleShotBlocks.Phys.Spec.refineKernel`): the kernel reads a coarse record by averaging `κN`
over the fine records of its fibre, each with its weight, given the faults of the towers
(`SingleShotBlocks.Phys.Spec.towerLawM_refine`). When `κN` is nonnegative, a probability law for
every record, and its law of the tower faults does not read the records, the pushed kernel has
the same three properties, so every bound on the law of the composite proved for kernels with
these properties applies to the finer families.

## Main definitions

* `FTQCLean.Tower.PairTower.Refines`: a family of outputs refines another one.
* `FTQCLean.Tower.PairTower.Refines.weight`: the weight of a fine record given a coarse one.
* `SingleShotBlocks.Phys.Spec.refineKernel`: the pushed kernel on the coarse records.

## Main statements

* `FTQCLean.Tower.PairTower.Refines.refl`: a family refines itself.
* `FTQCLean.Tower.PairTower.Refines.isOutput`: a refinement of a family of outputs is a family of
  outputs.
* `SingleShotBlocks.Phys.Spec.refineKernel_nonneg`, `SingleShotBlocks.Phys.Spec.sum_refineKernel`,
  `SingleShotBlocks.Phys.Spec.refineKernel_towerMarginal`: the pushed kernel is nonnegative, a
  probability law for every record, and its law of the tower faults does not read the records.
* `SingleShotBlocks.Phys.Spec.towerLawM_refine`: the law of the composite with the finer families
  is the law with the coarse families and the pushed kernel.

**Scope restriction:** as in `FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/UpTo.lean`
(`docs/paper-gaps/gottesman_unencoding.tex`). The pushed kernel is a probability law only when
the adversary's law of the tower faults does not read the records of the towers. The kernel
formulation generalises the source's model (§2, lines 95–125): one joint law of faults on all
locations is the instance with a kernel blind to the records and strategies that do not read the
record (`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Joint.lean`). This hypothesis restricts only the
adaptive adversaries beyond that model: their tower faults are non-adaptive, their engine faults
causal.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 2, 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower CircuitMemory SmallSetFlip
open scoped ComplexOrder

namespace Matrix

/-- **Trace normalization ignores a nonzero real scalar**: normalizing `c • M` by its trace
gives the normalization of `M` for every real `c ≠ 0`. -/
theorem normalizePosSemidef_ofReal_smul {n : Type*} [Fintype n] (x₀ : n) {c : ℝ} (hc : c ≠ 0)
    (M : Matrix n n ℂ) : normalizePosSemidef x₀ ((c : ℂ) • M) = normalizePosSemidef x₀ M := by
  have htr : ((c : ℂ) • M).trace.re = c * M.trace.re := by
    rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  unfold normalizePosSemidef
  simp only [htr, mul_eq_zero, hc, false_or]
  split_ifs with h
  · rfl
  · rw [smul_smul]
    congr 1
    push_cast
    field_simp

end Matrix

namespace FTQCLean.Tower.PairTower

variable {Out P : Type}

/-- **A family of outputs `out` refines a family `out₀`** of a tower (Gottesman
`arXiv:1310.2984v3`, §6, l.441–449, and §2, l.95: the outcomes recorded by the tower): an
idempotent map `coarse` on the records and nonnegative weights `q F s'`, summing to `1` over every
fibre of `coarse` for every choice of faults `F`, such that `out F s'` is `q F s'` times
`out₀ F (coarse s')`, the family `out₀` vanishes at the records off the image of `coarse`, and the
Pauli frame of the tower takes the same value at a record and at its image. -/
structure Refines (Z : PairTower Out P)
    (out out₀ : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ) where
  /-- The coarse record of a fine record. -/
  coarse : (Z.out.circ.Loc → F2) → Z.out.circ.Loc → F2
  /-- The coarse record of a coarse record is itself. -/
  coarse_coarse : ∀ s, coarse (coarse s) = coarse s
  /-- The weight of a fine record inside its fibre, given the faults. -/
  q : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) → ℝ
  /-- The weights are nonnegative. -/
  q_nonneg : ∀ F s', 0 ≤ q F s'
  /-- The weights sum to `1` over the fibre of every coarse record. -/
  sum_q : ∀ F s, coarse s = s → ∑ s' with coarse s' = s, q F s' = 1
  /-- The fine output is the weight times the coarse output at the coarse record. -/
  out_eq : ∀ F s', out F s' = (q F s' : ℂ) • out₀ F (coarse s')
  /-- The coarse family vanishes off the coarse records. -/
  out₀_eq_zero : ∀ F s, coarse s ≠ s → out₀ F s = 0
  /-- The frame does not see the refinement. -/
  fr_coarse : ∀ s', Z.fr (coarse s') = Z.fr s'

variable {Z : PairTower Out P}
  {out out₀ : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}

variable (Z out) in
/-- **A family refines itself**, with the identity on the records and weights `1`. -/
def Refines.refl : Z.Refines out out where
  coarse := id
  coarse_coarse _ := rfl
  q _ _ := 1
  q_nonneg _ _ := zero_le_one
  sum_q _ s _ := by simp [filter_eq']
  out_eq _ _ := by simp
  out₀_eq_zero _ _ h := (h rfl).elim
  fr_coarse _ := rfl

namespace Refines

/-- **A refinement of a family of outputs is a family of outputs**: the fine outputs are
nonnegative multiples of positive semidefinite matrices, and their traces summed over a fibre
give the trace of the coarse output. -/
theorem isOutput [Fintype P] [DecidableEq P] (r : Z.Refines out out₀) (h : Z.IsOutput out₀) :
    Z.IsOutput out where
  psd F s' := by
    rw [r.out_eq]
    exact (h.psd F _).smul (by exact_mod_cast r.q_nonneg F s')
  sum_trace F hF := by
    rw [← h.sum_trace F hF]
    simp only [r.out_eq, trace_smul, smul_eq_mul]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.filter fun s => r.coarse s = s)
      (g := r.coarse) fun s' _ => mem_filter.2 ⟨mem_univ _, r.coarse_coarse s'⟩,
      ← sum_filter_add_sum_filter_not univ fun s => r.coarse s = s]
    rw [sum_eq_zero (s := univ.filter fun s => ¬ r.coarse s = s) fun s hs => by
      rw [r.out₀_eq_zero F s (mem_filter.1 hs).2, trace_zero], add_zero]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_congr rfl fun s' hs' => by rw [(mem_filter.1 hs').2], ← sum_mul,
      ← Complex.ofReal_sum, r.sum_q F s (mem_filter.1 hs).2, Complex.ofReal_one, one_mul]

/-- **The normalized output in the frame does not see the refinement** where the weight is
nonzero. -/
theorem normOut_eq [Fintype P] [DecidableEq P] (r : Z.Refines out out₀)
    {F : Z.out.circ.Loc → Symp Z.out.circ.Q F2} {s' : Z.out.circ.Loc → F2} (hq : r.q F s' ≠ 0) :
    Z.normOut out F s' = Z.normOut out₀ F (r.coarse s') := by
  rw [normOut, normOut, r.out_eq, r.fr_coarse, Matrix.mul_smul, Matrix.smul_mul,
    normalizePosSemidef_ofReal_smul _ hq]

/-- **The weight of a fine record `s'` given a record `s`**: the weight `q F s'` when `s` is a
coarse record and `s'` lies in its fibre, `0` for the other fine records; the point mass at `s`
when `s` is not a coarse record. -/
noncomputable def weight (r : Z.Refines out out₀) (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2)
    (s s' : Z.out.circ.Loc → F2) : ℝ :=
  if r.coarse s = s then (if r.coarse s' = s then r.q F s' else 0) else if s' = s then 1 else 0

/-- **The weights are nonnegative**. -/
theorem weight_nonneg (r : Z.Refines out out₀) (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2)
    (s s' : Z.out.circ.Loc → F2) :
    0 ≤ r.weight F s s' := by
  unfold weight
  split_ifs
  exacts [r.q_nonneg F s', le_rfl, zero_le_one, le_rfl]

/-- **The weights of the fine records given a record sum to `1`**. -/
theorem sum_weight (r : Z.Refines out out₀) (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2)
    (s : Z.out.circ.Loc → F2) :
    ∑ s', r.weight F s s' = 1 := by
  unfold weight
  split_ifs with h
  · rw [← sum_filter]
    exact r.sum_q F s h
  · simp

/-- **The weight given the coarse record of `s'`** is the weight `q F s'`. -/
theorem weight_coarse (r : Z.Refines out out₀) (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2)
    (s' : Z.out.circ.Loc → F2) :
    r.weight F (r.coarse s') s' = r.q F s' := by
  simp [weight, r.coarse_coarse]

/-- **The weight given another coarse record vanishes**. -/
theorem weight_eq_zero (r : Z.Refines out out₀) {F : Z.out.circ.Loc → Symp Z.out.circ.Q F2}
    {s s' : Z.out.circ.Loc → F2} (hs : r.coarse s = s) (hne : s ≠ r.coarse s') :
    r.weight F s s' = 0 := by
  simp [weight, hs, Ne.symm hne]

end Refines

end FTQCLean.Tower.PairTower

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  {Ot : Type} {N : ℕ} {Z : Fin N → PairTower Ot (Qb κ ι)}
  {outs outs₀ : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) →
    ((Z t).out.circ.Loc → F2) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The pushed kernel on the coarse records** (Gottesman `arXiv:1310.2984v3`, §6,
l.441–449): given refinements `r t` of the families of the towers, the kernel `κN` of the
adversary's choices on the fine records is read at the records `s` by averaging over the fine
records `s'`, with the product over the towers of the weights of `s' t` given `s t`
(`PairTower.Refines.weight`) at the faults of the towers. -/
noncomputable def refineKernel (r : ∀ t, (Z t).Refines (outs t) (outs₀ t))
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ :=
  fun Ψ s x => ∑ s' : TowerRec (towerCircs Z),
    κN Ψ s' x * ∏ t, (r t).weight (towerFault Ψ x.2 t) (s t) (s' t)

variable {E}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- The products over the towers of the weights sum to `1` over the fine records. -/
theorem sum_prod_weight (r : ∀ t, (Z t).Refines (outs t) (outs₀ t))
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s : TowerRec (towerCircs Z)) :
    ∑ s' : TowerRec (towerCircs Z), ∏ t, (r t).weight (towerFault Ψ tc t) (s t) (s' t) = 1 := by
  have h := Fintype.prod_sum fun t (j : (Z t).out.circ.Loc → F2) =>
    (r t).weight (towerFault Ψ tc t) (s t) j
  rw [prod_congr rfl fun t _ => (r t).sum_weight (towerFault Ψ tc t) (s t), prod_const_one] at h
  exact h.symm

variable {κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
  E.Strategy × TowerChoice (towerCircs Z) → ℝ}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The pushed kernel is nonnegative** when `κN` is. -/
theorem refineKernel_nonneg (r : ∀ t, (Z t).Refines (outs t) (outs₀ t))
    (hκ0 : ∀ Ψ s' x, 0 ≤ κN Ψ s' x) : ∀ Ψ s x, 0 ≤ E.refineKernel r κN Ψ s x :=
  fun _ _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hκ0 _ _ _) (prod_nonneg fun t _ => (r t).weight_nonneg _ _ _)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the tower faults under the pushed kernel** is that of `κN` at any record, when
the law of the tower faults under `κN` does not read the records. -/
theorem sum_refineKernel_strategy (r : ∀ t, (Z t).Refines (outs t) (outs₀ t))
    (hκT : ∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc))
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (s s₀ : TowerRec (towerCircs Z))
    (tc : TowerChoice (towerCircs Z)) :
    ∑ S, E.refineKernel r κN Ψ s (S, tc) = ∑ S, κN Ψ s₀ (S, tc) := by
  unfold refineKernel
  rw [sum_comm]
  simp only [← sum_mul, hκT Ψ _ s₀ tc]
  rw [← mul_sum, sum_prod_weight, mul_one]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The pushed kernel is a probability law for every record** when `κN` is, and its law of the
tower faults does not read the records. -/
theorem sum_refineKernel (r : ∀ t, (Z t).Refines (outs t) (outs₀ t))
    (hκ1 : ∀ Ψ s', ∑ x, κN Ψ s' x = 1)
    (hκT : ∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) :
    ∀ Ψ s, ∑ x, E.refineKernel r κN Ψ s x = 1 := by
  intro Ψ s
  rw [Fintype.sum_prod_type_right]
  simp only [sum_refineKernel_strategy r hκT Ψ s s]
  rw [← Fintype.sum_prod_type_right (f := κN Ψ s), hκ1]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the tower faults under the pushed kernel does not read the records** when that
under `κN` does not. -/
theorem refineKernel_towerMarginal (r : ∀ t, (Z t).Refines (outs t) (outs₀ t))
    (hκT : ∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) :
    ∀ Ψ s s'' tc, ∑ S, E.refineKernel r κN Ψ s (S, tc) =
      ∑ S, E.refineKernel r κN Ψ s'' (S, tc) := fun Ψ s s'' tc => by
  rw [sum_refineKernel_strategy r hκT Ψ s s, sum_refineKernel_strategy r hκT Ψ s'' s]

variable (E)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **A kernel that reads the fine records of the towers is a kernel on the coarse records**
(Gottesman `arXiv:1310.2984v3`, §6, l.441–449; §2, l.95). Let the family `outs t` of every tower
refine the family `outs₀ t` (`PairTower.Refines`), the outputs `outs₀` be positive
semidefinite, and the rule `χ` fix the branch `sel` chooses on every record. Then the law of the
composite on the outputs `outs` with the kernel `κN` is the law on the outputs `outs₀` with the
pushed kernel (`Spec.refineKernel`). -/
theorem towerLawM_refine {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    {ctl : β → (E.Lab → Bool) → Out} {χ : Out → β} {sel : (E.Lab → Bool) → β}
    (hχ : IsRuleFix ctl χ sel) (basb : β → Fin B → Bool) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (hpsd₀ : ∀ t F s', (outs₀ t F s').PosSemidef)
    (r : ∀ t, (Z t).Refines (outs t) (outs₀ t))
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawM Z outs ctl basb sel pick w κN =
      E.towerLawM Z outs₀ ctl basb sel pick w (E.refineKernel r κN) := by
  have hpsd : ∀ t F s', (outs t F s').PosSemidef := fun t F s' => by
    rw [(r t).out_eq]
    exact (hpsd₀ t F _).smul (by exact_mod_cast (r t).q_nonneg F s')
  rw [E.towerLawM_eq_noisyMixture Z outs hχ basb pick hpsd w κN,
    E.towerLawM_eq_noisyMixture Z outs₀ hχ basb pick hpsd₀ w (E.refineKernel r κN)]
  funext o
  change ∑ ω : (Finset (JointLoc (towerCircs Z) E.Cells) ×
      (E.Strategy × TowerChoice (towerCircs Z))) × TowerRec (towerCircs Z), _ =
    ∑ ω : (Finset (JointLoc (towerCircs Z) E.Cells) ×
      (E.Strategy × TowerChoice (towerCircs Z))) × TowerRec (towerCircs Z), _
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun Ψ _ => sum_congr rfl fun S _ => sum_congr rfl fun tc _ => ?_
  -- the law on the coarse outputs at a record, with the product of the traces
  obtain ⟨G, hG⟩ : ∃ G : TowerRec (towerCircs Z) → ℝ, G = fun s =>
      (∏ t, ((outs₀ t (towerFault Ψ tc t) (s t)).trace).re) *
        E.adaptLawG ctl basb sel (fun b => outExt E.pairIn (sigmaTensor fun c =>
            (Z (pick b c)).normOut (outs₀ (pick b c)) (towerFault Ψ tc (pick b c))
              (s (pick b c))))
          (fun r l => E.faultOf (E.cellFault Ψ (S.val r)) 0 l.val) o := ⟨_, rfl⟩
  -- the fine record `s'` contributes its weight times the law at its coarse record
  have hfine : ∀ s' : TowerRec (towerCircs Z),
      (∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re) *
        E.adaptLawG ctl basb sel (fun b => outExt E.pairIn (sigmaTensor fun c =>
            (Z (pick b c)).normOut (outs (pick b c)) (towerFault Ψ tc (pick b c))
              (s' (pick b c))))
          (fun r l => E.faultOf (E.cellFault Ψ (S.val r)) 0 l.val) o =
      (∏ t, (r t).q (towerFault Ψ tc t) (s' t)) *
        G (fun t => (r t).coarse (s' t)) := by
    intro s'
    have htr : ∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re =
        (∏ t, (r t).q (towerFault Ψ tc t) (s' t)) *
          ∏ t, ((outs₀ t (towerFault Ψ tc t) ((r t).coarse (s' t))).trace).re := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun t _ => ?_
      rw [(r t).out_eq, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [htr, hG]
    by_cases hq : ∀ t, (r t).q (towerFault Ψ tc t) (s' t) ≠ 0
    · have hn : ∀ t, (Z t).normOut (outs t) (towerFault Ψ tc t) (s' t) =
          (Z t).normOut (outs₀ t) (towerFault Ψ tc t) ((r t).coarse (s' t)) :=
        fun t => (r t).normOut_eq (hq t)
      simp only [hn]
      ring
    · push Not at hq
      obtain ⟨t, ht⟩ := hq
      rw [prod_eq_zero (mem_univ t) ht]
      ring
  -- a record off the image contributes nothing
  have hG0 : ∀ s : TowerRec (towerCircs Z), (∃ t, (r t).coarse (s t) ≠ s t) → G s = 0 := by
    rintro s ⟨t, ht⟩
    rw [hG]
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ t) (by
      rw [(r t).out₀_eq_zero _ _ ht, trace_zero, Complex.zero_re])) _
  -- the sum over the records of the weights times the law
  have hsum : ∀ s' : TowerRec (towerCircs Z),
      ∑ s : TowerRec (towerCircs Z),
        (∏ t, (r t).weight (towerFault Ψ tc t) (s t) (s' t)) * G s =
      (∏ t, (r t).q (towerFault Ψ tc t) (s' t)) * G (fun t => (r t).coarse (s' t)) := by
    intro s'
    refine (sum_eq_single (fun t => (r t).coarse (s' t)) (fun s _ hs => ?_)
      fun h => absurd (mem_univ _) h).trans ?_
    swap
    · exact congrArg (· * _) (prod_congr rfl fun t _ => (r t).weight_coarse _ _)
    · by_cases hc : ∀ t, (r t).coarse (s t) = s t
      · obtain ⟨t, ht⟩ : ∃ t, s t ≠ (r t).coarse (s' t) := by
          by_contra h
          push Not at h
          exact hs (funext h)
        rw [prod_eq_zero (mem_univ t) ((r t).weight_eq_zero (hc t) ht), zero_mul]
      · push Not at hc
        rw [hG0 s hc, mul_zero]
  calc ∑ s' : TowerRec (towerCircs Z), w Ψ * κN Ψ s' (S, tc) *
        (∏ t, ((outs t (towerFault Ψ tc t) (s' t)).trace).re) *
        E.adaptLawG ctl basb sel (fun b => outExt E.pairIn (sigmaTensor fun c =>
            (Z (pick b c)).normOut (outs (pick b c)) (towerFault Ψ tc (pick b c))
              (s' (pick b c))))
          (fun r l => E.faultOf (E.cellFault Ψ (S.val r)) 0 l.val) o
      = ∑ s' : TowerRec (towerCircs Z), w Ψ * κN Ψ s' (S, tc) *
          ∑ s : TowerRec (towerCircs Z),
            (∏ t, (r t).weight (towerFault Ψ tc t) (s t) (s' t)) * G s := by
        refine sum_congr rfl fun s' _ => ?_
        rw [mul_assoc, hfine s', ← hsum s']
    _ = ∑ s : TowerRec (towerCircs Z), w Ψ * E.refineKernel r κN Ψ s (S, tc) * G s := by
        simp only [refineKernel, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
        ring
    _ = _ := by
        refine sum_congr rfl fun s _ => ?_
        rw [hG]
        ring

end SingleShotBlocks.Phys.Spec
