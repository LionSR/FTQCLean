/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.LawMenu

/-!
# The law of the engine fed by a menu of towers under one law of Pauli faults

Gottesman (`arXiv:1310.2984v3`, §2, lines 95–125) models the noise by a random fault path `F`,
a set of locations at which the circuit "will do something else" (line 95, item 1 at line 101),
with the probability that `F` contains a given set of `a` locations at most `p ^ a` (item 4,
line 112); in the adversarial version an adversary chooses "the locations and types of the
errors" subject to that constraint (line 115). Restricted to Pauli faults, this is one
probability law `ν` on pairs of a fault set `Ψ` and a Pauli operator at every location (the
faults `Fe` of the counted cells of the engine and the Pauli choices `tc` at the locations of the
towers), whose marginal law on fault sets is local stochastic. Classical feed-forward belongs to
the circuit, not to the noise.

This file reads such a law as an instance of the law of the composite with an adversary's kernel
(`SingleShotBlocks.Phys.Spec.towerLawM`): the fault-set law is the marginal of `ν`, and the kernel
is the conditional law of the Pauli faults given the fault set (`condKernel`), taken as fixed
cell faults that read neither the records of the engine nor those of the towers
(`SingleShotBlocks.Phys.Spec.constKernel`). The resulting law
(`SingleShotBlocks.Phys.Spec.towerLawJoint`) is the law of the experiment that samples
`(Ψ, Fe, tc)` from `ν` and runs the composite with these faults
(`SingleShotBlocks.Phys.Spec.towerLawJoint_eq_sum`). Its kernel does not read the noisy records
of the towers, so the marginal of the kernel on the Pauli choices of the towers is the same at
every noisy record (`SingleShotBlocks.Phys.Spec.constKernel_towerMarginal`).

## Main definitions

* `condKernel`: the conditional law of the second coordinate of a law on pairs given the first,
  a fixed point mass where the first coordinate has weight `0`.
* `SingleShotBlocks.Phys.Spec.towerLawJoint`: the law of the composite under one law `ν` of
  fault sets and Pauli faults on all locations.

## Main statements

* `condKernel_nonneg`, `sum_condKernel`, `mul_condKernel`: the conditional law is a kernel of
  probability laws, and the marginal weight times the conditional law is the joint law.
* `SingleShotBlocks.Phys.Spec.towerLawJoint_eq_sum`: the law of the composite under `ν` is the
  sum over the samples `(Ψ, (Fe, tc))` of `ν` and the noisy records of the towers of the run with
  these faults.
* `SingleShotBlocks.Phys.Spec.constKernel_towerMarginal`: the kernel of fixed cell faults built
  from a kernel that does not read the records has the same marginal on the Pauli choices of the
  towers at every noisy record.

**Scope restriction:** the faults are Pauli operators, as in
`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/LawMenu.lean`
(`docs/paper-gaps/gottesman_unencoding.tex`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §2, lines 95–125.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower CircuitMemory

section CondKernel

variable {L X : Type*} [Fintype X]

open Classical in
/-- **The conditional law of the second coordinate given the first**: for a law `ν` on pairs
`(Ψ, x)`, the law of `x` given `Ψ`, that is `ν (Ψ, x)` divided by the marginal weight
`∑ y, ν (Ψ, y)`; the point mass at `x₀` where the marginal weight is `0`. -/
noncomputable def condKernel (x₀ : X) (ν : L × X → ℝ) (Ψ : L) (x : X) : ℝ :=
  if ∑ y, ν (Ψ, y) = 0 then (if x = x₀ then 1 else 0) else ν (Ψ, x) / ∑ y, ν (Ψ, y)

/-- The conditional law of a nonnegative law is nonnegative. -/
theorem condKernel_nonneg {ν : L × X → ℝ} (hν : ∀ y, 0 ≤ ν y) (x₀ : X) (Ψ : L) (x : X) :
    0 ≤ condKernel x₀ ν Ψ x := by
  unfold condKernel
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (hν _) (sum_nonneg fun y _ => hν _)

/-- The conditional law sums to `1` at every value of the first coordinate. -/
theorem sum_condKernel (x₀ : X) (ν : L × X → ℝ) (Ψ : L) : ∑ x, condKernel x₀ ν Ψ x = 1 := by
  classical
  unfold condKernel
  by_cases h : ∑ y, ν (Ψ, y) = 0
  · simp only [h, ↓reduceIte]
    convert sum_ite_eq' univ x₀ fun _ => (1 : ℝ) using 2
    simp
  · simp only [h, ↓reduceIte, ← sum_div, div_self h]

/-- **The marginal weight times the conditional law is the joint law**, for a nonnegative
law. -/
theorem mul_condKernel {ν : L × X → ℝ} (hν : ∀ y, 0 ≤ ν y) (x₀ : X) (Ψ : L) (x : X) :
    (∑ y, ν (Ψ, y)) * condKernel x₀ ν Ψ x = ν (Ψ, x) := by
  unfold condKernel
  by_cases h : ∑ y, ν (Ψ, y) = 0
  · rw [h, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg fun y _ => hν (Ψ, y)).1 h x (mem_univ x)).symm
  · simp only [h, ↓reduceIte]
    exact mul_div_cancel₀ _ h

end CondKernel

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The tower marginal of a kernel of fixed cell faults blind to the records**: for a kernel
`κP` of the cell faults and the tower faults that reads the fault set only, the kernel of fixed
cell faults (`Spec.constKernel`) gives the Pauli choices `tc` of the towers the same weight, summed
over the strategies of the cell faults, at any two noisy records `s'` and `s''` of the towers. -/
theorem constKernel_towerMarginal {L R TC : Type*} [Fintype TC]
    (κP : L → (E.Cells → Fault) × TC → ℝ) (Ψ : L) (s' s'' : R) (tc : TC) :
    ∑ S, E.constKernel (fun Ψ _ => κP Ψ) Ψ s' (S, tc) =
      ∑ S, E.constKernel (fun Ψ _ => κP Ψ) Ψ s'' (S, tc) :=
  rfl

variable {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι))
  (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → ((Z t).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by a menu of towers under one law of Pauli faults on all
locations** (Gottesman `arXiv:1310.2984v3`, §2, lines 95–125, restricted to Pauli faults): the law
of the composite (`Spec.towerLawM`) with the marginal `∑ x, ν (Ψ, x)` of `ν` as the law of the
fault sets `Ψ`, and as the adversary's kernel the conditional law of `ν` given the fault set
(`condKernel`, with no fault and the identity at every tower location where the fault set has
weight `0`) read as fixed cell faults (`Spec.constKernel`). The joint law `ν` is on fault sets on
all locations, the counted cells of the engine and every location of every tower of the menu,
together with the faults `Fe` of the cells and the Pauli choices `tc` at the tower locations. -/
noncomputable def towerLawJoint {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (ν : Finset (JointLoc (towerCircs Z) E.Cells) ×
      ((E.Cells → Fault) × TowerChoice (towerCircs Z)) → ℝ) (o : Out) : ℝ :=
  E.towerLawM Z outs ctl basb sel pick (fun Ψ => ∑ x, ν (Ψ, x))
    (E.constKernel fun Ψ _ =>
      condKernel (0, fun _ _ => ⟨0, by simp [Symp.support]⟩) ν Ψ) o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the composite under one law of Pauli faults is the run on samples of that law**
(Gottesman `arXiv:1310.2984v3`, §2, lines 95–125): for a nonnegative law `ν`, the law
`Spec.towerLawJoint` is the sum, over the fault sets `Ψ`, the faults `Fe` of the cells and the
Pauli choices `tc` at the tower locations, weighted by `ν (Ψ, (Fe, tc))`, and over the noisy
records `s'` of the towers, of the following. For every branch `b`, the traces of the outputs of
the towers not used by `b`, times the Born probabilities of the records `r` of the engine on the
outputs of the towers of `b` (`Spec.towerInM`) with the cell faults `Fe` on `Ψ` on every record,
counted when `b` is the branch `sel` chooses and the controller of `b` reads `o`. -/
theorem towerLawJoint_eq_sum {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N)
    {ν : Finset (JointLoc (towerCircs Z) E.Cells) ×
      ((E.Cells → Fault) × TowerChoice (towerCircs Z)) → ℝ} (hν : ∀ y, 0 ≤ ν y) (o : Out) :
    E.towerLawJoint Z outs ctl basb sel pick ν o =
      ∑ Ψ, ∑ x : (E.Cells → Fault) × TowerChoice (towerCircs Z),
        ∑ s' : TowerRec (towerCircs Z), ν (Ψ, x) * ∑ b : β,
          (∏ t ∈ (univ.map (pick b))ᶜ, (outs t (towerFault Ψ x.2 t) (s' t)).trace).re *
            ∑ r : E.labsJ → Bool,
              if sel (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) s') = b ∧
                  ctl b (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) s') = o then
                recDistI (rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val)
                  (E.towerInM Z outs (pick b) Ψ x.2 s')
                  (fun l => E.faultOf (E.cellFault Ψ x.1) 0 l.val) r
              else 0 := by
  let _ : DecidableEq (E.Strategy × TowerChoice (towerCircs Z)) := Classical.decEq _
  set x₀ : (E.Cells → Fault) × TowerChoice (towerCircs Z) :=
    (0, fun _ _ => ⟨0, by simp [Symp.support]⟩)
  set g : (Finset (JointLoc (towerCircs Z) E.Cells) ×
      (E.Strategy × TowerChoice (towerCircs Z))) × TowerRec (towerCircs Z) → ℝ := fun ω =>
    ∑ b : β,
      (∏ t ∈ (univ.map (pick b))ᶜ, (outs t (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t)).trace).re *
        ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2) = o then
            recDistI (rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val)
              (E.towerInM Z outs (pick b) ω.1.1 ω.1.2.2 ω.2)
              (fun l => E.faultOf (E.cellFault ω.1.1
                (ω.1.2.1.val (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2))) 0 l.val) r
          else 0 with hg
  have key := sum_kernel_map (fun Ψ => ∑ x, ν (Ψ, x)) (fun Ψ _ => condKernel x₀ ν Ψ)
    (fun _ => (1 : ℝ)) (fun _ _ x => (E.constStrat x.1, x.2)) g
  simp only [mul_one] at key
  unfold towerLawJoint towerLawM constKernel
  refine key.symm.trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun Ψ _ => sum_congr rfl fun x _ => sum_congr rfl fun s' _ => ?_
  rw [mul_condKernel hν]
  rfl

end SingleShotBlocks.Phys.Spec
