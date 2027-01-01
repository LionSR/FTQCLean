/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.LawMenu
import FTQCLean.FT.Tower.CSS.Inputs.BranchOps
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Fold

/-!
# The law of the composite as the Born rule of joint branch operators on the qubits of the clock

In Gottesman (`arXiv:1310.2984v3`, Section 2, lines 95–125; Section 6, lines 441–449) the
engine acts on the very qubits on which the towers leave their outputs: there is one circuit on
one register. The law of the composite, `Spec.towerLawPF`, instead feeds the outputs of the towers
of a branch to the engine with the pairs as inputs, `Spec.circJ`, as its input state
(`Spec.towerInM`: the tensor product of the outputs on the pair names, the other names in
`|0⟩`). The names of that engine are lifetimes of physical qubits (`Spec.Name`). This file folds
the engine onto the qubits of the clock (`CSSTower.Circuit.fold` along `Spec.placeQ`): the name of
qubit `o` of pair `c` goes to the output qubit `outQ c o` of a tower, every other name to the
qubit of its cell, the block register and the syndrome ancillas. The register is the one on which
the layout of the menu, `SingleShotCSS.CSSProtocol.menuLayout_inPlace`, and the timeline in place,
`SingleShotCSS.CSSProtocol.inPlaceTimeline_serves`, are stated. The map is not injective on all
names, but it is injective on the names that the engine acts on (`Spec.injOn_placeQ`), so the
folded engine acts on occupants of the qubits of the clock (`Spec.exists_occOK_placeQ`), and its
Born-rule record distribution on any state of the clock is the term of `Spec.towerLawPF` on the
reduced state of the clock on the placed pair qubits (`Spec.recDistI_fold_placeQ`, from
`CSSInput.recDistI_fold`). The towers run on disjoint qubits, so their joint state is the tensor
product of their states; the product of states of the towers whose partial traces are their
outputs, fed to the folded engine, gives the term of `Spec.towerLawPF` on `Spec.towerInM` scaled by
the traces of the outputs of the towers not used by the branch
(`Spec.recDistI_fold_outExt_sigmaTensor`).

If the output of every tower `t` is realized by branch operators
(`FTQCLean.Tower.OutCirc.Branches.Realizes`: the output at a record is the partial trace onto
the output qubits of the sum of `A_j ρ₀ A_j†` over the branches `j` with that record), the law of
the composite is the law of the folded engine on the product of the branch states on the clock
(`Spec.towerLawPF_eq_placed`; the traces of the unused outputs are real, so the real part of
their product is the product of the real parts), and so the Born rule, from `|0…0⟩` on the qubits
of the clock, of the joint branch operators `Spec.jointOp`: the Kraus operator of an outcome of
the folded engine after the tensor product of one branch operator per tower
(`Spec.towerLawPF_eq_jointBorn`, `Spec.towerLawM_eq_jointBorn`). The branches of the noisy circuit
of a tower realize its output state (`FTQCLean.Tower.OutCirc.realizes_ofCirc`); those of the slot
towers are in `FTQCLean/FT/Tower/Magic/SlotBranches.lean`, and the instance of the end theorem is
`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`.

## What is not obtained here

* There is one family of joint operators per branch `b` of the engine (its towers `pick b`, final
  bases `basb b` and controller `ctl b`), summed with the fixed-point filter that `sel` chooses
  `b` on the shifted record; there is no single adaptive circuit. In particular the output qubits
  on which the folded engine acts depend on the branch.
* The law stays a mixture over the fault data of the adversary (the sample `ω`, its kernel and the
  cell faults it chooses on the record); the frame shift `Spec.frameRecM` is a classical function
  of the joint record (classical computation is free, line 125).
* The towers (`FTQCLean.Tower.Frag`) and the engine (`CSSTower.Circuit`) are two circuit types,
  glued here as matrices; the faults of a tower enter through the flip of its record and its final
  error, not per time step; every tower runs, the ones not chosen on a branch included. The
  initial preparations of the block register stay in the folded engine; they are inert
  (`Spec.eq_l0_of_mem_supp_progJ`).
* For an arbitrary choice of towers the joint operator is not one product over the time steps of
  the clock: its engine factor is the product, in time order, of the Kraus operators of the time
  steps of the clock, and for Steane towers its tower factor is the final errors of the towers
  times the product, in time order, of their placed time steps
  (`SingleShotBlocks.Phys.Spec.jointOp_eq_prod_engineLayer`,
  `SingleShotBlocks.Phys.Spec.jointOp_ofCirc_eq_prod`). On a branch of the menu of the end
  theorem the two are interleaved into one product over the time steps of the clock in
  `FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Interleave.lean`.

## Main statements

* `SingleShotBlocks.Phys.Spec.recDistI_fold_placeQ`,
  `SingleShotBlocks.Phys.Spec.recDistI_fold_outExt_sigmaTensor`: the folded engine on a state of
  the clock.
* `SingleShotBlocks.Phys.Spec.towerLawPF_eq_placed`: the law of the composite is the law of the
  folded engine on the branch states of the towers.
* `SingleShotBlocks.Phys.Spec.towerLawPF_eq_jointBorn`,
  `SingleShotBlocks.Phys.Spec.towerLawM_eq_jointBorn`: the law of the composite is the Born rule
  of the joint branch operators `SingleShotBlocks.Phys.Spec.jointOp` on the qubits of the clock.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 2, lines 95–125, and
Sections 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF

section Generic

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {ιT Out' : Type} [Fintype ιT] [DecidableEq ιT]
  {X : ιT → FTQCLean.Tower.Circ Out'}

-- The qubits of the clock are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The engine folded onto the clock on a state of the clock** (Gottesman `arXiv:1310.2984v3`,
Section 2, lines 95–125: one circuit on one register; line 113: a fresh qubit is introduced by a
preparation): for an engine program `P` that prepares every name outside the pair names before
using it, the Born-rule record distribution of the engine folded onto the qubits of the clock
along `Spec.placeQ` (qubit `o` of pair `c` on the qubit `outQ ⟨c, o⟩` of a tower) on a state `τ`
of the clock is that of the engine with the pairs as inputs on the reduced state of `τ` on the
placed pair qubits, the other names in `|0⟩`. -/
theorem recDistI_fold_placeQ {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P) (bas : E.labsJ → Bool)
    (outQ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) ↪ Σ k, (X k).Q)
    (τ : Matrix ((Fin B × Q) ⊕ (Fin T × Fin B × (CX ⊕ CZ)) ⊕ (Σ k, (X k).Q) → F2)
      ((Fin B × Q) ⊕ (Fin T × Fin B × (CX ⊕ CZ)) ⊕ (Σ k, (X k).Q) → F2) ℂ)
    (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    recDistI ((rebase ((E.circJ rdo).withProg P hP) bas).fold
        (E.placeQ fun c o => outQ ⟨c, o⟩)) τ F r =
      recDistI (rebase ((E.circJ rdo).withProg P hP) bas)
        (outExt E.pairIn
          (outTrace (outQ.trans (Function.Embedding.inr.trans Function.Embedding.inr)) τ)) F r := by
  obtain ⟨o, hocc⟩ := E.exists_occOK_placeQ (fun c o => outQ ⟨c, o⟩)
    (fun _ _ h => outQ.injective h) hP
  have hf : E.placeQ (fun c o => outQ ⟨c, o⟩) ∘ E.pairIn =
      outQ.trans (Function.Embedding.inr.trans Function.Embedding.inr) :=
    funext fun p => E.placeQ_pairName _ p.1 p.2
  have hinj : Function.Injective (E.placeQ (fun c o => outQ ⟨c, o⟩) ∘ E.pairIn) := by
    rw [hf]
    exact Function.Embedding.injective _
  have he : (⟨_, hinj⟩ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) ↪ _) =
      outQ.trans (Function.Embedding.inr.trans Function.Embedding.inr) :=
    Function.Embedding.ext (congrFun hf)
  refine (recDistI_fold (rebase ((E.circJ rdo).withProg P hP) bas)
    (E.placeQ fun c o => outQ ⟨c, o⟩) hocc E.pairIn hPF hinj τ F r).trans ?_
  exact congrArg (fun e => recDistI (rebase ((E.circJ rdo).withProg P hP) bas)
    (outExt E.pairIn (outTrace e τ)) F r) he

end Generic

section Menu

variable {B T Nt Ni : ℕ} {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {Ot : Type} {N : ℕ}

/-- **The output qubits of the towers of a branch**: qubit `o` of pair `c` is the output qubit
`o` of the tower `π c` of the menu `Z`, in the register of the qubits of all the towers. -/
def towerOutQ (Z : Fin N → PairTower Ot (Qb κ ι)) (π : Fin (Nt + Ni) ↪ Fin N) :
    (Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) ↪ Σ t, (Z t).out.circ.Q :=
  Function.Embedding.sigmaMap π fun c => (Z (π c)).out.out

variable (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ)) (Z : Fin N → PairTower Ot (Qb κ ι))
  (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → ((Z t).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The folded engine on the product state of the towers** (Gottesman `arXiv:1310.2984v3`,
Section 2, lines 95–125; Sections 6–7): let every tower `t` of the menu `Z` leave a state `ρT t`
on all its qubits whose partial trace onto its output qubits is its output `outs t` (with faults
on `Ψ`, at the noisy record `s' t`). On the qubits of the clock, with the qubits of the towers in
the product state `⊗_t ρT t` and the block register and the syndrome ancillas in `|0⟩`, the
Born-rule record distribution of the engine folded onto the clock with the pair names on the
output qubits of the towers `π c` of a branch is that of the engine with the pairs as inputs on
`Spec.towerInM`, scaled by the product of the traces of the outputs of the towers not used by the
branch. -/
theorem recDistI_fold_outExt_sigmaTensor {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P) (bas : E.labsJ → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s' : TowerRec (towerCircs Z))
    (ρT : ∀ t, Matrix ((Z t).out.circ.Q → F2) ((Z t).out.circ.Q → F2) ℂ)
    (hρ : ∀ t, outTrace (Z t).out.out (ρT t) = outs t (towerFault Ψ tc t) (s' t))
    (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    recDistI ((rebase ((E.circJ rdo).withProg P hP) bas).fold
        (E.placeQ (X := towerCircs Z) fun c o => towerOutQ Z π ⟨c, o⟩))
        (outExt (Function.Embedding.inr.trans Function.Embedding.inr) (sigmaTensor ρT)) F r =
      recDistI (rebase ((E.circJ rdo).withProg P hP) bas)
        ((∏ t ∈ (univ.map π)ᶜ, (outs t (towerFault Ψ tc t) (s' t)).trace) •
          E.towerInM Z outs π Ψ tc s') F r := by
  have key : outTrace (towerOutQ Z π) (sigmaTensor ρT) =
      (∏ t ∈ (univ.map π)ᶜ, (outs t (towerFault Ψ tc t) (s' t)).trace) •
        sigmaTensor fun c => outs (π c) (towerFault Ψ tc (π c)) (s' (π c)) := by
    rw [towerOutQ, outTrace_sigmaMap_sigmaTensor]
    simp only [hρ, ← Noiseless.trace_outTrace (Z _).out.out (ρT _)]
  rw [recDistI_fold_placeQ (X := towerCircs Z) E rdo P hP hPF bas (towerOutQ Z π),
    Noiseless.outTrace_trans, outTrace_outExt, key, towerInM]
  exact congrArg (fun σ => recDistI (rebase ((E.circJ rdo).withProg P hP) bas) σ F r)
    (outExt_smul E.pairIn _ _)

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- A finite product of complex numbers with zero imaginary part has zero imaginary part. -/
theorem im_prod_eq_zero {α : Type} (s : Finset α) {f : α → ℂ} (hf : ∀ a ∈ s, (f a).im = 0) :
    (∏ a ∈ s, f a).im = 0 :=
  Finset.prod_induction f (fun z : ℂ => z.im = 0)
    (fun a b ha hb => by rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero])
    Complex.one_im hf

variable (R : ∀ t, (Z t).out.Branches)

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The state of the qubits of the clock**: the tensor product over all the towers `t` of the
menu of the states of their branches (`OutCirc.Branches.state`) with faults on `Ψ` at their noisy
records `s' t`, on the qubits of the towers, the block register and the syndrome ancillas in
`|0⟩`. -/
noncomputable def towersState (Ψ : Finset (JointLoc (towerCircs Z) E.Cells))
    (tc : TowerChoice (towerCircs Z)) (s' : TowerRec (towerCircs Z)) :
    Matrix
      ((Fin B × Qb κ ι) ⊕ (Fin T × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ (Σ t, (Z t).out.circ.Q) → F2)
      ((Fin B × Qb κ ι) ⊕ (Fin T × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ (Σ t, (Z t).out.circ.Q) → F2) ℂ :=
  outExt (Function.Embedding.inr.trans Function.Embedding.inr)
    (sigmaTensor fun t => (R t).state (towerFault Ψ tc t) (s' t))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The composite law with the engine folded onto the clock** (Gottesman `arXiv:1310.2984v3`,
Section 2, lines 95–125: one circuit on one register; Sections 6–7): let the branches `R t`
realize the outputs `outs t` of every tower of the menu. For an engine program `P` that prepares
every name outside the pair names before using it, the law `Spec.towerLawPF` is the same sum over
the samples `ω`, the branches `b` and the consistent records `r` of the Born probabilities of the
engine of branch `b` folded onto the qubits of the clock with the pair names on the output qubits
of the towers `pick b c` (`Spec.placeQ`), on the state `Spec.towersState` of the clock in which
all the towers have run. The traces of the outputs of the towers not used by `b`, a factor of
`Spec.towerLawPF`, are absorbed by the partial trace over their qubits. -/
theorem towerLawPF_eq_placed (hR : ∀ t, (R t).Realizes (outs t))
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P)
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ)
    (flt : JointSampleOf (towerCircs Z) E.Cells E.Strategy → β → (E.labsJ → Bool) →
      E.Lab → Fault) (o : Out) :
    E.towerLawPF Z outs P hP ctl basb sel pick w κN flt o =
      ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
        w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β, ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = o then
            recDistI ((rebase ((E.circJ (ctl b)).withProg P hP) fun l =>
                (E.withFinal (basb b)).basis l.val).fold
                  (E.placeQ (X := towerCircs Z) fun c o => towerOutQ Z (pick b) ⟨c, o⟩))
              (E.towersState Z R ω.1.1 ω.1.2.2 ω.2) (fun l => flt ω b r l.val) r
          else 0 := by
  unfold towerLawPF
  refine Finset.sum_congr rfl fun ω _ => congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · refine Eq.symm ((E.recDistI_fold_outExt_sigmaTensor Z outs (ctl b) P hP hPF _ (pick b)
      ω.1.1 ω.1.2.2 ω.2 (fun t => (R t).state (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t))
      (fun t => (hR t _ _).symm) _ r).trans ?_)
    exact recDistI_smul_of_im _ (im_prod_eq_zero _ fun t _ => (R t).im_trace_eq_zero (hR t) _ _)
      _ _ _
  · rw [mul_zero]

-- The location spaces and the qubits of the clock are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The joint branch operator** of the towers of the menu and the engine on the qubits of the
clock: with the faults `Ψ`, `tc` at the towers and `F` at the engine, for the branches `j t` of
the towers (`OutCirc.Branches.op`) and the branch `m` of the engine with the pairs as inputs, its
program `P`, the read-out `rdo` and the final bases `bas`, the Kraus operator of the branch `m` of
the engine folded onto the clock with the pair names on the output qubits of the towers `π c`
(`Spec.placeQ`) times the tensor product of the branch operators of all the towers on their
qubits. -/
noncomputable def jointOp {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P) (bas : E.labsJ → Bool)
    (π : Fin (Nt + Ni) ↪ Fin N) (Ψ : Finset (JointLoc (towerCircs Z) E.Cells))
    (tc : TowerChoice (towerCircs Z)) (F : E.labsJ → Fault) (j : ∀ t, (R t).J)
    (m : E.labsJ → Bool) :
    Matrix
      ((Fin B × Qb κ ι) ⊕ (Fin T × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ (Σ t, (Z t).out.circ.Q) → F2)
      ((Fin B × Qb κ ι) ⊕ (Fin T × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ (Σ t, (Z t).out.circ.Q) → F2) ℂ :=
  ((rebase ((E.circJ rdo).withProg P hP) bas).fold
      (E.placeQ (X := towerCircs Z) fun c o => towerOutQ Z π ⟨c, o⟩)).krausOf F m *
    ManyBody.placeAlong (X := fun _ => F2) (Function.Embedding.inr.trans Function.Embedding.inr)
      (sigmaTensor fun t => (R t).op (towerFault Ψ tc t) (j t))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The composite law is the Born rule of the joint branch operators on the clock**
(Gottesman `arXiv:1310.2984v3`, Section 2, lines 95–125: one circuit on one register, from the
all-zero state; Sections 6–7: the towers feed the engine). Let the branches `R t` realize the
outputs `outs t` of every tower of the menu, and let the engine program `P` prepare every name
outside the pair names before using it. Then the law `Spec.towerLawPF` is the sum, over the
samples `ω` of the noise and the adversary, the branches `b` and the records `r` of the engine
consistent with `b` and with the read-out `o`, of the Born probabilities `tr (J ρ₀ J†)` of the
joint operators `J = Spec.jointOp` on the qubits of the clock (the block register, the syndrome
ancillas and the qubits of all the towers), from `|0…0⟩`, over the joint branches `(j, m)` whose
records are the noisy records `ω.2` of the towers and `r` of the engine. Every tower runs and is
acted on by its branch operator; the engine, folded onto the clock, acts on the output qubits of
the towers of the branch and on the qubits of its cells. -/
theorem towerLawPF_eq_jointBorn (hR : ∀ t, (R t).Realizes (outs t))
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P)
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ)
    (flt : JointSampleOf (towerCircs Z) E.Cells E.Strategy → β → (E.labsJ → Bool) →
      E.Lab → Fault) (o : Out) :
    E.towerLawPF Z outs P hP ctl basb sel pick w κN flt o =
      ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
        w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β, ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = o then
            ∑ j : ∀ t, (R t).J, ∑ m : E.labsJ → Bool,
              if (∀ t, (R t).record (towerFault ω.1.1 ω.1.2.2 t) (j t) = fun l => ω.2 t l) ∧
                  (fun l : E.labsJ => ((rebase ((E.circJ (ctl b)).withProg P hP) fun l =>
                      (E.withFinal (basb b)).basis l.val).fold
                    (E.placeQ (X := towerCircs Z) fun c o => towerOutQ Z (pick b) ⟨c, o⟩)).qrecord
                    (fun l => flt ω b r l.val) m l) = r then
                (trace (E.jointOp Z R (ctl b) P hP (fun l => (E.withFinal (basb b)).basis l.val)
                    (pick b) ω.1.1 ω.1.2.2 (fun l => flt ω b r l.val) j m
                      * (Matrix.pureProj (Pi.single 0 1)) *
                  (E.jointOp Z R (ctl b) P hP (fun l => (E.withFinal (basb b)).basis l.val)
                    (pick b) ω.1.1 ω.1.2.2 (fun l => flt ω b r l.val) j m)ᴴ)).re
              else 0
          else 0 := by
  rw [E.towerLawPF_eq_placed Z outs R hR P hP hPF]
  refine Finset.sum_congr rfl fun ω _ => congrArg _ (Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun r _ => ?_)
  refine if_congr Iff.rfl ?_ rfl
  rw [towersState]
  refine (recDistI_outExt_sigmaTensor_branches ((rebase ((E.circJ (ctl b)).withProg P hP) fun l =>
      (E.withFinal (basb b)).basis l.val).fold
        (E.placeQ (X := towerCircs Z) fun c o => towerOutQ Z (pick b) ⟨c, o⟩))
    (Function.Embedding.inr.trans Function.Embedding.inr)
    (fun t => (R t).op (towerFault ω.1.1 ω.1.2.2 t))
    (fun t => univ.filter fun j => (R t).record (towerFault ω.1.1 ω.1.2.2 t) j = fun l => ω.2 t l)
    _ r).trans ?_
  have hS : Fintype.piFinset (fun t =>
      univ.filter fun j => (R t).record (towerFault ω.1.1 ω.1.2.2 t) j = fun l => ω.2 t l) =
      univ.filter fun j : ∀ t, (R t).J =>
        ∀ t, (R t).record (towerFault ω.1.1 ω.1.2.2 t) (j t) = fun l => ω.2 t l := by
    ext j
    simp [Fintype.mem_piFinset]
  rw [hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ⟨hj, h₁⟩ h₂
    · exact absurd h₂.2 h₁
    · rfl
  · refine (Finset.sum_eq_zero fun m _ => ?_).symm
    split_ifs with h
    · exact absurd h.1 hj
    · rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the composite is the Born rule of the joint branch operators on the clock**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7; Section 2, lines 95–125):
`Spec.towerLawPF_eq_jointBorn` for the law `Spec.towerLawM`, the engine `Spec.circJ` with its own
program and the cell faults the strategy of the sample chooses on the shifted record. -/
theorem towerLawM_eq_jointBorn (hR : ∀ t, (R t).Realizes (outs t))
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) (o : Out) :
    E.towerLawM Z outs ctl basb sel pick w κN o =
      ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
        w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β, ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2) = o then
            ∑ j : ∀ t, (R t).J, ∑ m : E.labsJ → Bool,
              if (∀ t, (R t).record (towerFault ω.1.1 ω.1.2.2 t) (j t) = fun l => ω.2 t l) ∧
                  (fun l : E.labsJ =>
                    ((rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val).fold
                      (E.placeQ (X := towerCircs Z) fun c o => towerOutQ Z (pick b) ⟨c, o⟩)).qrecord
                      (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                        (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2))) 0 l.val) m l) =
                    r then
                (trace (E.jointOp Z R (ctl b) E.circProgJ (List.Perm.refl _)
                    (fun l => (E.withFinal (basb b)).basis l.val) (pick b) ω.1.1 ω.1.2.2
                    (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                      (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2))) 0 l.val) j m *
                    (Matrix.pureProj (Pi.single 0 1)) *
                  (E.jointOp Z R (ctl b) E.circProgJ (List.Perm.refl _)
                    (fun l => (E.withFinal (basb b)).basis l.val) (pick b) ω.1.1 ω.1.2.2
                    (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                      (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2))) 0 l.val) j m)ᴴ)).re
              else 0
          else 0 :=
  E.towerLawPF_eq_jointBorn Z outs R hR E.circProgJ (List.Perm.refl _) E.prepFirst_circProgJ ctl
    basb sel pick w κN _ o

end Menu

end SingleShotBlocks.Phys.Spec
