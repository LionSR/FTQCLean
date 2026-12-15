/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLawMenu
import FTQCLean.FT.Tower.CSSInputRelabel
import FTQCLean.FT.Tower.SigmaTensorOutTrace

/-!
# The engine placed on the output qubits of the towers of a branch

In Gottesman (`arXiv:1310.2984v3`, Section 2, lines 95–125; Section 6, lines 441–449) the
engine acts on the very qubits on which the towers leave their outputs: there is one circuit on
one register. The law of the composite, `Spec.towerLawPF`, instead feeds the outputs of the towers
of a branch to the engine with the pairs as inputs, `Spec.circJ`, as its input state
(`Spec.towerInM`: the tensor product of the outputs on the pair names, the other names in
`|0⟩`). This file places the engine on a register made of the qubits of the towers and of the
names of the engine, with the name of qubit `o` of pair `c` placed on the output qubit `outQ c o`
of a tower (`Spec.inPlaceEmb`), and shows that the Born-rule record distribution of the placed
engine on any state of that register is the term of `Spec.towerLawPF` on the reduced state of the
register on the placed pair qubits (`Spec.recDistI_relabel_inPlaceEmb`). For the towers of a
branch `π` of a menu `Z` (`Spec.towerOutQ`), a state of the register whose reduced state on
their output qubits is the tensor product of their outputs gives exactly the term of
`Spec.towerLawPF` (`Spec.recDistI_towerInM_eq_relabel`).

The towers run on disjoint qubits, so their joint state is the tensor product of their states.
If every tower `t` leaves on all its qubits a state whose partial trace onto its output qubits is
its output `outs t`, the product of these states on the qubits of the towers, with the other
names of the engine in `|0⟩`, fed to the placed engine gives the term of `Spec.towerLawPF` on the
input `Spec.towerInM` scaled by the traces of the outputs of the towers not used by the branch
(`Spec.recDistI_relabel_outExt_sigmaTensor`, from `CSSInput.outTrace_sigmaMap_sigmaTensor`). For
towers whose outputs are the output states of their circuits (`OutCirc.towerOut`), these states
are the states of the circuits at their noisy records (`OutCirc.branchState`,
`Spec.recDistI_relabel_branchState`).

## What is not obtained here

* The names of the engine other than the pair names are lifetimes of physical qubits
  (`Spec.Name`); they are kept as qubits of their own in the register, not folded back onto the
  qubits of the clock (`Spec.placeQ` does that folding, and it is not injective, since a cell
  qubit carries several lifetimes). The register is therefore the qubits of the towers and the
  lifetimes of the engine, not the physical register of the clock.
* The outputs of the slot towers (`FTQCLean.Tower.slotMeasuredRaw`,
  `FTQCLean.Tower.magicDelivered`) are not written here as
  partial traces of states of their circuits; the hypothesis of
  `Spec.recDistI_relabel_outExt_sigmaTensor` is discharged only for outputs `OutCirc.towerOut`.
* The scalar is the product of the complex traces; `Spec.towerLawPF` carries the real part of
  that product. The assembly of `Spec.towerLawPF` as the Born law of one circuit (the sum over
  branches and records, the frame shift `Spec.frameRecP`, the tower records) is not done here.

## Main definitions

* `FTQCLean.Tower.OutCirc.branchState`: the state of a faulted circuit at a noisy record, on all
  its qubits.
* `SingleShotBlocks.Phys.Spec.inPlaceEmb`: the names of the engine placed on a register, the pair
  names on given qubits.
* `SingleShotBlocks.Phys.Spec.towerOutQ`: the output qubits of the towers of a branch.

## Main statements

* `SingleShotBlocks.Phys.Spec.recDistI_relabel_inPlaceEmb`.
* `SingleShotBlocks.Phys.Spec.recDistI_towerInM_eq_relabel`.
* `SingleShotBlocks.Phys.Spec.recDistI_relabel_outExt_sigmaTensor`,
  `SingleShotBlocks.Phys.Spec.recDistI_relabel_branchState`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 2, lines 95–125, and
Sections 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace FTQCLean.Tower.OutCirc

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)

open FTQCLean.Semantics in
/-- **The state of the faulted circuit at a noisy record**, on all its qubits: the sum of the
unnormalized states `K ρ₀ K†` of the branches of the noisy circuit with faults `F` whose
measurement record is `s'`. Its partial trace onto the output qubits is `OutCirc.towerOut`. -/
noncomputable def branchState (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    Matrix (X.circ.Q → F2) (X.circ.Q → F2) ℂ :=
  ∑ p with X.circ.frag.locRecord
      (FlatCircuit.rawFaultedReadout X.circ.frag.flat (X.circ.frag.stepFault F) p) = s',
    (FlatCircuit.toFaultedQICCircuit X.circ.frag.flat (X.circ.frag.stepFault F)).kraus
        StabGate.ev p * Frag.ρ₀ *
      ((FlatCircuit.toFaultedQICCircuit X.circ.frag.flat (X.circ.frag.stepFault F)).kraus
        StabGate.ev p)ᴴ

omit [DecidableEq O] in
/-- The output of the faulted circuit is the partial trace of its state onto the output
qubits. -/
theorem outTrace_branchState (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    outTrace X.out (X.branchState F s') = X.towerOut F s' :=
  rfl

end FTQCLean.Tower.OutCirc

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF

section Generic

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {R₀ : Type}

/-- **The names of the engine placed on a register**: the name of qubit `o` of pair `c` on the
qubit `outQ ⟨c, o⟩` of `R₀`, every other name on a qubit of its own. -/
noncomputable def inPlaceEmb (outQ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) ↪ R₀) : E.Name ↪ R₀ ⊕ E.Name :=
  ⟨Function.extend E.pairIn (fun p => .inl (outQ p)) .inr, by
    intro n n' h
    by_cases hn : ∃ p, E.pairIn p = n <;> by_cases hn' : ∃ p, E.pairIn p = n'
    · obtain ⟨p, rfl⟩ := hn
      obtain ⟨p', rfl⟩ := hn'
      simp only [E.pairIn.injective.extend_apply] at h
      rw [outQ.injective (Sum.inl_injective h)]
    · obtain ⟨p, rfl⟩ := hn
      rw [E.pairIn.injective.extend_apply, Function.extend_apply' _ _ _ hn'] at h
      exact absurd h Sum.inl_ne_inr
    · obtain ⟨p', rfl⟩ := hn'
      rw [E.pairIn.injective.extend_apply, Function.extend_apply' _ _ _ hn] at h
      exact absurd h Sum.inr_ne_inl
    · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn'] at h
      exact Sum.inr_injective h⟩

omit [Fintype CX] [Fintype CZ] in
/-- The pair names, placed: `E.pairIn` followed by `E.inPlaceEmb outQ` is `outQ` into the first
summand of the register. -/
theorem pairIn_trans_inPlaceEmb (outQ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) ↪ R₀) :
    E.pairIn.trans (E.inPlaceEmb outQ) = outQ.trans Function.Embedding.inl := by
  ext p
  rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply]
  exact E.pairIn.injective.extend_apply (fun p => (Sum.inl (outQ p) : R₀ ⊕ E.Name)) Sum.inr p

variable [Fintype R₀] [DecidableEq R₀]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The placed engine on a state of the register** (Gottesman `arXiv:1310.2984v3`, Section 2,
lines 95–125: one circuit on one register): for an engine program `P` that prepares every name
outside the pair names before using it, the Born-rule record distribution of the engine placed
along `E.inPlaceEmb outQ` on a state `τ` of the register is that of the engine with the pairs as
inputs on the reduced state of `τ` on the placed pair qubits, the other names in `|0⟩`. -/
theorem recDistI_relabel_inPlaceEmb {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P) (bas : E.labsJ → Bool)
    (outQ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) ↪ R₀) (τ : Matrix (R₀ ⊕ E.Name → F2) (R₀ ⊕ E.Name → F2) ℂ)
    (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    recDistI ((rebase ((E.circJ rdo).withProg P hP) bas).relabel (E.inPlaceEmb outQ)) τ F r =
      recDistI (rebase ((E.circJ rdo).withProg P hP) bas)
        (outExt E.pairIn (outTrace (outQ.trans Function.Embedding.inl) τ)) F r := by
  rw [← pairIn_trans_inPlaceEmb E outQ]
  exact recDistI_relabel_eq_outExt (rebase ((E.circJ rdo).withProg P hP) bas)
    (E.inPlaceEmb outQ) E.pairIn hPF τ F r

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

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The term of the composite law is the placed engine** (Gottesman `arXiv:1310.2984v3`,
Section 2, lines 95–125; Sections 6–7): let `τ` be a state of the register of the qubits of the
towers of the menu `Z` and the names of the engine whose reduced state on the output qubits of the
towers `π c` of a branch is the tensor product of their outputs `outs (π c)`, with faults on `Ψ`
at the noisy records `s'`. Then the Born-rule record distribution of the engine with the pairs as
inputs on `Spec.towerInM`, the term of `Spec.towerLawPF`, is that of the engine placed on `τ`
with the pair names on the output qubits of these towers. -/
theorem recDistI_towerInM_eq_relabel {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P) (bas : E.labsJ → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s' : TowerRec (towerCircs Z))
    (τ : Matrix ((Σ t, (Z t).out.circ.Q) ⊕ E.Name → F2) ((Σ t, (Z t).out.circ.Q) ⊕ E.Name → F2) ℂ)
    (hτ : outTrace ((towerOutQ Z π).trans Function.Embedding.inl) τ =
      sigmaTensor fun c => outs (π c) (towerFault Ψ tc (π c)) (s' (π c)))
    (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    recDistI (rebase ((E.circJ rdo).withProg P hP) bas) (E.towerInM Z outs π Ψ tc s') F r =
      recDistI ((rebase ((E.circJ rdo).withProg P hP) bas).relabel
        (E.inPlaceEmb (towerOutQ Z π))) τ F r := by
  rw [recDistI_relabel_inPlaceEmb E rdo P hP hPF bas (towerOutQ Z π) τ F r, hτ]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The placed engine on the product state of the towers** (Gottesman `arXiv:1310.2984v3`,
Section 2, lines 95–125; Sections 6–7): let every tower `t` of the menu `Z` leave a state `ρT t`
on all its qubits whose partial trace onto its output qubits is its output `outs t` (with faults
on `Ψ`, at the noisy record `s' t`). On the register of the qubits of all the towers in the
product state `⊗_t ρT t` and the other names of the engine in `|0⟩`, the Born-rule record
distribution of the engine placed with the pair names on the output qubits of the towers `π c`
of a branch is that of the engine with the pairs as inputs on `Spec.towerInM`, scaled by the
product of the traces of the outputs of the towers not used by the branch. -/
theorem recDistI_relabel_outExt_sigmaTensor {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P) (bas : E.labsJ → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s' : TowerRec (towerCircs Z))
    (ρT : ∀ t, Matrix ((Z t).out.circ.Q → F2) ((Z t).out.circ.Q → F2) ℂ)
    (hρ : ∀ t, outTrace (Z t).out.out (ρT t) = outs t (towerFault Ψ tc t) (s' t))
    (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    recDistI ((rebase ((E.circJ rdo).withProg P hP) bas).relabel
        (E.inPlaceEmb (towerOutQ Z π)))
        (outExt (Function.Embedding.inl : _ ↪ _ ⊕ E.Name) (sigmaTensor ρT)) F r =
      recDistI (rebase ((E.circJ rdo).withProg P hP) bas)
        ((∏ t ∈ (univ.map π)ᶜ, (outs t (towerFault Ψ tc t) (s' t)).trace) •
          E.towerInM Z outs π Ψ tc s') F r := by
  have key : outTrace ((towerOutQ Z π).trans Function.Embedding.inl)
      (outExt (Function.Embedding.inl : _ ↪ _ ⊕ E.Name) (sigmaTensor ρT)) =
      (∏ t ∈ (univ.map π)ᶜ, (outs t (towerFault Ψ tc t) (s' t)).trace) •
        sigmaTensor fun c => outs (π c) (towerFault Ψ tc (π c)) (s' (π c)) := by
    rw [Noiseless.outTrace_trans, outTrace_outExt, towerOutQ, outTrace_sigmaMap_sigmaTensor]
    simp only [hρ, ← Noiseless.trace_outTrace (Z _).out.out (ρT _)]
  rw [recDistI_relabel_inPlaceEmb E rdo P hP hPF bas (towerOutQ Z π) _ F r, key, towerInM]
  exact congrArg (fun σ => recDistI (rebase ((E.circJ rdo).withProg P hP) bas) σ F r)
    (outExt_smul E.pairIn _ _)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The placed engine on the product of the branch states of the towers** (Gottesman
`arXiv:1310.2984v3`, Section 2, lines 95–125; Sections 6–7): for towers whose outputs are the
output states of their circuits (`OutCirc.towerOut`), the product of the states of the towers on
all their qubits at their noisy records (`OutCirc.branchState`), with the other names of the
engine in `|0⟩`, fed to the placed engine gives the term of `Spec.towerLawPF` on these outputs,
scaled by the product of the traces of the outputs of the towers not used by the branch. -/
theorem recDistI_relabel_branchState {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (hPF : PrepFirst (Set.range E.pairIn) P) (bas : E.labsJ → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s' : TowerRec (towerCircs Z)) (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    recDistI ((rebase ((E.circJ rdo).withProg P hP) bas).relabel
        (E.inPlaceEmb (towerOutQ Z π)))
        (outExt (Function.Embedding.inl : _ ↪ _ ⊕ E.Name)
          (sigmaTensor fun t => (Z t).out.branchState (towerFault Ψ tc t) (s' t))) F r =
      recDistI (rebase ((E.circJ rdo).withProg P hP) bas)
        ((∏ t ∈ (univ.map π)ᶜ, ((Z t).out.towerOut (towerFault Ψ tc t) (s' t)).trace) •
          E.towerInM Z (fun t => (Z t).out.towerOut) π Ψ tc s') F r :=
  E.recDistI_relabel_outExt_sigmaTensor Z (fun t => (Z t).out.towerOut) rdo P hP hPF bas π Ψ tc
    s' _ (fun t => (Z t).out.outTrace_branchState _ _) F r

end Menu

end SingleShotBlocks.Phys.Spec
