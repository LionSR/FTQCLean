/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLawMenu
import FTQCLean.FT.Tower.CSSInputBranchOps

/-!
# The law of the composite as the Born rule of joint branch operators on one register

In Gottesman (`arXiv:1310.2984v3`, Section 2, lines 95–125; Section 6, lines 441–449) the
engine acts on the very qubits on which the towers leave their outputs: there is one circuit on
one register. The law of the composite, `Spec.towerLawPF`, instead feeds the outputs of the towers
of a branch to the engine with the pairs as inputs, `Spec.circJ`, as its input state
(`Spec.towerInM`: the tensor product of the outputs on the pair names, the other names in
`|0⟩`). This file places the engine on a register made of the qubits of the towers and of the
names of the engine, with the name of qubit `o` of pair `c` placed on the output qubit `outQ c o`
of a tower (`Spec.inPlaceEmb`), and shows that the Born-rule record distribution of the placed
engine on any state of that register is the term of `Spec.towerLawPF` on the reduced state of the
register on the placed pair qubits (`Spec.recDistI_relabel_inPlaceEmb`). The towers run on
disjoint qubits, so their joint state is the tensor product of their states; the product of
states of the towers whose partial traces are their outputs, fed to the placed engine, gives the
term of `Spec.towerLawPF` on `Spec.towerInM` scaled by the traces of the outputs of the towers not
used by the branch (`Spec.recDistI_relabel_outExt_sigmaTensor`).

If the output of every tower `t` is realized by branch operators
(`FTQCLean.Tower.OutCirc.Branches.Realizes`: the output at a record is the partial trace onto
the output qubits of the sum of `A_j ρ₀ A_j†` over the branches `j` with that record), the law of
the composite is the law of the placed engine on the product of the branch states
(`Spec.towerLawPF_eq_placed`; the traces of the unused outputs are real, so the real part of
their product is the product of the real parts), and so the Born rule, from `|0…0⟩` on the
register, of the joint branch operators `Spec.jointOp`: the Kraus operator of an outcome of the
placed engine after the tensor product of one branch operator per tower
(`Spec.towerLawPF_eq_jointBorn`, `Spec.towerLawM_eq_jointBorn`). The branches of the noisy circuit
of a tower realize its output state (`FTQCLean.Tower.OutCirc.realizes_ofCirc`); those of the slot
towers are in `FTQCLean/FT/Tower/SlotBranches.lean`, and the instance of the end theorem is
`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`.

## What is not obtained here

* The names of the engine other than the pair names are lifetimes of physical qubits
  (`Spec.Name`); they are kept as qubits of their own in the register, not folded back onto the
  qubits of the clock (`Spec.placeQ` does that folding, and it is not injective, since a cell
  qubit carries several lifetimes). The register is therefore the qubits of the towers and the
  lifetimes of the engine, not the physical register of the clock.
* There is one family of joint operators per branch `b` of the engine (its towers `pick b`, final
  bases `basb b` and controller `ctl b`), summed with the fixed-point filter that `sel` chooses
  `b` on the shifted record; there is no single adaptive circuit.
* The law stays a mixture over the fault data of the adversary (the sample `ω`, its kernel and the
  cell faults it chooses on the record); the frame shift `Spec.frameRecM` is a classical function
  of the joint record (classical computation is free, line 125).
* The towers (`FTQCLean.Tower.Frag`) and the engine (`CSSTower.Circuit`) are two circuit types,
  glued here as matrices; the faults of a tower enter through the flip of its record and its final
  error, not per time step; every tower runs, the ones not chosen on a branch included.

## Main definitions

* `SingleShotBlocks.Phys.Spec.inPlaceEmb`: the names of the engine placed on a register, the pair
  names on given qubits.
* `SingleShotBlocks.Phys.Spec.towerOutQ`: the output qubits of the towers of a branch.
* `SingleShotBlocks.Phys.Spec.towersState`, `SingleShotBlocks.Phys.Spec.jointOp`: the product of
  the branch states of the towers on the register, and the joint branch operators.

## Main statements

* `SingleShotBlocks.Phys.Spec.recDistI_relabel_inPlaceEmb`,
  `SingleShotBlocks.Phys.Spec.recDistI_relabel_outExt_sigmaTensor`.
* `SingleShotBlocks.Phys.Spec.towerLawPF_eq_placed`: the law of the composite is the law of the
  placed engine on the branch states of the towers.
* `SingleShotBlocks.Phys.Spec.towerLawPF_eq_jointBorn`,
  `SingleShotBlocks.Phys.Spec.towerLawM_eq_jointBorn`: the law of the composite is the Born rule
  of the joint branch operators.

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

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- A finite product of complex numbers with zero imaginary part has zero imaginary part. -/
theorem im_prod_eq_zero {α : Type} (s : Finset α) {f : α → ℂ} (hf : ∀ a ∈ s, (f a).im = 0) :
    (∏ a ∈ s, f a).im = 0 :=
  Finset.prod_induction f (fun z : ℂ => z.im = 0)
    (fun a b ha hb => by rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero])
    Complex.one_im hf

variable (R : ∀ t, (Z t).out.Branches)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The state of the register of the towers and the engine**: the tensor product over all the
towers `t` of the menu of the states of their branches (`OutCirc.Branches.state`) with faults on
`Ψ` at their noisy records `s' t`, on the qubits of the towers, the names of the engine in
`|0⟩`. -/
noncomputable def towersState (Ψ : Finset (JointLoc (towerCircs Z) E.Cells))
    (tc : TowerChoice (towerCircs Z)) (s' : TowerRec (towerCircs Z)) :
    Matrix ((Σ t, (Z t).out.circ.Q) ⊕ E.Name → F2) ((Σ t, (Z t).out.circ.Q) ⊕ E.Name → F2) ℂ :=
  outExt (Function.Embedding.inl : _ ↪ _ ⊕ E.Name)
    (sigmaTensor fun t => (R t).state (towerFault Ψ tc t) (s' t))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The composite law with the engine placed on the register of the towers** (Gottesman
`arXiv:1310.2984v3`, Section 2, lines 95–125: one circuit on one register; Sections 6–7): let the
branches `R t` realize the outputs `outs t` of every tower of the menu. For an engine program `P`
that prepares every name outside the pair names before using it, the law `Spec.towerLawPF` is
the same sum over the samples `ω`, the branches `b` and the consistent records `r` of the Born
probabilities of the engine of branch `b` placed with the pair names on the output qubits of the
towers `pick b c` (`Spec.inPlaceEmb`), on the state `Spec.towersState` of the register in which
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
                (E.withFinal (basb b)).basis l.val).relabel (E.inPlaceEmb (towerOutQ Z (pick b))))
              (E.towersState Z R ω.1.1 ω.1.2.2 ω.2) (fun l => flt ω b r l.val) r
          else 0 := by
  unfold towerLawPF
  refine Finset.sum_congr rfl fun ω _ => congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · refine Eq.symm ((E.recDistI_relabel_outExt_sigmaTensor Z outs (ctl b) P hP hPF _ (pick b)
      ω.1.1 ω.1.2.2 ω.2 (fun t => (R t).state (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t))
      (fun t => (hR t _ _).symm) _ r).trans ?_)
    exact recDistI_smul_of_im _ (im_prod_eq_zero _ fun t _ => (R t).im_trace_eq_zero (hR t) _ _)
      _ _ _
  · rw [mul_zero]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The joint branch operator** of the towers of the menu and the engine on one register: with
the faults `Ψ`, `tc` at the towers and `F` at the engine, for the branches `j t` of the towers
(`OutCirc.Branches.op`) and the branch `m` of the engine with the pairs as inputs, its program
`P`, the read-out `rdo` and the final bases `bas`, the Kraus operator of the branch `m` of the
engine placed with the pair names on the output qubits of the towers `π c` (`Spec.inPlaceEmb`)
times the tensor product of the branch operators of all the towers on their qubits. -/
noncomputable def jointOp {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P) (bas : E.labsJ → Bool)
    (π : Fin (Nt + Ni) ↪ Fin N) (Ψ : Finset (JointLoc (towerCircs Z) E.Cells))
    (tc : TowerChoice (towerCircs Z)) (F : E.labsJ → Fault) (j : ∀ t, (R t).J)
    (m : E.labsJ → Bool) :
    Matrix ((Σ t, (Z t).out.circ.Q) ⊕ E.Name → F2) ((Σ t, (Z t).out.circ.Q) ⊕ E.Name → F2) ℂ :=
  ((rebase ((E.circJ rdo).withProg P hP) bas).relabel (E.inPlaceEmb (towerOutQ Z π))).krausOf F m *
    ManyBody.placeAlong (X := fun _ => F2) Function.Embedding.inl
      (sigmaTensor fun t => (R t).op (towerFault Ψ tc t) (j t))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The composite law is the Born rule of the joint branch operators on one register**
(Gottesman `arXiv:1310.2984v3`, Section 2, lines 95–125: one circuit on one register, from the
all-zero state; Sections 6–7: the towers feed the engine). Let the branches `R t` realize the
outputs `outs t` of every tower of the menu, and let the engine program `P` prepare every name
outside the pair names before using it. Then the law `Spec.towerLawPF` is the sum, over the
samples `ω` of the noise and the adversary, the branches `b` and the records `r` of the engine
consistent with `b` and with the read-out `o`, of the Born probabilities `tr (J ρ₀ J†)` of the
joint operators `J = Spec.jointOp` on the register of the qubits of all the towers and the names
of the engine, from `|0…0⟩`, over the joint branches `(j, m)` whose records are the noisy records
`ω.2` of the towers and `r` of the engine. Every tower runs and is acted on by its branch
operator; the engine acts on the output qubits of the towers of the branch. -/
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
                      (E.withFinal (basb b)).basis l.val).relabel
                    (E.inPlaceEmb (towerOutQ Z (pick b)))).qrecord
                    (fun l => flt ω b r l.val) m l) = r then
                (trace (E.jointOp Z R (ctl b) P hP (fun l => (E.withFinal (basb b)).basis l.val)
                    (pick b) ω.1.1 ω.1.2.2 (fun l => flt ω b r l.val) j m * Frag.ρ₀ *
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
      (E.withFinal (basb b)).basis l.val).relabel (E.inPlaceEmb (towerOutQ Z (pick b))))
    Function.Embedding.inl (fun t => (R t).op (towerFault ω.1.1 ω.1.2.2 t))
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
/-- **The law of the composite is the Born rule of the joint branch operators on one register**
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
                    ((rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val).relabel
                      (E.inPlaceEmb (towerOutQ Z (pick b)))).qrecord
                      (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                        (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2))) 0 l.val) m l) =
                    r then
                (trace (E.jointOp Z R (ctl b) E.circProgJ (List.Perm.refl _)
                    (fun l => (E.withFinal (basb b)).basis l.val) (pick b) ω.1.1 ω.1.2.2
                    (fun l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val
                      (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) ω.2))) 0 l.val) j m *
                    Frag.ρ₀ *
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
