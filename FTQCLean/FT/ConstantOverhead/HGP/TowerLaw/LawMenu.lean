/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.AdaptivePair
import FTQCLean.FT.ConstantOverhead.SingleShot.PairDelivers

/-!
# The law of the engine fed by a menu of towers with adaptively chosen branches

In Gottesman's protocol (`arXiv:1310.2984v3`, Theorem 1 and Sections 6–7) the ancilla pairs of
the teleported gates and the initial pairs are the outputs of towers, which run under the same
noise as the engine, and the correction after a logical Bell measurement may choose which tower
feeds a later pair (§6, l.441). This file defines the law of that composite experiment and proves
that it is the intermediate law `Spec.physAdaptLawM` of the engine on the delivered pair states
conjugated by the residual errors of the towers.

The composite is the following. Every tower `t` of a menu `Z` runs with its faults on the fault
set and leaves, at its noisy record `s' t`, an unnormalized output state `outs t F (s' t)`, whose
trace is the probability of that record. In branch `b` the pair of slot `c` of the engine is the
output of tower `pick b c`; the outputs of the other towers are traced out. The engine with the
pairs as inputs runs on the tensor product of the outputs of the branch (`Spec.towerInM`), with
the final bases of the branch, and the controller of the branch reads the record shifted by the
Pauli frames of the towers of the branch, read from their noisy records (`Spec.frameRecM`). The
branch must be consistent: it is the branch `sel` chooses on the shifted record that it reads.
The input `Spec.towerInM` is a formula in the outputs; when the outputs are partial traces of the
states of branch operators of the towers, the same law is the Born rule of joint branch operators
on the qubits of the clock, the engine folded onto them (`Spec.towerLawM_eq_jointBorn`, in
`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/InPlace.lean`).

The adversary sees the fault set and the noisy records of the towers, and chooses the Pauli faults
of the towers and a causal strategy of the cell faults (`Spec.Strategy`). On a record of the
engine, the cell faults are those the strategy chooses on the record as the controller of the
branch reads it, shifted by the frames of the towers; the shift is a constant of the branch and
of the noisy records, so the fault at a counted location depends on the outcomes of the engine in
strictly earlier rounds only. The law of the composite (`Spec.towerLawM`) sums, over the samples
of the noise, the noisy records and the consistent pairs of a record and a branch, the Born
probabilities of the engine.

The towers enter only through the form of their outputs: tower `t` delivers the state `ρY t` with
its tracking rule and its residual (`FTQCLean.Tower.PairTower.Delivers`). The proof reindexes the
noisy records by the ideal ones (`Spec.recFlip`), reads every used output as the probability of its
ideal record times its state with the frame and the residual error, cancels the frame against the
record shift record by record (`CSSInput.recDistI_outExt_shift`), and reads every unused output as
the probability of its ideal record. At the read-outs `o` only the branch `χ o` contributes, on both
sides (`Spec.adaptLawG_eq`).

The Steane towers of the protocol, one per pair, form the menu of one branch; with fixed cell
faults (`Spec.constKernel`) the composite is `Spec.towerLaw`, and its identity with the
intermediate law `Spec.physLawIn` is the case of one branch (`Spec.towerLaw_eq_physLawIn`).

## Main definitions

* `SingleShotBlocks.Phys.Spec.towerInM`: the tensor product of the outputs of the towers of a
  branch, on the pair inputs of `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.frameRecP`, `Spec.towerLawPF`, `Spec.towerLawP`: the record shift
  of the Pauli frames of the towers of a branch, the law of the composite for a given assignment
  of faults to the labels of the engine, and the law of the composite, for the engine with its
  program read in a given order `P` (a permutation of `Spec.circProgJ`).
* `SingleShotBlocks.Phys.Spec.frameRecM`, `Spec.towerLawM`: the same for the program of
  `Spec.circJ` itself; the law of the composite.
* `SingleShotBlocks.Phys.Spec.towerLaw`: the law of the composite fed by the Steane towers of the
  pairs, with fixed cell faults.

## Main statements

* `SingleShotBlocks.Phys.Spec.sum_recDistI_towerInM_of_coef`: on one sample and one branch, the
  Born law of the engine on outputs whose coefficients are those of matrices `R k` shifted by the
  frames, times scalars `c k`, read with the frame shift, is the product of the scalars times the
  Born law on the tensor product of the `R k`.
* `SingleShotBlocks.Phys.Spec.sum_recDistI_towerInM`: on one sample and one branch, the Born law
  of the engine on the delivered outputs, read with the frame shift, is the probability of the
  ideal records times the Born law on the delivered states conjugated by the residual errors.
* `SingleShotBlocks.Phys.Spec.towerLawM_eq_mixture`: for any controllers of the branches, the law
  of the composite is the mixture over the samples of the law with adaptively chosen branches on
  the delivered states conjugated by the residual errors.
* `SingleShotBlocks.Phys.Spec.towerLawM_eq_physAdaptLawM`: with the controllers of the branches
  `Spec.branchCtrl`, the law of the composite is the intermediate law `Spec.physAdaptLawM`.
* `SingleShotBlocks.Phys.Spec.existsUnique_branch_shift`: when the branch is the history of
  frames chosen by causal frame maps and the towers are chosen causally, exactly one branch is
  consistent with each record, so the composite runs one branch on each record.
* `SingleShotBlocks.Phys.Spec.towerLaw_eq_physLawIn`: the law of the composite fed by the Steane
  towers is the intermediate law `Spec.physLawIn`, when every tower prepares its pair state.

The adversary's kernel `κN` of the composite reads the noisy records; the intermediate law then
has the kernel `κN` read at the noisy records of the ideal records and of the adversary's own
tower faults. A kernel that does not read the records gives the same kernel on both sides.
The kernel formulation generalises the source's model of one law of faults on all locations
(§2, lines 95–125): one joint law is the instance with a kernel blind to the records and
strategies that do not read the record (`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Joint.lean`).

**Scope restriction:** as in `FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Law.lean` and
`FTQCLean/FT/ConstantOverhead/HGP/AdaptiveTower.lean` (`docs/paper-gaps/gottesman_unencoding.tex`,
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`). In addition, every tower of the menu
runs in every branch, the unused outputs being discarded, and the states delivered by the towers
unused in some branch have trace `1`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι))
  (outs : ∀ t, ((Z t).out.circ.Loc → Symp (Z t).out.circ.Q F2) → ((Z t).out.circ.Loc → F2) →
    Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

/-! ### The composite -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The inputs of the engine from the towers of a branch**: the tensor product over the pair
slots `c` of the output `outs (π c)` of tower `π c` of the menu, with its faults on the fault set
`Ψ` (the adversary's Pauli choices `tc`) at its noisy record `s' (π c)`, on the pair inputs of
`Spec.circJ`, the other qubits in `|0⟩`. -/
noncomputable def towerInM (π : Fin (Nt + Ni) ↪ Fin N)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s' : TowerRec (towerCircs Z)) : Matrix (E.Name → F2) (E.Name → F2) ℂ :=
  outExt E.pairIn (sigmaTensor fun c => outs (π c) (towerFault Ψ tc (π c)) (s' (π c)))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The record shift of the Pauli frames of the towers of a branch, for an engine program `P`**:
the record, on all labels, of the engine with the pairs as inputs, its program `Spec.circProgJ`
read in the order `P`, and the final bases `bas`, run without faults and tape from the point of
the frames `fr (s' (π c))` of the towers `π c` of the menu at their noisy records. A Pauli
operator on the input of a CSS circuit shifts its record by this amount
(`CSSInput.recDistI_pmat_conj`); the controller of the branch reads the record plus this
shift. -/
noncomputable def frameRecP (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    (bas : Fin B → Bool) (π : Fin (Nt + Ni) ↪ Fin N) (s' : TowerRec (towerCircs Z)) :
    E.Lab → Bool :=
  CSSLine.ext (grecord
    (rebase ((E.circJ fun _ => ()).withProg P hP) fun l => (E.withFinal bas).basis l.val)
    (Function.extend E.pairIn (fun p => ofF (Symp.x ((Z (π p.1)).fr (s' (π p.1)))) p.2) 0)
    (Function.extend E.pairIn (fun p => ofF (Symp.z ((Z (π p.1)).fr (s' (π p.1)))) p.2) 0)
    0 0)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The record shift of the Pauli frames of the towers of a branch**: `Spec.frameRecP` for the
program `Spec.circProgJ` of `Spec.circJ` itself. -/
noncomputable def frameRecM (bas : Fin B → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (s' : TowerRec (towerCircs Z)) : E.Lab → Bool :=
  E.frameRecP Z E.circProgJ (List.Perm.refl _) bas π s'

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by a menu of towers with adaptively chosen branches, for an
engine program `P` and a fault assignment `flt`** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
§§6–7, l.441; §2, l.95–125): the sum, over the fault sets `Ψ` of law `w`, the adversary's choices
of weight `κN Ψ s'` (a causal strategy `S` of the cell faults and Pauli faults `tc` at the tower
locations) and the noisy records `s'` of the towers (the last coordinate of the sample `ω`), of
the following. For every branch `b`, the outputs of the towers not used by `b` are traced out,
and for every record `r` of the engine with the pairs as inputs, its program read in the order
`P`, on the outputs of the towers `pick b c` (`Spec.towerInM`) with the final bases `basb b`,
read by the controller `ctl b` with the shift of the frames of these towers (`Spec.frameRecP`),
the Born probability of `r` with the faults `flt ω b r` on the labels of the engine counts when
`b` is the branch `sel` chooses on the shifted record and the controller reads `o`. The law of the
composite is the instance `Spec.towerLawP` at the faults the strategy chooses; other assignments
differ from it at the initial preparations only (`Spec.towerLawPF_eq_towerLawP`). -/
noncomputable def towerLawPF (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ)
    (flt : JointSampleOf (towerCircs Z) E.Cells E.Strategy → β → (E.labsJ → Bool) →
      E.Lab → Fault) (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
    w ω.1.1 * κN ω.1.1 ω.2 ω.1.2 * ∑ b : β,
      (∏ t ∈ (univ.map (pick b))ᶜ, (outs t (towerFault ω.1.1 ω.1.2.2 t) (ω.2 t)).trace).re *
        ∑ r : E.labsJ → Bool,
          if sel (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = b ∧
              ctl b (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2) = o then
            recDistI ((rebase ((E.circJ (ctl b)).withProg P hP)) fun l =>
                (E.withFinal (basb b)).basis l.val)
              (E.towerInM Z outs (pick b) ω.1.1 ω.1.2.2 ω.2) (fun l => flt ω b r l.val) r
          else 0

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by a menu of towers with adaptively chosen branches, for an
engine program `P`** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§6–7, l.441; §2,
l.95–125): `Spec.towerLawPF` with the cell faults on the record `r` those the strategy `S` of the
sample chooses on the shifted record, and no fault at the other labels (`Spec.faultOf`). The
adversary thus sees the fault set, the noisy records of the towers and the outcomes of the engine
in strictly earlier rounds, and never the quantum state. -/
noncomputable def towerLawP (P : List (E.labsJ × CSSTower.Op E.Name)) (hP : E.circProgJ.Perm P)
    {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) (o : Out) : ℝ :=
  E.towerLawPF Z outs P hP ctl basb sel pick w κN (fun ω b r => E.faultOf (E.cellFault ω.1.1
    (ω.1.2.1.val (CSSLine.ext r + E.frameRecP Z P hP (basb b) (pick b) ω.2))) 0) o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by a menu of towers with adaptively chosen branches** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§6–7, l.441; §2, l.95–125): `Spec.towerLawP` for the program
`Spec.circProgJ` of the engine `Spec.circJ` itself. -/
noncomputable def towerLawM {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) (o : Out) : ℝ :=
  E.towerLawP Z outs E.circProgJ (List.Perm.refl _) ctl basb sel pick w κN o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- `Spec.frameRecP` at the program `Spec.circProgJ` of `Spec.circJ` is `Spec.frameRecM`. -/
theorem frameRecP_circProgJ : E.frameRecP Z E.circProgJ (List.Perm.refl _) = E.frameRecM Z :=
  rfl

/-- `Spec.circJ` with its own program `Spec.circProgJ` is `Spec.circJ`: the law `Spec.towerLawP`
at `Spec.circProgJ` unfolds to the engine `Spec.circJ`. -/
theorem circJ_withProg_circProgJ {Out : Type} (rdo : (E.Lab → Bool) → Out) :
    (E.circJ rdo).withProg E.circProgJ (List.Perm.refl _) = E.circJ rdo :=
  rfl

/-! ### One branch -/

variable (ρY : Fin N → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine on outputs of the towers of a branch with given coefficients, on one sample**
(Gottesman `arXiv:1310.2984v3`, Sections 6–7): let the output of each tower `π k` of the branch,
with faults on `Ψ` at the noisy records `s'`, have the phase-point coefficients of a matrix `R k`
shifted by the bits of the frame of the tower at its noisy record, times a scalar `c k`. Then the
Born law of the engine with the final bases `bas` on these outputs, read by `rdo` with the shift
of the frames of these towers and with the faults `F` chosen on the shifted record, is the product
of the scalars `c k` times the Born law of the engine on the tensor product of the matrices `R k`,
with the faults `F` chosen on the record. -/
theorem sum_recDistI_towerInM_of_coef {Out : Type} [DecidableEq Out]
    (rdo : (E.Lab → Bool) → Out) (bas : Fin B → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s' : TowerRec (towerCircs Z)) (c : Fin (Nt + Ni) → ℝ)
    (R : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hc : ∀ k a b, ppCoef (outs (π k) (towerFault Ψ tc (π k)) (s' (π k))) a b = (c k : ℂ) *
      ppCoef (R k) (a + ofF (Symp.x ((Z (π k)).fr (s' (π k)))))
        (b + ofF (Symp.z ((Z (π k)).fr (s' (π k))))))
    (F : (E.Lab → Bool) → E.labsJ → Fault) (o : Out) :
    ∑ r : E.labsJ → Bool,
        (if rdo (CSSLine.ext r + E.frameRecM Z bas π s') = o then
          recDistI (rebase (E.circJ rdo) fun l => (E.withFinal bas).basis l.val)
            (E.towerInM Z outs π Ψ tc s') (F (CSSLine.ext r + E.frameRecM Z bas π s')) r
        else 0) =
      (∏ k, c k) *
        ∑ r : E.labsJ → Bool,
          if (rebase (E.circJ rdo) fun l => (E.withFinal bas).basis l.val).readout r = o then
            recDistI (rebase (E.circJ rdo) fun l => (E.withFinal bas).basis l.val)
              (outExt E.pairIn (sigmaTensor R)) (F (CSSLine.ext r)) r
          else 0 := by
  set bs : E.labsJ → Bool := fun l => (E.withFinal bas).basis l.val with hbs
  set wfX : (Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) → Bool := fun p =>
    ofF (Symp.x ((Z (π p.1)).fr (s' (π p.1)))) p.2 with hwfX
  set wfZ : (Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) → Bool := fun p =>
    ofF (Symp.z ((Z (π p.1)).fr (s' (π p.1)))) p.2 with hwfZ
  set gJ : E.labsJ → Bool := grecord (rebase (E.circJ rdo) bs) (Function.extend E.pairIn wfX 0)
    (Function.extend E.pairIn wfZ 0) 0 0 with hgJ
  set P := ∏ k, c k with hP
  -- the coefficients of the outputs of the towers
  have hcoef : ∀ a b, ppCoef (sigmaTensor fun k =>
      outs (π k) (towerFault Ψ tc (π k)) (s' (π k))) a b =
      P * ppCoef (sigmaTensor R) (a + wfX) (b + wfZ) := by
    intro a b
    rw [ppCoef_sigmaTensor, ppCoef_sigmaTensor, hP, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hc k _ _
  -- the record distribution at one record, for any faults
  have hrec : ∀ (G : E.labsJ → Fault) (r : E.labsJ → Bool),
      recDistI (rebase (E.circJ rdo) bs) (E.towerInM Z outs π Ψ tc s') G (r + gJ) =
        P * recDistI (rebase (E.circJ rdo) bs) (outExt E.pairIn (sigmaTensor R)) G r := by
    intro G r
    refine (recDistI_outExt_shift (rebase (E.circJ rdo) bs) E.pairIn E.prepFirst_circProgJ _
      (sigmaTensor R) _ wfX wfZ hcoef G (r + gJ)).trans ?_
    exact congrArg
      (fun r' => P * recDistI (rebase (E.circJ rdo) bs) (outExt E.pairIn (sigmaTensor R)) G r')
      (add_add_cancel_bool r gJ)
  have hr : ∀ r : E.labsJ → Bool,
      (if rdo (CSSLine.ext (r + gJ) + E.frameRecM Z bas π s') = o then
        recDistI (rebase (E.circJ rdo) bs) (E.towerInM Z outs π Ψ tc s')
          (F (CSSLine.ext (r + gJ) + E.frameRecM Z bas π s')) (r + gJ) else 0) =
      P * if (rebase (E.circJ rdo) bs).readout r = o then
        recDistI (rebase (E.circJ rdo) bs) (outExt E.pairIn (sigmaTensor R)) (F (CSSLine.ext r))
          r else 0 := by
    intro r
    have h1 : CSSLine.ext (r + gJ) + E.frameRecM Z bas π s' = CSSLine.ext r :=
      (congrArg (· + CSSLine.ext gJ) (CSSLine.ext_add_bool r gJ)).trans (add_add_cancel_bool _ _)
    rw [h1, hrec, mul_ite, mul_zero]
    rfl
  refine ((Equiv.sum_comp (Equiv.addRight gJ) _).symm.trans
    (Finset.sum_congr rfl fun r _ => hr r)).trans ?_
  rw [← Finset.mul_sum]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine on the delivered outputs of the towers of a branch, on one sample**
(Gottesman `arXiv:1310.2984v3`, Sections 6–7): when every tower `t` of the menu delivers the
state `ρY t` with its residual (`PairTower.Delivers`), the Born law of the engine with the final
bases `bas` on the outputs of the towers `π c` with faults on `Ψ` at the noisy records of the ideal
records `s`, read by `rdo` with the shift of the frames of these towers and with the faults `F`
chosen on the shifted record, is the probability of their ideal records times the Born law of the
engine on the states `ρY (π c)` conjugated by the residual errors of the towers at `s`, with the
faults `F` chosen on the record (`sum_recDistI_towerInM_of_coef`). -/
theorem sum_recDistI_towerInM {Out : Type} [DecidableEq Out] (rdo : (E.Lab → Bool) → Out)
    (bas : Fin B → Bool) (π : Fin (Nt + Ni) ↪ Fin N)
    (hdel : ∀ t, (Z t).Delivers (outs t) (ρY t))
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s : TowerRec (towerCircs Z)) (F : (E.Lab → Bool) → E.labsJ → Fault) (o : Out) :
    ∑ r : E.labsJ → Bool,
        (if rdo (CSSLine.ext r + E.frameRecM Z bas π (E.noisyRec Ψ tc s)) = o then
          recDistI (rebase (E.circJ rdo) fun l => (E.withFinal bas).basis l.val)
            (E.towerInM Z outs π Ψ tc (E.noisyRec Ψ tc s))
            (F (CSSLine.ext r + E.frameRecM Z bas π (E.noisyRec Ψ tc s))) r
        else 0) =
      (∏ c, (Z (π c)).out.circ.frag.recLaw (s (π c))) *
        ∑ r : E.labsJ → Bool,
          if (rebase (E.circJ rdo) fun l => (E.withFinal bas).basis l.val).readout r = o then
            recDistI (rebase (E.circJ rdo) fun l => (E.withFinal bas).basis l.val)
              (outExt E.pairIn (conjSigma (fun c => E.towerRes Z Ψ tc s (π c)) fun c => ρY (π c)))
              (F (CSSLine.ext r)) r
          else 0 := by
  refine E.sum_recDistI_towerInM_of_coef Z outs rdo bas π Ψ tc (E.noisyRec Ψ tc s)
    (fun c => (Z (π c)).out.circ.frag.recLaw (s (π c)))
    (fun c => Pauli.toMatrix (GenPauli.ofSymp (E.towerRes Z Ψ tc s (π c)) : Pauli _) *
      ρY (π c) * (Pauli.toMatrix (GenPauli.ofSymp (E.towerRes Z Ψ tc s (π c)) : Pauli _))ᴴ)
    (fun k a b => ?_) F o
  rw [hdel (π k) (towerFault Ψ tc (π k)) (adm_towerFault Ψ tc (π k)).2,
    E.noisyRec_add_flip Ψ tc s (π k), ppCoef_pauli_conj]
  simp only [map_add, ofF_add, add_assoc, towerRes]

/-! ### The law -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The towers of a menu feeding the engine with adaptively chosen branches give the mixture of
the law with adaptively chosen branches** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§6–7,
l.441). Let every tower `t` of the menu deliver the state `ρY t` with its tracking rule and its
residual, let the towers unused in some branch deliver states of trace `1`, and let the rule `χ` fix
the branch `sel` chooses on every record. Then the law of the composite, with any controllers `ctl`
of the branches and any kernel `κN` of the adversary's choices given the fault set and the noisy
records, is the mixture, over the samples `ω` of the joint noise with the ideal records as last
coordinate and the kernel `κN` read at the noisy records of `ω`, of the law with adaptively chosen
branches (`Spec.adaptLawG`) whose branch `b` has as input the states `ρY (pick b c)`, each
conjugated by the residual error of its tower at the ideal records, and whose cell faults on a
record are those the strategy of `ω` chooses on it. -/
theorem towerLawM_eq_mixture {β Out : Type} [Fintype β] [DecidableEq β] [DecidableEq Out]
    {ctl : β → (E.Lab → Bool) → Out} {χ : Out → β} {sel : (E.Lab → Bool) → β}
    (hχ : IsRuleFix ctl χ sel) (basb : β → Fin B → Bool) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (hdel : ∀ t, (Z t).Delivers (outs t) (ρY t))
    (htr : ∀ b, ∀ t ∉ univ.map (pick b), (ρY t).trace = 1)
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawM Z outs ctl basb sel pick w κN = fun o =>
      ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
        jointWeightRec w (fun Ψ s x => κN Ψ (E.noisyRec Ψ x.2 s) x) ω *
          E.adaptLawG ctl basb sel (fun b => outExt E.pairIn
            (conjSigma (fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c))
              fun c => ρY (pick b c)))
            (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o := by
  funext o
  unfold towerLawM towerLawP towerLawPF
  dsimp only [circJ_withProg_circProgJ]
  rw [frameRecP_circProgJ]
  refine ((E.recFlip (towerCircs Z) E.Strategy).sum_comp _).symm.trans
    (Finset.sum_congr rfl fun ω _ => ?_)
  obtain ⟨⟨Ψ, S, tc⟩, s⟩ := ω
  have hf : E.recFlip (towerCircs Z) E.Strategy ((Ψ, S, tc), s) =
      ((Ψ, S, tc), E.noisyRec Ψ tc s) := rfl
  rw [hf, E.adaptLawG_eq hχ]
  -- the unused towers weigh the probability of their ideal records
  have hU : ∀ b, (∏ t ∈ (univ.map (pick b))ᶜ,
      (outs t (towerFault Ψ tc t) (E.noisyRec Ψ tc s t)).trace).re =
        ∏ t ∈ (univ.map (pick b))ᶜ, (Z t).out.circ.frag.recLaw (s t) := by
    intro b
    rw [← Complex.ofReal_re (∏ t ∈ (univ.map (pick b))ᶜ, (Z t).out.circ.frag.recLaw (s t)),
      Complex.ofReal_prod]
    refine congrArg Complex.re (Finset.prod_congr rfl fun t ht => ?_)
    rw [(hdel t).trace (adm_towerFault Ψ tc t).2, E.noisyRec_add_flip Ψ tc s t,
      htr b t (Finset.mem_compl.1 ht), mul_one]
  have hW : ∀ π : Fin (Nt + Ni) ↪ Fin N, recWeight s =
      (∏ c, (Z (π c)).out.circ.frag.recLaw (s (π c))) *
        ∏ t ∈ (univ.map π)ᶜ, (Z t).out.circ.frag.recLaw (s t) := by
    intro π
    rw [recWeight, ← Finset.prod_mul_prod_compl (univ.map π), Finset.prod_map]
  -- only the branch `χ o` contributes
  have hb : ∀ b ∈ (univ : Finset β), b ≠ χ o →
      (∏ t ∈ (univ.map (pick b))ᶜ,
        (outs t (towerFault Ψ tc t) (E.noisyRec Ψ tc s t)).trace).re *
        ∑ r : E.labsJ → Bool,
          (if sel (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) (E.noisyRec Ψ tc s)) = b ∧
              ctl b (CSSLine.ext r + E.frameRecM Z (basb b) (pick b) (E.noisyRec Ψ tc s)) = o then
            recDistI (rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val)
              (E.towerInM Z outs (pick b) Ψ tc (E.noisyRec Ψ tc s))
              (fun l => E.faultOf (E.cellFault Ψ (S.val (CSSLine.ext r +
                E.frameRecM Z (basb b) (pick b) (E.noisyRec Ψ tc s)))) 0 l.val) r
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
      (if sel (CSSLine.ext r + E.frameRecM Z (basb (χ o)) (pick (χ o)) (E.noisyRec Ψ tc s)) =
            χ o ∧
          ctl (χ o) (CSSLine.ext r + E.frameRecM Z (basb (χ o)) (pick (χ o))
            (E.noisyRec Ψ tc s)) = o then
        recDistI (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val)
          (E.towerInM Z outs (pick (χ o)) Ψ tc (E.noisyRec Ψ tc s))
          (fun l => E.faultOf (E.cellFault Ψ (S.val (CSSLine.ext r +
            E.frameRecM Z (basb (χ o)) (pick (χ o)) (E.noisyRec Ψ tc s)))) 0 l.val) r
        else 0) =
      if ctl (χ o) (CSSLine.ext r + E.frameRecM Z (basb (χ o)) (pick (χ o))
          (E.noisyRec Ψ tc s)) = o then
        recDistI (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val)
          (E.towerInM Z outs (pick (χ o)) Ψ tc (E.noisyRec Ψ tc s))
          (fun l => E.faultOf (E.cellFault Ψ (S.val (CSSLine.ext r +
            E.frameRecM Z (basb (χ o)) (pick (χ o)) (E.noisyRec Ψ tc s)))) 0 l.val) r
        else 0 :=
    fun r => if_congr ⟨And.right, fun h => ⟨((hχ _ (χ o)).1 (by rw [h])).symm, h⟩⟩ rfl rfl
  rw [Finset.sum_congr rfl fun r _ => hcond r]
  erw [E.sum_recDistI_towerInM Z outs ρY (ctl (χ o)) (basb (χ o)) (pick (χ o)) hdel Ψ tc s
    (fun R l => E.faultOf (E.cellFault Ψ (S.val R)) 0 l.val) o]
  rw [hU, jointWeightRec, hW (pick (χ o))]
  refine (congrArg (HMul.hMul (w Ψ * κN Ψ (E.noisyRec Ψ tc s) (S, tc))) ?_).trans
    (mul_assoc _ _ _).symm
  rw [← mul_assoc, mul_comm (∏ t ∈ (univ.map (pick (χ o)))ᶜ, (Z t).out.circ.frag.recLaw (s t))]
  -- the two record sums differ by the projections `((Ψ, S, tc), s).1.1` of the sample
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by a menu of towers with adaptively chosen branches is the
intermediate law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§6–7, l.441). Let every tower `t`
of the menu deliver the state `ρY t` with its tracking rule and its residual (`hdel`), the towers
unused in some branch states of trace `1` (`htr`), let the pair state `ρb b c` of slot `c` in branch
`b` be the state delivered by the tower `pick b c` (`hρ`), and let the rule `χ` fix the branch `sel`
chooses on every record for the controllers of the branches `Spec.branchCtrl` (`hχ`). Then the law
of the composite, with the kernel `κN` of the adversary's choices (a causal strategy of the cell
faults and the faults of the towers) given the fault set and the noisy records, is the intermediate
law `Spec.physAdaptLawM` on the states `ρb`, whose kernel is `κN` read at the noisy records of the
ideal records and of the adversary's tower faults. For a kernel that does not read the records, `fun
Ψ _ x => κ Ψ x`, this kernel is the same; for fixed cell faults (`Spec.constKernel`) the
intermediate law is `Spec.physAdaptLawM_constKernel`. -/
theorem towerLawM_eq_physAdaptLawM
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {β : Type} [Fintype β] [DecidableEq β]
    (basb : β → Fin B → Bool) (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    {χ : (Fin Nt → O) × (fin → O) → β} {sel : (E.Lab → Bool) → β}
    (hχ : IsRuleFix (E.branchCtrl decS decS₁ rd fin basb Γb) χ sel)
    (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hdel : ∀ t, (Z t).Delivers (outs t) (ρY t))
    (htr : ∀ b, ∀ t ∉ univ.map (pick b), (ρY t).trace = 1)
    (hρ : ∀ b c, ρb b c = ρY (pick b c))
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κN : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ) :
    E.towerLawM Z outs (E.branchCtrl decS decS₁ rd fin basb Γb) basb sel pick w κN =
      E.physAdaptLawM decS decS₁ rd fin basb Γb sel Z pick ρb w
        fun Ψ s x => κN Ψ (E.noisyRec Ψ x.2 s) x := by
  obtain rfl : ρb = fun b c => ρY (pick b c) := funext fun b => funext (hρ b)
  exact E.towerLawM_eq_mixture Z outs ρY hχ basb pick hdel htr w κN

/-! ### The consistent branch -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Exactly one branch is consistent with a record** (Gottesman `arXiv:1310.2984v3`, §6,
l.441: the correction depends on the result of an earlier measurement). Let the branch be a
history `h` of the controller's frames after the gates, chosen on a record by reproducing it
(`Spec.adaptFrames`) with causal frame maps `Γb`, and let the menu tower `pick h c` feeding the
ancilla pair of gate `k` depend only on the frames after the gates before `k`, and the towers of
the initial pairs not on the history. Then for every record `R` and noisy records `s'` of the
towers there is exactly one history `h` that is chosen on the record `R` shifted by the frames of
the towers of `h` (`Spec.frameRecM`): the frames of the towers feeding the pairs after gate `k`
reach only the records of the rounds after the measurement of gate `k`. -/
theorem existsUnique_branch_shift
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    {Γb : (Fin Nt → O) → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2}
    (hΓ : CausalSteps Γb) (bas : Fin B → Bool) {pick : (Fin Nt → O) → Fin (Nt + Ni) ↪ Fin N}
    (hpick : CausalSteps fun h k => pick h (Fin.castAdd Ni k))
    (hpick0 : ∀ h h' j, pick h (Fin.natAdd Nt j) = pick h' (Fin.natAdd Nt j))
    (R : E.Lab → Bool) (s' : TowerRec (towerCircs Z)) :
    ∃! h, E.adaptFrames decS decS₁ rd Γb (R + E.frameRecM Z bas (pick h) s') = h := by
  refine ATower.existsUnique_fix_of_rank (fun k : Fin Nt => (k : ℕ)) _ fun y y' i hy => ?_
  refine E.adaptFrames_congr decS decS₁ rd hΓ i fun l hl => ?_
  simp only [Pi.add_apply]
  refine congrArg (R l + ·) ?_
  -- the frames of the towers that can differ are on the pairs fed after gate `i`
  set S : Set E.Name := {q | ∃ k : Fin Nt, i < k ∧ ∃ o, E.pairIn ⟨Fin.castAdd Ni k, o⟩ = q}
  have hpk : ∀ c, (∀ k : Fin Nt, c = Fin.castAdd Ni k → k ≤ i) → pick y c = pick y' c := by
    intro c hc
    induction c using Fin.addCases with
    | left k => exact hpick y y' k fun j hj => hy j (lt_of_lt_of_le hj (hc k rfl))
    | right j => exact hpick0 y y' j
  have hS : ∀ x ∈ (rebase (E.circJ fun _ => ()) fun l => (E.withFinal bas).basis l.val).prog,
      E.timeRank x.1.val < E.chain.measTime i + 1 → ∀ q ∈ x.2.supp, q ∉ S := by
    rintro x hx hxr q hq ⟨k, hik, o, rfl⟩
    have h1 := E.pairRound_le_timeRank_of_mem_supp hx hq
    rw [E.pairRound_castAdd] at h1
    have h4 := E.chain.four_le_period
    have hk : (i : ℕ) + 1 ≤ k := hik
    have := Nat.mul_le_mul_left E.chain.period hk
    have e1 : (E.chain.measTime i : ℕ) = E.chain.start + E.chain.period * i + 2 := rfl
    rw [Nat.mul_succ] at this
    omega
  have hext : ∀ v v' : (Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) → Bool,
      (∀ p, (∀ k : Fin Nt, p.1 = Fin.castAdd Ni k → k ≤ i) → v p = v' p) →
      ∀ q ∉ S, Function.extend E.pairIn v 0 q = Function.extend E.pairIn v' 0 q := by
    intro v v' hv q hq
    by_cases hr : ∃ p, E.pairIn p = q
    · obtain ⟨p, rfl⟩ := hr
      rw [E.pairIn.injective.extend_apply, E.pairIn.injective.extend_apply]
      refine hv p fun k hk => not_lt.1 fun hik => hq ⟨k, hik, p.2, ?_⟩
      rw [← hk]
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
  unfold frameRecM frameRecP CSSLine.ext
  split_ifs with hlJ
  · refine grecord_eq_of_untouched _ (fun l : E.labsJ => E.timeRank l.val) E.pairwise_circProgJ
      (E.chain.measTime i + 1) hS (hext _ _ fun p hp => ?_) (hext _ _ fun p hp => ?_) 0 0
      (Nat.lt_succ_of_le hl)
    · rw [hpk p.1 hp]
    · rw [hpk p.1 hp]
  · rfl

/-! ### The Steane towers of the pairs -/

section Steane

variable {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
  {Out : Type} (rdo : (E.Lab → Bool) → Out)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by the Steane towers of the pairs** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and Sections 6–7): the law of the composite (`Spec.towerLawM`)
with one branch, in which pair `c` is the output of the faulted Steane tower of level `n c` on the
preparation `X c` (`steanePT`), the controller `rdo` reads the record shifted by the frames of
the towers, and the final bases are those of `E`. The adversary chooses, from the fault set, the
cell faults `Fe` and the Pauli faults `tc` of the towers with law `κP Ψ`, and the cell faults do
not depend on any outcome (`Spec.constKernel`). -/
noncomputable def towerLaw [DecidableEq Out]
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) : Out → ℝ :=
  E.towerLawM (fun c => steanePT (X c) (n c)) (fun c => (Steane.tower (X c) (n c)).towerOut)
    (fun _ : Unit => rdo) (fun _ => E.finalBasis) (fun _ => ()) (fun _ => Function.Embedding.refl _)
    w (E.constKernel fun Ψ _ => κP Ψ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The Steane towers feeding the engine give the intermediate law, for any pair states**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7): when every tower `c` prepares, with
its tracking rule, the state `ρ c`, the law of the engine fed by the faulted towers, with the
controller reading the record shifted by the frames of the towers, is the intermediate law
`Spec.physLawIn` on the states `ρ`. This is `Spec.towerLawM_eq_mixture` for one branch, read for
fixed cell faults. -/
theorem towerLaw_eq_physLawIn [DecidableEq Out]
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hprep : ∀ c, (Steane.tower (X c) (n c)).Prepares (Steane.towerFr (X c) (n c)) (ρ c))
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.towerLaw X n rdo w κP = E.physLawIn X n rdo ρ w κP := by
  let _ : DecidableEq (E.Strategy × TowerChoice (steaneTowers X n)) := Classical.decEq _
  rw [towerLaw, E.towerLawM_eq_mixture (fun c => steanePT (X c) (n c))
    (fun c => (Steane.tower (X c) (n c)).towerOut) ρ (χ := fun _ => ())
    (fun _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩)
    (fun _ => E.finalBasis) (fun _ => Function.Embedding.refl _)
    (fun c => PairTower.Delivers.of_outCirc rfl (hprep c).delivers)
    (fun _ t ht => absurd (mem_map_of_mem _ (mem_univ t)) ht)]
  funext o
  unfold constKernel
  refine (sum_kernel_map w (fun Ψ _ => κP Ψ) recWeight (fun _ _ x => (E.constStrat x.1, x.2))
    fun ω => E.adaptLawG (fun _ : Unit => rdo) (fun _ => E.finalBasis) (fun _ => ())
      (fun _ => outExt E.pairIn (conjSigma
        (fun c => E.towerRes (fun c => steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2 c) ρ))
      (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o).symm.trans
    (Finset.sum_congr rfl fun ω _ => ?_)
  refine congrArg (jointWeightRec w (fun Ψ _ => κP Ψ) ω * ·) ?_
  exact E.adaptLawG_const_eq (ctl := fun _ : Unit => rdo) (χ := fun _ => ()) (sel := fun _ => ())
    (fun _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩)
    (fun _ => E.finalBasis) _ (fun l => E.faultOf (E.cellFault ω.1.1 ω.1.2.1) 0 l.val) o

end Steane

end SingleShotBlocks.Phys.Spec
