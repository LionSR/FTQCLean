/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputDensity
import FTQCLean.FT.Tower.PhysJunctionInput
import FTQCLean.FT.Tower.Steane.CSSTowerPrepares

/-!
# The law of the engine fed by the outputs of the unencoding towers

In Gottesman's protocol (`arXiv:1310.2984v3`, Sections 6–7 and Theorem 1) the ancilla pairs of
the teleported gates and the initial pairs are the outputs of preparation and unencoding towers,
which run under the same noise as the engine. This file defines the law of the composite
(`Spec.towerLaw`), proves that it is the intermediate law `Spec.physLawIn` of the engine on the
prepared pair states conjugated by the residual errors of the towers, whenever every tower
prepares its pair state (`Spec.towerLaw_eq_physLawIn`). For the CSS states of the pair codes this
is the law `Spec.physLaw` of the intermediate circuit with ideal encoding networks and the
residual errors of the towers injected on the pairs (`Spec.towerLaw_eq_physLaw`). The file also
proves the bound of Theorem 1 for the composite whose towers are the Steane towers of the CSS
states of the pair codes (`Spec.tvDist_towerLaw_le`).

The composite is the following. Under the joint noise of the towers and the engine (a fault set,
the adversary's faults at the faulty engine locations and Pauli faults at the faulty tower
locations), tower `c` runs with its faults and leaves, at its noisy record `s' c`, the
unnormalized state `OutCirc.towerOut` of its output qubits, whose trace is the probability of
that record. These output qubits are the pair inputs `Spec.pairIn` of the engine with the pairs
as inputs (`Spec.circJ`), which runs on the tensor product of the outputs (`Spec.towerIn`) with
the faults of the engine cells. The Pauli frame `fr (s' c)` of each tower, read from its noisy
record, is applied classically: a Pauli operator on the input of a CSS circuit is a shift of its
record (`CSSInput.recDistI_pmat_conj`), and the controller reads the record shifted by the record
of the frame (`Spec.frameRec`). The law of the composite sums, over the samples of the noise and
the noisy records of the towers, the Born law of the engine on these inputs.

The proof reads the output of tower `c` at the noisy record `s'` as the probability of the ideal
record `s = s' + flip F` times its pair state with the frame and the residual error at `s`
(`OutCirc.ppCoef_towerOut`). The residual depends on the ideal record, so the equality is a
mixture over the ideal records: the noisy records are reindexed by the ideal ones
(`Spec.recFlip`), which is possible because the adversary's kernel sees the fault set only and
not the records. The frame cancels against the record shift (`CSSInput.recDistI_outExt_shift`),
which leaves the pair states conjugated by the residuals (`Spec.physLawIn`). For the CSS states,
each is the average over the tape of the encoding network of its pair
(`CSSInput.sum_ppCoef_sigmaTensor_cssRho_mul`), and the residual is the error injected on the
pair in `Spec.physLaw` (`Spec.bornLaw_circ_faultOf`). The junction adds no counted location: the
faults of the composite are those of `Spec.physLaw`.

## Main definitions

* `SingleShotBlocks.Phys.Spec.towerIn`: the tensor product of the faulted outputs of the towers
  at their noisy records, on the pair inputs of `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.frameRec`: the record shift of the Pauli frames of the towers.
* `SingleShotBlocks.Phys.Spec.towerLaw`: the law of the composite.
* `SingleShotBlocks.Phys.Spec.recFlip`: the reindexing of the samples by the noisy records.
* `CSSInput.conjSigma`: a tensor product of states, each conjugated by a Pauli operator.
* `SingleShotBlocks.Phys.Spec.towerRes`: the residual error of a tower at its ideal record.
* `SingleShotBlocks.Phys.Spec.physLawIn`: the intermediate law on arbitrary pair states.

## Main statements

* `SingleShotBlocks.Phys.Spec.bornLawI_towerIn_gen`: on one sample, the Born law of the engine
  on the outputs of towers preparing any pair states `ρ c`, at the noisy records `recFlip`, with
  the frame shift, is the weight of the ideal records times the Born law of the engine on the
  states `ρ c` conjugated by the residuals.
* `SingleShotBlocks.Phys.Spec.towerLaw_eq_physLawIn`: the law of the composite is the
  intermediate law `physLawIn`, when every tower prepares its pair state.
* `SingleShotBlocks.Phys.Spec.physLawIn_cssRho`: on the CSS states of the pair codes, the
  intermediate law is the physical law.
* `SingleShotBlocks.Phys.Spec.bornLawI_towerIn`: on one sample, the Born law of the engine on
  the outputs of the towers at the noisy records `recFlip`, with the frame shift, is the weight
  of the ideal records times the law of the engine with ideal encoding networks and the
  residuals injected.
* `SingleShotBlocks.Phys.Spec.towerLaw_eq_physLaw`: the law of the composite is the physical
  law, when every tower prepares the CSS state of its pair code.
* `SingleShotBlocks.Phys.Spec.tvDist_towerLaw_le`: with the Steane towers of level `ℓ` of the
  CSS states of the pair codes, the law of the controller's final read-outs of the composite is
  within `ε` in total variation of the logical Born law, each final block measured in its basis
  `finalBasis`, under `SingleShotCSS.TeleTowerBound` over the `Nt + Ni` towers and a fault-set law
  that is local stochastic of rate `p`.

**Scope restriction:** compared with Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, the
composite differs as follows.

* The faults are Pauli faults, and the adversary's kernel depends on the fault set only, not on
  the outcomes of the towers or of the engine.
* The Pauli frames of the towers are applied classically: they enter as a shift of the record
  read by the controller (`Spec.frameRec`).
* The outputs of the towers are the qubits of the blocks, with no transfer location
  (`docs/paper-gaps/gottesman_unencoding.tex`). Initial pair `j` enters the engine at round
  `period j` and waits there as live blocks, with noise and an extraction every round.
* The gates are logical CSS gates (`HGPCSSGate`), each acting on its block by its map `Me`, and
  the links transversal `CNOT`s between two blocks; there is no supply of magic states.
* The gates are sequential, one per period.
* The syndromes are extracted with bare ancillas, the `X` checks first
  (`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`).
* Classical computation (decoding, frame updates) takes no time step and no location.
* Some conditions on the live blocks are hypotheses of `Spec.tvDist_towerLaw_le`: the data block
  of every gate is live when the gate starts, and every read-out point is at the end, on a block
  live at the end and live in the logical run.
* The initial blocks are prepared in pairs, by the codes of the initial pairs; their logical
  state is the logical CSS state of the joint read-outs of the points of these codes
  (`initReadSpace`), which need not be a product over the blocks.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace CSSInput

/-! ### Shifted states on the unprepared qubits -/

/-- The ideal record of the zero point without faults and tape is zero. -/
theorem grecord_zero {Out : Type} (C : Circuit Out) : grecord C 0 0 0 0 = 0 := by
  have h := grecord_add C 0 0 0 0 0 0
  simp only [add_zero] at h
  funext l
  have hl := congrFun h l
  simp only [Pi.add_apply, Pi.zero_apply] at hl ⊢
  revert hl
  cases grecord C 0 0 0 0 l <;> decide

/-- **The record distribution on a shifted state of the unprepared qubits**: if every qubit
outside the image of `out` is prepared before it is used, and the coefficients of `σ` are `c`
times those of `σ'` shifted by `(u, v)`, then the record distribution on `σ ⊗ |0…0⟩⟨0…0|` at `r`
is `c` times that on `σ' ⊗ |0…0⟩⟨0…0|` at `r` shifted by the ideal record of the point `(u, v)`
extended by zero. -/
theorem recDistI_outExt_shift {Out I : Type} (C : Circuit Out) [Fintype I] [DecidableEq I]
    (out : I ↪ C.Q) (hP : PrepFirst (Set.range out) C.prog)
    (σ σ' : Matrix (I → F2) (I → F2) ℂ) (c : ℝ) (u v : I → Bool)
    (hσ : ∀ a b, ppCoef σ a b = c * ppCoef σ' (a + u) (b + v)) (F : C.L → Fault)
    (r : C.L → Bool) :
    recDistI C (outExt out σ) F r = c * recDistI C (outExt out σ') F
      (r + grecord C (Function.extend out u 0) (Function.extend out v 0) 0 0) := by
  have hext : ∀ a w : I → Bool,
      Function.extend out (a + w) 0 = Function.extend out a 0 + Function.extend out w 0 := by
    intro a w
    funext y
    by_cases hy : ∃ p, out p = y
    · obtain ⟨p, rfl⟩ := hy
      simp only [Pi.add_apply, out.injective.extend_apply]
    · simp only [Pi.add_apply, Function.extend_apply' _ _ _ hy, Pi.zero_apply, add_zero]
  have hshift : ∀ a b, lawOf (fun ω => grecord C (Function.extend out (a + u) 0)
      (Function.extend out (b + v) 0) F ω) r = lawOf (fun ω => grecord C (Function.extend out a 0)
      (Function.extend out b 0) F ω)
        (r + grecord C (Function.extend out u 0) (Function.extend out v 0) 0 0) := by
    intro a b
    simp only [hext, grecord_add]
    exact lawOf_add_const C _ _ r
  set K : (I → Bool) → (I → Bool) → ℂ := fun a b => (c : ℂ) * ppCoef σ' a b *
    (lawOf (fun ω => grecord C (Function.extend out (a + u) 0) (Function.extend out (b + v) 0)
      F ω) r : ℂ) with hK
  have e1 : ∀ a b, (c : ℂ) * ppCoef σ' (a + u) (b + v) *
      (lawOf (fun ω => grecord C (Function.extend out a 0) (Function.extend out b 0) F ω) r : ℂ) =
      K (a + u) (b + v) := by
    intro a b
    simp only [hK, add_add_cancel_bool]
  rw [recDistI_outExt C out hP, recDistI_outExt C out hP]
  simp only [hσ]
  refine (congrArg Complex.re (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => e1 a b)).trans ?_
  rw [sum_sum_add_right K u v]
  simp only [hK, hshift, mul_assoc, ← Finset.mul_sum]
  exact Complex.re_ofReal_mul _ _

/-- **The Pauli conjugate of a tensor product**: the tensor product of the states `ρ i`, each
conjugated by the Pauli operator of `v i`. -/
noncomputable def conjSigma {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)] (v : ∀ i, Symp (B i) F2) (ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) :
    Matrix ((Σ i, B i) → F2) ((Σ i, B i) → F2) ℂ :=
  sigmaTensor fun i => pmat (Symp.x (v i)) (Symp.z (v i)) * ρ i *
    (pmat (Symp.x (v i)) (Symp.z (v i)))ᴴ

section ConjSigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

/-- **The coefficients of the Pauli conjugate of a tensor product** are those of the tensor
product shifted by the bits of the Pauli operators. -/
theorem ppCoef_conjSigma (v : ∀ i, Symp (B i) F2) (ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ)
    (x z : (Σ i, B i) → Bool) :
    ppCoef (conjSigma v ρ) x z = ppCoef (sigmaTensor ρ) (x + fun p => ofF (Symp.x (v p.1)) p.2)
      (z + fun p => ofF (Symp.z (v p.1)) p.2) := by
  rw [conjSigma, ppCoef_sigmaTensor, ppCoef_sigmaTensor]
  exact Finset.prod_congr rfl fun i _ => ppCoef_pauli_conj (v i) (ρ i) _ _

/-- **The Pauli conjugate of a tensor product of density matrices is a density matrix.** -/
theorem isDensity_conjSigma (v : ∀ i, Symp (B i) F2) {ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ}
    (hρ : ∀ i, MTower.IsDensity (ρ i)) : MTower.IsDensity (conjSigma v ρ) :=
  isDensity_sigmaTensor fun i => isDensity_pmat_conj (hρ i) _ _

end ConjSigma

end CSSInput

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Q ⊕ Q)) (n : Fin (Nt + Ni) → ℕ)

/-! ### The composite -/

/-- **The inputs of the engine from the towers**: the tensor product over the pairs `c` of the
output of tower `c` with its faults on the fault set `Ψ` (the adversary's Pauli choices `tc`) at
its noisy record `s' c`, on the pair inputs of `Spec.circJ`, the other qubits in `|0⟩`. -/
noncomputable def towerIn (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (tc : TowerChoice (steaneTowers X n)) (s' : TowerRec (steaneTowers X n)) :
    Matrix (E.Name → F2) (E.Name → F2) ℂ :=
  outExt E.pairIn (sigmaTensor fun c =>
    (steaneUnenc.lev (X c) (n c)).towerOut (towerFault Ψ tc c) (s' c))

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-- **The record shift of the Pauli frames of the towers**: the record, on all labels, of the
engine with the pairs as inputs run without faults and tape from the point of the frames
`frLev (s' c)` of the towers at their noisy records. A Pauli operator on the input of a CSS
circuit shifts its record by this amount (`CSSInput.recDistI_pmat_conj`); the controller reads
the record plus this shift. -/
noncomputable def frameRec (s' : TowerRec (steaneTowers X n)) : E.Lab → Bool :=
  CSSLine.ext (grecord (E.circJ rdo)
    (Function.extend E.pairIn
      (fun p => ofF (Symp.x (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2) 0)
    (Function.extend E.pairIn
      (fun p => ofF (Symp.z (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2) 0)
    0 0)

/-- **The cell faults of a sample**: the adversary's fault on every faulty counted location, no
fault on the other counted locations. -/
def cellFault (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) (Fe : E.Cells → Fault) :
    E.Cells → Fault :=
  fun l => if l ∈ Ψ.toLeft then Fe l else 0

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the engine fed by the towers** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
Sections 6–7): the sum, over the fault sets `Ψ` of law `w`, the adversary's choices of law
`κP Ψ` (faults `Fe` at the counted locations, Pauli faults `tc` at the tower locations) and the
noisy records `s'` of the towers (the last coordinate of the sample), of the Born law of the
engine with the pairs as inputs (`Spec.circJ`) on the outputs of the faulted towers at `s'`
(`Spec.towerIn`), with the cell faults of the sample, and with the controller `rdo` reading the
record shifted by the frames of the towers (`Spec.frameRec`). The probability of the noisy
records is the trace of the outputs of the towers. -/
noncomputable def towerLaw [DecidableEq Out]
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
    w ω.1.1 * κP ω.1.1 ω.1.2 *
      bornLawI (E.circJ fun R => rdo (R + E.frameRec X n rdo ω.2))
        (E.towerIn X n ω.1.1 ω.1.2.2 ω.2)
        (fun l => E.faultOf (E.cellFault X n ω.1.1 ω.1.2.1) 0 l.1) o

/-! ### The noisy records -/

/-- **The noisy records of the towers**: the ideal record `s c` of tower `c` plus the flip of its
faults on the fault set `Ψ` (`FTQCLean.Tower.Circ.out_eq`). -/
noncomputable def noisyRec (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (tc : TowerChoice (steaneTowers X n)) (s : TowerRec (steaneTowers X n)) :
    TowerRec (steaneTowers X n) :=
  fun c => s c + (steaneUnenc.lev (X c) (n c)).circ.frag.flip (towerFault Ψ tc c)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem noisyRec_add_flip (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (tc : TowerChoice (steaneTowers X n)) (s : TowerRec (steaneTowers X n)) (c : Fin (Nt + Ni)) :
    E.noisyRec X n Ψ tc s c + (steaneUnenc.lev (X c) (n c)).circ.frag.flip (towerFault Ψ tc c) =
      s c := by
  rw [noisyRec, add_assoc, F2.vec_add_self, add_zero]

/-- **The reindexing of the samples by the noisy records**: the sample with the ideal records
replaced by the noisy records of its faults, an involution. -/
noncomputable def recFlip : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault) ≃
    JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault) where
  toFun ω := (ω.1, E.noisyRec X n ω.1.1 ω.1.2.2 ω.2)
  invFun ω := (ω.1, E.noisyRec X n ω.1.1 ω.1.2.2 ω.2)
  left_inv ω := Prod.ext rfl (funext fun c => E.noisyRec_add_flip X n ω.1.1 ω.1.2.2 ω.2 c)
  right_inv ω := Prod.ext rfl (funext fun c => E.noisyRec_add_flip X n ω.1.1 ω.1.2.2 ω.2 c)

/-! ### The intermediate law on arbitrary pair states -/

/-- **The residual error of tower `c`**: the residual of tower `c` with its faults on the fault
set `Ψ` (the adversary's Pauli choices `tc`) at its ideal record `s c`. -/
noncomputable def towerRes (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (tc : TowerChoice (steaneTowers X n)) (s : TowerRec (steaneTowers X n)) (c : Fin (Nt + Ni)) :
    Symp (Q ⊕ Q) F2 :=
  (steaneUnenc.lev (X c) (n c)).residual (steaneUnenc.frLev (X c) decTrX decTrZ (n c))
    (towerFault Ψ tc c) (s c)

variable (ρ : Fin (Nt + Ni) → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law on the pair states `ρ`** (Gottesman `arXiv:1310.2984v3`, Theorem 1
and Sections 6–7): the mixture, over the samples `ω` of the joint noise of law `jointWeight w κP`,
of the Born law of the engine with the pairs as inputs (`Spec.circJ`) on the tensor product of
the states `ρ c` of the pairs, each conjugated by the residual error of its tower at the ideal
records of `ω` (`Spec.towerRes`), with the cell faults of `ω`. -/
noncomputable def physLawIn [DecidableEq Out] (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
    jointWeight w κP ω * bornLawI (E.circJ rdo)
      (outExt E.pairIn (conjSigma (E.towerRes X n ω.1.1 ω.1.2.2 ω.2) ρ))
      (fun l => E.faultOf (E.cellFault X n ω.1.1 ω.1.2.1) 0 l.1) o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The inner laws of the intermediate law are probability laws**: if every `ρ c` is a density
matrix, the Born law of the engine on the residual-conjugated pair states is a probability law,
for every sample. -/
theorem isProbDist_physLawIn_inner [DecidableEq Out] [Fintype Out]
    (hρ : ∀ c, MTower.IsDensity (ρ c)) (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (tc : TowerChoice (steaneTowers X n)) (s : TowerRec (steaneTowers X n))
    (F : E.labsJ → Fault) :
    IsProbDist (bornLawI (E.circJ rdo) (outExt E.pairIn (conjSigma (E.towerRes X n Ψ tc s) ρ)) F) :=
  isProbDist_bornLawI (E.circJ rdo) (isDensity_outExt E.pairIn (isDensity_conjSigma _ hρ)) F

/-! ### One sample -/

/-- The Born law of the engine with the pairs as inputs, read by the controller with a record
shift `g`. -/
theorem bornLawI_circJ_shift [DecidableEq Out] (g : E.Lab → Bool)
    (ρ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) (o : Out) :
    bornLawI (E.circJ fun R => rdo (R + g)) ρ F o =
      ∑ r, if rdo (CSSLine.ext r + g) = o then recDistI (E.circJ rdo) ρ F r else 0 :=
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine on the outputs of the towers, on one sample, for any pair states**
(Gottesman `arXiv:1310.2984v3`, Sections 6–7): when every tower `c` prepares, with its tracking
rule, the state `ρ c`, the Born law of the engine with the pairs as inputs on the outputs of the
towers with faults on `Ψ` at the noisy records of the ideal records `s`, read with the shift of
the frames, is the weight of the ideal records times the Born law of the engine on the tensor
product of the states `ρ c` conjugated by the residual errors of the towers at `s`. -/
theorem bornLawI_towerIn_gen [DecidableEq Out]
    (hprep : ∀ c, (steaneUnenc.lev (X c) (n c)).Prepares
      (steaneUnenc.frLev (X c) decTrX decTrZ (n c)) (ρ c))
    (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) (tc : TowerChoice (steaneTowers X n))
    (F : E.labsJ → Fault) (s : TowerRec (steaneTowers X n)) (o : Out) :
    bornLawI (E.circJ fun R => rdo (R + E.frameRec X n rdo (E.noisyRec X n Ψ tc s)))
        (E.towerIn X n Ψ tc (E.noisyRec X n Ψ tc s)) F o =
      recWeight s *
        bornLawI (E.circJ rdo) (outExt E.pairIn (conjSigma (E.towerRes X n Ψ tc s) ρ)) F o := by
  set s' := E.noisyRec X n Ψ tc s with hs'
  set wfX : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (Symp.x (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2 with hwfX
  set wfZ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (Symp.z (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2 with hwfZ
  set gJ := grecord (E.circJ rdo) (Function.extend E.pairIn wfX 0)
    (Function.extend E.pairIn wfZ 0) 0 0 with hgJ
  set σR := conjSigma (E.towerRes X n Ψ tc s) ρ with hσR
  -- the coefficients of the outputs of the towers
  have hcoef : ∀ a b, ppCoef (sigmaTensor fun c =>
      (steaneUnenc.lev (X c) (n c)).towerOut (towerFault Ψ tc c) (s' c)) a b =
      recWeight s * ppCoef σR (a + wfX) (b + wfZ) := by
    intro a b
    rw [hσR, ppCoef_conjSigma, ppCoef_sigmaTensor, ppCoef_sigmaTensor, recWeight,
      Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [OutCirc.ppCoef_towerOut _ (hprep c), E.noisyRec_add_flip X n Ψ tc s c]
    congr 2
    · funext q
      simp only [Pi.add_apply, map_add, ofF_add, hwfX, towerRes]
      exact (add_assoc _ _ _).symm
    · funext q
      simp only [Pi.add_apply, map_add, ofF_add, hwfZ, towerRes]
      exact (add_assoc _ _ _).symm
  -- the record distribution at one record
  have hrec : ∀ r, recDistI (E.circJ rdo) (E.towerIn X n Ψ tc s') F (r + gJ) =
      recWeight s * recDistI (E.circJ rdo) (outExt E.pairIn σR) F r := by
    intro r
    refine (recDistI_outExt_shift (E.circJ rdo) E.pairIn E.prepFirst_circProgJ _ σR _ wfX wfZ
      hcoef F (r + gJ)).trans ?_
    exact congrArg (fun r' => recWeight s * recDistI (E.circJ rdo) (outExt E.pairIn σR) F r')
      (add_add_cancel_bool r gJ)
  refine (E.bornLawI_circJ_shift rdo _ _ F o).trans ?_
  have hr : ∀ r : (E.circJ rdo).L → Bool,
      (if rdo (CSSLine.ext (r + gJ) + E.frameRec X n rdo s') = o then
        recDistI (E.circJ rdo) (E.towerIn X n Ψ tc s') F (r + gJ) else 0) =
      recWeight s * if (E.circJ rdo).readout r = o then
        recDistI (E.circJ rdo) (outExt E.pairIn σR) F r else 0 := by
    intro r
    have h1 : CSSLine.ext (r + gJ) + E.frameRec X n rdo s' = CSSLine.ext r :=
      (congrArg (· + CSSLine.ext gJ) (CSSLine.ext_add_bool r gJ)).trans (add_add_cancel_bool _ _)
    rw [h1, hrec, mul_ite, mul_zero]
    rfl
  refine ((Equiv.sum_comp (Equiv.addRight gJ) _).symm.trans
    (Finset.sum_congr rfl fun r _ => hr r)).trans ?_
  rw [← Finset.mul_sum]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine on residual-conjugated CSS states is the physical circuit** (Gottesman
`arXiv:1310.2984v3`, Sections 6–7): the Born law of the engine with the pairs as inputs on the
tensor product of the CSS states of the pair codes, each conjugated by the Pauli operator of
`v c`, is the average, over the bits `t` of the preparations of the encoding networks, of the
law of the outcome from the points prepared from `t` plus the errors `v`. -/
theorem bornLawI_conjSigma_cssRho [DecidableEq Out] (v : Fin (Nt + Ni) → Symp (Q ⊕ Q) F2)
    (F : E.labsJ → Fault) (o : Out) :
    bornLawI (E.circJ rdo) (outExt E.pairIn (conjSigma v fun c => cssRho (E.code c))) F o =
      ((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ *
        ∑ t : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool, lawOf (fun ωJ : E.labsJ → Bool =>
          (E.circJ rdo).readout (grecord (E.circJ rdo)
            (Function.extend E.pairIn (E.encPtX t + fun p => ofF (fun o =>
              pairSymp (v p.1) (xCoord o)) p.2) 0)
            (Function.extend E.pairIn (E.encPtZ t + fun p => ofF (fun o =>
              pairSymp (v p.1) (zCoord o)) p.2) 0)
            F ωJ)) o := by
  set wrX : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (fun o => pairSymp (v p.1) (xCoord o)) p.2 with hwrX
  set wrZ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (fun o => pairSymp (v p.1) (zCoord o)) p.2 with hwrZ
  set f : ((Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool) → (E.labsJ → Bool) → E.labsJ → Bool :=
    fun t ωJ => grecord (E.circJ rdo) (Function.extend E.pairIn (E.encPtX t + wrX) 0)
      (Function.extend E.pairIn (E.encPtZ t + wrZ) 0) F ωJ with hf
  have hcoef : ∀ a b, ppCoef (conjSigma v fun c => cssRho (E.code c)) a b =
      (1 : ℝ) * ppCoef (sigmaTensor fun c => cssRho (E.code c)) (a + (wrX + 0))
        (b + (wrZ + 0)) := by
    intro a b
    rw [ppCoef_conjSigma, Complex.ofReal_one, one_mul, add_zero, add_zero]
    congr 2
    · funext p
      simp only [hwrX, pairSymp_xCoord]
    · funext p
      simp only [hwrZ, pairSymp_zCoord]
  have hrec : ∀ r, recDistI (E.circJ rdo)
      (outExt E.pairIn (conjSigma v fun c => cssRho (E.code c))) F r =
        ((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ * ∑ t, lawOf (f t) r := by
    intro r
    rw [recDistI_outExt_cssRho E.enc (E.circJ rdo) E.pairIn E.prepFirst_circProgJ _ _ wrX 0 wrZ 0
      hcoef F r, one_mul, Function.extend_zero, grecord_zero, add_zero]
    rfl
  unfold bornLawI
  simp only [hrec]
  have e : ∀ r, (if (E.circJ rdo).readout r = o then
      ((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ * ∑ t, lawOf (f t) r else 0) =
      ((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ *
        ∑ t, if (E.circJ rdo).readout r = o then lawOf (f t) r else 0 := by
    intro r
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => sum_ite_lawOf (f t) _ o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine on the outputs of the towers, on one sample** (Gottesman `arXiv:1310.2984v3`,
Sections 6–7): when every tower prepares the CSS state of its pair code, the Born law of the
engine with the pairs as inputs on the outputs of the towers with faults on `Ψ` at the noisy
records of the ideal records `s`, read with the shift of the frames, is the weight of the ideal
records times the average, over the bits `t` of the preparations of the encoding networks, of
the law of the outcome from the points prepared from `t` plus the residual errors of the towers
at `s`. -/
theorem bornLawI_towerIn [DecidableEq Out]
    (hprep : ∀ c, (steaneUnenc.lev (X c) (n c)).Prepares
      (steaneUnenc.frLev (X c) decTrX decTrZ (n c)) (cssRho (E.code c)))
    (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) (tc : TowerChoice (steaneTowers X n))
    (Fe : E.Cells → Fault) (s : TowerRec (steaneTowers X n)) (o : Out) :
    bornLawI (E.circJ fun R => rdo (R + E.frameRec X n rdo (E.noisyRec X n Ψ tc s)))
        (E.towerIn X n Ψ tc (E.noisyRec X n Ψ tc s)) (fun l => E.faultOf Fe 0 l.1) o =
      recWeight s * (((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ *
        ∑ t : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool, lawOf (fun ωJ : E.labsJ → Bool =>
          (E.circJ rdo).readout (grecord (E.circJ rdo)
            (Function.extend E.pairIn (E.encPtX t + fun p => ofF (fun o =>
              pairSymp ((steaneUnenc.lev (X p.1) (n p.1)).residual
                (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1)) (towerFault Ψ tc p.1) (s p.1))
                (xCoord o)) p.2) 0)
            (Function.extend E.pairIn (E.encPtZ t + fun p => ofF (fun o =>
              pairSymp ((steaneUnenc.lev (X p.1) (n p.1)).residual
                (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1)) (towerFault Ψ tc p.1) (s p.1))
                (zCoord o)) p.2) 0)
            (fun l => E.faultOf Fe 0 l.1) ωJ)) o) :=
  (E.bornLawI_towerIn_gen X n rdo _ hprep Ψ tc _ s o).trans
    (congrArg (recWeight s * ·) (E.bornLawI_conjSigma_cssRho rdo _ _ o))

/-! ### The law -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The towers feeding the engine give the intermediate law, for any pair states**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7): when every tower `c` prepares, with
its tracking rule, the state `ρ c`, the law of the engine fed by the faulted towers, with the
controller reading the record shifted by the frames of the towers, is the intermediate law
`Spec.physLawIn` on the states `ρ`, sample by sample of the joint noise. -/
theorem towerLaw_eq_physLawIn [DecidableEq Out]
    (hprep : ∀ c, (steaneUnenc.lev (X c) (n c)).Prepares
      (steaneUnenc.frLev (X c) decTrX decTrZ (n c)) (ρ c))
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.towerLaw X n rdo w κP = E.physLawIn X n rdo ρ w κP := by
  funext o
  refine ((E.recFlip X n).sum_comp _).symm.trans (Finset.sum_congr rfl fun ω _ => ?_)
  refine (congrArg (w ω.1.1 * κP ω.1.1 ω.1.2 * ·) (E.bornLawI_towerIn_gen X n rdo ρ hprep ω.1.1
    ω.1.2.2 _ ω.2 o)).trans ?_
  simp only [jointWeight, mul_assoc]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law on the CSS states of the pair codes is the physical law**: with every
`ρ c` the CSS state of the pair code of `c`, the intermediate law `Spec.physLawIn` is the law
`Spec.physLaw` of the physical circuit with ideal encoding networks and the residual errors of
the towers injected on the pairs. -/
theorem physLawIn_cssRho [DecidableEq Out]
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.physLawIn X n rdo (fun c => cssRho (E.code c)) w κP = E.physLaw X n rdo w κP := by
  funext o
  refine Finset.sum_congr rfl fun ω _ => congrArg (jointWeight w κP ω * ·) ?_
  exact (E.bornLawI_conjSigma_cssRho rdo _ _ o).trans (E.bornLaw_circ_faultOf rdo
    (E.cellFault X n ω.1.1 ω.1.2.1) (towerAnc X n ω) o).symm

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The towers feeding the engine give the physical law** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and Sections 6–7): when every tower prepares, with its tracking rule, the CSS state of
the pair code of its pair, the law of the engine fed by the faulted towers, with the controller
reading the record shifted by the frames of the towers, is the physical law of the composite
circuit, sample by sample of the joint noise. -/
theorem towerLaw_eq_physLaw [DecidableEq Out]
    (hprep : ∀ c, (steaneUnenc.lev (X c) (n c)).Prepares
      (steaneUnenc.frLev (X c) decTrX decTrZ (n c)) (cssRho (E.code c)))
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.towerLaw X n rdo w κP = E.physLaw X n rdo w κP :=
  (E.towerLaw_eq_physLawIn X n rdo _ hprep w κP).trans (E.physLawIn_cssRho X n rdo w κP)

end SingleShotBlocks.Phys.Spec

/-! ### The bound of the engine fed by the towers -/

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-- **A read-out after the part read in a basis is the selection of that basis**: for read-outs
`rdx` of the `X` part and `rdz` of the `Z` part, the corrected outcome read by both after
`basisPart b` is the pair of the two read-outs reduced to the component of the basis `b`
(`LogicalCSS.selPair`). -/
theorem teleOut_prod_basisPart {S : ℕ} {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0]
    [AddCommGroup Y0] [Module F2 Y0] {rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0}
    {rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0} (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0)
    (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0) (b : Bool) (C : TeleChain B T Nt)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (F0 : Fin B → Symp (Qb κ ι) F2)
    (c : Fin Nt → Symp (Qb κ ι) F2) (fid : Fin (T + 1) × Fin B → Symp (Qb κ ι) F2)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (e : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    (m : Fin (T + 1) × Fin B) :
    teleOut H C τX τZ decS decS₁ Γ ((rdx.prod rdz) ∘ₗ basisPart b) F0 c fid a e m =
      LogicalCSS.selPair b (teleOut H C τX τZ decS decS₁ Γ (rdx.prod rdz) F0 c fid a e m) := by
  unfold teleOut
  rw [LinearMap.comp_apply]
  generalize fid m + _ + _ = v
  have hx : rdx (Symp.mk 0 (Symp.z v)) = 0 := hrdX _ (Symp.x_mk _ _)
  have hz : rdz (Symp.mk (Symp.x v) 0) = 0 := hrdZ _ (Symp.z_mk _ _)
  have hv : v = Symp.mk (Symp.x v) 0 + Symp.mk 0 (Symp.z v) := by
    rw [Symp.mk_add, add_zero, zero_add, Symp.mk_x_z]
  cases b
  · rw [basisPart_false]
    conv_rhs => rw [hv]
    simp only [LogicalCSS.selPair, Bool.false_eq_true, ↓reduceIte, LinearMap.coe_prod,
      Function.prod_apply, map_add, hx, hz, Prod.fst_add, add_zero]
  · rw [basisPart_true]
    conv_rhs => rw [hv]
    simp only [LogicalCSS.selPair, ↓reduceIte, LinearMap.coe_prod, Function.prod_apply, map_add,
      hz, hx, Prod.snd_add, zero_add]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The engine fed by the towers is close to the logical Born law** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7). Every pair of the engine is the output of a faulted
Steane tower of level `ℓ` (`steaneUnenc.lev`) on the preparation of the CSS state of its pair
code: the ancilla codes of the gates `G` and the codes `V0` of the initial pairs. Under the joint
noise of these towers, the engine cells and the read-out cells, with a fault-set law `w` local
stochastic of rate `p` and an adversary's kernel `κP` choosing Pauli faults on the faulty
locations from the fault set, the law of the controller's final read-outs at the points `fin`,
each block `i` measured in the basis `E.finalBasis i` and read by `rdz` (its `Z` part) after an
`X` measurement and by `rdx` (its `X` part) after a `Z` measurement, with the Pauli frames of the
towers read from their records (`Spec.towerLaw`), is within `ε` in total variation of the Born law
of the logical circuit `logicalCirc false Mx Nt` on the logical CSS state of the logical subspace
of the initial state (the read-outs by `rdx` of the points of the CSS states of the initial pair
codes `V0 j` placed on their blocks, `initReadSpace`), measured block by block in the bases
`E.finalBasis` (`LogicalCSS.mixedAmp`). The hypotheses are the tower-and-extraction bound
`TeleTowerBound` over the `Nt + Ni` towers; the liveness of the data block of every gate when the
gate starts (`Spec.DataLive`) and of both blocks of every link in its round (`Spec.LinkLive`);
the read-out blocks occupied at the end from the blocks of the initial pairs (`hocc`); read-outs
vanishing on the stabilizers and on the other part, with logical outcomes paired by a
nondegenerate pairing `β` that is the dot product of the `X` and `Z` parts of syndrome-free
points (`hβ`), every `Z` value read from a syndrome-free point without `X` part (`hsurj`); and
gate actions `Mx j`, `Mz j` on the two read-outs adjoint to each other's inverses (`hadj`).

The proof identifies the law with the intermediate model `Spec.physLaw`
(`Spec.towerLaw_eq_physLaw`; every tower prepares the CSS state of its pair code,
`Steane.steane_cssState_prepares_lev`) and bounds that law by
`TeleTowerBound.tvDist_born_init_le`, with the joint read-outs of the initial state
(`initReadSpace_prod_le_jointSpace`, `exists_mem_initReadSpace_prod_eq`). -/
theorem tvDist_towerLaw_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd)
    (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (hsX : ∀ l, #(E.effXE l) ≤ s) (hsZ : ∀ l, #(E.effZE l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l => e ∈ E.effXE l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZE l) ≤ K')
    (G : Fin Nt → HGPCSSGate H) (hA : ∀ k, E.code (Fin.castAdd Ni k) = (G k).anc)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrdx : ∀ s ∈ hgpSympStab H, rdx s = 0) (hrdz : ∀ s ∈ hgpSympStab H, rdz s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0)
    (hβ : ∀ u v, hgpSympCheck H *ᵥ u = 0 → hgpSympCheck H *ᵥ v = 0 →
      β (rdx u) (rdz v) = Symp.x u ⬝ᵥ Symp.z v)
    (hsurj : ∀ y, ∃ v, hgpSympCheck H *ᵥ v = 0 ∧ Symp.x v = 0 ∧ rdz v = y)
    (Mx : Fin Nt → X0 ≃ₗ[F2] X0) (Mz : Fin Nt → Y0 ≃ₗ[F2] Y0)
    (hadj : ∀ j x z, β (Mx j x) (Mz j z) = β x z)
    (hMx : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdx ((G j).frame v) = Mx j (rdx v))
    (hMz : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdz ((G j).frame v) = Mz j (rdz v))
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (hV0 : ∀ j, E.code (Fin.natAdd Nt j) = V0 j)
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    (hocc : ∀ m ∈ fin, E.chain.occRun (TeleChain.initOcc E.init₁ E.init₂) Nt m.2 = 1)
    (w : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers
        (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    tvDist
      (E.towerLaw (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) (fun _ => ℓ)
        (E.ctrl decS decS₁ (fun k => (G k).frame) (rdx.prod rdz) fin) w κP)
      (pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.mixedAmp β E.finalBasis
          (LogicalCSS.permVec (E.chain.logicalCirc false Mx Nt)
            (LogicalCSS.cssVec (initReadSpace rdx E.init₁ E.init₂ V0))) y‖ ^ 2) ≤ ε := by
  have hprep : ∀ c, (steaneUnenc.lev (cssState (Fin.append (fun k => (G k).anc) V0 c)) ℓ).Prepares
      (steaneUnenc.frLev (cssState (Fin.append (fun k => (G k).anc) V0 c)) decTrX decTrZ ℓ)
      (CSSInput.cssRho (E.code c)) := by
    intro c
    have hcode : E.code c = Fin.append (fun k => (G k).anc) V0 c := by
      induction c using Fin.addCases with
      | left k => rw [hA k, Fin.append_left]
      | right j => rw [hV0 j, Fin.append_right]
    rw [hcode]
    exact Steane.steane_cssState_prepares_lev _ ℓ
  rw [E.towerLaw_eq_physLaw _ _ _ hprep]
  have hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0 := fun s hs =>
    Prod.ext (hrdx s hs) (hrdz s hs)
  let Sf : Submodule F2 (Symp (Qb κ ι) F2) := LinearMap.ker (hgpSympCheck H).mulVecLin
  have hβ' : ∀ u ∈ Sf, ∀ v ∈ Sf, β (rdx u) (rdz v) = Symp.x u ⬝ᵥ Symp.z v :=
    fun u hu v hv => hβ u v (LinearMap.mem_ker.1 hu) (LinearMap.mem_ker.1 hv)
  have hVf : ∀ j, ∀ q ∈ BlockCSS.cssPhase (V0 j), halfL q ∈ Sf ∧ halfR q ∈ Sf := by
    intro j q hq
    have hq' : q ∈ BlockCSS.cssPhase (E.code (Fin.natAdd Nt j)) := by
      rw [hV0 j]
      exact hq
    obtain ⟨h1, h2⟩ := E.hgpSympCheck_half_of_pairSynFree hHX hHZ hc _ hq'
    exact ⟨LinearMap.mem_ker.2 h1, LinearMap.mem_ker.2 h2⟩
  have hJ := initReadSpace_prod_le_jointSpace rdx rdz β Sf hβ' E.init_inj V0 hVf
  have hJD : ∀ q ∈ LogicalCSS.jointSpace β (initReadSpace rdx E.init₁ E.init₂ V0),
      ∃ q' ∈ initReadSpace (rdx.prod rdz) E.init₁ E.init₂ V0, ∀ m ∈ fin,
        E.chain.logicalRun TeleChain.linkXZ
            (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) q Nt m.2 =
          E.chain.logicalRun TeleChain.linkXZ
            (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) q' Nt m.2 := by
    intro q hq
    obtain ⟨q', hq', hqq⟩ := exists_mem_initReadSpace_prod_eq rdx rdz β Sf hβ' E.init_inj V0 hVf
      hrdX (fun y => by
        obtain ⟨v, hv, hvx, hvy⟩ := hsurj y
        exact ⟨v, LinearMap.mem_ker.2 hv, hvx, hvy⟩) hq
    refine ⟨q', hq', fun m hm => ?_⟩
    have h0 := E.chain.logicalRun_eq_zero_of_occRun TeleChain.linkXZ
      TeleChain.linkXZ_eq_zero_of_live (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap)
      (F0 := TeleChain.initOcc E.init₁ E.init₂) (x0 := q - q') (fun i hi => by
        unfold TeleChain.initOcc at hi
        split_ifs at hi with hi'
        · rw [Pi.sub_apply, hqq i hi', sub_self]
        · exact absurd hi (by decide)) Nt m.2 (hocc m hm)
    let out : Fin Nt → (Fin B → X0 × Y0) → X0 × Y0 := fun j x =>
      (Mx j).toLinearMap.prodMap (Mz j).toLinearMap (x (E.chain.gate j).data)
    have hadd := E.chain.blockRun_add _ _ _ TeleChain.linkXZ_add q' (q - q') out out out
      (fun k F G => by simp only [out, Pi.add_apply, map_add]) Nt m.2
    rw [add_sub_cancel] at hadd
    simp only [TeleChain.logicalRun]
    rw [hadd]
    simp only [TeleChain.logicalRun] at h0
    rw [h0, add_zero]
  have hSp0 : ∀ j, ∀ v ∈ (BlockCSS.cssPhase (V0 j)).map pairSymp.toLinearMap,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        (fun i => (rdx.prod rdz) (initBlock E.init₁ E.init₂ (Pi.single j (fstBlock v))
          (Pi.single j (sndBlock v)) i)) ∈
          initReadSpace (rdx.prod rdz) E.init₁ E.init₂ V0 := by
    intro j v hv
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hv
    rw [LinearEquiv.coe_coe, fstBlock_pairSymp_eq_halfL, sndBlock_pairSymp_eq_halfR]
    exact ⟨LinearMap.mem_ker.1 (hVf j q hq).1, LinearMap.mem_ker.1 (hVf j q hq).2,
      initRead_single_mem (rdx.prod rdz) _ _ V0 hq⟩
  have hπ : pushforward
      (fun r : E.labs → Bool => fun i => (rdx.prod rdz) (E.tapeInit (CSSLine.ext r) i))
      (unifLabTape E.labs) =
        LogicalCSS.unifOn (initReadSpace (rdx.prod rdz) E.init₁ E.init₂ V0) := by
    rw [E.pushforward_tapeInit_labs (rdx.prod rdz), funext hV0]
  have hfin : ∀ m ∈ fin, E.chain.start + E.chain.period * Nt ≤ m.1 := fun m hm => by
    rw [(hfinL m hm).1, Fin.val_last]
    exact E.chain.start_add_le
  refine le_of_eq_of_le ?_ (h.tvDist_born_init_le hVd E.chain E.init_le fin
    (stagger E.slot E.τX) (stagger E.slot E.τZ) decS hdecS decS₁ hdecS₁ _ E.effXE E.effZE hsX hsZ
    hKX hKZ G rdx rdz hrdx hrdz hrdX hrdZ β hl hr Mx Mz hadj hMx hMz _ E.init₁ E.init₂ E.init_ne
    V0 _ _ hJ hJD hSp0
    (fun j v hv => Submodule.mem_map.2 ⟨_, cssState_mem _ v hv, rfl⟩) w hw (E.engKernel _ _ κP)
    (E.engKernel_nonneg _ _ hκ0) (E.sum_engKernel _ _ hκ0 hκ1) (unifLabTape E.labs)
    (isProbDist_unifLabTape _) (fun r => E.tapeInit (CSSLine.ext r))
    (fun r i => E.hgpSympCheck_tapeInit
      (fun j _ hy => E.hgpSympCheck_half_of_pairSynFree hHX hHZ hc _ hy) _ i)
    (fun r => E.tapeAncL (CSSLine.ext r)) (fun r => E.tapeAncR (CSSLine.ext r))
    (fun r j => E.frame_tapeAncL_add_tapeAncR_mem G hA _ j)
    hπ E.finalBasis hfin fun m hm => E.chain.liveRun_of_occRun (hocc m hm))
  congr 1
  rw [E.physLaw_eq_frame hHX hHZ hd hL hc decS decS₁ _ (fun k => (G k).frame_mem_hgpSympStab)
    (rdx.prod rdz) hrd fin hfinL]
  simp only [teleOut_prod_basisPart hrdX hrdZ]
  simp only [← E.initTeleErrX_engSample G V0 ℓ, ← E.initTeleErrZ_engSample G V0 ℓ]
  rw [← E.pushforward_engSample]

end SingleShotBlocks.Phys.Spec
