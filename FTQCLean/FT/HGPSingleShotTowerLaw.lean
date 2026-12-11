/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysJunctionInput

/-!
# The law of the engine fed by the outputs of the unencoding towers

In Gottesman's protocol (`arXiv:1310.2984v3`, Sections 6–7 and Theorem 1) the ancilla pairs of
the teleported gates and the initial pairs are the outputs of preparation and unencoding towers,
which run under the same noise as the engine. This file defines the law of the composite
(`Spec.towerLaw`) and proves that it is the physical law `Spec.physLaw` of the engine with ideal
encoding networks and the residual errors of the towers injected on the pairs
(`Spec.towerLaw_eq_physLaw`), whenever every tower prepares the CSS state of its pair code.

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
record `s = s' + flip F` times the CSS state with the frame and the residual error at `s`
(`OutCirc.ppCoef_towerOut`). The residual depends on the ideal record, so the equality is a
mixture over the ideal records: the noisy records are reindexed by the ideal ones
(`Spec.recFlip`), which is possible because the adversary's kernel sees the fault set only and
not the records. The frame cancels against the record shift, the CSS state is the average over
the tape of the encoding network of its pair (`CSSInput.sum_ppCoef_sigmaTensor_cssRho_mul`), and
the residual is the error injected on the pair in `Spec.physLaw`
(`Spec.bornLaw_circ_faultOf`). The junction adds no counted location: the faults of the
composite are those of `Spec.physLaw`.

## Main definitions

* `SingleShotBlocks.Phys.Spec.towerIn`: the tensor product of the faulted outputs of the towers
  at their noisy records, on the pair inputs of `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.frameRec`: the record shift of the Pauli frames of the towers.
* `SingleShotBlocks.Phys.Spec.towerLaw`: the law of the composite.
* `SingleShotBlocks.Phys.Spec.recFlip`: the reindexing of the samples by the noisy records.

## Main statements

* `SingleShotBlocks.Phys.Spec.bornLawI_towerIn`: on one sample, the Born law of the engine on
  the outputs of the towers at the noisy records `recFlip`, with the frame shift, is the weight
  of the ideal records times the law of the engine with ideal encoding networks and the
  residuals injected.
* `SingleShotBlocks.Phys.Spec.towerLaw_eq_physLaw`: the law of the composite is the physical
  law, when every tower prepares the CSS state of its pair code.

**Scope restriction:** the statement inherits the restrictions of `Spec.physLaw` other than the
ideal encoding networks (`FTQCLean.FT.HGPSingleShotPhysLaw`). The adversary's kernel depends on
the fault set only, not on the outcomes of the towers or of the engine. The initial pairs wait
from the end of their towers to the first round without counted locations
(`docs/paper-gaps/gottesman_unencoding.tex`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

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
            (fun l => E.faultOf Fe 0 l.1) ωJ)) o) := by
  set s' := E.noisyRec X n Ψ tc s with hs'
  set res : ∀ c, Symp (Q ⊕ Q) F2 := fun c => (steaneUnenc.lev (X c) (n c)).residual
    (steaneUnenc.frLev (X c) decTrX decTrZ (n c)) (towerFault Ψ tc c) (s c) with hres
  set wfX : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (Symp.x (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2 with hwfX
  set wfZ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (Symp.z (steaneUnenc.frLev (X p.1) decTrX decTrZ (n p.1) (s' p.1))) p.2 with hwfZ
  set wrX : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (fun o => pairSymp (res p.1) (xCoord o)) p.2 with hwrX
  set wrZ : (Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool := fun p =>
    ofF (fun o => pairSymp (res p.1) (zCoord o)) p.2 with hwrZ
  set FJ : E.labsJ → Fault := fun l => E.faultOf Fe 0 l.1 with hFJ
  set gJ := grecord (E.circJ rdo) (Function.extend E.pairIn wfX 0)
    (Function.extend E.pairIn wfZ 0) 0 0 with hgJ
  set f : ((Σ _ : Fin (Nt + Ni), Q ⊕ Q) → Bool) → (E.labsJ → Bool) → E.labsJ → Bool :=
    fun t ωJ => grecord (E.circJ rdo) (Function.extend E.pairIn (E.encPtX t + wrX) 0)
      (Function.extend E.pairIn (E.encPtZ t + wrZ) 0) FJ ωJ with hf
  -- the coefficients of the outputs of the towers
  have hcoef : ∀ a b, ppCoef (sigmaTensor fun c =>
      (steaneUnenc.lev (X c) (n c)).towerOut (towerFault Ψ tc c) (s' c)) a b =
      (recWeight s : ℂ) * ppCoef (sigmaTensor fun c => cssRho (E.code c))
        (a + (wrX + wfX)) (b + (wrZ + wfZ)) := by
    intro a b
    rw [ppCoef_sigmaTensor, ppCoef_sigmaTensor, recWeight, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [OutCirc.ppCoef_towerOut _ (hprep c), E.noisyRec_add_flip X n Ψ tc s c]
    congr 2
    · funext q
      simp only [Pi.add_apply, map_add, ofF_add, hwfX, hwrX, pairSymp_xCoord, hres]
      exact congrArg _ (add_comm _ _)
    · funext q
      simp only [Pi.add_apply, map_add, ofF_add, hwfZ, hwrZ, pairSymp_zCoord, hres]
      exact congrArg _ (add_comm _ _)
  -- the record distribution at one record
  have hrec : ∀ r, recDistI (E.circJ rdo) (E.towerIn X n Ψ tc s') FJ r =
      recWeight s * (((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ *
        ∑ t, lawOf (f t) (r + gJ)) :=
    fun r => recDistI_outExt_cssRho E.enc (E.circJ rdo) E.pairIn E.prepFirst_circProgJ _ _
      wrX wfX wrZ wfZ hcoef FJ r
  refine (E.bornLawI_circJ_shift rdo _ _ FJ o).trans ?_
  have hr : ∀ r : (E.circJ rdo).L → Bool,
      (if rdo (CSSLine.ext (r + gJ) + E.frameRec X n rdo s') = o then
        recDistI (E.circJ rdo) (E.towerIn X n Ψ tc s') FJ (r + gJ) else 0) =
      if (E.circJ rdo).readout r = o then recWeight s *
        (((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ * ∑ t, lawOf (f t) r) else 0 := by
    intro r
    have h1 : CSSLine.ext (r + gJ) + E.frameRec X n rdo s' = CSSLine.ext r :=
      (congrArg (· + CSSLine.ext gJ) (CSSLine.ext_add_bool r gJ)).trans (add_add_cancel_bool _ _)
    rw [h1, hrec, add_add_cancel_bool]
    rfl
  refine ((Equiv.sum_comp (Equiv.addRight gJ) _).symm.trans
    (Finset.sum_congr rfl fun r _ => hr r)).trans ?_
  have e : ∀ r, (if (E.circJ rdo).readout r = o then recWeight s *
      (((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ * ∑ t, lawOf (f t) r) else 0) =
      recWeight s * (((2 : ℝ) ^ Fintype.card (Σ _ : Fin (Nt + Ni), Q ⊕ Q))⁻¹ *
        ∑ t, if (E.circJ rdo).readout r = o then lawOf (f t) r else 0) := by
    intro r
    split_ifs <;> simp
  refine (Finset.sum_congr rfl fun r _ => e r).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun t _ => sum_ite_lawOf (f t) _ o

/-! ### The law -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The towers feeding the engine give the physical law** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and Sections 6–7): when every tower prepares, with its tracking rule, the CSS state of
the pair code of its pair, the law of the engine fed by the faulted towers, with the controller
reading the record shifted by the frames of the towers, is the physical law of the composite
circuit, sample by sample of the joint noise. -/
theorem towerLaw_eq_physLaw [DecidableEq Out] (hT : 0 < T)
    (hprep : ∀ c, (steaneUnenc.lev (X c) (n c)).Prepares
      (steaneUnenc.frLev (X c) decTrX decTrZ (n c)) (cssRho (E.code c)))
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.towerLaw X n rdo w κP = E.physLaw X n rdo w κP := by
  funext o
  refine ((E.recFlip X n).sum_comp _).symm.trans (Finset.sum_congr rfl fun ω _ => ?_)
  refine (congrArg (w ω.1.1 * κP ω.1.1 ω.1.2 * ·) (E.bornLawI_towerIn X n rdo hprep ω.1.1
    ω.1.2.2 (E.cellFault X n ω.1.1 ω.1.2.1) ω.2 o)).trans ?_
  refine Eq.trans ?_ (congrArg (jointWeight w κP ω * ·) (E.bornLaw_circ_faultOf rdo hT
    (E.cellFault X n ω.1.1 ω.1.2.1) (towerAnc X n ω) o)).symm
  simp only [jointWeight, mul_assoc]
  rfl

end SingleShotBlocks.Phys.Spec
