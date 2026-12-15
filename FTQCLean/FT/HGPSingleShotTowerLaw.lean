/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputDensity
import FTQCLean.FT.Tower.PhysJunctionInput
import FTQCLean.FT.Tower.Steane.CSSTowerPrepares
import FTQCLean.FT.SingleShotJointPull

/-!
# The law of the engine fed by the outputs of the unencoding towers

In Gottesman's protocol (`arXiv:1310.2984v3`, Sections 6–7 and Theorem 1) the ancilla pairs of
the teleported gates and the initial pairs are the outputs of preparation and unencoding towers,
which run under the same noise as the engine. This file defines the law of the composite
(`Spec.towerLaw`) and proves that it is the intermediate law `Spec.physLawIn` of the engine on the
prepared pair states conjugated by the residual errors of the towers, whenever every tower
prepares its pair state (`Spec.towerLaw_eq_physLawIn`). It also reads a read-out after the part
read in a basis as the selection of that basis (`Spec.teleOut_prod_basisPart`).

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
which leaves the pair states conjugated by the residuals (`Spec.physLawIn`).

## Main definitions

* `SingleShotBlocks.Phys.Spec.towerIn`: the tensor product of the faulted outputs of the towers
  at their noisy records, on the pair inputs of `Spec.circJ`.
* `SingleShotBlocks.Phys.Spec.frameRec`: the record shift of the Pauli frames of the towers.
* `SingleShotBlocks.Phys.Spec.towerLaw`: the law of the composite.
* `SingleShotBlocks.Phys.Spec.recFlip`: the reindexing of the samples by the noisy records,
  for any family of towers.
* `CSSInput.conjSigma`: a tensor product of states, each conjugated by a Pauli operator.
* `SingleShotBlocks.Phys.Spec.towerRes`, `SingleShotBlocks.Phys.Spec.cellFault`: the residual
  error of a tower at its ideal record and the cell faults of a sample, for any family of towers.
* `SingleShotBlocks.Phys.Spec.physLawIn`: the intermediate law on arbitrary pair states.

## Main statements

* `SingleShotBlocks.Phys.Spec.bornLawI_towerIn_gen`: on one sample, the Born law of the engine
  on the outputs of towers preparing any pair states `ρ c`, at the noisy records `recFlip`, with
  the frame shift, is the weight of the ideal records times the Born law of the engine on the
  states `ρ c` conjugated by the residuals.
* `SingleShotBlocks.Phys.Spec.towerLaw_eq_physLawIn`: the law of the composite is the
  intermediate law `physLawIn`, when every tower prepares its pair state.
* `SingleShotBlocks.Phys.Spec.cellFault_pull`, `SingleShotBlocks.Phys.Spec.towerRes_pull`: the
  cell faults and the residual errors of a sample read on a subfamily of the towers
  (`ConstantOverheadJointNoise.JointSampleOf.pull`) are those of the sample.
* `SingleShotBlocks.Phys.Spec.teleOut_prod_basisPart`: a read-out after the part read in a
  basis is the selection of that basis.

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

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 6–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace CSSInput

/-! ### Shifted states on the unprepared qubits -/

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

/-! ### The samples of the joint noise of a family of towers -/

section Towers

variable {Ot : Type} {N : ℕ} {Y : Fin N → Circ Ot}

/-- **The cell faults of a sample**: the adversary's fault on every faulty counted location, no
fault on the other counted locations. -/
def cellFault (Ψ : Finset (JointLoc Y E.Cells)) (Fe : E.Cells → Fault) : E.Cells → Fault :=
  fun l => if l ∈ Ψ.toLeft then Fe l else 0

/-- **The noisy records of the towers**: the ideal record `s c` of tower `c` plus the flip of its
faults on the fault set `Ψ` (`FTQCLean.Tower.Circ.out_eq`). -/
noncomputable def noisyRec (Ψ : Finset (JointLoc Y E.Cells)) (tc : TowerChoice Y)
    (s : TowerRec Y) : TowerRec Y :=
  fun c => s c + (Y c).frag.flip (towerFault Ψ tc c)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem noisyRec_add_flip (Ψ : Finset (JointLoc Y E.Cells)) (tc : TowerChoice Y)
    (s : TowerRec Y) (c : Fin N) :
    E.noisyRec Ψ tc s c + (Y c).frag.flip (towerFault Ψ tc c) = s c := by
  rw [noisyRec, add_assoc, F2.vec_add_self, add_zero]

variable (Y) in
/-- **The reindexing of the samples by the noisy records**: the sample with the ideal records
replaced by the noisy records of its faults, an involution. -/
noncomputable def recFlip : JointSampleOf Y E.Cells (E.Cells → Fault) ≃
    JointSampleOf Y E.Cells (E.Cells → Fault) where
  toFun ω := (ω.1, E.noisyRec ω.1.1 ω.1.2.2 ω.2)
  invFun ω := (ω.1, E.noisyRec ω.1.1 ω.1.2.2 ω.2)
  left_inv ω := Prod.ext rfl (funext fun c => E.noisyRec_add_flip ω.1.1 ω.1.2.2 ω.2 c)
  right_inv ω := Prod.ext rfl (funext fun c => E.noisyRec_add_flip ω.1.1 ω.1.2.2 ω.2 c)

/-- **The residual error of tower `c`** of a family `Z` of towers: the residual of tower `c` with
its faults on the fault set `Ψ` (the adversary's Pauli choices `tc`) at its ideal record
`s c`. -/
noncomputable def towerRes (Z : Fin N → PairTower Ot Q)
    (Ψ : Finset (JointLoc (towerCircs Z) E.Cells)) (tc : TowerChoice (towerCircs Z))
    (s : TowerRec (towerCircs Z)) (c : Fin N) :
    Symp (Q ⊕ Q) F2 :=
  (Z c).out.residual (Z c).fr (towerFault Ψ tc c) (s c)

omit [Fintype CX] [Fintype CZ] in
/-- The cell faults of a sample read on the towers `π c` are those of the sample. -/
theorem cellFault_pull {M : ℕ} (π : Fin M ↪ Fin N) {C : Type*}
    (ω : JointSampleOf Y E.Cells C) (Fe : E.Cells → Fault) :
    E.cellFault (ω.pull π).1.1 Fe = E.cellFault ω.1.1 Fe := by
  funext l
  simp only [cellFault, toLeft_pull]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The residual error of tower `c` of a sample read on the towers `π c` is that of tower
`π c`. -/
theorem towerRes_pull (Z : Fin N → PairTower Ot Q) {M : ℕ} (π : Fin M ↪ Fin N) {C : Type*}
    (ω : JointSampleOf (towerCircs Z) E.Cells C) (c : Fin M) :
    E.towerRes (fun c => Z (π c)) (ω.pull π).1.1 (ω.pull π).1.2.2 (ω.pull π).2 c =
      E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (π c) := by
  simp only [towerRes]
  rw [towerFault_pull π ω c]
  rfl

end Towers

variable {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Q ⊕ Q)) (n : Fin (Nt + Ni) → ℕ)

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-! ### The intermediate law on arbitrary pair states -/

variable (ρ : Fin (Nt + Ni) → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law on the pair states `ρ`** (Gottesman `arXiv:1310.2984v3`, Theorem 1
and Sections 6–7): the mixture, over the samples `ω` of the joint noise of law
`jointWeightRec w (fun Ψ _ => κP Ψ)`, of the Born law of the engine with the pairs as inputs
(`Spec.circJ`) on the tensor product of the states `ρ c` of the pairs, each conjugated by the
residual error of its tower at the ideal records of `ω` (`Spec.towerRes`), with the cell faults
of `ω`. -/
noncomputable def physLawIn [DecidableEq Out] (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
    jointWeightRec w (fun Ψ _ => κP Ψ) ω * bornLawI (E.circJ rdo)
      (outExt E.pairIn (conjSigma (E.towerRes (fun c => steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2) ρ))
      (fun l => E.faultOf (E.cellFault ω.1.1 ω.1.2.1) 0 l.val) o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The inner laws of the intermediate law are probability laws**: if every `ρ c` is a density
matrix, the Born law of the engine on the residual-conjugated pair states is a probability law,
for every sample. -/
theorem isProbDist_physLawIn_inner [DecidableEq Out] [Fintype Out]
    (hρ : ∀ c, MTower.IsDensity (ρ c)) (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (tc : TowerChoice (steaneTowers X n)) (s : TowerRec (steaneTowers X n))
    (F : E.labsJ → Fault) :
    IsProbDist (bornLawI (E.circJ rdo)
      (outExt E.pairIn (conjSigma (E.towerRes (fun c => steanePT (X c) (n c)) Ψ tc s) ρ)) F) :=
  isProbDist_bornLawI (E.circJ rdo) (isDensity_outExt E.pairIn (isDensity_conjSigma _ hρ)) F

end SingleShotBlocks.Phys.Spec

/-! ### Read-outs in a basis -/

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

end SingleShotBlocks.Phys.Spec
