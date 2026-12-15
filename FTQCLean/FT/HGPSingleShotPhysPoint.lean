/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLaw
import FTQCLean.FT.HGPSingleShotTeleportDefect
import FTQCLean.FT.Tower.CSSInputAdaptiveFault
import FTQCLean.FT.Tower.PhysTimeRank

/-!
# The engine on arbitrary pair states, sample by sample

In Gottesman's protocol (`arXiv:1310.2984v3`, Theorem 1 and Sections 5–7) the engine runs on the
outputs of the towers, which are the prepared pair states up to residual Pauli errors
(`SingleShotBlocks.Phys.Spec.physLawIn`). On one sample of the joint noise, the Born law of the
engine on such inputs expands over the points of the phase-point expansion of the pair states
(`CSSInput.recDistI_outExt`). This file computes the controller's read-out at every such point on
a good sample, and from it the Born law itself.

The point of the pairs is arbitrary: its halves need only have zero syndrome, with no relation to
the codes of the pairs. It is read as the zero point of the encoding networks of the physical
circuit plus an error injected on the pairs (`Spec.faultOf`), so the controller lemmas of the
physical circuit apply unchanged. On a good sample (`SingleShotCSS.TeleInitGood`, which covers
every extra point of the pairs with halves of zero syndrome), the read-out at the input point
`y + r` (`r` the residual errors of the towers) is the logical run of the read-outs of
`y + r + R`, `R` the representatives of the residuals, in which step `k` is shifted by the
read-out of the failure of the pair relation of its ancilla pair
(`SingleShotCSS.teleOut_eq_pairLogicalRun_of_good`). If every shift `r + R` stabilizes its pair
state and the coefficients of the pair states live on points with halves of zero syndrome,
the shift `r + R` is absorbed by the coefficients, and the Born law on the good sample is the
signed pushforward `CSSInput.ppPush` of the coefficients of the pair states along that logical
read-out. This holds for cell faults chosen on the record by a causal strategy
(`Spec.CausalStrat`): the fault at a counted location is a function of the outcomes of the engine
in strictly earlier rounds, and not of the outcomes of the same or later rounds nor of the
quantum state; the sample must then be good for the cell faults chosen on every record.

## Main definitions

* `CSSInput.bitPairVec`: the vector of a pair of bit vectors on the qubits of all pairs, as one
  error vector of two blocks per pair.
* `SingleShotBlocks.Phys.Spec.pairLogicalOut`: the shifted logical run of the read-outs of the
  errors of the pairs.
* `SingleShotBlocks.Phys.Spec.pairFrameOut`: the carried frame of the errors of the pairs on the
  output block of a gate right after the gate.
* `ConstantOverheadJointNoise.JointSampleOf.withChoice`: a sample with another choice of the
  adversary at the circuit locations.
* `SingleShotBlocks.Phys.Spec.CausalStrat`, `SingleShotBlocks.Phys.Spec.Strategy`,
  `SingleShotBlocks.Phys.Spec.constStrat`: the causal strategies of the cell faults, and the
  strategy of fixed cell faults.
* `SingleShotBlocks.Phys.Spec.stratLawI`: the Born law of the engine under a causal strategy.

## Main statements

* `CSSInput.sum_causalFault_outExt_eq_ppPush`: the Born law under a causal adaptive Pauli
  adversary, on a state whose read-out is constant on the runs from every point of its support, is
  the signed pushforward of its coefficients.
* `CSSInput.ppPush_conjSigma`, `CSSInput.ppPush_sigmaTensor_shift`: the signed pushforward of a
  Pauli conjugate of a tensor product, and its invariance under the stabilizers of the factors.
* `SingleShotBlocks.Phys.Spec.ext_grecord_circJ_faultOf`,
  `SingleShotBlocks.Phys.Spec.errXZ_faultOf_cellFault`: the record of the engine at a point of the
  pairs is a record of the physical circuit, and its error vectors on a sample.
* `SingleShotBlocks.Phys.Spec.readout_grecord_circJ_of_good`: on a good sample, the controller's
  read-out of the engine at the input point `y` plus the residuals of the towers is the shifted
  logical run.
* `SingleShotBlocks.Phys.Spec.frameOut_grecord_circJ_of_good`: on a good sample, the controller's
  frame after a gate at the input point `y` plus the residuals of the towers is the carried frame
  of the errors of the pairs.
* `SingleShotBlocks.Phys.Spec.causalF_circJ_cellFault`: a causal strategy is a causal adaptive
  Pauli adversary of the engine.
* `SingleShotBlocks.Phys.Spec.stratLawI_eq_ppPush_of_readout`: on a sample, the Born law of the
  engine under a causal strategy, whose read-out at every shifted point is a function of the
  shifted point, is the signed pushforward of the coefficients of the pair states along that
  function.
* `SingleShotBlocks.Phys.Spec.stratLawI_eq_ppPush_of_good`: on a sample good for every choice of
  the strategy, the Born law of the engine on the pair states conjugated by the residuals is the
  signed pushforward of the coefficients of the pair states along the shifted logical run.
* `SingleShotBlocks.Phys.Spec.stratLawI_ctrlF_eq_ppPush_of_good`: the same with the controller's
  frames after the gates added to the read-out, pushed along the carried frames.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace CSSInput

/-! ### Born laws as signed pushforwards -/

/-- **A Born law under a causal Pauli adversary with constant read-outs on the support is a
signed pushforward**: let the bases `bas r` and the Pauli faults `F r` be chosen causally on the
record (`CSSInput.CausalF`), and let every qubit outside the image of `out` be prepared before it
is used. If from every point `(a, b)` with nonzero coefficient of `σ`, every record `r` that the
run with the tape `ω` and the choices made on `r` produces is read as `h a b`, then the Born law
of the records read as `o` on `σ ⊗ |0…0⟩⟨0…0|`, each computed with the bases and faults chosen on
it, is the signed pushforward of the coefficients of `σ` along `h`. Faults and bases that do not
depend on the record give the Born law `bornLawI`. -/
theorem sum_causalFault_outExt_eq_ppPush {Out I : Type} [DecidableEq Out] {C : Circuit Out}
    {bas : (C.L → Bool) → C.L → Bool} {F : (C.L → Bool) → C.L → Fault} {rk : C.L → ℕ}
    (hc : CausalF C bas F rk) [Fintype I] [DecidableEq I] (out : I ↪ C.Q)
    (hP : PrepFirst (Set.range out) C.prog) (σ : Matrix (I → F2) (I → F2) ℂ)
    (h : (I → Bool) → (I → Bool) → Out)
    (hh : ∀ a b, ppCoef σ a b ≠ 0 → ∀ r ω, grecord (rebase C (bas r)) (Function.extend out a 0)
      (Function.extend out b 0) (F r) ω = r → C.readout r = h a b) (o : Out) :
    ∑ r, (if C.readout r = o then recDistI (rebase C (bas r)) (outExt out σ) (F r) r else 0) =
      ppPush σ h o := by
  have hlaw : ∀ (r : C.L → Bool) (x z : C.Q → Bool),
      lawOf (fun ω => grecord (rebase C (bas r)) x z (F r) ω) r =
        lawOf (fun ω => grs bas F x z ω) r := fun r x z => by
    unfold lawOf
    exact congrArg (fun s : Finset (C.L → Bool) => (#s : ℝ) / 2 ^ Fintype.card C.L)
      (Finset.filter_congr fun ω _ => grec_eq_iff_grs hc x z ω r)
  have e : ∀ r, (if C.readout r = o then recDistI (rebase C (bas r)) (outExt out σ) (F r) r
      else 0) = (∑ a, ∑ b, ppCoef σ a b * ((if C.readout r = o then
        lawOf (fun ω => grs bas F (Function.extend out a 0) (Function.extend out b 0) ω) r
        else 0 : ℝ) : ℂ)).re := by
    intro r
    rw [recDistI_outExt (rebase C (bas r)) out hP]
    simp only [hlaw]
    split_ifs <;> simp
  unfold ppPush
  rw [Finset.sum_congr rfl fun r _ => e r, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_ite_lawOf]
  by_cases h0 : ppCoef σ a b = 0
  · simp [h0]
  · rw [show (fun ω => C.readout (grs bas F (Function.extend out a 0) (Function.extend out b 0)
        ω)) = fun _ => h a b from funext fun ω =>
        hh a b h0 _ ω ((grec_eq_iff_grs hc _ _ ω _).2 rfl), lawOf_eq_sum_div]
    split_ifs with hab
    · simp
    · simp

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] {α : Type} [DecidableEq α]

/-- **The signed pushforward of a Pauli conjugate of a tensor product** along a map is that of
the tensor product along the map precomposed with the shift by the bits of the Pauli operators. -/
theorem ppPush_conjSigma (v : ∀ i, Symp (B i) F2) (ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ)
    (g : ((Σ i, B i) → Bool) → ((Σ i, B i) → Bool) → α) :
    ppPush (conjSigma v ρ) (fun x z => g (x + fun p => ofF (Symp.x (v p.1)) p.2)
      (z + fun p => ofF (Symp.z (v p.1)) p.2)) = ppPush (sigmaTensor ρ) g := by
  funext o
  unfold ppPush
  simp only [ppCoef_conjSigma]
  exact congrArg Complex.re
    (sum_sum_add_right (fun x z => if g x z = o then ppCoef (sigmaTensor ρ) x z else 0) _ _)

/-- **The signed pushforward of a tensor product is invariant under the stabilizers of the
factors**: shifting the points by the bits of Pauli operators `v i` fixing the factors `ρ i` does
not change it. -/
theorem ppPush_sigmaTensor_shift {ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ}
    (v : ∀ i, Symp (B i) F2) (hv : ∀ i, v i ∈ stateStab (ρ i))
    (g : ((Σ i, B i) → Bool) → ((Σ i, B i) → Bool) → α) :
    ppPush (sigmaTensor ρ) (fun x z => g (x + fun p => ofF (Symp.x (v p.1)) p.2)
      (z + fun p => ofF (Symp.z (v p.1)) p.2)) = ppPush (sigmaTensor ρ) g := by
  have hc : ∀ x z, ppCoef (sigmaTensor ρ) x z = ppCoef (sigmaTensor ρ)
      (x + fun p => ofF (Symp.x (v p.1)) p.2) (z + fun p => ofF (Symp.z (v p.1)) p.2) := by
    intro x z
    rw [ppCoef_sigmaTensor, ppCoef_sigmaTensor]
    refine Finset.prod_congr rfl fun i _ =>
      (ppCoef_add_of_mem_stateStab (hv i) (fun q => x ⟨i, q⟩) fun q => z ⟨i, q⟩).trans
        (congrArg₂ (ppCoef (ρ i)) (funext fun q => ?_) (funext fun q => ?_)) <;> rfl
  funext o
  unfold ppPush
  congr 1
  refine Eq.trans ?_ (sum_sum_add_right (fun x z => if g x z = o then ppCoef (sigmaTensor ρ) x z
    else 0) (fun p => ofF (Symp.x (v p.1)) p.2) fun p => ofF (Symp.z (v p.1)) p.2)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  rw [hc x z]

end Sigma

/-! ### Points of pairs as error vectors -/

section Pairs

variable {N : ℕ} {Q : Type}

/-- **The error vector of pair `c` of a point** `(x, z)` on the qubits of all pairs: the vector
of two blocks whose `X` part is the bits of `x` on pair `c` and whose `Z` part is those of `z`,
in the coordinates of `pairSymp`. -/
noncomputable def bitPairVec (x z : (Σ _ : Fin N, Q ⊕ Q) → Bool) (c : Fin N) :
    (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2 :=
  pairSymp (Symp.mk (toF fun o => x ⟨c, o⟩) (toF fun o => z ⟨c, o⟩))

/-- The error vector of pairs is additive. -/
theorem bitPairVec_add (x z x' z' : (Σ _ : Fin N, Q ⊕ Q) → Bool) (c : Fin N) :
    bitPairVec (x + x') (z + z') c = bitPairVec x z c + bitPairVec x' z' c := by
  rw [bitPairVec, bitPairVec, bitPairVec, ← map_add, Symp.mk_add, ← toF_add, ← toF_add]
  rfl

/-- The error vector of pairs of the bits of the `X` and `Z` parts of symplectic vectors `v c` is
the vector of `v c`. -/
theorem bitPairVec_ofF (v : Fin N → Symp (Q ⊕ Q) F2) (c : Fin N) :
    bitPairVec (fun p => ofF (Symp.x (v p.1)) p.2) (fun p => ofF (Symp.z (v p.1)) p.2) c =
      pairSymp (v c) := by
  rw [bitPairVec]
  congr 1
  simp only [toF_ofF]
  exact Symp.mk_x_z (v c)

/-- The bits of the `X` coordinates of the error vectors of a point are its `X` bits. -/
theorem ofF_bitPairVec_xCoord (x z : (Σ _ : Fin N, Q ⊕ Q) → Bool) :
    (fun p : Σ _ : Fin N, Q ⊕ Q => ofF (fun o => bitPairVec x z p.1 (xCoord o)) p.2) = x := by
  funext p
  simp only [bitPairVec, pairSymp_xCoord, Symp.x_mk]
  exact congrFun (ofF_toF fun o => x ⟨p.1, o⟩) p.2

/-- The bits of the `Z` coordinates of the error vectors of a point are its `Z` bits. -/
theorem ofF_bitPairVec_zCoord (x z : (Σ _ : Fin N, Q ⊕ Q) → Bool) :
    (fun p : Σ _ : Fin N, Q ⊕ Q => ofF (fun o => bitPairVec x z p.1 (zCoord o)) p.2) = z := by
  funext p
  simp only [bitPairVec, pairSymp_zCoord, Symp.z_mk]
  exact congrFun (ofF_toF fun o => z ⟨p.1, o⟩) p.2

end Pairs

end CSSInput

namespace ConstantOverheadJointNoise

/-- **A sample with another choice of the adversary at the circuit locations**: the fault path,
the tower faults and the ideal records of `ω`, with the choice `x` at the circuit locations. -/
def JointSampleOf.withChoice {N : ℕ} {Out : Type} {Y : Fin N → Circ Out} {α C C' : Type*}
    (ω : JointSampleOf Y α C) (x : C') : JointSampleOf Y α C' :=
  ((ω.1.1, (x, ω.1.2.2)), ω.2)

end ConstantOverheadJointNoise

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF ComposableFT ExtractionSchedule ConstantOverheadCircuit

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-- **The shifted logical run of the errors of the pairs** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–445): the logical run, with the links `lk` and the gate actions `M`, from the
read-outs by `rd` of the initial errors of the blocks from the errors `v (Fin.natAdd Nt j)` of the
initial pairs, in which step `k` is shifted by the read-out of the failure
`Γ k (fstBlock u) + sndBlock u` of the pair relation of the error `u = v (Fin.castAdd Ni k)` of
its ancilla pair. -/
noncomputable def pairLogicalOut {O : Type*} [AddCommGroup O] [Module F2 O]
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (lk : Fin B × Fin B → (Fin B → O) → Fin B → O) (M : Fin Nt → O →ₗ[F2] O)
    (v : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) : Fin B → O :=
  E.chain.pairLogicalRun lk M
    (fun i => rd (initErr E.init₁ E.init₂ (fun j => v (Fin.natAdd Nt j)) i))
    (fun k => rd (Γ k (fstBlock (v (Fin.castAdd Ni k))) + sndBlock (v (Fin.castAdd Ni k)))) Nt

/-- **The carried frame of the errors of the pairs after a gate** (Gottesman
`arXiv:1310.2984v3`, Section 5 and Section 6, eqs. (28)–(29)): on the output block of gate `k`
right after gate `k`, the carried second halves of the errors `p j = v (Fin.castAdd Ni j)` of the
ancilla pairs plus the carried defects `Γ j (fstBlock (p j)) + sndBlock (p j)`, both started from
the initial errors of the blocks from the errors `v (Fin.natAdd Nt j)` of the initial pairs, read
by `rd`. -/
def pairFrameOut {O : Type*} [AddCommGroup O] [Module F2 O]
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (v : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) (k : Fin Nt) : O :=
  rd (E.chain.blockRun TeleChain.linkSymp (initErr E.init₁ E.init₂ fun j => v (Fin.natAdd Nt j))
      (fun j _ => sndBlock (v (Fin.castAdd Ni j))) (k + 1) (E.chain.gate k).anc₂ +
    E.chain.blockRun TeleChain.linkSymp (initErr E.init₁ E.init₂ fun j => v (Fin.natAdd Nt j))
      (fun j F => Γ j (fstBlock (v (Fin.castAdd Ni j))) + sndBlock (v (Fin.castAdd Ni j)) +
        Γ j (F (E.chain.gate j).data)) (k + 1) (E.chain.gate k).anc₂)

/-- **The tape quantities of a tape on the labels of the engine with the pairs as inputs
vanish**: such a tape reads `false` on the labels of the pairs. -/
theorem tapes_ext_labsJ {Out : Type} (rdo : (E.Lab → Bool) → Out) (ωJ : E.labsJ → Bool) :
    E.tapeInit (CSSLine.ext fun l : (E.circ rdo).L => CSSLine.ext ωJ l.val) = 0 ∧
      E.tapeAncL (CSSLine.ext fun l : (E.circ rdo).L => CSSLine.ext ωJ l.val) = 0 ∧
      E.tapeAncR (CSSLine.ext fun l : (E.circ rdo).L => CSSLine.ext ωJ l.val) = 0 := by
  have hp0 : ∀ c, E.pairPt (CSSLine.ext fun l : (E.circ rdo).L => CSSLine.ext ωJ l.val) c = 0 := by
    intro c
    refine (E.pairPt_ext (CSSLine.ext ωJ) c).trans ?_
    have e : (fun o => bf (CSSLine.ext ωJ (E.lEP c o))) = 0 := funext fun o => by
      simp only [CSSLine.ext]
      split_ifs with h
      · exact absurd (E.isPair_of_mem_labsJ h) (by simp [lEP, isPair])
      · rfl
    rw [pairPt, e, map_zero]
  refine ⟨funext fun i => ?_, funext fun k => ?_, funext fun k => ?_⟩
  · simp [tapeInit, hp0, initBlock]
  · simp [tapeAncL, hp0]
  · simp [tapeAncR, hp0]

/-- **The record of the engine with the pairs as inputs at a point of the pairs is the record of
the physical circuit** with the error `a` of the pairs injected on the pairs (`Spec.faultOf`) and
the tape extended by `false` on the labels of the pairs. -/
theorem ext_grecord_circJ_faultOf {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (Fe : E.Cells → Fault) (a : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (ωJ : E.labsJ → Bool) :
    CSSLine.ext (grecord (E.circJ rdo)
        (Function.extend E.pairIn (fun p => ofF (fun o => a p.1 (xCoord o)) p.2) 0)
        (Function.extend E.pairIn (fun p => ofF (fun o => a p.1 (zCoord o)) p.2) 0)
        (fun l => E.faultOf Fe 0 l.val) ωJ) =
      CSSLine.ext ((E.circ rdo).record (E.circFault (E.faultOf Fe a))
        fun l => CSSLine.ext ωJ l.val) := by
  set ωL : E.Lab → Bool := CSSLine.ext ωJ
  have hpt : ∀ c, E.pairPt ωL c = 0 := fun c => by
    have e : (fun o => bf (ωL (E.lEP c o))) = 0 := funext fun o => by
      simp only [ωL, CSSLine.ext]
      split_ifs with h
      · exact absurd (E.isPair_of_mem_labsJ h) (by simp [lEP, isPair])
      · rfl
    rw [pairPt, e, map_zero]
  have h0x : (fun p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι =>
      ofF (Symp.x (0 : Symp (Qb κ ι ⊕ Qb κ ι) F2)) p.2) = 0 := rfl
  have h0z : (fun p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι =>
      ofF (Symp.z (0 : Symp (Qb κ ι ⊕ Qb κ ι) F2)) p.2) = 0 := rfl
  have hX : E.pairX (E.faultOf Fe a) ωL =
      Function.extend E.pairIn (fun p => ofF (fun o => a p.1 (xCoord o)) p.2) 0 := by
    rw [E.pairX_faultOf]
    simp only [hpt, h0x, zero_add]
  have hZ : E.pairZ (E.faultOf Fe a) ωL =
      Function.extend E.pairIn (fun p => ofF (fun o => a p.1 (zCoord o)) p.2) 0 := by
    rw [E.pairZ_faultOf]
    simp only [hpt, h0z, zero_add]
  have hF : (fun l : (E.circJ rdo).L => E.faultOf Fe a l.val) = fun l => E.faultOf Fe 0 l.val :=
    funext fun l => E.faultOf_of_isPair (E.isPair_of_mem_labsJ l.property) Fe a
  have hω : (fun l : (E.circJ rdo).L => ωL l.val) = ωJ := funext fun l => by
    simp only [ωL, CSSLine.ext, l.property, ↓reduceDIte]
    rfl
  have h := E.ext_record_circ rdo (E.faultOf Fe a) ωL
  rw [hX, hZ, hF, hω] at h
  exact h.symm

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The error vectors of the physical circuit at a point of the pairs, on a sample** (Gottesman
`arXiv:1310.2984v3`, §7): with the faults of the cells of a sample `ω` and the error `a` of the
pairs injected on the pairs, the engine's sector errors are the adversary's choice of the induced
engine sample on the effective locations of the faulty cells plus the injections of `a` on the
initial pairs and on the ancilla pairs, with the read-out flips of the induced sample. -/
theorem errXZ_faultOf_cellFault {Ot : Type} {N : ℕ} {Y : Fin N → FTQCLean.Tower.Circ Ot}
    (ω : JointSampleOf Y E.Cells (E.Cells → Fault))
    (a : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :
    E.errX (CSSLine.ext (E.circFault (E.faultOf (E.cellFault ω.1.1 ω.1.2.1) a))) =
        (restrictTo (ω.1.1.toLeft.toLeft.biUnion E.effXE) (E.engSample ω).1.2.1.1.1 +
            ∑ j, pairInjX (initPl (E.chain.initRound E.init_le) E.init₁ E.init₂ j)
              (a (Fin.natAdd Nt j)) +
            ∑ k, pairInjX (E.chain.pl k) (a (Fin.castAdd Ni k)),
          readFlip ω.1.1.toLeft (E.engSample ω).1.2.1.1.2) ∧
      E.errZ (CSSLine.ext (E.circFault (E.faultOf (E.cellFault ω.1.1 ω.1.2.1) a))) =
        (restrictTo (ω.1.1.toLeft.toLeft.biUnion E.effZE) (E.engSample ω).1.2.1.2.1 +
            ∑ j, pairInjZ (initPl (E.chain.initRound E.init_le) E.init₁ E.init₂ j)
              (a (Fin.natAdd Nt j)) +
            ∑ k, pairInjZ (E.chain.pl k) (a (Fin.castAdd Ni k)),
          readFlip ω.1.1.toLeft (E.engSample ω).1.2.1.2.2) := by
  set Fe := E.cellFault ω.1.1 ω.1.2.1
  have hA : ∀ l, CSSLine.ext (E.circFault (E.faultOf Fe a)) (.inl l) ≠ 0 →
      l ∈ ω.1.1.toLeft := by
    intro l h
    by_contra hl
    refine h ?_
    rw [ext_circFault]
    split_ifs
    · exact ite_eq_right_iff.2 fun h => absurd h hl
    · rfl
  have hE := E.engErr_congr (F := CSSLine.ext (E.circFault (E.faultOf Fe a)))
    (G := CSSLine.ext (E.physFault ω)) fun l => by
      rw [physFault, ext_circFault, ext_circFault]
      rfl
  simp only [engErr, Prod.mk.injEq] at hE
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hE
  constructor
  · rw [E.errX_eq_event _ _ hA]
    simp only [E.injVec_ext_circFault, E.injVec_faultOf, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, h1, h2]
    rw [add_comm (∑ k : Fin Nt, _), add_assoc]
    rfl
  · rw [E.errZ_eq_event _ _ hA]
    simp only [E.injVec_ext_circFault, E.injVec_faultOf, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, h3, h4]
    rw [add_comm (∑ k : Fin Nt, _), add_assoc]
    rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The controller's read-out of the engine at a point of the pairs, on a good sample**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7). Let the run of the sample be good
(`SingleShotCSS.TeleInitGood`, with the residual subspaces `Sp`, `Sp0` of points with halves of
zero syndrome), and let `y` be any error of the pairs with halves of zero syndrome. Then for every
tape, the controller's final read-outs of the engine run from the point `r + y` of the pairs, `r`
the residual errors of the towers, with the faults of the cells of the sample, are the shifted
logical run `Spec.pairLogicalOut` of `r + y + R`, `R` the representatives of the residuals, each
reduced to the component of the final basis of its block. -/
theorem readout_grecord_circJ_of_good (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (hΓ0 : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [AddCommGroup Y0] [Module F2 Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → (rdx.prod rdz) (Γ j v) = M j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault))
    (hgood : TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX) (stagger E.slot E.τZ)
      decS decS₁ Γ E.effXE E.effZE
      (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) Sp Sp0 E.init₁ E.init₂
      (E.engSample ω))
    (y : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hy : ∀ c, hgpSympCheck H *ᵥ fstBlock (y c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (y c) = 0)
    (ωJ : E.labsJ → Bool) :
    (E.circJ (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin)).readout
      (grecord (E.circJ (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin))
        (Function.extend E.pairIn
          (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (xCoord o)) p.2) 0)
        (Function.extend E.pairIn
          (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (zCoord o)) p.2) 0)
        (fun l => E.faultOf (E.cellFault ω.1.1 ω.1.2.1) 0 l.val) ωJ) =
      fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
        (E.pairLogicalOut Γ (rdx.prod rdz) lk M (fun c => towerAnc X n ω c + y c +
          supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c)
            (pairRegion (towerReg X n ω c))) m.val.2) := by
  refine (congrArg (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin)
    (E.ext_grecord_circJ_faultOf _ (E.cellFault ω.1.1 ω.1.2.1)
      (fun c => towerAnc X n ω c + y c) ωJ)).trans ?_
  funext m
  obtain ⟨⟨t, i⟩, hm⟩ := m
  obtain ⟨rfl, hi⟩ := hfinL _ hm
  refine (E.physOut_record_eq_teleOut hHX hHZ hd hL hc _ _
    (E.encFree_ext_circFault (E.encFree_faultOf _ _)) _ decS decS₁ Γ hΓS
    (rdx.prod rdz) hrd hi).trans ?_
  obtain ⟨hI, hAL, hAR⟩ := E.tapes_ext_labsJ (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin) ωJ
  obtain ⟨hX, hZ⟩ := E.errXZ_faultOf_cellFault ω fun c => towerAnc X n ω c + y c
  have hsf : ∀ c, hgpSympCheck H *ᵥ fstBlock (towerAnc X n ω c + y c +
      supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c) (pairRegion (towerReg X n ω c))) = 0 ∧
      hgpSympCheck H *ᵥ sndBlock (towerAnc X n ω c + y c +
      supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c) (pairRegion (towerReg X n ω c))) =
        0 := fun c => by
    have hmem : towerAnc X n ω c + supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c)
        (pairRegion (towerReg X n ω c)) ∈ Fin.append Sp Sp0 c := hgood.1 c
    obtain ⟨e1, e2⟩ := hSp c _ hmem
    obtain ⟨e3, e4⟩ := hy c
    rw [add_right_comm]
    exact ⟨by rw [map_add fstBlock _ (y c), mulVec_add, e1, e3, add_zero],
      by rw [map_add sndBlock _ (y c), mulVec_add, e2, e4, add_zero]⟩
  have he0 := (prep_defect_mem E.init₁ E.init₂ (rdx.prod rdz) ⊤ _ fun j =>
    ⟨(hsf (Fin.natAdd Nt j)).1, (hsf (Fin.natAdd Nt j)).2, Submodule.mem_top⟩).1
  simp only [Fin.append_right] at he0
  rw [hI, hAL, hAR, teleOut_prod_basisPart hrdX hrdZ, hX, hZ]
  refine congrArg _ ((teleOut_eq_pairLogicalRun_of_good (hgood.2 y hy) hΓ0
    (fun k => by simpa only [Fin.append_left, pairTowerAnc_engSample,
      pairTowerReg_engSample] using hsf (Fin.castAdd Ni k)) he0 (rdx.prod rdz)
    hrd lk hlk M hM 0 (fun _ => by simp) 0 0 (fun _ => by simp) hm
    (by rw [Fin.val_last]; exact E.chain.start_add_le)).trans ?_)
  simp only [pairLogicalOut, Fin.append_left, Fin.append_right, Pi.zero_apply, map_zero, zero_add,
    add_zero, pairTowerAnc_engSample, pairTowerReg_engSample]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The controller's frame after a gate at a point of the pairs, on a good sample** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and Sections 5–7, eqs. (28)–(29)). Let the run of the sample be
good (`SingleShotCSS.TeleInitGood`), and let `y` be any error of the pairs with halves of zero
syndrome. Then for every tape and every read-out `rdo` of the record, the controller's frame on
the output block of gate `k` right after gate `k` (`Spec.physFrame`), read by a read-out `rd`
vanishing on the stabilizers, in the engine run from the point `r + y` of the pairs (`r` the
residual errors of the towers) with the faults of the cells of the sample, is the carried frame
`Spec.pairFrameOut` of the errors `r + y + R` of the pairs, `R` the representatives of the
residuals. -/
theorem frameOut_grecord_circJ_of_good (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (fin : Finset (Fin (T + 1) × Fin B))
    {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault))
    (hgood : TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX) (stagger E.slot E.τZ)
      decS decS₁ Γ E.effXE E.effZE
      (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) Sp Sp0 E.init₁ E.init₂
      (E.engSample ω))
    (y : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hy : ∀ c, hgpSympCheck H *ᵥ fstBlock (y c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (y c) = 0)
    {Out : Type} (rdo : (E.Lab → Bool) → Out) (ωJ : E.labsJ → Bool) (k : Fin Nt) :
    E.physFrame decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd
        (CSSLine.ext (grecord (E.circJ rdo)
          (Function.extend E.pairIn
            (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (xCoord o)) p.2) 0)
          (Function.extend E.pairIn
            (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (zCoord o)) p.2) 0)
          (fun l => E.faultOf (E.cellFault ω.1.1 ω.1.2.1) 0 l.val) ωJ)) k =
      E.pairFrameOut Γ rd (fun c => towerAnc X n ω c + y c +
        supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c)
          (pairRegion (towerReg X n ω c))) k := by
  rw [E.ext_grecord_circJ_faultOf rdo (E.cellFault ω.1.1 ω.1.2.1)
      (fun c => towerAnc X n ω c + y c) ωJ,
    E.physFrame_record hHX hHZ hd hL hc rdo _ (E.encFree_ext_circFault (E.encFree_faultOf _ _)) _
      decS decS₁ Γ hΓS rd hrd k]
  obtain ⟨hI, hAL, hAR⟩ := E.tapes_ext_labsJ rdo ωJ
  obtain ⟨hX, hZ⟩ := E.errXZ_faultOf_cellFault ω fun c => towerAnc X n ω c + y c
  have hlk0 : ∀ (e : Fin B × Fin B) (F : Fin B → Symp (Qb κ ι) F2), (∀ i, F i = 0) →
      ∀ i, TeleChain.linkSymp e F i = 0 := fun e F hF i => by
    rw [show F = 0 from funext hF]
    funext o
    rcases o with q | q <;>
    · simp only [TeleChain.linkSymp, TeleChain.linkAdd, Pi.zero_apply, Sum.elim_inl,
        Sum.elim_inr]
      split_ifs <;> rfl
  have hc0 : E.chain.idealRec TeleChain.linkSymp 0 0 0 = 0 := funext fun j => by
    simp only [TeleChain.idealRec, TeleChain.idealRun, Pi.zero_apply, add_zero]
    exact E.chain.blockRun_inv (fun v : Symp (Qb κ ι) F2 => v = 0) rfl _ hlk0 0 (fun _ => rfl) _
      (fun _ _ _ => rfl) _ _
  have hf0 : E.chain.frameRun TeleChain.linkSymp Γ 0 (E.chain.idealRec TeleChain.linkSymp 0 0 0)
      (k + 1) (E.chain.gate k).anc₂ = 0 := by
    rw [hc0]
    exact E.chain.blockRun_inv (fun v : Symp (Qb κ ι) F2 => v = 0) rfl _ hlk0 0 (fun _ => rfl) _
      (fun j F hF => by simp [hF]) _ _
  have hg := (hgood.2 y hy (E.chain.idealRec TeleChain.linkSymp 0 0 0) 0).1 (k + 1)
    (E.chain.gate k).anc₂
  rw [hf0, add_zero] at hg
  have hs := hrd _ hg
  rw [map_add, map_add] at hs
  have key : ∀ a b c : O, a + b + c = 0 → a = b + c := fun a b c h => by
    rw [f2_eq_add_add a (b + c), ← add_assoc a b c, h, add_zero]
  rw [hI, hAL, hAR, hX, hZ]
  refine (key _ _ _ hs).trans ?_
  rw [pairFrameOut, map_add]
  simp only [Fin.append_left, Fin.append_right, pairTowerAnc_engSample, pairTowerReg_engSample]

/-! ### Cell faults chosen from earlier records -/

/-- **A causal strategy of the cell faults** (Gottesman `arXiv:1310.2984v3`, §2, l.95–125: the
adversary of the local stochastic fault model, here choosing Pauli faults from the classical
outcomes already measured): the fault `S r c` at the counted location `c` depends on the record
`r` of the engine only through the labels of strictly earlier rounds (`Spec.timeRank`). The
strategy sees neither the outcomes of the round of `c` and of later rounds nor the quantum state.
-/
def CausalStrat (S : (E.Lab → Bool) → E.Cells → Fault) : Prop :=
  ∀ r r' c, (∀ j, E.timeRank j < E.timeRank (Sum.inl c) → r j = r' j) → S r c = S r' c

/-- **The strategies of the adversary at the counted locations**: the causal strategies of the
cell faults (`Spec.CausalStrat`). A strategy that does not depend on the record is a fixed
choice of the cell faults (`Spec.constStrat`). -/
abbrev Strategy : Type :=
  {S : (E.Lab → Bool) → E.Cells → Fault // E.CausalStrat S}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- The causal strategies form a finite type. -/
noncomputable instance instFintypeStrategy : Fintype E.Strategy :=
  Fintype.ofFinite _

/-- **The strategy of fixed cell faults** `Fe`, which does not read the record. -/
def constStrat (Fe : E.Cells → Fault) : E.Strategy :=
  ⟨fun _ => Fe, fun _ _ _ _ => rfl⟩

/-- **The faults of a causal strategy are causal on every label**: at every label `l`, the fault
pattern of the cell faults `S r` on the faulty counted locations `Ψ` depends on the record `r`
only through the labels of rounds strictly before that of `l`. -/
theorem faultOf_cellFault_congr {Ot : Type} {N : ℕ} {Y : Fin N → FTQCLean.Tower.Circ Ot}
    (Ψ : Finset (JointLoc Y E.Cells)) {S : (E.Lab → Bool) → E.Cells → Fault}
    (hS : E.CausalStrat S) {r r' : E.Lab → Bool} (l : E.Lab)
    (h : ∀ j, E.timeRank j < E.timeRank l → r j = r' j) :
    E.faultOf (E.cellFault Ψ (S r)) 0 l = E.faultOf (E.cellFault Ψ (S r')) 0 l := by
  rcases l with c | x
  · simp only [faultOf, cellFault, hS r r' c h]
  · rcases x with _ | _ | _ | _ <;> rfl

/-- **A causal strategy is a causal adaptive Pauli adversary of the engine** with the pairs as
inputs (`CSSInput.CausalF`), for the rounds of the labels: the program is ordered by rounds
(`Spec.pairwise_circProgJ`). -/
theorem causalF_circJ_cellFault {Out : Type} (rdo : (E.Lab → Bool) → Out) {Ot : Type} {N : ℕ}
    {Y : Fin N → FTQCLean.Tower.Circ Ot} (Ψ : Finset (JointLoc Y E.Cells))
    {S : (E.Lab → Bool) → E.Cells → Fault} (hS : E.CausalStrat S) :
    CausalF (E.circJ rdo) (fun _ => (E.circJ rdo).basis)
      (fun r l => E.faultOf (E.cellFault Ψ (S (CSSLine.ext r))) 0 l.val)
      (fun l => E.timeRank l.val) :=
  ⟨⟨E.pairwise_circProgJ, fun _ _ _ _ => rfl⟩, fun r r' l hr =>
    E.faultOf_cellFault_congr Ψ hS l.val fun j hj => by
      unfold CSSLine.ext
      split_ifs with hlJ
      · exact hr ⟨j, hlJ⟩ hj
      · rfl⟩

/-- **The Born law of the engine under a causal strategy of the cell faults** (Gottesman
`arXiv:1310.2984v3`, §2, l.95–125, and Theorem 1): with the pairs as inputs on `σ`, the
probability of the read-outs `o` is the total Born probability of the records `r` read as `o`,
each computed with the faults `S r` chosen on `r` at the faulty counted locations `Ψ`. For the
strategy `fun _ => Fe` it is, by definition, the Born law `bornLawI` with the cell faults `Fe`. -/
noncomputable def stratLawI {Out : Type} [DecidableEq Out] (rdo : (E.Lab → Bool) → Out)
    (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ) {Ot : Type} {N : ℕ}
    {Y : Fin N → FTQCLean.Tower.Circ Ot} (Ψ : Finset (JointLoc Y E.Cells))
    (S : (E.Lab → Bool) → E.Cells → Fault) (o : Out) : ℝ :=
  ∑ r : E.labsJ → Bool, if (E.circJ rdo).readout r = o then
    recDistI (E.circJ rdo) σ (fun l => E.faultOf (E.cellFault Ψ (S (CSSLine.ext r))) 0 l.val) r
  else 0

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The Born law of the engine on the pair states under a causal strategy, with a read-out of
the shifted points, is a signed pushforward** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
Sections 5–7; §2, l.95–125). Let the error of every tower `c` plus its representative on the
region of the tower (`towerAnc`, `supportedRep`) stabilize the state `ρ c` of the pair, let the
coefficients of every `ρ c` live on points with halves of zero syndrome, let the cell faults be
chosen by a causal strategy `S` (`Spec.CausalStrat`), and let the read-out of the engine run from
the point `r + y` of the pairs (`r` the residual errors of the towers) with the cell faults `S rec`
chosen on any record `rec`, for every error `y` of the pairs with halves of zero syndrome and
every tape, be `Φ` of `r + y + R`, `R` the representatives of the residuals. Then the Born law of
the engine on the pair states conjugated by the residual errors of the towers, with the cell
faults chosen by `S` (`Spec.stratLawI`), is the signed pushforward of the coefficients of the
tensor product of the `ρ c` along `Φ`. -/
theorem stratLawI_eq_ppPush_of_readout {Out : Type} [DecidableEq Out]
    (rdo : (E.Lab → Bool) → Out)
    {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)) {Ch : Type}
    (ω : JointSampleOf (steaneTowers X n) E.Cells Ch) {S : (E.Lab → Bool) → E.Cells → Fault}
    (hS : E.CausalStrat S)
    (Φ : (Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) → Out)
    (hΦ : ∀ (rec : E.Lab → Bool) (y : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2),
      (∀ c, hgpSympCheck H *ᵥ fstBlock (y c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (y c) = 0) →
      ∀ ωJ, (E.circJ rdo).readout (grecord (E.circJ rdo)
          (Function.extend E.pairIn
            (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (xCoord o)) p.2) 0)
          (Function.extend E.pairIn
            (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (zCoord o)) p.2) 0)
          (fun l => E.faultOf (E.cellFault ω.1.1 (S rec)) 0 l.val) ωJ) =
        Φ fun c => towerAnc X n ω c + y c +
          supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c) (pairRegion (towerReg X n ω c)))
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hfix : ∀ c, pairSymp.symm (towerAnc X n ω c + supportedRep (Fin.append Sp Sp0 c)
      (towerAnc X n ω c) (pairRegion (towerReg X n ω c))) ∈ stateStab (ρ c))
    (hsupp : ∀ c x z, ppCoef (ρ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0) :
    E.stratLawI rdo (outExt E.pairIn (conjSigma
        (E.towerRes (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2) ρ))
        ω.1.1 S =
      ppPush (sigmaTensor ρ) fun x z => Φ (bitPairVec x z) := by
  set r := E.towerRes (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2
  set rep : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2 := fun c =>
    supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c) (pairRegion (towerReg X n ω c))
  set rX : (Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) → Bool := fun p => ofF (Symp.x (r p.1)) p.2
    with hrX
  set rZ : (Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) → Bool := fun p => ofF (Symp.z (r p.1)) p.2
    with hrZ
  have hanc : ∀ c, towerAnc X n ω c = bitPairVec rX rZ c :=
    fun c => (bitPairVec_ofF r c).symm
  have hbool : ∀ u w : (Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) → Bool, u + (w + u) = w :=
    fun u w => funext fun p => by
      simp only [Pi.add_apply]
      cases u p <;> cases w p <;> rfl
  have hh : ∀ a b, ppCoef (conjSigma r ρ) a b ≠ 0 → ∀ (rec : E.Lab → Bool) ωJ,
      (E.circJ rdo).readout
        (grecord (E.circJ rdo) (Function.extend E.pairIn a 0)
          (Function.extend E.pairIn b 0)
          (fun l => E.faultOf (E.cellFault ω.1.1 (S rec)) 0 l.val)
          ωJ) =
        Φ fun c => towerAnc X n ω c + bitPairVec (a + rX) (b + rZ) c + rep c := by
    intro a b hab rec ωJ
    rw [ppCoef_conjSigma, ppCoef_sigmaTensor] at hab
    have hy : ∀ c, hgpSympCheck H *ᵥ fstBlock (bitPairVec (a + rX)
        (b + rZ) c) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (bitPairVec (a + rX)
          (b + rZ) c) = 0 :=
      fun c => hsupp c _ _ (Finset.prod_ne_zero_iff.1 hab c (mem_univ c))
    have hab' : ∀ c, towerAnc X n ω c + bitPairVec (a + rX)
        (b + rZ) c = bitPairVec a b c := fun c => by
      rw [hanc c, ← bitPairVec_add, hbool, hbool]
    have key := hΦ rec _ hy ωJ
    have hx : (fun p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι => ofF (fun o =>
        (towerAnc X n ω p.1 + bitPairVec (a + rX) (b + rZ) p.1) (xCoord o)) p.2) = a := by
      simp only [hab']
      exact ofF_bitPairVec_xCoord a b
    have hz : (fun p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι => ofF (fun o =>
        (towerAnc X n ω p.1 + bitPairVec (a + rX) (b + rZ) p.1) (zCoord o)) p.2) = b := by
      simp only [hab']
      exact ofF_bitPairVec_zCoord a b
    rw [hx, hz] at key
    exact key
  have hmain : E.stratLawI rdo (outExt E.pairIn (conjSigma r ρ)) ω.1.1 S =
      ppPush (conjSigma r ρ) fun a b =>
        Φ fun c => towerAnc X n ω c + bitPairVec (a + rX) (b + rZ) c + rep c :=
    funext fun o => sum_causalFault_outExt_eq_ppPush (E.causalF_circJ_cellFault rdo ω.1.1 hS)
      E.pairIn E.prepFirst_circProgJ _ _ (fun a b hab rr ωJ hrr => by
        rw [← hrr]
        exact hh a b hab (CSSLine.ext rr) ωJ) o
  rw [hmain]
  have hc := ppPush_conjSigma r ρ fun x z =>
    Φ fun c => towerAnc X n ω c + bitPairVec x z c + rep c
  rw [← hrX, ← hrZ] at hc
  rw [hc]
  have e : ∀ x z, (fun c => towerAnc X n ω c + bitPairVec x z c + rep c) =
      bitPairVec (x + fun p => ofF (Symp.x (pairSymp.symm (towerAnc X n ω p.1 + rep p.1))) p.2)
        (z + fun p => ofF (Symp.z (pairSymp.symm (towerAnc X n ω p.1 + rep p.1))) p.2) :=
    fun x z => funext fun c => by
      rw [bitPairVec_add, bitPairVec_ofF (fun c => pairSymp.symm (towerAnc X n ω c + rep c)) c,
        LinearEquiv.apply_symm_apply, add_left_comm, add_assoc]
  simp only [e]
  exact ppPush_sigmaTensor_shift (fun c => pairSymp.symm (towerAnc X n ω c + rep c)) hfix
    fun x z => Φ (bitPairVec x z)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The Born law of the engine on the pair states under a causal strategy, on a good sample, is
a signed pushforward** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7; §2,
l.95–125). Let the cell faults be chosen by a causal strategy `S`, let the run of the sample be
good (`SingleShotCSS.TeleInitGood`) for the cell faults `S rec` chosen on every record `rec`, let
the error of every tower `c` plus its representative on the region of the tower (`towerAnc`,
`supportedRep`) stabilize the state `ρ c` of the pair, and let the coefficients of every `ρ c`
live on points with halves of zero syndrome. Then the Born law of the engine on the pair states
conjugated by the residual errors of the towers, with the cell faults chosen by `S`
(`Spec.stratLawI`), is the signed pushforward of the coefficients of the tensor product of the
`ρ c` along the shifted logical run `Spec.pairLogicalOut` of the point, each final read-out
reduced to the component of the final basis of its block. -/
theorem stratLawI_eq_ppPush_of_good (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (hΓ0 : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [DecidableEq X0] [AddCommGroup Y0]
    [Module F2 Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → (rdx.prod rdz) (Γ j v) = M j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0) {Ch : Type}
    (ω : JointSampleOf (steaneTowers X n) E.Cells Ch) {S : (E.Lab → Bool) → E.Cells → Fault}
    (hS : E.CausalStrat S)
    (hgood : ∀ rec, TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX)
      (stagger E.slot E.τZ) decS decS₁ Γ E.effXE E.effZE
      (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) Sp Sp0 E.init₁ E.init₂
      (E.engSample (ω.withChoice (S rec))))
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hfix : ∀ c, pairSymp.symm (towerAnc X n ω c + supportedRep (Fin.append Sp Sp0 c)
      (towerAnc X n ω c) (pairRegion (towerReg X n ω c))) ∈ stateStab (ρ c))
    (hsupp : ∀ c x z, ppCoef (ρ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0) :
    E.stratLawI (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin)
        (outExt E.pairIn (conjSigma
          (E.towerRes (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2) ρ))
        ω.1.1 S =
      ppPush (sigmaTensor ρ) fun x z => fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
        (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.val.2) :=
  E.stratLawI_eq_ppPush_of_readout (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin) X n Sp Sp0 ω hS
    (fun v m => LogicalCSS.selPair (E.finalBasis m.val.2)
      (E.pairLogicalOut Γ (rdx.prod rdz) lk M v m.val.2))
    (fun rec y hy ωJ => E.readout_grecord_circJ_of_good hHX hHZ hd hL hc decS decS₁ Γ hΓS hΓ0
      rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL X n Sp Sp0 hSp (ω.withChoice (S rec))
      (hgood rec) y hy ωJ) ρ hfix hsupp

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The Born law of the controller's frames and final read-outs under a causal strategy, on a
good sample, is a signed pushforward** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections
5–7; §2, l.95–125). Under the hypotheses of `Spec.stratLawI_eq_ppPush_of_good`, the Born law of
the engine read out by the controller's frames after the gates and its final read-outs
(`Spec.ctrlF`), with the cell faults chosen by the causal strategy `S`, is the signed pushforward
of the coefficients of the tensor product of the `ρ c` along the carried frames
`Spec.pairFrameOut` and the shifted logical run `Spec.pairLogicalOut` of the point, each final
read-out reduced to the component of the final basis of its block. -/
theorem stratLawI_ctrlF_eq_ppPush_of_good (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (hΓ0 : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [DecidableEq X0] [AddCommGroup Y0]
    [Module F2 Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → (rdx.prod rdz) (Γ j v) = M j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0) {Ch : Type}
    (ω : JointSampleOf (steaneTowers X n) E.Cells Ch) {S : (E.Lab → Bool) → E.Cells → Fault}
    (hS : E.CausalStrat S)
    (hgood : ∀ rec, TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX)
      (stagger E.slot E.τZ) decS decS₁ Γ E.effXE E.effZE
      (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) Sp Sp0 E.init₁ E.init₂
      (E.engSample (ω.withChoice (S rec))))
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hfix : ∀ c, pairSymp.symm (towerAnc X n ω c + supportedRep (Fin.append Sp Sp0 c)
      (towerAnc X n ω c) (pairRegion (towerReg X n ω c))) ∈ stateStab (ρ c))
    (hsupp : ∀ c x z, ppCoef (ρ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0) :
    E.stratLawI (E.ctrlF decS decS₁ Γ (rdx.prod rdz) fin)
        (outExt E.pairIn (conjSigma
          (E.towerRes (fun c => FTQCLean.Tower.Steane.steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2) ρ))
        ω.1.1 S =
      ppPush (sigmaTensor ρ) fun x z =>
        (fun k => E.pairFrameOut Γ (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
            (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.val.2)) :=
  E.stratLawI_eq_ppPush_of_readout (E.ctrlF decS decS₁ Γ (rdx.prod rdz) fin) X n Sp Sp0 ω hS
    (fun v => (fun k => E.pairFrameOut Γ (rdx.prod rdz) v k,
      fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
        (E.pairLogicalOut Γ (rdx.prod rdz) lk M v m.val.2)))
    (fun rec y hy ωJ => Prod.ext
      (funext fun k => E.frameOut_grecord_circJ_of_good hHX hHZ hd hL hc decS decS₁ Γ hΓS
        (rdx.prod rdz) hrd fin X n Sp Sp0 (ω.withChoice (S rec)) (hgood rec) y hy
        (E.ctrlF decS decS₁ Γ (rdx.prod rdz) fin) ωJ k)
      (E.readout_grecord_circJ_of_good hHX hHZ hd hL hc decS decS₁ Γ hΓS hΓ0 rdx rdz
        hrd hrdX hrdZ lk hlk M hM fin hfinL X n Sp Sp0 hSp (ω.withChoice (S rec)) (hgood rec) y
        hy ωJ)) ρ hfix hsupp

end SingleShotBlocks.Phys.Spec
