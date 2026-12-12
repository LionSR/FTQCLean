/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLaw
import FTQCLean.FT.HGPSingleShotTeleportDefect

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
(`SingleShotCSS.teleOut_eq_pairLogicalRun_of_good`). If the subspaces of the residuals fix the
pair states and the coefficients of the pair states live on points with halves of zero syndrome,
the shift `r + R` is absorbed by the coefficients, and the Born law on the good sample is the
signed pushforward `CSSInput.ppPush` of the coefficients of the pair states along that logical
read-out.

## Main definitions

* `CSSInput.bitPairVec`: the vector of a pair of bit vectors on the qubits of all pairs, as one
  error vector of two blocks per pair.
* `SingleShotBlocks.Phys.Spec.pairLogicalOut`: the shifted logical run of the read-outs of the
  errors of the pairs.

## Main statements

* `CSSInput.bornLawI_outExt_eq_ppPush`: a Born law on a state whose read-out is constant on the
  runs from every point of its support is the signed pushforward of its coefficients.
* `CSSInput.ppPush_conjSigma`, `CSSInput.ppPush_sigmaTensor_shift`: the signed pushforward of a
  Pauli conjugate of a tensor product, and its invariance under the stabilizers of the factors.
* `SingleShotBlocks.Phys.Spec.readout_grecord_circJ_of_good`: on a good sample, the controller's
  read-out of the engine at the input point `y` plus the residuals of the towers is the shifted
  logical run.
* `SingleShotBlocks.Phys.Spec.bornLawI_circJ_eq_ppPush_of_good`: on a good sample, the Born law of
  the engine on the pair states conjugated by the residuals is the signed pushforward of the
  coefficients of the pair states along the shifted logical run.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace CSSInput

/-! ### Born laws as signed pushforwards -/

/-- **A Born law with constant read-outs on the support is a signed pushforward**: if every
qubit outside the image of `out` is prepared before it is used, and from every point `(a, b)`
with nonzero coefficient of `σ` the read-out of the record is `h a b` for every tape, then the
Born law of the circuit on `σ ⊗ |0…0⟩⟨0…0|` is the signed pushforward of the coefficients of `σ`
along `h`. -/
theorem bornLawI_outExt_eq_ppPush {Out I : Type} [DecidableEq Out] (C : Circuit Out) [Fintype I]
    [DecidableEq I] (out : I ↪ C.Q) (hP : PrepFirst (Set.range out) C.prog)
    (σ : Matrix (I → F2) (I → F2) ℂ) (F : C.L → Fault) (h : (I → Bool) → (I → Bool) → Out)
    (hh : ∀ a b, ppCoef σ a b ≠ 0 → ∀ ω,
      C.readout (grecord C (Function.extend out a 0) (Function.extend out b 0) F ω) = h a b) :
    bornLawI C (outExt out σ) F = ppPush σ h := by
  funext o
  have e : ∀ r, (if C.readout r = o then recDistI C (outExt out σ) F r else 0) =
      (∑ a, ∑ b, ppCoef σ a b * ((if C.readout r = o then
        lawOf (fun ω => grecord C (Function.extend out a 0) (Function.extend out b 0) F ω) r
        else 0 : ℝ) : ℂ)).re := by
    intro r
    rw [recDistI_outExt C out hP]
    split_ifs <;> simp
  unfold bornLawI ppPush
  rw [Finset.sum_congr rfl fun r _ => e r, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_ite_lawOf]
  by_cases hc : ppCoef σ a b = 0
  · simp [hc]
  · rw [show (fun ω => C.readout (grecord C (Function.extend out a 0) (Function.extend out b 0)
        F ω)) = fun _ => h a b from funext (hh a b hc), lawOf_eq_sum_div]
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

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF ComposableFT ExtractionSchedule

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
      decS decS₁ Γ E.effXE E.effZE X n Sp Sp0 E.init₁ E.init₂ (E.engSample X n ω))
    (y : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hy : ∀ c, hgpSympCheck H *ᵥ fstBlock (y c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (y c) = 0)
    (ωJ : E.labsJ → Bool) :
    (E.circJ (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin)).readout
      (grecord (E.circJ (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin))
        (Function.extend E.pairIn
          (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (xCoord o)) p.2) 0)
        (Function.extend E.pairIn
          (fun p => ofF (fun o => (towerAnc X n ω p.1 + y p.1) (zCoord o)) p.2) 0)
        (fun l => E.faultOf (E.cellFault X n ω.1.1 ω.1.2.1) 0 l.1) ωJ) =
      fun m : fin => LogicalCSS.selPair (E.finalBasis m.1.2)
        (E.pairLogicalOut Γ (rdx.prod rdz) lk M (fun c => towerAnc X n ω c + y c +
          supportedRep (Fin.append Sp Sp0 c) (towerAnc X n ω c)
            (pairRegion (towerReg X n ω c))) m.1.2) := by
  set a : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2 :=
    fun c => towerAnc X n ω c + y c with ha
  set Fe := E.cellFault X n ω.1.1 ω.1.2.1 with hFe
  set ωL : E.Lab → Bool := CSSLine.ext ωJ with hωL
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
  have hF : (fun l : E.labsJ => E.faultOf Fe a l.1) = fun l => E.faultOf Fe 0 l.1 :=
    funext fun l => E.faultOf_of_isPair (E.isPair_of_mem_labsJ l.2) Fe a
  have hω : (fun l : E.labsJ => ωL l.1) = ωJ := funext fun l => by simp [ωL, CSSLine.ext, l.2]
  refine Eq.trans ?_ ((E.outcome_circ_eq (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin) (E.faultOf Fe a)
    ωL).symm.trans ?_)
  · rw [hX, hZ]
    exact congrArg₂ (fun (G : E.labsJ → Fault) (ω' : E.labsJ → Bool) =>
      (E.circJ (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin)).readout
        (grecord (E.circJ (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin)) _ _ G ω')) hF.symm hω.symm
  funext m
  obtain ⟨⟨t, i⟩, hm⟩ := m
  obtain ⟨rfl, hi⟩ := hfinL _ hm
  refine (E.physOut_record_eq_teleOut hHX hHZ hd hL hc _ (E.circFault (E.faultOf Fe a))
    (E.encFree_ext_circFault (E.encFree_faultOf Fe a)) (fun l => ωL l.1) decS decS₁ Γ hΓS
    (rdx.prod rdz) hrd hi).trans ?_
  sorry

end SingleShotBlocks.Phys.Spec
