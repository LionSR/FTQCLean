/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordSchedule
import FTQCLean.FT.Schema.CliffordWordInput
import FTQCLean.FT.Tower.NetRhoPoints
import FTQCLean.FT.Tower.CSSPairTeleState

/-!
# The final logical readout of the protocol of a compiled Clifford circuit

The protocol `SingleShotCSSFamily.cliffCircuitProtocol` of a logical Clifford circuit `Cl`
teleports the gates of the compiled pairs `compileCliff Cl` through encoded ancillas, starting
from initial pairs that encode the logical input `inp` (Gottesman `arXiv:1310.2984v3`, Theorem 1
and Section 6, lines 441–449). The bound `constant_overhead_cliffProtocol_physIn` compares the
physical circuit with a signed law of the logical read-outs at the points of the pair states.
This file shows that the readout of the data blocks at the end turns that signed law into the
mixed-basis Born law of the circuit. The statement is proved for pair states that are the encoded
ancillas of the gates followed by the encodings `FTQCLean.Tower.cssPairInRho (σin j)` of
arbitrary matrices `σin j` of the logical qubits of the initial pairs; the Born law is then that
of the circuit on the tensor product `CliffordWord.pairTensor σin`.

The route: every such pair state is an encoding by the two networks of the pair
(`SingleShotCSS.eq_netRho_append_cssPairInRho`), so on the support of the pair states the pair
errors have halves without syndrome (`SingleShotCSS.halves_bitPairVec_of_ppCoef_ne_zero`) and the
shifted logical run of the joint read-outs is the image of a run of logical coordinates
(`SingleShotCSS.pairLogicalRun_cliff`); the signed law is a sum over logical points
(`NetSplit.ppPush_sigmaTensor_netRho`); on the embedded register the run of logical coordinates
is the run of the chain of the pairs (`CliffCompile.cliffRun_regEmb`); and the law of that run is
the Born law (`CliffordWord.re_sum_readOut_compile_pairTensor`), once the two spare blocks are
summed out.

## Main definitions

* `FTQCLean.Tower.cssPairInRho`: the encoding of a logical state of a pair of blocks.

## Main statements

* `SingleShotCSS.CliffCompile.pushforward_readFin_cliffProtocolOn`: the readout `readFin` of
  the data blocks pushes the signed logical law of the encoded ancillas and of encoded arbitrary
  logical states `σin j` of the initial pairs forward to the Born law
  `cliffLawOn (pairTensor σin)` of the circuit.
* `SingleShotCSS.CliffCompile.pushforward_readFin_cliffProtocol`: the same statement for a
  protocol with the data of a compiled circuit on the input `inp`, with the Born law `cliffLaw`.
* `SingleShotCSSFamily.pushforward_readFin_cliffCircuitProtocol`: the same statement for the
  protocol `cliffCircuitProtocol`.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport CircuitMemory

/-! ### Initial blocks -/

namespace SingleShotBlocks

variable {B Ni : ℕ}

/-- An additive map commutes with the initial blocks. -/
theorem map_initBlock {V W : Type*} [AddCommMonoid V] [AddCommMonoid W] (i₁ i₂ : Fin Ni → Fin B)
    (f : V →+ W) (f₁ f₂ : Fin Ni → V) (i : Fin B) :
    f (initBlock i₁ i₂ f₁ f₂ i) = initBlock i₁ i₂ (fun j => f (f₁ j)) (fun j => f (f₂ j)) i := by
  simp only [initBlock, map_sum, map_add, apply_ite f, map_zero]

/-- The initial blocks of pairs on embedded blocks, on an embedded block. -/
theorem initBlock_emb {B' : ℕ} (emb : Fin B' ↪ Fin B) (i₁ i₂ : Fin Ni → Fin B') {V : Type*}
    [AddCommMonoid V] (f₁ f₂ : Fin Ni → V) (i : Fin B') :
    initBlock (fun j => emb (i₁ j)) (fun j => emb (i₂ j)) f₁ f₂ (emb i) =
      initBlock i₁ i₂ f₁ f₂ i := by
  simp only [initBlock, emb.injective.eq_iff]

end SingleShotBlocks

/-! ### Logical points of the pairs -/

namespace PhaseTeleport

/-- Relabelling the qubits of a point of bits. -/
theorem comap_bpt {ι κ : Type} (f : κ → ι) (x z : ι → Bool) :
    Symp.comap f (bpt x z) = bpt (x ∘ f) (z ∘ f) := by
  rw [bpt, Symp.comap_mk]
  rfl

end PhaseTeleport

namespace FTQCLean.Tower

variable {Q : Type} [DecidableEq Q] {L : Finset Q}

omit [DecidableEq Q] in
/-- **The product of logical `|0⟩` and `|+⟩` states on two copies, relabelled**: the code
`logInPair q₁ q₂` is the code of the words vanishing on the qubits of `L ⊕ L` prepared in `|0⟩`,
read on the pair register. -/
theorem logInPair_eq_xBlocks (q₁ q₂ : L → Bool) :
    logInPair q₁ q₂ = LogicalCSS.xBlocks (Y := F2) (Sum.elim q₁ q₂ ∘ (pairRegEquiv L).symm) := by
  ext a
  rw [mem_logInPair, LogicalCSS.mem_xBlocks, (pairRegEquiv L).symm.forall_congr_left]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Sum.forall,
    Sum.elim_inl, Sum.elim_inr]
  rfl

/-- **The coefficients of the logical product state of a pair** are those of the CSS state of the
words of `L ⊕ L` vanishing on the qubits prepared in `|0⟩`, at the relabelled point. -/
theorem ppCoef_cssRho_logInPair (q₁ q₂ : L → Bool) (x z : pairReg L → Bool) :
    ppCoef (cssRho (logInPair q₁ q₂)) x z =
      ppCoef (cssRho (LogicalCSS.xBlocks (Y := F2) (Sum.elim q₁ q₂))) (x ∘ pairRegEquiv L)
        (z ∘ pairRegEquiv L) := by
  rw [logInPair_eq_xBlocks, CliffordWord.ppCoef_cssRho_xBlocks,
    CliffordWord.ppCoef_cssRho_xBlocks, Fintype.card_congr (pairRegEquiv L)]
  refine if_congr ?_ rfl rfl
  rw [(pairRegEquiv L).symm.forall_congr_left, (pairRegEquiv L).symm.forall_congr_left]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

omit [DecidableEq Q] in
/-- **The logical product state of a pair is the relabelled CSS state** of the words of `L ⊕ L`
vanishing on the qubits prepared in `|0⟩`: the two matrices have the same phase-point
coefficients (`ppCoef_cssRho_logInPair`). -/
theorem cssRho_logInPair (q₁ q₂ : L → Bool) :
    cssRho (logInPair q₁ q₂) =
      (cssRho (LogicalCSS.xBlocks (Y := F2) (Sum.elim q₁ q₂))).submatrix
        ((pairRegEquiv L).symm.arrowCongr (Equiv.refl F2))
        ((pairRegEquiv L).symm.arrowCongr (Equiv.refl F2)) := by
  classical
  rw [← sum_ppCoef_smul (cssRho (logInPair q₁ q₂)), ← sum_ppCoef_smul (Matrix.submatrix _ _ _)]
  simp only [ppCoef_cssRho_logInPair, ppCoef_submatrix, Equiv.symm_symm]

variable [Fintype Q]

/-- **The encoding of a logical state of a pair of blocks** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449): a matrix `σ` on the logical qubits `L ⊕ L` of the two blocks, `L` the
logical pivots of a CSS code `C`, relabelled to the pair register and encoded by the two networks
of the pair, as the initial pairs and the encoded ancillas are (`cssRho_pairCode_cssInCode`,
`cssPairRho_eq`). -/
noncomputable def cssPairInRho (C : CSSCode Q)
    (σ : Matrix (cssLogPiv C ⊕ cssLogPiv C → F2) (cssLogPiv C ⊕ cssLogPiv C → F2) ℂ) :
    Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ :=
  netRho (cssStabBasis C).pair ((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock)
    (pairReg (cssLogPiv C))
    (σ.submatrix ((pairRegEquiv (cssLogPiv C)).symm.arrowCongr (Equiv.refl F2))
      ((pairRegEquiv (cssLogPiv C)).symm.arrowCongr (Equiv.refl F2)))

end FTQCLean.Tower

namespace SingleShotCSS

open SingleShotBlocks FTQCLean.Tower HGPSSF

section Run

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- The initial blocks of points of zero syndrome have zero syndrome. -/
theorem hgpSympCheck_initBlock {B Ni : ℕ} (i₁ i₂ : Fin Ni → Fin B)
    {f₁ f₂ : Fin Ni → Symp (Qb κ ι) F2} (h₁ : ∀ j, hgpSympCheck H *ᵥ f₁ j = 0)
    (h₂ : ∀ j, hgpSympCheck H *ᵥ f₂ j = 0) (i : Fin B) :
    hgpSympCheck H *ᵥ initBlock i₁ i₂ f₁ f₂ i = 0 := by
  have e := map_initBlock i₁ i₂ (mulVecLin (hgpSympCheck H)).toAddMonoidHom f₁ f₂ i
  simp only [LinearMap.toAddMonoidHom_coe, mulVecLin_apply, h₁, h₂] at e
  rw [e]
  simp [initBlock]

/-- **The shifted logical run of the read-outs of a Clifford protocol in logical coordinates**
(Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449): when the corrections are the frame maps
`cssCliffFrame` of logical gates `gs k`, acting on the joint read-outs by `cliffLogAct`, and every
pair error has halves of zero syndrome, the shifted logical run of the joint read-outs is the
image under `logReadEquiv` of the run of the logical coordinates, in which step `k` writes the
frame map of its gates applied to the coordinates of the first half of its pair plus those of the
second half, plus the frame map applied to its data block. -/
theorem pairLogicalRun_cliff {B T Nt Ni : ℕ} (C : TeleChain B T Nt)
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode H)))) (i₁ i₂ : Fin Ni → Fin B)
    (v : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hv : ∀ c, hgpSympCheck H *ᵥ fstBlock (v c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (v c) = 0)
    (n : ℕ) (i : Fin B) :
    C.pairLogicalRun TeleChain.linkXZ (fun k => cliffLogAct H (gs k))
        (fun i => (logRead H).prod (logReadZ H) (initErr i₁ i₂ (fun j => v (Fin.natAdd Nt j)) i))
        (fun k => (logRead H).prod (logReadZ H) (cssCliffFrame (hgpEngineCode H) (gs k)
          (fstBlock (v (Fin.castAdd Ni k))) + sndBlock (v (Fin.castAdd Ni k)))) n i =
      logReadEquiv H (C.blockRun TeleChain.linkSymp
        (initBlock i₁ i₂
          (fun j => cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.natAdd Nt j))))
          (fun j => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.natAdd Nt j)))))
        (fun k F => CliffordCircuit.frameLin ((gs k).map EncGate.toCliff)
            (cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.castAdd Ni k)))) +
          cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.castAdd Ni k))) +
          CliffordCircuit.frameLin ((gs k).map EncGate.toCliff) (F (C.gate k).data)) n i) := by
  have hinit : (fun i => (logRead H).prod (logReadZ H)
      (initErr i₁ i₂ (fun j => v (Fin.natAdd Nt j)) i)) = fun i => logReadEquiv H
        (initBlock i₁ i₂
          (fun j => cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.natAdd Nt j))))
          (fun j => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.natAdd Nt j)))) i) := by
    funext i
    rw [initErr, logRead_prod_eq_logReadEquiv (hgpSympCheck_initBlock i₁ i₂ (fun j => (hv _).1)
      (fun j => (hv _).2) i)]
    exact congrArg (logReadEquiv H)
      (map_initBlock i₁ i₂ (cssLogCoord (hgpEngineCode H)).toAddMonoidHom _ _ i)
  rw [TeleChain.pairLogicalRun, hinit]
  refine (C.blockRun_comp_of_inv (fun _ => True) trivial (logReadEquiv H) (map_zero _)
    TeleChain.linkSymp TeleChain.linkXZ (fun _ _ _ _ => trivial)
    (fun e F _ i => logReadEquiv_linkSymp e F i) _ (fun _ => trivial) _ _
    (fun _ _ _ => trivial) (fun k F _ => ?_) n i).symm
  have hz : hgpSympCheck H *ᵥ (cssCliffFrame (hgpEngineCode H) (gs k)
      (fstBlock (v (Fin.castAdd Ni k))) + sndBlock (v (Fin.castAdd Ni k))) = 0 := by
    rw [mulVec_add, hgpSympCheck_cssCliffFrame (gs k) _ (hv _).1, (hv _).2, add_zero]
  rw [logRead_prod_eq_logReadEquiv hz, map_add (cssLogCoord _), cssLogCoord_cssCliffFrame,
    cliffLogAct_logReadEquiv, ← map_add]

/-- The logical coordinates of the first half of the error of a pair, read at a point of the
pairs, are the logical coordinates `netCoord` of its point on the first block. -/
theorem cssLogCoord_fstBlock_bitPairVec {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)
    {N : ℕ} (x z : (Σ _ : Fin N, Q ⊕ Q) → Bool) (c : Fin N) :
    cssLogCoord C (fstBlock (bitPairVec x z c)) = Symp.comap logFst
      (netCoord (cssPrepBasis C).pair (cssStabBasis C).pair (pairReg (cssLogPiv C))
        (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) := by
  rw [bitPairVec, fstBlock_pairSymp]
  exact (comap_logFst_pairCoord C _).symm

/-- The logical coordinates of the second half of the error of a pair, read at a point of the
pairs, are the logical coordinates `netCoord` of its point on the second block. -/
theorem cssLogCoord_sndBlock_bitPairVec {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)
    {N : ℕ} (x z : (Σ _ : Fin N, Q ⊕ Q) → Bool) (c : Fin N) :
    cssLogCoord C (sndBlock (bitPairVec x z c)) = Symp.comap logSnd
      (netCoord (cssPrepBasis C).pair (cssStabBasis C).pair (pairReg (cssLogPiv C))
        (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) := by
  rw [bitPairVec, sndBlock_pairSymp]
  exact (comap_logSnd_pairCoord C _).symm

/-- **On the support of a state of a pair encoded by the two networks of the pair, both halves
have zero syndrome** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449): whatever the
logical state `σ`, a point with a nonzero coefficient has both halves of its `X` part in `C_Z^⊥`
and both halves of its `Z` part in `C_X^⊥` (`NetSplit.ppCoef_ne_zero`). -/
theorem halves_of_ppCoef_netRho_ne_zero
    (σ : Matrix (pairReg (cssLogPiv (hgpEngineCode H)) → F2)
      (pairReg (cssLogPiv (hgpEngineCode H)) → F2) ℂ) {x z : Qb κ ι ⊕ Qb κ ι → Bool}
    (hc : ppCoef (netRho (cssStabBasis (hgpEngineCode H)).pair
      ((cssPrepCode (hgpEngineCode H)).comap fstBlock ⊓
        (cssPrepCode (hgpEngineCode H)).comap sndBlock)
      (pairReg (cssLogPiv (hgpEngineCode H))) σ) x z ≠ 0) :
    hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
      hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 := by
  obtain ⟨hx, hz⟩ := (netSplit_cssPair (hgpEngineCode H)).ppCoef_ne_zero _ hc
  rw [PivotBasis.pair_encX] at hx
  simp only [Submodule.mem_inf, Submodule.mem_comap, fstBlock_sumElim, sndBlock_sumElim,
    encX_mem_cssPrepCode_iff] at hx
  have hz1 : fstBlock (toF z) ∈ (hgpEngineCode H).C_X.dual := LinearCode.mem_dual.2 fun s hs => by
    have h := LinearCode.mem_dual.1 hz (Sum.elim s 0) (Submodule.mem_inf.2
      ⟨by rw [Submodule.mem_comap, fstBlock_sumElim]; exact hs,
        by rw [Submodule.mem_comap, sndBlock_sumElim]; exact (hgpEngineCode H).C_X.zero_mem⟩)
    rwa [dotProduct_eq_blocks, fstBlock_sumElim, sndBlock_sumElim, zero_dotProduct,
      add_zero] at h
  have hz2 : sndBlock (toF z) ∈ (hgpEngineCode H).C_X.dual := LinearCode.mem_dual.2 fun s hs => by
    have h := LinearCode.mem_dual.1 hz (Sum.elim 0 s) (Submodule.mem_inf.2
      ⟨by rw [Submodule.mem_comap, fstBlock_sumElim]; exact (hgpEngineCode H).C_X.zero_mem,
        by rw [Submodule.mem_comap, sndBlock_sumElim]; exact hs⟩)
    rwa [dotProduct_eq_blocks, fstBlock_sumElim, sndBlock_sumElim, zero_dotProduct,
      zero_add] at h
  rw [fstBlock_pairSymp, sndBlock_pairSymp, Symp.x_mk, Symp.z_mk]
  exact ⟨hgpSympCheck_mulVec_mk ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hx.1)
      ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 hz1),
    hgpSympCheck_mulVec_mk ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hx.2)
      ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 hz2)⟩

/-- **On the support of the coefficients of pairs encoded by the two networks of the pair, the
errors of the pairs have halves of zero syndrome** (`halves_of_ppCoef_netRho_ne_zero`). -/
theorem halves_bitPairVec_of_ppCoef_ne_zero {N : ℕ}
    {σ : Fin N → Matrix (pairReg (cssLogPiv (hgpEngineCode H)) → F2)
      (pairReg (cssLogPiv (hgpEngineCode H)) → F2) ℂ}
    {x z : (Σ _ : Fin N, Qb κ ι ⊕ Qb κ ι) → Bool}
    (h : ppCoef (sigmaTensor fun c => netRho (cssStabBasis (hgpEngineCode H)).pair
      ((cssPrepCode (hgpEngineCode H)).comap fstBlock ⊓
        (cssPrepCode (hgpEngineCode H)).comap sndBlock)
      (pairReg (cssLogPiv (hgpEngineCode H))) (σ c)) x z ≠ 0) (c : Fin N) :
    hgpSympCheck H *ᵥ fstBlock (bitPairVec x z c) = 0 ∧
      hgpSympCheck H *ᵥ sndBlock (bitPairVec x z c) = 0 := by
  rw [ppCoef_sigmaTensor] at h
  exact halves_of_ppCoef_netRho_ne_zero _ (Finset.prod_ne_zero_iff.1 h c (mem_univ c))

/-- **The pair states of teleported Clifford gates and of encoded logical input states, encoded
by the two networks** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449): when the state
of gate `k` is the encoded ancilla `cssPairRho` of its logical gates `gs k`, the encoding of
`Ũ_k |Φ⟩⟨Φ| Ũ_k†` (`cssPairRho_eq`), and the state of initial pair `j` is the encoding
`cssPairInRho` of a logical state `σin j` of the pair, the family is the encoding of the
appended family of logical states. -/
theorem eq_netRho_append_cssPairInRho {Nt Np : ℕ}
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode H))))
    (σin : Fin Np → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (ρ : Fin (Nt + Np) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) = cssPairRho (hgpEngineCode H) (gs k))
    (hρin : ∀ j, ρ (Fin.natAdd Nt j) = cssPairInRho (hgpEngineCode H) (σin j)) :
    ρ = fun c => netRho (cssStabBasis (hgpEngineCode H)).pair
        ((cssPrepCode (hgpEngineCode H)).comap fstBlock ⊓
          (cssPrepCode (hgpEngineCode H)).comap sndBlock)
        (pairReg (cssLogPiv (hgpEngineCode H)))
        (Fin.append (fun k =>
            CliffordCircuit.toMatrix (((gs k).map EncGate.toSnd).map EncGate.toCliff) *
            cssRho (bellLogCode (cssLogPiv (hgpEngineCode H))) *
            (CliffordCircuit.toMatrix (((gs k).map EncGate.toSnd).map EncGate.toCliff))ᴴ)
          (fun j => (σin j).submatrix
            ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))
            ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))) c) := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun j => ?_) c
  · rw [hρg, Fin.append_left, cssPairRho_eq]
  · rw [hρin, Fin.append_right, cssPairInRho]

end Run

end SingleShotCSS

namespace SingleShotCSS

namespace CliffCompile

open SingleShotBlocks SingleShotBlocks.TeleChain CliffordWord CnotCompile FTQCLean.Tower HGPSSF
  ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Np : ℕ} (hB : 2 * Np + 2 ≤ B)

/-- **The readout of the data blocks at the end**: the joint read-outs of the final data blocks,
turned back into the `X` and `Z` logical coordinates of each data block by `logReadEquiv`. -/
noncomputable def readFin (T : ℕ) :
    (finData hB T → LogX H × LogZ H) →
      Fin (2 * Np) → (cssLogPiv (hgpEngineCode H) → F2) × (cssLogPiv (hgpEngineCode H) → F2) :=
  fun r i => (Symp.x ((logReadEquiv H).symm (r ⟨_, mem_finData hB T i⟩)),
    Symp.z ((logReadEquiv H).symm (r ⟨_, mem_finData hB T i⟩)))

/-- **Reading the data blocks at the end**: reading the joint read-outs of points of the blocks,
each in the basis of its block, by `readFin` is reading the points themselves (`readOut`). -/
theorem readFin_selPair (T : ℕ) (fb : Fin B → Bool)
    (R : Fin B → Symp (cssLogPiv (hgpEngineCode H)) F2) :
    readFin hB T (fun m => LogicalCSS.selPair (fb m.1.2) (logReadEquiv H (R m.1.2))) =
      fun i => readOut fb R (dataBlock hB i) := by
  funext i
  simp only [readFin, selPair_logReadEquiv, LinearEquiv.symm_apply_apply, readOut]
  cases fb (dataBlock hB i) <;> simp [LogicalCSS.selPair]


/-- **Summing over the points of the pairs, gates first and initial pairs second**: a sum over
pairs of points `(a, b)` of `Nt + Ni` registers, weighted by the products of coefficients `σc`,
is the sum over the relabelled points of the `Ni` initial pairs and of the `Nt` gates, with the
coefficients split accordingly. -/
theorem sum_sum_prod_append {Nt Ni : ℕ} {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (σc : Fin (Nt + Ni) → X → X → ℂ) (γ : Fin Nt → Y → Y → ℂ) (δ : Fin Ni → Y → Y → ℂ)
    (hγ : ∀ k x₁ x₂, σc (Fin.castAdd Ni k) x₁ x₂ = γ k (e x₁) (e x₂))
    (hδ : ∀ j x₁ x₂, σc (Fin.natAdd Nt j) x₁ x₂ = δ j (e x₁) (e x₂))
    (F : (Fin Ni → Y × Y) → (Fin Nt → Y × Y) → ℂ) :
    ∑ a : Fin (Nt + Ni) → X, ∑ b : Fin (Nt + Ni) → X, (∏ c, σc c (a c) (b c)) *
        F (fun j => (e (a (Fin.natAdd Nt j)), e (b (Fin.natAdd Nt j))))
          (fun k => (e (a (Fin.castAdd Ni k)), e (b (Fin.castAdd Ni k)))) =
      ∑ a' : Fin Ni → Y × Y, (∏ j, δ j (a' j).1 (a' j).2) *
        ∑ u : Fin Nt → Y × Y, (∏ k, γ k (u k).1 (u k).2) * F a' u := by
  rw [← Fintype.sum_prod_type']
  rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin (Nt + Ni)) (fun _ => X) (fun _ => X))
    (fun q => (∏ c, σc c (q c).1 (q c).2) *
      F (fun j => (e (q (Fin.natAdd Nt j)).1, e (q (Fin.natAdd Nt j)).2))
        (fun k => (e (q (Fin.castAdd Ni k)).1, e (q (Fin.castAdd Ni k)).2))) _ fun q => rfl]
  rw [← Fintype.sum_equiv (Fin.appendEquiv Nt Ni)
    (fun r => (∏ c, σc c (Fin.append r.1 r.2 c).1 (Fin.append r.1 r.2 c).2) *
      F (fun j => (e (r.2 j).1, e (r.2 j).2)) (fun k => (e (r.1 k).1, e (r.1 k).2))) _
    fun r => by simp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr (e.prodCongr e)) _ _ fun a' => ?_
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr (e.prodCongr e)) _ _ fun u => ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, hγ, hδ]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.refl_symm, Function.comp_apply,
    id, Equiv.prodCongr_apply, Prod.map]
  rw [mul_comm (∏ x, γ x _ _), mul_assoc]
  rfl

/-- A point of `m + n` blocks agrees with `y` on the first `m` blocks exactly when it is
`Fin.append y s` for some point `s` of the last `n` blocks, and then for exactly one. -/
theorem ite_castAdd_eq_sum_append {m n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (Z : Fin (m + n) → V) (y : Fin m → V) :
    (if (fun i => Z (Fin.castAdd n i)) = y then (1 : ℂ) else 0) =
      ∑ s : Fin n → V, if Z = Fin.append y s then 1 else 0 := by
  rw [Finset.sum_eq_single (fun j => Z (Fin.natAdd m j))]
  · by_cases h : (fun i => Z (Fin.castAdd n i)) = y
    · rw [ite_eq_left h, ite_eq_left]
      rw [← h, Fin.append_castAdd_natAdd]
    · rw [ite_eq_right h, ite_eq_right]
      intro hZ
      apply h
      rw [hZ]
      funext i
      simp
  · intro s _ hs
    rw [ite_eq_right]
    intro hZ
    apply hs
    rw [hZ]
    funext j
    simp
  · intro h
    exact absurd (mem_univ _) h

/-- **Marginalizing the spare blocks**: summing over the points `s` of the last `n` blocks a law
that vanishes unless they read `0` gives the law on the first `m` blocks. -/
theorem sum_ite_append_eq {m n : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Zero V]
    (f : (Fin m → V) → ℝ) (y : Fin m → V) :
    ∑ s : Fin n → V, (if ∀ j, Fin.append y s (Fin.natAdd m j) = 0 then
      f (fun i => Fin.append y s (Fin.castAdd n i)) else 0) = f y := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro s _ hs
    rw [ite_eq_right]
    intro h
    apply hs
    funext j
    simpa using h j
  · intro h
    exact absurd (mem_univ _) h

/-- **The run of the logical coordinates of the pairs** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449): on the chain `Ch` of the compiled pairs `P`, from the logical points
`Pt c` of the pairs, the initial pairs placed on the blocks `initL`, `initR` (first and second
block of each), and step `k` writing on its output block the frame map of its gates applied to
the first half of its ancilla pair plus the second half, plus the frame map applied to its data
block. -/
noncomputable def cliffRun {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q}
    (P : List (OutPair (2 * Np) L)) {T : ℕ} (Ch : TeleChain B T (2 * P.length))
    (Pt : Fin (2 * P.length + Np) → Symp (pairReg L) F2) : Fin B → Symp L F2 :=
  Ch.blockRun linkSymp
    (initBlock (initL hB) (initR hB) (fun j => Symp.comap logFst (Pt (Fin.natAdd _ j)))
      (fun j => Symp.comap logSnd (Pt (Fin.natAdd _ j))))
    (fun k F => CliffordCircuit.frameLin (outPairGate P k)
        (Symp.comap logFst (Pt (Fin.castAdd Np k))) + Symp.comap logSnd (Pt (Fin.castAdd Np k)) +
      CliffordCircuit.frameLin (outPairGate P k) (F (Ch.gate k).data))
    (2 * P.length)

/-- **The run of the logical coordinates on the register of the compile theorem**: on the
embedded blocks, `cliffRun` at the logical points `bpt (a c) (b c)` is the run of the chain of
the pairs `logChain P Ch` from the initial blocks `pairInit` of the initial pairs, with the
outputs `pairPt` of the gates, all points relabelled from the pair register to `L ⊕ L`. -/
theorem cliffRun_regEmb {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q}
    (P : List (OutPair (2 * Np) L)) {T : ℕ} (Ch : TeleChain B T (2 * P.length))
    (hg : Ch.gate = tele hB P) (hl : Ch.link = link hB P)
    (a b : Fin (2 * P.length + Np) → pairReg L → Bool) (i : Fin (2 * Np + 2)) :
    cliffRun hB P Ch (fun c => bpt (a c) (b c)) (regEmb hB i) =
      (logChain P Ch).blockRun linkSymp
        (pairInit fun j =>
          (a (Fin.natAdd _ j) ∘ pairRegEquiv L, b (Fin.natAdd _ j) ∘ pairRegEquiv L))
        (fun k F => pairPt (CliffordCircuit.frameLin (outPairGate P k))
            (a (Fin.castAdd Np k) ∘ pairRegEquiv L, b (Fin.castAdd Np k) ∘ pairRegEquiv L) +
          CliffordCircuit.frameLin (outPairGate P k) (F ((logChain P Ch).gate k).data))
        (2 * P.length) i := by
  have hinit : (initBlock (initL hB) (initR hB)
      (fun j => Symp.comap logFst (bpt (a (Fin.natAdd _ j)) (b (Fin.natAdd _ j))))
      (fun j => Symp.comap logSnd (bpt (a (Fin.natAdd _ j)) (b (Fin.natAdd _ j))))) ∘ regEmb hB =
      pairInit fun j => (a (Fin.natAdd _ j) ∘ pairRegEquiv L,
        b (Fin.natAdd _ j) ∘ pairRegEquiv L) := by
    funext i
    refine (initBlock_emb (regEmb hB) (fun j => Fin.castAdd 2 (pairBlockL j))
      (fun j => Fin.castAdd 2 (pairBlockR j)) _ _ i).trans ?_
    simp only [comap_bpt]
    rfl
  rw [cliffRun, blockRun_logChain hB P Ch hg hl linkSymp linkSymp
    (fun e F i => linkSymp_map (regEmb hB) e F i), hinit]
  intro k F
  rw [hg]
  simp only [comap_bpt]
  rfl

set_option synthInstance.maxSize 4096 in
/-- **The final logical readout of the logical coordinates is the Born law of the logical
circuit** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449). Let the state of gate `k`
be the encoded ancilla `cssPairRho` of its logical gates and the state of initial pair `j` the
encoding `cssPairInRho` of any matrix `σin j` of the logical qubits of the pair. Pushing the
tensor product of these states forward along the readout, in the bases `fb`, of the logical
coordinates on the data blocks of the run `cliffRun` gives the mixed-basis Born law
`cliffLawOn (pairTensor σin)` of the logical Clifford circuit `Cl` on the tensor product of the
matrices of the pairs. No condition on the matrices `σin j` is needed: both sides are linear in
each of them. -/
theorem ppPush_readOut_cliffRun (hBd : 0 < 2 * Np)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode H))))
    (σin : Fin Np → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (ρ : Fin (2 * (compileCliff hBd Cl).length + Np) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) = cssPairRho (hgpEngineCode H)
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
    (hρin : ∀ j, ρ (Fin.natAdd _ j) = cssPairInRho (hgpEngineCode H) (σin j))
    {T : ℕ} (Ch : TeleChain B T (2 * (compileCliff hBd Cl).length))
    (hg : Ch.gate = tele hB (compileCliff hBd Cl)) (hl : Ch.link = link hB (compileCliff hBd Cl))
    (fb : Fin B → Bool) :
    ppPush (sigmaTensor ρ)
      (fun x z => fun i => readOut fb (cliffRun hB (compileCliff hBd Cl) Ch fun c =>
        netCoord (cssPrepBasis (hgpEngineCode H)).pair (cssStabBasis (hgpEngineCode H)).pair
          (pairReg (cssLogPiv (hgpEngineCode H))) (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩)
        (dataBlock hB i)) =
      cliffLawOn (pairTensor σin) (fun i => fb (dataBlock hB i)) Cl := by
  have hd : ∀ i : Fin (2 * Np), dataBlock hB i = regEmb hB (Fin.castAdd 2 i) := fun _ => rfl
  have hρ := eq_netRho_append_cssPairInRho _ σin ρ hρg hρin
  subst hρ
  funext y
  refine ((netSplit_cssPair (hgpEngineCode H)).ppPush_sigmaTensor_netRho _
    (fun Pt i => readOut fb (cliffRun hB _ Ch Pt) (dataBlock hB i)) y).trans ?_
  have key : ∀ a b : Fin (2 * (compileCliff hBd Cl).length + Np) →
      pairReg (cssLogPiv (hgpEngineCode H)) → Bool,
      (if (fun i => readOut fb (cliffRun hB _ Ch fun c => bpt (a c) (b c)) (dataBlock hB i)) = y
        then (1 : ℂ) else 0) =
      ∑ s : Fin 2 → (cssLogPiv (hgpEngineCode H) → F2) × (cssLogPiv (hgpEngineCode H) → F2),
        if readOut (fun i => fb (regEmb hB i)) ((logChain (compileCliff hBd Cl) Ch).blockRun
          linkSymp (pairInit fun j => (a (Fin.natAdd _ j) ∘ pairRegEquiv _,
            b (Fin.natAdd _ j) ∘ pairRegEquiv _))
          (fun k F => pairPt (CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k))
              (a (Fin.castAdd Np k) ∘ pairRegEquiv _, b (Fin.castAdd Np k) ∘ pairRegEquiv _) +
            CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)
              (F ((logChain (compileCliff hBd Cl) Ch).gate k).data))
          (2 * (compileCliff hBd Cl).length)) = Fin.append y s then 1 else 0 := by
    intro a b
    rw [← ite_castAdd_eq_sum_append]
    refine if_congr ?_ rfl rfl
    refine Eq.congr_left (funext fun i => ?_)
    rw [readOut, readOut, hd, cliffRun_regEmb hB _ Ch hg hl]
  simp only [key, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm, Complex.re_sum]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (sum_ite_append_eq _ y)
  have hγ : ∀ k (x₁ x₂ : pairReg (cssLogPiv (hgpEngineCode H)) → Bool),
      ppCoef (Fin.append (fun k =>
          CliffordCircuit.toMatrix (((EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)).map
            EncGate.toSnd).map EncGate.toCliff) *
          cssRho (bellLogCode (cssLogPiv (hgpEngineCode H))) *
          (CliffordCircuit.toMatrix (((EncGate.encOfCirc
            (outPairGate (compileCliff hBd Cl) k)).map EncGate.toSnd).map EncGate.toCliff))ᴴ)
        (fun j => (σin j).submatrix
          ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))
          ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2)))
        (Fin.castAdd Np k)) x₁ x₂ =
      ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate (compileCliff hBd Cl) k)))
        (x₁ ∘ pairRegEquiv _) (x₂ ∘ pairRegEquiv _) := by
    intro k x₁ x₂
    rw [Fin.append_left, ppCoef_cssPairLogical, map_toCliff_encOfCirc_outPairGate]
  have hδ : ∀ j (x₁ x₂ : pairReg (cssLogPiv (hgpEngineCode H)) → Bool),
      ppCoef (Fin.append (fun k =>
          CliffordCircuit.toMatrix (((EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)).map
            EncGate.toSnd).map EncGate.toCliff) *
          cssRho (bellLogCode (cssLogPiv (hgpEngineCode H))) *
          (CliffordCircuit.toMatrix (((EncGate.encOfCirc
            (outPairGate (compileCliff hBd Cl) k)).map EncGate.toSnd).map EncGate.toCliff))ᴴ)
        (fun j => (σin j).submatrix
          ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))
          ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2)))
        (Fin.natAdd _ j)) x₁ x₂ =
      ppCoef (σin j) (x₁ ∘ pairRegEquiv _) (x₂ ∘ pairRegEquiv _) := by
    intro j x₁ x₂
    rw [Fin.append_right, ppCoef_submatrix, Equiv.symm_symm]
  refine (congrArg Complex.re (sum_sum_prod_append
    ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl Bool)) _
    (fun k => ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate (compileCliff hBd Cl) k))))
    (fun j => ppCoef (σin j)) hγ hδ
    (fun a' u => if readOut (fun i => fb (regEmb hB i))
      ((logChain (compileCliff hBd Cl) Ch).blockRun linkSymp (pairInit a')
        (fun k F => pairPt (CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)) (u k) +
          CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)
            (F ((logChain (compileCliff hBd Cl) Ch).gate k).data))
        (2 * (compileCliff hBd Cl).length)) = Fin.append y s then (1 : ℂ) else 0))).trans ?_
  exact re_sum_readOut_compile_pairTensor hBd Cl (logChain (compileCliff hBd Cl) Ch) rfl rfl σin
    (fun i => fb (regEmb hB i)) (Fin.append y s)

set_option synthInstance.maxSize 4096 in
/-- **The final logical readout of a protocol with the data of a compiled Clifford circuit, on
any logical states of the initial pairs** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
Section 6, lines 441–449). Let the protocol `Pr` teleport the gates of the compiled pairs
`compileCliff Cl`: its corrections are the frame maps of the encoded gates of the pairs, its
schedule and links those of the pairs on the embedded register, and its initial pairs sit on the
blocks `initL`, `initR`. Let the pair states `ρ` be the encoded ancillas `cssPairRho` of those
gates followed by the encodings `cssPairInRho (σin j)` of arbitrary matrices `σin j` of the
logical qubits of the initial pairs. Then pushing the signed logical law of the pair states
`ρ` forward along the readout `readFin` of the data blocks gives the mixed-basis Born law
`cliffLawOn (pairTensor σin)` of `Cl` on the tensor product of the matrices of the pairs, in
the final bases of the data blocks. The states `ρ` need not be prepared by `Pr.prep`. -/
theorem pushforward_readFin_cliffProtocolOn (hBd : 0 < 2 * Np)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode H))))
    (σin : Fin Np → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (Pr : CSSProtocol H B (2 * (compileCliff hBd Cl).length) Np)
    (ρ : Fin (2 * (compileCliff hBd Cl).length + Np) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) = cssPairRho (hgpEngineCode H)
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
    (hρin : ∀ j, ρ (Fin.natAdd _ j) = cssPairInRho (hgpEngineCode H) (σin j))
    (hframe : Pr.frame = fun k => cssCliffFrame (hgpEngineCode H)
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
    (htele : Pr.tele = tele hB (compileCliff hBd Cl))
    (hlink : Pr.link = link hB (compileCliff hBd Cl))
    (hi₁ : Pr.init₁ = initL hB) (hi₂ : Pr.init₂ = initR hB)
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData) :
    pushforward (readFin hB Pr.rounds) (ppPush (sigmaTensor ρ) fun x z =>
      fun m : finData hB Pr.rounds => LogicalCSS.selPair ((Pr.physSpec hinj d).finalBasis m.1.2)
        ((Pr.physSpec hinj d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
          TeleChain.linkXZ
          (fun k => cliffLogAct H (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
          (bitPairVec x z) m.1.2)) =
      cliffLawOn (pairTensor σin) (fun i => d.finalBasis (dataBlock hB i)) Cl := by
  rw [pushforward_ppPush, hframe]
  have hρ := eq_netRho_append_cssPairInRho _ σin ρ hρg hρin
  refine (ppPush_congr_support fun x z hx => ?_).trans
    (ppPush_readOut_cliffRun hB hBd Cl σin ρ hρg hρin Pr.chain htele hlink d.finalBasis)
  rw [hρ] at hx
  have hv := halves_bitPairVec_of_ppCoef_ne_zero hx
  rw [← readFin_selPair hB Pr.rounds]
  refine congrArg (readFin hB Pr.rounds) (funext fun m => congrArg (LogicalCSS.selPair _) ?_)
  refine (pairLogicalRun_cliff Pr.chain _ Pr.init₁ Pr.init₂ (bitPairVec x z) hv _ _).trans ?_
  simp only [cssLogCoord_fstBlock_bitPairVec, cssLogCoord_sndBlock_bitPairVec,
    map_toCliff_encOfCirc_outPairGate, hi₁, hi₂]
  rfl

set_option synthInstance.maxSize 4096 in
/-- **The final logical readout of a protocol with the data of a compiled Clifford circuit has
the Born law of the circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 6, lines
441–449). Let the protocol `Pr` teleport the gates of the compiled pairs `compileCliff Cl`: its
corrections are the frame maps of the encoded gates of the pairs, its pair states the encoded
ancillas of those gates followed by the initial pairs encoding the input `inp`, its schedule and
links those of the pairs on the embedded register, and its initial pairs sit on the blocks
`initL`, `initR`. Then pushing the signed logical law of its pair states (the comparison law of
`constant_overhead_cliffProtocol_physIn`) forward along the readout `readFin` of the data blocks
gives the mixed-basis Born law `cliffLaw` of `Cl` on `inp`, in the final bases of the data
blocks: `pushforward_readFin_cliffProtocolOn` with the CSS states of the input codes of the
pairs, whose tensor product is the input state. -/
theorem pushforward_readFin_cliffProtocol (hBd : 0 < 2 * Np)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode H))))
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode H) → Bool)
    (Pr : CSSProtocol H B (2 * (compileCliff hBd Cl).length) Np)
    (hgs : ∀ k, 2 * #(cssLogPiv (hgpEngineCode H)) +
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)).length ≤
        2 * Fintype.card (Qb κ ι))
    (hframe : Pr.frame = fun k => cssCliffFrame (hgpEngineCode H)
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
    (hprep : Pr.prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)) hgs (initCode inp))
    (htele : Pr.tele = tele hB (compileCliff hBd Cl))
    (hlink : Pr.link = link hB (compileCliff hBd Cl))
    (hi₁ : Pr.init₁ = initL hB) (hi₂ : Pr.init₂ = initR hB)
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData) :
    pushforward (readFin hB Pr.rounds) (ppPush (sigmaTensor fun c => (Pr.prep c).ρ) fun x z =>
      fun m : finData hB Pr.rounds => LogicalCSS.selPair ((Pr.physSpec hinj d).finalBasis m.1.2)
        ((Pr.physSpec hinj d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
          TeleChain.linkXZ
          (fun k => cliffLogAct H (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
          (bitPairVec x z) m.1.2)) =
      cliffLaw inp (fun i => d.finalBasis (dataBlock hB i)) Cl := by
  rw [cliffLaw_eq_cliffLawOn, ← pairTensor_cssRho_pairInCode]
  refine pushforward_readFin_cliffProtocolOn hB hBd Cl _ Pr _ (fun k => ?_) (fun j => ?_) hframe
    htele hlink hi₁ hi₂ hinj d
  · rw [hprep, CSSProtocol.cliffPrep, Fin.append_left]
    rfl
  · rw [hprep, CSSProtocol.cliffPrep, Fin.append_right]
    exact (cssRho_pairCode_cssInCode _ _ _).trans (congrArg _ (cssRho_logInPair _ _))

end CliffCompile

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

set_option synthInstance.maxSize 4096 in
/-- **The final logical readout of the protocol of a compiled logical Clifford circuit has the
Born law of the circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 6, lines
441–449): for the protocol `cliffCircuitProtocol` of the circuit `Cl` on the input `inp`, pushing
the signed logical law of its pair states (the comparison law of
`constant_overhead_cliffProtocol_physIn`) forward along the readout `readFin` of the data blocks
gives the mixed-basis Born law `cliffLaw` of `Cl` on `inp`, in the final bases of the data
blocks. -/
theorem pushforward_readFin_cliffCircuitProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (d : (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).PhysData) :
    pushforward (CliffCompile.readFin hB (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp
        Cl).rounds)
      (ppPush (sigmaTensor fun c =>
        ((F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).prep c).ρ) fun x z =>
        fun m' : CnotCompile.finData hB
          (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).rounds =>
          LogicalCSS.selPair (((F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).physSpec
            (CnotCompile.injective_init hB) d).finalBasis m'.1.2)
          (((F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).physSpec
            (CnotCompile.injective_init hB) d).pairLogicalOut
            (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).frame
            ((logRead (F.H m)).prod (logReadZ (F.H m))) TeleChain.linkXZ
            (fun k => cliffLogAct (F.H m)
              (EncGate.encOfCirc (outPairGate (compileCliff (by omega) Cl) k)))
            (bitPairVec x z) m'.1.2)) =
      cliffLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl :=
  CliffCompile.pushforward_readFin_cliffProtocol hB (by omega) Cl inp _
    (hgs_compileCliff F m _ Cl) rfl rfl rfl rfl rfl rfl (CnotCompile.injective_init hB) d

end SingleShotCSSFamily
