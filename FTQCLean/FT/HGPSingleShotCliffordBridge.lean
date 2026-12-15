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

The statements also cover the logical frames of the gate teleportations. At a fixed choice of
the frame maps, each gate pair may carry the encoding `FTQCLean.Tower.cssPairInRho (τ k)` of an
arbitrary logical state `τ k`; the joint law of the read-out frames and of the final read-out is
then a sum over the logical points of the initial pairs and of the gate pairs, weighted by their
coefficients, of the indicator that the logical frames and the logical final read-out take the
given values (`SingleShotCSS.CliffCompile.pushforward_frames_readFin_pairsProtocolOn`). The
logical frame of step `k` is the read-out of `SingleShotBlocks.TeleChain.frameOut`, which at a
step without link is the frame map applied to the Bell point `bellRun`
(`SingleShotBlocks.TeleChain.frameOut_of_link_none`).

The route: every such pair state is an encoding by the two networks of the pair
(`SingleShotCSS.eq_netRho_cssPairInRho`), so on the support of the pair states the pair
errors have halves without syndrome (`SingleShotCSS.halves_bitPairVec_of_ppCoef_ne_zero`) and the
shifted logical run of the joint read-outs and the read-out frames are images of runs of logical
coordinates (`SingleShotCSS.pairLogicalRun_cliff`, `SingleShotCSS.pairFrameOut_cliff`); the
signed law is a sum over logical points (`NetSplit.ppPush_sigmaTensor_netRho`); on the embedded
register these runs are the runs of the chain of the pairs (`CliffCompile.pairRun_regEmb`,
`CliffCompile.pairFrame_regEmb`); and, the frames summed out, the law of the final run is
the Born law (`CliffordWord.re_sum_readOut_compile_pairTensor`), once the two spare blocks are
summed out.

## Main definitions

* `FTQCLean.Tower.cssPairInRho`: the encoding of a logical state of a pair of blocks.

## Main statements

* `SingleShotCSS.CliffCompile.pushforward_frames_readFin_pairsProtocolOn`: the joint law of the
  read-out frames and of the final read-out, for encoded arbitrary logical states of the gate
  pairs and of the initial pairs, as a sum over logical points.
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

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt) {K : Type}

/-- **The carried frame after a step of a logical run** (Gottesman `arXiv:1310.2984v3`,
Section 5 and Section 6, eqs. (28)–(29)): on the output block of step `k` right after it, the
run in which every step writes the second half `u₂` of its pair point, plus the logical run in
which step `j` writes `Γ j (u₁ j) + u₂ j + Γ j F_data` (as in `TeleChain.bellRun`), both from the
initial points `P0`. -/
def frameOut (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2)
    (Γ : Fin Nt → Symp K F2 → Symp K F2) (P0 : Fin B → Symp K F2)
    (u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool)) (k : Fin Nt) : Symp K F2 :=
  C.blockRun lk P0 (fun j _ => bpt ((u j).1 ∘ Sum.inr) ((u j).2 ∘ Sum.inr)) (k + 1)
      (C.gate k).anc₂ +
    C.blockRun lk P0 (fun j F => pairPt (Γ j) (u j) + Γ j (F (C.gate j).data)) (k + 1)
      (C.gate k).anc₂

/-- **At a step without a link the carried frame is the frame map of the Bell outcome**
(Gottesman `arXiv:1310.2984v3`, Section 6, l.441): the second halves cancel, and the frame is
`Γ k` applied to the first half `u₁` of the pair point plus the point of the data block before
the step, which is the Bell outcome `TeleChain.bellRun` of step `k`. -/
theorem frameOut_of_link_none (lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2)
    {Γ : Fin Nt → Symp K F2 → Symp K F2} (hΓ : ∀ k p q, Γ k (p + q) = Γ k p + Γ k q)
    (P0 : Fin B → Symp K F2) (u : Fin Nt → (K ⊕ K → Bool) × (K ⊕ K → Bool)) {k : Fin Nt}
    (hk : C.link k = none) : C.frameOut lk Γ P0 u k = Γ k (C.bellRun lk Γ P0 u k) := by
  have h2 : ∀ v : Symp K F2, v + v = 0 := fun v => by
    rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]
  obtain ⟨k, hkN⟩ := k
  rw [frameOut, bellRun, C.blockRun_succ_of_none lk P0 _ hkN hk,
    C.blockRun_succ_of_none lk P0 _ hkN hk, ite_eq_left rfl, ite_eq_left rfl, pairPt, hΓ]
  calc _ = Γ ⟨k, hkN⟩ (bpt ((u ⟨k, hkN⟩).1 ∘ Sum.inl) ((u ⟨k, hkN⟩).2 ∘ Sum.inl)) +
          Γ ⟨k, hkN⟩ (C.blockRun lk P0 (fun j F => pairPt (Γ j) (u j) + Γ j (F (C.gate j).data))
            k (C.gate ⟨k, hkN⟩).data) +
          (bpt ((u ⟨k, hkN⟩).1 ∘ Sum.inr) ((u ⟨k, hkN⟩).2 ∘ Sum.inr) +
            bpt ((u ⟨k, hkN⟩).1 ∘ Sum.inr) ((u ⟨k, hkN⟩).2 ∘ Sum.inr)) := by abel
    _ = _ := by rw [h2, add_zero]

end SingleShotBlocks.TeleChain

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

/-- **The encoded ancilla of logical Clifford gates is the encoding of the vectorization state of
their circuit**: `cssPairRho C gs`, the encoding of `Ũ |Φ⟩⟨Φ| Ũ†` (`cssPairRho_eq`), is
`cssPairInRho C (teleState U)` for the matrix `U` of the circuit of the gates; the two logical
matrices have the same phase-point coefficients (`ppCoef_cssPairLogical`). -/
theorem cssPairRho_eq_cssPairInRho (C : CSSCode Q) (gs : List (EncGate (cssLogPiv C))) :
    cssPairRho C gs =
      cssPairInRho C (teleState (CliffordCircuit.toMatrix (gs.map EncGate.toCliff))) := by
  classical
  rw [cssPairRho_eq, cssPairInRho]
  congr 1
  rw [← sum_ppCoef_smul (CliffordCircuit.toMatrix _ * _ * _),
    ← sum_ppCoef_smul (Matrix.submatrix _ _ _)]
  simp only [ppCoef_cssPairLogical, ppCoef_submatrix, Equiv.symm_symm]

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

/-- **The joint read-outs of the initial errors in logical coordinates**: when the errors of the
initial pairs have halves of zero syndrome, the joint read-out of the initial error of every block
is the image under `logReadEquiv` of the initial blocks of the logical coordinates of the halves. -/
theorem logRead_prod_initErr {B Ni : ℕ} (i₁ i₂ : Fin Ni → Fin B)
    (s0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hv : ∀ j, hgpSympCheck H *ᵥ fstBlock (s0 j) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (s0 j) = 0)
    (i : Fin B) :
    (logRead H).prod (logReadZ H) (initErr i₁ i₂ s0 i) = logReadEquiv H
      (initBlock i₁ i₂ (fun j => cssLogCoord (hgpEngineCode H) (fstBlock (s0 j)))
        (fun j => cssLogCoord (hgpEngineCode H) (sndBlock (s0 j))) i) := by
  rw [initErr, logRead_prod_eq_logReadEquiv (hgpSympCheck_initBlock i₁ i₂ (fun j => (hv j).1)
    (fun j => (hv j).2) i)]
  exact congrArg (logReadEquiv H)
    (map_initBlock i₁ i₂ (cssLogCoord (hgpEngineCode H)).toAddMonoidHom _ _ i)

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
  rw [TeleChain.pairLogicalRun,
    funext fun i => logRead_prod_initErr i₁ i₂ _ (fun j => hv (Fin.natAdd Nt j)) i]
  refine (C.blockRun_comp_of_inv (fun _ => True) trivial (logReadEquiv H) (map_zero _)
    TeleChain.linkSymp TeleChain.linkXZ (fun _ _ _ _ => trivial)
    (fun e F _ i => logReadEquiv_linkSymp e F i) _ (fun _ => trivial) _ _
    (fun _ _ _ => trivial) (fun k F _ => ?_) n i).symm
  have hz : hgpSympCheck H *ᵥ (cssCliffFrame (hgpEngineCode H) (gs k)
      (fstBlock (v (Fin.castAdd Ni k))) + sndBlock (v (Fin.castAdd Ni k))) = 0 := by
    rw [mulVec_add, hgpSympCheck_cssCliffFrame (gs k) _ (hv _).1, (hv _).2, add_zero]
  rw [logRead_prod_eq_logReadEquiv hz, map_add (cssLogCoord _), cssLogCoord_cssCliffFrame,
    cliffLogAct_logReadEquiv, ← map_add]

/-- **The joint read-outs of the run of the errors of the pairs in logical coordinates**: with the
frame maps `cssCliffFrame` of logical gates `gs k` and pair errors whose halves have zero
syndrome, the joint read-out of the run in which step `k` writes `Γ_k u₁ + u₂ + Γ_k F_data` on its
output block is the image under `logReadEquiv` of the run of the logical coordinates
(`pairLogicalRun_cliff`). -/
theorem logRead_blockRun_cliff {B T Nt Ni : ℕ} (C : TeleChain B T Nt)
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode H)))) (i₁ i₂ : Fin Ni → Fin B)
    (v : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hv : ∀ c, hgpSympCheck H *ᵥ fstBlock (v c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (v c) = 0)
    (n : ℕ) (i : Fin B) :
    (logRead H).prod (logReadZ H) (C.blockRun TeleChain.linkSymp
        (initErr i₁ i₂ fun j => v (Fin.natAdd Nt j))
        (fun k F => cssCliffFrame (hgpEngineCode H) (gs k) (fstBlock (v (Fin.castAdd Ni k))) +
          sndBlock (v (Fin.castAdd Ni k)) + cssCliffFrame (hgpEngineCode H) (gs k)
            (F (C.gate k).data)) n i) =
      logReadEquiv H (C.blockRun TeleChain.linkSymp
        (initBlock i₁ i₂
          (fun j => cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.natAdd Nt j))))
          (fun j => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.natAdd Nt j)))))
        (fun k F => CliffordCircuit.frameLin ((gs k).map EncGate.toCliff)
            (cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.castAdd Ni k)))) +
          cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.castAdd Ni k))) +
          CliffordCircuit.frameLin ((gs k).map EncGate.toCliff) (F (C.gate k).data)) n i) := by
  rw [← pairLogicalRun_cliff C gs i₁ i₂ v hv n i]
  exact C.blockRun_comp_of_inv (fun w => hgpSympCheck H *ᵥ w = 0) (mulVec_zero _)
    ((logRead H).prod (logReadZ H)) (map_zero _) TeleChain.linkSymp TeleChain.linkXZ
    (fun e F hF => hgpSympCheck_linkSymp e F hF)
    (fun e F _ => TeleChain.prod_linkSymp _ _ (fun _ hw => logRead_eq_zero_of_x hw)
      (fun _ hw => logReadZ_eq_zero_of_z hw) e F)
    _ (hgpSympCheck_initBlock i₁ i₂ (fun j => (hv _).1) (fun j => (hv _).2)) _ _
    (fun k F hF => by
      rw [mulVec_add, mulVec_add, hgpSympCheck_cssCliffFrame (gs k) _ (hv _).1, (hv _).2,
        hgpSympCheck_cssCliffFrame (gs k) _ (hF _), add_zero, add_zero])
    (fun k F hF => by rw [map_add, logRead_prod_cssCliffFrame (gs k) (hF _)]) n i

/-- **The joint read-outs of the carried second halves in logical coordinates**: when the halves
of the pair errors have zero syndrome, the joint read-out of the run in which step `k` writes the
second half of its ancilla pair on its output block is the image under `logReadEquiv` of the run of
the logical coordinates. -/
theorem logRead_blockRun_snd {B T Nt Ni : ℕ} (C : TeleChain B T Nt) (i₁ i₂ : Fin Ni → Fin B)
    (v : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hv : ∀ c, hgpSympCheck H *ᵥ fstBlock (v c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (v c) = 0)
    (n : ℕ) (i : Fin B) :
    (logRead H).prod (logReadZ H) (C.blockRun TeleChain.linkSymp
        (initErr i₁ i₂ fun j => v (Fin.natAdd Nt j))
        (fun k _ => sndBlock (v (Fin.castAdd Ni k))) n i) =
      logReadEquiv H (C.blockRun TeleChain.linkSymp
        (initBlock i₁ i₂
          (fun j => cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.natAdd Nt j))))
          (fun j => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.natAdd Nt j)))))
        (fun k _ => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.castAdd Ni k)))) n i) := by
  rw [C.blockRun_map ((logRead H).prod (logReadZ H)) (map_zero _) TeleChain.linkSymp
      TeleChain.linkXZ (TeleChain.prod_linkSymp _ _ (fun _ hw => logRead_eq_zero_of_x hw)
        (fun _ hw => logReadZ_eq_zero_of_z hw)),
    C.blockRun_map (logReadEquiv H) (map_zero _) TeleChain.linkSymp TeleChain.linkXZ
      logReadEquiv_linkSymp]
  congr 1
  · exact funext fun i => logRead_prod_initErr i₁ i₂ _ (fun j => hv (Fin.natAdd Nt j)) i
  · exact funext fun k => funext fun _ => logRead_prod_eq_logReadEquiv (hv _).2

/-- **The carried frame of a Clifford protocol in logical coordinates** (Gottesman
`arXiv:1310.2984v3`, Section 5 and Section 6, lines 441–449): with the frame maps `cssCliffFrame`
of logical gates `gs k` and pair errors whose halves have zero syndrome, the joint read-out of the
carried frame `Phys.Spec.pairFrameOut` after gate `k` is the image under `logReadEquiv` of the sum,
on the output block of gate `k` right after it, of the run of the logical coordinates of the
second halves and of the run of the logical coordinates of the chain. -/
theorem pairFrameOut_cliff {B T Nt Ni : ℕ} (E : Phys.Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
    (gs : Fin Nt → List (EncGate (cssLogPiv (hgpEngineCode H))))
    (v : Fin (Nt + Ni) → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hv : ∀ c, hgpSympCheck H *ᵥ fstBlock (v c) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (v c) = 0)
    (k : Fin Nt) :
    E.pairFrameOut (fun k => cssCliffFrame (hgpEngineCode H) (gs k))
        ((logRead H).prod (logReadZ H)) v k =
      logReadEquiv H (E.chain.blockRun TeleChain.linkSymp
          (initBlock E.init₁ E.init₂
            (fun j => cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.natAdd Nt j))))
            (fun j => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.natAdd Nt j)))))
          (fun j _ => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.castAdd Ni j)))) (k + 1)
          (E.chain.gate k).anc₂ +
        E.chain.blockRun TeleChain.linkSymp
          (initBlock E.init₁ E.init₂
            (fun j => cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.natAdd Nt j))))
            (fun j => cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.natAdd Nt j)))))
          (fun j F => CliffordCircuit.frameLin ((gs j).map EncGate.toCliff)
              (cssLogCoord (hgpEngineCode H) (fstBlock (v (Fin.castAdd Ni j)))) +
            cssLogCoord (hgpEngineCode H) (sndBlock (v (Fin.castAdd Ni j))) +
            CliffordCircuit.frameLin ((gs j).map EncGate.toCliff) (F (E.chain.gate j).data))
          (k + 1) (E.chain.gate k).anc₂) := by
  rw [Phys.Spec.pairFrameOut, map_add, map_add, logRead_blockRun_snd E.chain _ _ v hv,
    logRead_blockRun_cliff E.chain gs _ _ v hv]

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

/-- **Pair states encoding logical states are encodings by the two networks** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): when the state of gate `k` is the encoding
`cssPairInRho` of a logical state `τ k` of its pair and the state of initial pair `j` the encoding
of a logical state `σin j`, the family is the encoding of the appended family of logical states,
relabelled to the pair register. -/
theorem eq_netRho_cssPairInRho {Nt Np : ℕ}
    (τ : Fin Nt → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (σin : Fin Np → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (ρ : Fin (Nt + Np) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) = cssPairInRho (hgpEngineCode H) (τ k))
    (hρin : ∀ j, ρ (Fin.natAdd Nt j) = cssPairInRho (hgpEngineCode H) (σin j)) :
    ρ = fun c => netRho (cssStabBasis (hgpEngineCode H)).pair
        ((cssPrepCode (hgpEngineCode H)).comap fstBlock ⊓
          (cssPrepCode (hgpEngineCode H)).comap sndBlock)
        (pairReg (cssLogPiv (hgpEngineCode H)))
        ((Fin.append τ σin c).submatrix
          ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))
          ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))) := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun j => ?_) c
  · rw [hρg, Fin.append_left, cssPairInRho]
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
    readFin hB T (fun m => LogicalCSS.selPair (fb m.val.2) (logReadEquiv H (R m.val.2))) =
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

/-- **The marginal of a signed law of two outputs**: the signed law of the second output is the
sum over the first output of the signed law of the pair of outputs. -/
theorem ppPush_eq_sum_ppPush_prod {O : Type} [Fintype O] [DecidableEq O] {α β : Type}
    [Fintype α] [DecidableEq α] [DecidableEq β] (ρ : Matrix (O → F2) (O → F2) ℂ)
    (g₁ : (O → Bool) → (O → Bool) → α) (g₂ : (O → Bool) → (O → Bool) → β) (y : β) :
    ppPush ρ g₂ y = ∑ f, ppPush ρ (fun x z => (g₁ x z, g₂ x z)) (f, y) := by
  unfold ppPush
  rw [← Complex.re_sum]
  congr 1
  refine Eq.trans ?_ Finset.sum_comm.symm
  refine Finset.sum_congr rfl fun x _ => Eq.trans ?_ Finset.sum_comm.symm
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, mem_univ, ite_true]

/-- **The marginal of a pushforward of a signed law of two outputs**: pushing the signed law of the
second output forward along `h` is summing over the first output the pushforward of the signed law
of the pair along `Prod.map id h`. -/
theorem pushforward_ppPush_eq_sum {O : Type} [Fintype O] [DecidableEq O] {α β γ : Type}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ρ : Matrix (O → F2) (O → F2) ℂ) (g₁ : (O → Bool) → (O → Bool) → α)
    (g₂ : (O → Bool) → (O → Bool) → β) (h : β → γ) (y : γ) :
    pushforward h (ppPush ρ g₂) y =
      ∑ f, pushforward (Prod.map id h) (ppPush ρ fun x z => (g₁ x z, g₂ x z)) (f, y) := by
  rw [pushforward_ppPush, ppPush_eq_sum_ppPush_prod ρ g₁]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pushforward_ppPush]
  rfl

/-- **The marginal of a signed sum of indicators of two outputs**: summing over the first output
the signed sum of the indicators of both outputs gives the signed sum of the indicators of the
second output. -/
theorem sum_re_sum_ite_and {A U α β : Type} [Fintype A] [Fintype U] [Fintype α] [DecidableEq α]
    [DecidableEq β] (wa : A → ℂ) (wu : U → ℂ) (Fo : A → U → α) (Go : A → U → β) (y : β) :
    ∑ f, (∑ a, wa a * ∑ u, wu u * if Fo a u = f ∧ Go a u = y then (1 : ℂ) else 0).re =
      (∑ a, wa a * ∑ u, wu u * if Go a u = y then (1 : ℂ) else 0).re := by
  rw [← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  simp only [ite_and, Finset.sum_ite_eq, mem_univ, ite_true]

set_option synthInstance.maxSize 4096 in
/-- **The signed law of encoded logical states of the pairs as a law of logical points**
(Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449). Let the state of gate `k` be the
encoding `cssPairInRho (τ k)` of a logical state `τ k` of its pair and the state of initial pair
`j` the encoding of a logical state `σin j`. Then pushing the tensor product of the pair states
forward along any function `g` of the logical points `netCoord` of the pairs is the signed sum,
over logical points `a j` of the initial pairs and `u k` of the gates, of the products of the
phase-point coefficients of the logical states, of the indicator of `g` at those points. -/
theorem ppPush_sigmaTensor_cssPairInRho {Nt Ni : ℕ}
    (τ : Fin Nt → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (σin : Fin Ni → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Ni k) = cssPairInRho (hgpEngineCode H) (τ k))
    (hρin : ∀ j, ρ (Fin.natAdd Nt j) = cssPairInRho (hgpEngineCode H) (σin j))
    {α : Type} [DecidableEq α]
    (g : (Fin (Nt + Ni) → Symp (pairReg (cssLogPiv (hgpEngineCode H))) F2) → α) (o : α) :
    ppPush (sigmaTensor ρ) (fun x z => g fun c =>
        netCoord (cssPrepBasis (hgpEngineCode H)).pair (cssStabBasis (hgpEngineCode H)).pair
          (pairReg (cssLogPiv (hgpEngineCode H))) (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) o =
      (∑ a : Fin Ni → (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool) ×
          (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool),
        (∏ j, ppCoef (σin j) (a j).1 (a j).2) *
        ∑ u : Fin Nt → (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool) ×
            (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool),
          (∏ k, ppCoef (τ k) (u k).1 (u k).2) *
          if g (Fin.append
              (fun k => bpt ((u k).1 ∘ (pairRegEquiv _).symm) ((u k).2 ∘ (pairRegEquiv _).symm))
              fun j => bpt ((a j).1 ∘ (pairRegEquiv _).symm) ((a j).2 ∘ (pairRegEquiv _).symm)) = o
          then 1 else 0).re := by
  rw [eq_netRho_cssPairInRho τ σin ρ hρg hρin,
    (netSplit_cssPair (hgpEngineCode H)).ppPush_sigmaTensor_netRho _ g o]
  congr 1
  refine Eq.trans ?_ (sum_sum_prod_append
    ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl Bool))
    (fun c => ppCoef ((Fin.append τ σin c).submatrix
      ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))
      ((pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl F2))))
    (fun k => ppCoef (τ k)) (fun j => ppCoef (σin j)) (fun k x₁ x₂ => ?_) (fun j x₁ x₂ => ?_)
    fun a u => if g (Fin.append
      (fun k => bpt ((u k).1 ∘ (pairRegEquiv _).symm) ((u k).2 ∘ (pairRegEquiv _).symm))
      fun j => bpt ((a j).1 ∘ (pairRegEquiv _).symm) ((a j).2 ∘ (pairRegEquiv _).symm)) = o
      then (1 : ℂ) else 0)
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hpt : (fun c => bpt (a c) (b c)) = Fin.append
        (fun k => bpt (a (Fin.castAdd Ni k)) (b (Fin.castAdd Ni k)))
        (fun j => bpt (a (Fin.natAdd Nt j)) (b (Fin.natAdd Nt j))) :=
      (Fin.append_castAdd_natAdd (f := fun c => bpt (a c) (b c))).symm
    have he : ∀ w : pairReg (cssLogPiv (hgpEngineCode H)) → Bool,
        (pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm.arrowCongr (Equiv.refl Bool) w ∘
          (pairRegEquiv (cssLogPiv (hgpEngineCode H))).symm = w :=
      fun w => funext fun q => by simp
    rw [hpt]
    simp only [he]
  · rw [Fin.append_left, ppCoef_submatrix, Equiv.symm_symm]
    rfl
  · rw [Fin.append_right, ppCoef_submatrix, Equiv.symm_symm]
    rfl

/-- **The run of the logical coordinates of the pairs with frame maps `Γ`** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): on a chain `Ch`, from the logical points `Pt c` of
the pairs, the initial pairs placed on the blocks `initL`, `initR` (first and second block of
each), and step `k` writing on its output block the frame map `Γ k` applied to the first half of
its ancilla pair plus the second half, plus `Γ k` applied to its data block. -/
noncomputable def pairRun {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q} {T Nt : ℕ}
    (Ch : TeleChain B T Nt) (Γ : Fin Nt → Symp L F2 →ₗ[F2] Symp L F2)
    (Pt : Fin (Nt + Np) → Symp (pairReg L) F2) : ℕ → Fin B → Symp L F2 :=
  Ch.blockRun linkSymp
    (initBlock (initL hB) (initR hB) (fun j => Symp.comap logFst (Pt (Fin.natAdd _ j)))
      (fun j => Symp.comap logSnd (Pt (Fin.natAdd _ j))))
    (fun k F => Γ k (Symp.comap logFst (Pt (Fin.castAdd Np k))) +
      Symp.comap logSnd (Pt (Fin.castAdd Np k)) + Γ k (F (Ch.gate k).data))

/-- **The run of the logical coordinates of the second halves of the pairs**: as `pairRun`, step
`k` writing on its output block only the second half of its ancilla pair. -/
noncomputable def sndRun {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q} {T Nt : ℕ}
    (Ch : TeleChain B T Nt) (Pt : Fin (Nt + Np) → Symp (pairReg L) F2) : ℕ → Fin B → Symp L F2 :=
  Ch.blockRun linkSymp
    (initBlock (initL hB) (initR hB) (fun j => Symp.comap logFst (Pt (Fin.natAdd _ j)))
      (fun j => Symp.comap logSnd (Pt (Fin.natAdd _ j))))
    (fun k _ => Symp.comap logSnd (Pt (Fin.castAdd Np k)))

/-- **The carried frame of the logical coordinates after step `k`** (Gottesman
`arXiv:1310.2984v3`, Section 5 and Section 6, eqs. (28)–(29)): on the output block of step `k`
right after it, the sum of the runs `sndRun` and `pairRun`. -/
noncomputable def pairFrame {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q} {T Nt : ℕ}
    (Ch : TeleChain B T Nt) (Γ : Fin Nt → Symp L F2 →ₗ[F2] Symp L F2)
    (Pt : Fin (Nt + Np) → Symp (pairReg L) F2) (k : Fin Nt) : Symp L F2 :=
  sndRun hB Ch Pt (k + 1) (Ch.gate k).anc₂ + pairRun hB Ch Γ Pt (k + 1) (Ch.gate k).anc₂

/-- **The run of the logical coordinates of the pairs** of the chain `Ch` of the compiled pairs
`P`, with the frame maps of the circuits of the steps, after the last step. -/
noncomputable def cliffRun {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q}
    (P : List (OutPair (2 * Np) L)) {T : ℕ} (Ch : TeleChain B T (2 * P.length))
    (Pt : Fin (2 * P.length + Np) → Symp (pairReg L) F2) : Fin B → Symp L F2 :=
  pairRun hB Ch (fun k => CliffordCircuit.frameLin (outPairGate P k)) Pt (2 * P.length)

/-- The initial blocks of the logical points of the pairs, on the embedded register, are the
initial blocks `pairInit` of the points of the pairs relabelled from the pair register. -/
theorem initBlock_regEmb {Q : Type} {L : Finset Q} {Nt : ℕ}
    (a : Fin Np → (L ⊕ L → Bool) × (L ⊕ L → Bool)) (Pt : Fin Nt → Symp (pairReg L) F2) :
    (initBlock (initL hB) (initR hB)
      (fun j => Symp.comap logFst (Fin.append Pt
        (fun j => bpt ((a j).1 ∘ (pairRegEquiv L).symm) ((a j).2 ∘ (pairRegEquiv L).symm))
          (Fin.natAdd _ j)))
      (fun j => Symp.comap logSnd (Fin.append Pt
        (fun j => bpt ((a j).1 ∘ (pairRegEquiv L).symm) ((a j).2 ∘ (pairRegEquiv L).symm))
          (Fin.natAdd _ j)))) ∘ regEmb hB = pairInit a := by
  funext i
  refine (initBlock_emb (regEmb hB) (fun j => Fin.castAdd 2 (pairBlockL j))
    (fun j => Fin.castAdd 2 (pairBlockR j)) _ _ i).trans ?_
  simp only [Fin.append_right, comap_bpt]
  rfl

/-- **The run of the logical coordinates on the register of the compile theorem**: on the
embedded blocks, `pairRun` at the logical points of the pairs relabelled from the points `u k` of
the gates and `a j` of the initial pairs is the run of the chain of the pairs `logChain P Ch` from
the initial blocks `pairInit a`, with the outputs `pairPt`. -/
theorem pairRun_regEmb {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q}
    (P : List (OutPair (2 * Np) L)) {T : ℕ} (Ch : TeleChain B T (2 * P.length))
    (hg : Ch.gate = tele hB P) (hl : Ch.link = link hB P)
    (Γ : Fin (2 * P.length) → Symp L F2 →ₗ[F2] Symp L F2)
    (a : Fin Np → (L ⊕ L → Bool) × (L ⊕ L → Bool))
    (u : Fin (2 * P.length) → (L ⊕ L → Bool) × (L ⊕ L → Bool)) (n : ℕ) (i : Fin (2 * Np + 2)) :
    pairRun hB Ch Γ (Fin.append
        (fun k => bpt ((u k).1 ∘ (pairRegEquiv L).symm) ((u k).2 ∘ (pairRegEquiv L).symm))
        fun j => bpt ((a j).1 ∘ (pairRegEquiv L).symm) ((a j).2 ∘ (pairRegEquiv L).symm))
        n (regEmb hB i) =
      (logChain P Ch).blockRun linkSymp (pairInit a)
        (fun k F => pairPt (Γ k) (u k) + Γ k (F ((logChain P Ch).gate k).data)) n i := by
  rw [pairRun, blockRun_logChain hB P Ch hg hl linkSymp linkSymp
    (fun e F i => linkSymp_map (regEmb hB) e F i), initBlock_regEmb]
  intro k F
  rw [hg]
  simp only [Fin.append_left, comap_bpt]
  rfl

/-- **The run of the second halves on the register of the compile theorem**: on the embedded
blocks, `sndRun` at the relabelled logical points is the run of `logChain P Ch` from the initial
blocks `pairInit a` in which step `k` writes the second half of `u k`. -/
theorem sndRun_regEmb {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q}
    (P : List (OutPair (2 * Np) L)) {T : ℕ} (Ch : TeleChain B T (2 * P.length))
    (hg : Ch.gate = tele hB P) (hl : Ch.link = link hB P)
    (a : Fin Np → (L ⊕ L → Bool) × (L ⊕ L → Bool))
    (u : Fin (2 * P.length) → (L ⊕ L → Bool) × (L ⊕ L → Bool)) (n : ℕ) (i : Fin (2 * Np + 2)) :
    sndRun hB Ch (Fin.append
        (fun k => bpt ((u k).1 ∘ (pairRegEquiv L).symm) ((u k).2 ∘ (pairRegEquiv L).symm))
        fun j => bpt ((a j).1 ∘ (pairRegEquiv L).symm) ((a j).2 ∘ (pairRegEquiv L).symm))
        n (regEmb hB i) =
      (logChain P Ch).blockRun linkSymp (pairInit a)
        (fun k _ => bpt ((u k).1 ∘ Sum.inr) ((u k).2 ∘ Sum.inr)) n i := by
  rw [sndRun, blockRun_logChain hB P Ch hg hl linkSymp linkSymp
    (fun e F i => linkSymp_map (regEmb hB) e F i), initBlock_regEmb]
  intro k F
  simp only [Fin.append_left, comap_bpt]
  rfl

/-- **The carried frame on the register of the compile theorem**: `pairFrame` at the relabelled
logical points is the carried frame `TeleChain.frameOut` of the chain of the pairs from the
initial blocks `pairInit a`. -/
theorem pairFrame_regEmb {Q : Type} [Fintype Q] [DecidableEq Q] {L : Finset Q}
    (P : List (OutPair (2 * Np) L)) {T : ℕ} (Ch : TeleChain B T (2 * P.length))
    (hg : Ch.gate = tele hB P) (hl : Ch.link = link hB P)
    (Γ : Fin (2 * P.length) → Symp L F2 →ₗ[F2] Symp L F2)
    (a : Fin Np → (L ⊕ L → Bool) × (L ⊕ L → Bool))
    (u : Fin (2 * P.length) → (L ⊕ L → Bool) × (L ⊕ L → Bool)) (k : Fin (2 * P.length)) :
    pairFrame hB Ch Γ (Fin.append
        (fun k => bpt ((u k).1 ∘ (pairRegEquiv L).symm) ((u k).2 ∘ (pairRegEquiv L).symm))
        (fun j => bpt ((a j).1 ∘ (pairRegEquiv L).symm) ((a j).2 ∘ (pairRegEquiv L).symm))) k =
      (logChain P Ch).frameOut linkSymp (fun k => Γ k) (pairInit a) u k := by
  have h2 : (Ch.gate k).anc₂ = regEmb hB ((logChain P Ch).gate k).anc₂ := by
    rw [hg]
    rfl
  rw [pairFrame, h2, sndRun_regEmb hB P Ch hg hl, pairRun_regEmb hB P Ch hg hl]
  rfl

set_option synthInstance.maxSize 4096 in
/-- **The carried frames and the final logical readout of the logical coordinates**
(Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449). On a chain `Ch` with the schedule and
the links of the pairs `P`, let the state of gate `k` be the encoding `cssPairInRho (τ k)` of any
logical state `τ k` of its pair and the state of initial pair `j` the encoding of any logical
state `σin j`, and let the frame maps be any linear maps `Γ k` of the logical points. Then the
signed law of the joint read-outs of the carried frames `pairFrame` after every step and of the
readout, in the bases `fb`, of the data blocks of the run `pairRun` at the end, at the outcome
`(f, y)`, is the signed sum over logical points `a j` of the initial pairs and `u k` of the gates,
weighted by the products of the coefficients of `σin j` and `τ k`, of the indicator that the
carried frames `TeleChain.frameOut` of the chain of the pairs read `f` and the data blocks of its
run read `y`. -/
theorem ppPush_pairFrame_readOut (P : List (OutPair (2 * Np) (cssLogPiv (hgpEngineCode H))))
    {T : ℕ} (Ch : TeleChain B T (2 * P.length)) (hg : Ch.gate = tele hB P)
    (hl : Ch.link = link hB P)
    (τ : Fin (2 * P.length) →
      Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
        (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (σin : Fin Np → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (ρ : Fin (2 * P.length + Np) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) = cssPairInRho (hgpEngineCode H) (τ k))
    (hρin : ∀ j, ρ (Fin.natAdd _ j) = cssPairInRho (hgpEngineCode H) (σin j))
    (Γ : Fin (2 * P.length) →
      Symp (cssLogPiv (hgpEngineCode H)) F2 →ₗ[F2] Symp (cssLogPiv (hgpEngineCode H)) F2)
    (fb : Fin B → Bool) (f : Fin (2 * P.length) → LogX H × LogZ H)
    (y : Fin (2 * Np) → (cssLogPiv (hgpEngineCode H) → F2) × (cssLogPiv (hgpEngineCode H) → F2)) :
    ppPush (sigmaTensor ρ) (fun x z =>
      ((fun k => logReadEquiv H (pairFrame hB Ch Γ (fun c =>
          netCoord (cssPrepBasis (hgpEngineCode H)).pair (cssStabBasis (hgpEngineCode H)).pair
            (pairReg (cssLogPiv (hgpEngineCode H))) (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) k)),
        fun i => readOut fb (pairRun hB Ch Γ (fun c =>
          netCoord (cssPrepBasis (hgpEngineCode H)).pair (cssStabBasis (hgpEngineCode H)).pair
            (pairReg (cssLogPiv (hgpEngineCode H))) (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩)
          (2 * P.length)) (dataBlock hB i))) (f, y) =
      (∑ a : Fin Np → (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool) ×
          (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool),
        (∏ j, ppCoef (σin j) (a j).1 (a j).2) *
        ∑ u : Fin (2 * P.length) →
            (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool) ×
              (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool),
          (∏ k, ppCoef (τ k) (u k).1 (u k).2) *
          if (fun k => logReadEquiv H
                ((logChain P Ch).frameOut linkSymp (fun k => Γ k) (pairInit a) u k)) = f ∧
              (fun i => readOut (fun i => fb (regEmb hB i))
                ((logChain P Ch).blockRun linkSymp (pairInit a)
                  (fun k F => pairPt (Γ k) (u k) + Γ k (F ((logChain P Ch).gate k).data))
                  (2 * P.length)) (Fin.castAdd 2 i)) = y
          then 1 else 0).re := by
  rw [ppPush_sigmaTensor_cssPairInRho τ σin ρ hρg hρin (fun Pt =>
    ((fun k => logReadEquiv H (pairFrame hB Ch Γ Pt k)),
      fun i => readOut fb (pairRun hB Ch Γ Pt (2 * P.length)) (dataBlock hB i)))]
  have hd : ∀ (R : Fin B → Symp (cssLogPiv (hgpEngineCode H)) F2) (i : Fin (2 * Np)),
      readOut fb R (dataBlock hB i) =
        readOut (fun i => fb (regEmb hB i)) (fun i => R (regEmb hB i)) (Fin.castAdd 2 i) :=
    fun _ _ => rfl
  simp only [Prod.mk.injEq, pairFrame_regEmb hB P Ch hg hl, hd, pairRun_regEmb hB P Ch hg hl]

/-- **The logical compile theorem over the initial pairs, read on the data blocks**: the
statement `re_sum_readOut_compile_pairTensor` with the spare blocks summed out. -/
theorem re_sum_readOut_castAdd_compile {K : Type} [Fintype K] [DecidableEq K] {T : ℕ}
    (hBd : 0 < 2 * Np) (Cl : List (CliffStep (2 * Np) K))
    (C : TeleChain (2 * Np + 2) T (2 * (compileCliff hBd Cl).length))
    (hg : C.gate = outPairTele (compileCliff hBd Cl))
    (hl : C.link = outPairLink (compileCliff hBd Cl))
    (σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ)
    (bas : Fin (2 * Np + 2) → Bool) (y : Fin (2 * Np) → (K → F2) × (K → F2)) :
    (∑ a : Fin Np → (K ⊕ K → Bool) × (K ⊕ K → Bool),
      (∏ j, ppCoef (σin j) (a j).1 (a j).2) *
      ∑ u : Fin (2 * (compileCliff hBd Cl).length) → (K ⊕ K → Bool) × (K ⊕ K → Bool),
        (∏ k, ppCoef (teleState (CliffordCircuit.toMatrix (outPairGate (compileCliff hBd Cl) k)))
          (u k).1 (u k).2) *
        if (fun i => readOut bas (C.blockRun linkSymp (pairInit a) (fun k F =>
          pairPt (CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)) (u k) +
            CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k) (F (C.gate k).data))
          (2 * (compileCliff hBd Cl).length)) (Fin.castAdd 2 i)) = y then 1 else 0).re =
      cliffLawOn (pairTensor σin) (fun i => bas (Fin.castAdd 2 i)) Cl y := by
  simp only [ite_castAdd_eq_sum_append, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm, Complex.re_sum]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (sum_ite_append_eq _ y)
  rw [← re_sum_readOut_compile_pairTensor hBd Cl C hg hl σin bas (Fin.append y s)]
  simp only [Finset.mul_sum]

set_option synthInstance.maxSize 4096 in
/-- **The final logical readout of the logical coordinates is the Born law of the logical
circuit** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449). Let the state of gate `k`
be the encoded ancilla `cssPairRho` of its logical gates and the state of initial pair `j` the
encoding `cssPairInRho` of any matrix `σin j` of the logical qubits of the pair. Pushing the
tensor product of these states forward along the readout, in the bases `fb`, of the logical
coordinates on the data blocks of the run `cliffRun` gives the mixed-basis Born law
`cliffLawOn (pairTensor σin)` of the logical Clifford circuit `Cl` on the tensor product of the
matrices of the pairs: `ppPush_pairFrame_readOut` with the carried frames summed out. No condition
on the matrices `σin j` is needed: both sides are linear in each of them. -/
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
  funext y
  rw [ppPush_eq_sum_ppPush_prod _ fun x z k => logReadEquiv H (pairFrame hB Ch
    (fun k => CliffordCircuit.frameLin (outPairGate (compileCliff hBd Cl) k)) (fun c =>
      netCoord (cssPrepBasis (hgpEngineCode H)).pair (cssStabBasis (hgpEngineCode H)).pair
        (pairReg (cssLogPiv (hgpEngineCode H))) (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) k)]
  refine (Finset.sum_congr rfl fun f _ => ppPush_pairFrame_readOut hB _ Ch hg hl _ σin ρ
    (fun k => by rw [hρg, cssPairRho_eq_cssPairInRho, map_toCliff_encOfCirc_outPairGate])
    hρin _ fb f y).trans ?_
  rw [sum_re_sum_ite_and]
  exact re_sum_readOut_castAdd_compile hBd Cl _ rfl rfl σin _ y

set_option synthInstance.maxSize 4096 in
/-- **The carried frames and the final logical readout of a protocol with the schedule of pairs**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 6, lines 441–449). Let the protocol `Pr`
have the schedule and the links of the pairs `P` on the embedded register and its initial pairs
on the blocks `initL`, `initR`. Let the frame maps be the frame maps `cssCliffFrame` of any lists
`gs k` of logical gates, acting on the joint read-outs by `cliffLogAct`. Let the state of gate
`k` be the encoding `cssPairInRho (τ k)` of any logical state `τ k` of its pair, and the state of
initial pair `j` the encoding of any logical state `σin j`. Then the signed law of the joint
read-outs of the carried frames `Phys.Spec.pairFrameOut` after every gate and of the final
logical read-outs of the data blocks, each in its basis `fb` and read by `readFin`, at the outcome
`(f, y)`, is the signed sum over logical points `a j` of the initial pairs and `u k` of the gates,
weighted by the products of the coefficients of `σin j` and `τ k`, of the indicator that the
carried frames `TeleChain.frameOut` of the chain of the pairs, with the frame maps of the circuits
of `gs k`, read `f` under `logReadEquiv` and the data blocks of its run read `y`. -/
theorem pushforward_frames_readFin_pairsProtocolOn
    (P : List (OutPair (2 * Np) (cssLogPiv (hgpEngineCode H))))
    (Pr : CSSProtocol H B (2 * P.length) Np)
    (τ : Fin (2 * P.length) →
      Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
        (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (σin : Fin Np → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (ρ : Fin (2 * P.length + Np) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) = cssPairInRho (hgpEngineCode H) (τ k))
    (hρin : ∀ j, ρ (Fin.natAdd _ j) = cssPairInRho (hgpEngineCode H) (σin j))
    (gs : Fin (2 * P.length) → List (EncGate (cssLogPiv (hgpEngineCode H))))
    (htele : Pr.tele = tele hB P) (hlink : Pr.link = link hB P)
    (hi₁ : Pr.init₁ = initL hB) (hi₂ : Pr.init₂ = initR hB)
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)
    (fb : Fin B → Bool) (f : Fin (2 * P.length) → LogX H × LogZ H)
    (y : Fin (2 * Np) → (cssLogPiv (hgpEngineCode H) → F2) × (cssLogPiv (hgpEngineCode H) → F2)) :
    pushforward (Prod.map id (readFin hB Pr.rounds)) (ppPush (sigmaTensor ρ) fun x z =>
      ((fun k => (Pr.physSpec hinj d).pairFrameOut
          (fun k => cssCliffFrame (hgpEngineCode H) (gs k)) ((logRead H).prod (logReadZ H))
          (bitPairVec x z) k),
        fun m : finData hB Pr.rounds => LogicalCSS.selPair (fb m.val.2)
          ((Pr.physSpec hinj d).pairLogicalOut (fun k => cssCliffFrame (hgpEngineCode H) (gs k))
            ((logRead H).prod (logReadZ H)) TeleChain.linkXZ (fun k => cliffLogAct H (gs k))
            (bitPairVec x z) m.val.2))) (f, y) =
      (∑ a : Fin Np → (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool) ×
          (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool),
        (∏ j, ppCoef (σin j) (a j).1 (a j).2) *
        ∑ u : Fin (2 * P.length) →
            (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool) ×
              (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → Bool),
          (∏ k, ppCoef (τ k) (u k).1 (u k).2) *
          if (fun k => logReadEquiv H ((logChain P Pr.chain).frameOut linkSymp
                (fun k => CliffordCircuit.frameLin ((gs k).map EncGate.toCliff))
                (pairInit a) u k)) = f ∧
              (fun i => readOut (fun i => fb (regEmb hB i))
                ((logChain P Pr.chain).blockRun linkSymp (pairInit a)
                  (fun k F => pairPt (CliffordCircuit.frameLin ((gs k).map EncGate.toCliff)) (u k)
                    + CliffordCircuit.frameLin ((gs k).map EncGate.toCliff)
                      (F ((logChain P Pr.chain).gate k).data))
                  (2 * P.length)) (Fin.castAdd 2 i)) = y
          then 1 else 0).re := by
  rw [pushforward_ppPush]
  refine (congrFun (ppPush_congr_support fun x z hx => ?_) (f, y)).trans
    (ppPush_pairFrame_readOut hB P Pr.chain htele hlink τ σin ρ hρg hρin
      (fun k => CliffordCircuit.frameLin ((gs k).map EncGate.toCliff)) fb f y)
  rw [eq_netRho_cssPairInRho τ σin ρ hρg hρin] at hx
  have hv := halves_bitPairVec_of_ppCoef_ne_zero hx
  refine Prod.ext (funext fun k => ?_) ?_
  · have e₁ : (Pr.physSpec hinj d).init₁ = initL hB := hi₁
    have e₂ : (Pr.physSpec hinj d).init₂ = initR hB := hi₂
    refine (pairFrameOut_cliff _ gs (bitPairVec x z) hv k).trans ?_
    simp only [cssLogCoord_fstBlock_bitPairVec, cssLogCoord_sndBlock_bitPairVec, e₁, e₂]
    rfl
  · rw [Prod.map_snd]
    dsimp only
    rw [← readFin_selPair hB Pr.rounds]
    congr 1
    funext m
    congr 1
    refine (pairLogicalRun_cliff Pr.chain gs Pr.init₁ Pr.init₂ (bitPairVec x z) hv _ _).trans ?_
    simp only [cssLogCoord_fstBlock_bitPairVec, cssLogCoord_sndBlock_bitPairVec, hi₁, hi₂]
    rfl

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
the final bases of the data blocks: `pushforward_frames_readFin_pairsProtocolOn` with the carried
frames summed out. The states `ρ` need not be prepared by `Pr.prep`. -/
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
      fun m : finData hB Pr.rounds => LogicalCSS.selPair ((Pr.physSpec hinj d).finalBasis m.val.2)
        ((Pr.physSpec hinj d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
          TeleChain.linkXZ
          (fun k => cliffLogAct H (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
          (bitPairVec x z) m.val.2)) =
      cliffLawOn (pairTensor σin) (fun i => d.finalBasis (dataBlock hB i)) Cl := by
  funext y
  rw [hframe, pushforward_ppPush_eq_sum _ fun x z k => (Pr.physSpec hinj d).pairFrameOut
    (fun k => cssCliffFrame (hgpEngineCode H)
      (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
    ((logRead H).prod (logReadZ H)) (bitPairVec x z) k]
  refine (Finset.sum_congr rfl fun f _ => pushforward_frames_readFin_pairsProtocolOn hB _ Pr _
    σin ρ (fun k => by rw [hρg, cssPairRho_eq_cssPairInRho]) hρin _ htele hlink hi₁ hi₂ hinj d
    (Pr.physSpec hinj d).finalBasis f y).trans ?_
  rw [sum_re_sum_ite_and]
  simp only [map_toCliff_encOfCirc_outPairGate]
  exact re_sum_readOut_castAdd_compile hBd Cl _ rfl rfl σin _ y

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
      fun m : finData hB Pr.rounds => LogicalCSS.selPair ((Pr.physSpec hinj d).finalBasis m.val.2)
        ((Pr.physSpec hinj d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
          TeleChain.linkXZ
          (fun k => cliffLogAct H (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
          (bitPairVec x z) m.val.2)) =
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
            (CnotCompile.injective_init hB) d).finalBasis m'.val.2)
          (((F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).physSpec
            (CnotCompile.injective_init hB) d).pairLogicalOut
            (F.cliffCircuitProtocol s hs S₀ βt W m B hNp hB inp Cl).frame
            ((logRead (F.H m)).prod (logReadZ (F.H m))) TeleChain.linkXZ
            (fun k => cliffLogAct (F.H m)
              (EncGate.encOfCirc (outPairGate (compileCliff (by omega) Cl) k)))
            (bitPairVec x z) m'.val.2)) =
      cliffLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl :=
  CliffCompile.pushforward_readFin_cliffProtocol hB (by omega) Cl inp _
    (hgs_compileCliff F m _ Cl) rfl rfl rfl rfl rfl rfl (CnotCompile.injective_init hB) d

end SingleShotCSSFamily
