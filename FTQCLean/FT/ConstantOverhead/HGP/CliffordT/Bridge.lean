/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordBridge

/-!
# The read-out frames and the final logical readout of the teleported Clifford+T protocol

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a `T` gate through the
state `(I ⊗ T)|Φ⟩` and then teleports the correction `S^b` through `(I ⊗ S^b)|Φ⟩`, the bit `b`
chosen from the Bell outcome of the `T` step. The protocol
`SingleShotCSSFamily.ctTeleProtocol` of a logical Clifford+T circuit `Ct` has the schedule and the
links of the pairs `CliffordWord.ttPairs Ct`. This file fixes the correction bits `c` (one branch
of the adaptive protocol): step `k` uses the frame map of the circuit `ttCirc c Ct k`, and the
pair of gate `k` carries the encoding of the vectorization state `teleState (ttMat c Ct k)` of the
gate of the step. The joint signed law of the read-out frames of the steps and of the final
logical read-out of the data blocks is then the logical sum of
`CliffordWord.re_sum_readOut_ttCompile`, over the phase points of the input state with the spare
blocks at `A(0, 0)` and over the points of the vectorization states, of the indicator that the
logical frames and the final read-out of the data blocks take the given values.

## Main statements

* `CliffordWord.ttCirc_isEnc`, `CliffordWord.map_toCliff_encOfCirc_ttCirc`: the circuit of every
  step is at most one Hadamard, phase or CNOT gate, and its encoded gates, read back as Clifford
  gates, are that circuit.
* `CliffordWord.frameOut_logChain_even`: at an even step the logical frame is the frame map
  applied to the Bell outcome `bellRun` of the step.
* `SingleShotCSSFamily.prep_castAdd_pairsProtocol`,
  `SingleShotCSSFamily.prep_castAdd_ctTeleProtocol`: the state of gate `k` of the protocol is the
  encoding of the vectorization state of the circuit of the step.
* `SingleShotCSSFamily.fiberWeight_frames_readFin_ctTeleProtocol`: the joint law of the frames
  and of the final read-out on one branch.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport CircuitMemory

namespace CliffordWord

open FTQCLean.Tower SingleShotBlocks SingleShotBlocks.TeleChain SingleShotCSS.CliffCompile

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The circuit of every step is at most one Hadamard, phase or CNOT gate**, for every choice
of the correction bits `c`: at a Clifford pair or a `T` pair the circuit is that of the compiled
pairs (`outPairGate_ttPairs`), at the correction pair of a `T` gate it is `S_q` or empty, and at
an odd step it is empty. -/
theorem ttCirc_isEnc (hBd : 0 < Bd) (Ct : List (CTStep Bd K)) (c : ℕ → Bool)
    (k : Fin (2 * (ttPairs hBd Ct).length)) :
    (ttCirc c Ct k).length ≤ 1 ∧ ∀ g ∈ ttCirc c Ct k, (EncGate.ofCliff? g).isSome := by
  have hP := (isEncPairs_ttPairs hBd Ct).gate_outPairGate k
  rw [outPairGate_ttPairs] at hP
  unfold ttCirc at hP ⊢
  split_ifs at hP ⊢ with hk
  · rcases hs : ttSlot Ct 0 (k / 2) with g' | ⟨i, q⟩ | ⟨i, q⟩ <;> rw [hs] at hP
    · exact hP
    · simp [slotCirc]
    · simp only [slotCirc]
      split_ifs <;> simp [EncGate.ofCliff?]
  · simp

omit [Fintype K] in
/-- **The encoded gates of the circuit of a step, read back, are that circuit** (`ttCirc_isEnc`).
-/
theorem map_toCliff_encOfCirc_ttCirc {R : Type} [DecidableEq R] {L : Finset R} (hBd : 0 < Bd)
    (Ct : List (CTStep Bd L)) (c : ℕ → Bool) (k : Fin (2 * (ttPairs hBd Ct).length)) :
    (EncGate.encOfCirc (ttCirc c Ct k)).map EncGate.toCliff = ttCirc c Ct k :=
  EncGate.map_toCliff_encOfCirc (ttCirc_isEnc hBd Ct c k).2

omit [Fintype K] [DecidableEq K] in
/-- **The logical frame at an even step** of the chain of the pairs: at an even step there is no
link (`outPairLink_even`), so the carried frame `frameOut` is the frame map applied to the Bell
outcome `bellRun` of the step (`TeleChain.frameOut_of_link_none`). -/
theorem frameOut_logChain_even {B Np T : ℕ} (P : List (OutPair (2 * Np) K))
    (Ch : TeleChain B T (2 * P.length)) {Γ : Fin (2 * P.length) → Symp K F2 → Symp K F2}
    (hΓ : ∀ k p q, Γ k (p + q) = Γ k p + Γ k q) (P0 : Fin (2 * Np + 2) → Symp K F2)
    (u : Fin (2 * P.length) → (K ⊕ K → Bool) × (K ⊕ K → Bool)) {k : Fin (2 * P.length)}
    (hk : (k : ℕ) % 2 = 0) :
    (logChain P Ch).frameOut linkSymp Γ P0 u k =
      Γ k ((logChain P Ch).bellRun linkSymp Γ P0 u k) :=
  (logChain P Ch).frameOut_of_link_none linkSymp hΓ P0 u (by simp [logChain, outPairLink, hk])

end CliffordWord

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **The state of a gate of the protocol of a list of pairs** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449): when the circuit `g k` of step `k` consists of Hadamard, phase and
CNOT gates, the encoded ancilla of gate `k` of `pairsProtocol` is the encoding `cssPairInRho` of
the vectorization state of the matrix of `g k`. -/
theorem prep_castAdd_pairsProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (P : List (OutPair (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (g : Fin (2 * P.length) → CliffordCircuit (cssLogPiv (hgpEngineCode (F.H m))))
    (hg : ∀ k, (g k).length ≤ 1) (k : Fin (2 * P.length))
    (hgk : ∀ x ∈ g k, (EncGate.ofCliff? x).isSome) :
    ((F.pairsProtocol s hs S₀ βt eT W m B hB inp P g hg).prep (Fin.castAdd Np k)).ρ =
      cssPairInRho (hgpEngineCode (F.H m)) (teleState (CliffordCircuit.toMatrix (g k))) := by
  have hprep : (F.pairsProtocol s hs S₀ βt eT W m B hB inp P g hg).prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (g k)) (fun k => F.hgs_of_length_le_one m (hg k))
      (initCode inp) := rfl
  have hρ : (PairPrep.ofGates (EncGate.encOfCirc (g k)) (F.hgs_of_length_le_one m (hg k))).ρ =
      cssPairRho (hgpEngineCode (F.H m)) (EncGate.encOfCirc (g k)) := rfl
  rw [hprep, CSSProtocol.cliffPrep, Fin.append_left, hρ, cssPairRho_eq_cssPairInRho,
    EncGate.map_toCliff_encOfCirc hgk]

/-- **The state of a gate of the teleported Clifford+T protocol** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): the encoded ancilla of gate `k` of
`ctTeleProtocol` is the encoding `cssPairInRho` of the vectorization state of the matrix of the
circuit `outPairGate (ttPairs Ct) k` of the compiled pairs (the empty circuit at the `T` and the
correction pairs). -/
theorem prep_castAdd_ctTeleProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ) (hs : 0 < s)
    (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m)))))
    (k : Fin (2 * (ttPairs (by omega) Ct).length)) :
    ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).prep (Fin.castAdd Np k)).ρ =
      cssPairInRho (hgpEngineCode (F.H m))
        (teleState (CliffordCircuit.toMatrix (outPairGate (ttPairs (by omega) Ct) k))) :=
  F.prep_castAdd_pairsProtocol s hs S₀ βt eT W m B hB inp _ _ _ k
    ((isEncPairs_ttPairs _ Ct).gate_outPairGate k).2

set_option synthInstance.maxSize 4096 in
/-- **The read-out frames and the final logical readout of the teleported Clifford+T protocol on
one branch** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 6, lines 441–449). Fix the
correction bits `c`. Let step `k` of the protocol `ctTeleProtocol` of the logical Clifford+T
circuit `Ct` use the frame map `cssCliffFrame` of the encoded gates of the circuit
`ttCirc c Ct k`, let the pair of gate `k` carry the encoding `cssPairInRho` of the vectorization
state `teleState (ttMat c Ct k)` of the gate of the step, and the initial pairs their prepared
states. Then the signed law of the joint read-outs of the carried frames `pairFrameOut` after
every step and of the final logical read-outs of the data blocks, each in its basis `fb` and read
by `readFin`, at the outcome `(f, y)`, is the logical sum of
`CliffordWord.re_sum_readOut_ttCompile` with the correction bits `c`: over the phase points
`(x, z)` of the input state `|inp⟩⟨inp|` with the spare blocks at `A(0, 0)` and the points `u k`
of the vectorization states, weighted by their coefficients, of the indicator that the logical
frames `frameOut` read `f` under `logReadEquiv` and the data blocks of the logical run, with the
frame maps `ttFrame c Ct k`, read `y`. By `CliffordWord.frameOut_logChain_even`, the logical frame
of an even step is the frame map of the step applied to its Bell outcome. -/
theorem fiberWeight_frames_readFin_ctTeleProtocol (F : SingleShotCSSFamily κ ι D R) (s : ℕ)
    (hs : 0 < s) (S₀ βt eT W m B : ℕ) {Np : ℕ} (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
    (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
    (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))) (c : ℕ → Bool)
    (ρ : Fin (2 * (ttPairs (by omega) Ct).length + Np) →
      Matrix (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2) (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m) → F2) ℂ)
    (hρg : ∀ k, ρ (Fin.castAdd Np k) =
      cssPairInRho (hgpEngineCode (F.H m)) (teleState (ttMat c Ct k)))
    (hρin : ∀ j, ρ (Fin.natAdd _ j) =
      ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).prep (Fin.natAdd _ j)).ρ)
    (d : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).PhysData) (fb : Fin B → Bool)
    (f : Fin (2 * (ttPairs (by omega) Ct).length) → LogX (F.H m) × LogZ (F.H m))
    (y : Fin (2 * Np) →
      (cssLogPiv (hgpEngineCode (F.H m)) → F2) × (cssLogPiv (hgpEngineCode (F.H m)) → F2)) :
    fiberWeight (Prod.map id
        (readFin hB (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds))
      (ppPush (sigmaTensor ρ) fun x z =>
        ((fun k => ((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
            (CnotCompile.injective_init hB) d).pairFrameOut
            (fun k => cssCliffFrame (hgpEngineCode (F.H m)) (EncGate.encOfCirc (ttCirc c Ct k)))
            ((logRead (F.H m)).prod (logReadZ (F.H m))) (bitPairVec x z) k),
          fun m' : CnotCompile.finData hB
              (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).rounds =>
            LogicalCSS.selPair (fb m'.val.2)
              (((F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).physSpec
                (CnotCompile.injective_init hB) d).pairLogicalOut
                (fun k => cssCliffFrame (hgpEngineCode (F.H m))
                  (EncGate.encOfCirc (ttCirc c Ct k)))
                ((logRead (F.H m)).prod (logReadZ (F.H m))) TeleChain.linkXZ
                (fun k => cliffLogAct (F.H m) (EncGate.encOfCirc (ttCirc c Ct k)))
                (bitPairVec x z) m'.val.2))) (f, y) =
      (∑ x, ∑ z, ppCoef (regTensor (vecMulVec (inputVec inp) (star (inputVec inp))) (ppoB 0 0))
          x z *
        ∑ u : Fin (2 * (ttPairs (by omega) Ct).length) →
            (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → Bool) ×
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → Bool),
          (∏ k : Fin (2 * (ttPairs (by omega) Ct).length),
            ppCoef (teleState (ttMat c Ct k)) (u k).1 (u k).2) *
          if (fun k => logReadEquiv (F.H m)
                ((logChain (ttPairs (by omega) Ct)
                    (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).chain).frameOut linkSymp
                  (fun k => ttFrame c Ct k) (FTQCLean.Tower.blockFrame (bpt x z)) u k)) = f ∧
              (fun i => readOut (fun i => fb (regEmb hB i))
                ((logChain (ttPairs (by omega) Ct)
                    (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).chain).blockRun linkSymp
                  (FTQCLean.Tower.blockFrame (bpt x z)) (fun k G => pairPt (ttFrame c Ct k) (u k) +
                    ttFrame c Ct k (G ((logChain (ttPairs (by omega) Ct)
                      (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).chain).gate k).data))
                  (2 * (ttPairs (by omega) Ct).length)) (Fin.castAdd 2 i)) = y
          then 1 else 0).re := by
  have hprep : (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (outPairGate (ttPairs (by omega) Ct) k))
      (F.hgs_ttPairs m _ Ct) (initCode inp) := rfl
  have hin : ∀ j, ρ (Fin.natAdd _ j) =
      cssPairInRho (hgpEngineCode (F.H m)) (cssRho (pairInCode inp j)) := by
    intro j
    rw [hρin, hprep, CSSProtocol.cliffPrep, Fin.append_right]
    exact (cssRho_pairCode_cssInCode _ _ _).trans (congrArg _ (cssRho_logInPair _ _))
  refine (fiberWeight_frames_readFin_pairsProtocolOn hB _ _ _ _ ρ hρg hin _ rfl rfl rfl rfl
    (CnotCompile.injective_init hB) d fb f y).trans ?_
  simp only [map_toCliff_encOfCirc_ttCirc]
  rw [← pairTensor_cssRho_pairInCode]
  exact congrArg Complex.re (sum_ppCoef_pairTensor_mul _ fun P0 =>
    ∑ u : Fin (2 * (ttPairs (by omega) Ct).length) →
        (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → Bool) ×
          (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → Bool),
      (∏ k : Fin (2 * (ttPairs (by omega) Ct).length),
        ppCoef (teleState (ttMat c Ct k)) (u k).1 (u k).2) *
      if (fun k => logReadEquiv (F.H m)
            ((logChain (ttPairs (by omega) Ct)
                (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).chain).frameOut linkSymp
              (fun k => ttFrame c Ct k) P0 u k)) = f ∧
          (fun i => readOut (fun i => fb (regEmb hB i))
            ((logChain (ttPairs (by omega) Ct)
                (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).chain).blockRun linkSymp
              P0 (fun k G => pairPt (ttFrame c Ct k) (u k) +
                ttFrame c Ct k (G ((logChain (ttPairs (by omega) Ct)
                  (F.ctTeleProtocol s hs S₀ βt eT W m B hNp hB inp Ct).chain).gate k).data))
              (2 * (ttPairs (by omega) Ct).length)) (Fin.castAdd 2 i)) = y
      then 1 else 0).symm

end SingleShotCSSFamily
