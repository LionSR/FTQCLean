/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotProtocol
import FTQCLean.FT.HGPSingleShotTeleportPrep
import FTQCLean.FT.Tower.BlockCSSLaw

/-!
# Chains of teleported logical CSS gates: the noiseless circuit and the logical circuit

Gottesman (`arXiv:1310.2984v3`, Theorem 1) claims that the output distribution of the
fault-tolerant simulation is close to the output distribution of the ideal circuit. This file
states this for a chain of teleported logical CSS gates on `B` blocks of `hgp H H`, with the
noiseless block circuit of `FTQCLean/FT/Tower/BlockCSSLaw.lean` in place of the ideal tape of
`SingleShotCSS.TeleCSSBound.tvDist_born_le`, so that the hypotheses on that tape disappear.

The data are a `BlockCSS.Prep`: for each block `i` a CSS code `V i` with
`C_X ≤ V i ≤ C_Z^⊥` (so that its CSS state is a code state of `hgp H H`), and for each step `k`
the ancilla code `A k = (G k).anc` of its gate, each with a pivot basis.

* In words, `BlockCSS.Prep.bornLaw_corrOut_eq_logicalBorn`: run the noiseless block circuit, read
  every final block in the `Z` basis and correct the read-out by the Pauli frame computed from
  the Bell records. The Born law of the corrected read-out on the blocks alive at the end is the
  Born law, on those blocks, of the logical circuit `TeleChain.logicalCirc` applied to the tensor
  product of the logical CSS states of the initial blocks. Both sides are Born laws of genuine
  quantum circuits; the statement is exact.
* In words, `BlockCSS.Prep.TeleCSSBound.tvDist_frameReadOut_le`: under the hypotheses of
  `TeleCSSBound`, take the record of a noisy run to be the record of that noiseless circuit plus
  the decoded Pauli flips of the run, the tape of the circuit being independent of the noise
  sample (`BlockCSS.Prep.frameReadOut`). The law of the corrected read-out is then within `ε` in
  total variation of the Born law of the logical circuit.
* In words, `SingleShotCSS.TeleTowerBound.tvDist_frameReadOut_init_le`: the same bound when the
  initial data blocks of the noisy run are prepared in pairs by towers as well, from the tower
  bound with one tower per gate and one per initial pair
  (`FTQCLean/FT/HGPSingleShotTeleportPrep.lean`): the ideal tape of
  `SingleShotCSS.TeleTowerBound.tvDist_born_init_le` is the tape of the noiseless block circuit.
* `SingleShotCSSFamily.constant_overhead_protocol_born`: the constant-overhead protocol of
  `SingleShotCSSFamily.constant_overhead_protocol`, whose clock, width and location count include
  the towers of its initial pairs, with the guarantee extended
  (`SingleShotCSS.CSSProtocol.BornGuarantee`) by the bound in total variation for the protocol
  with tower-prepared initial blocks (`SingleShotCSS.CSSProtocol.InitBornBound`), derived from its
  tower bound, and by the bound with perfect initial blocks
  (`SingleShotCSS.CSSProtocol.BornBound`), derived from its failure bound.

Readiness of the blocks, needed for the records of the noiseless circuit, is derived from
liveness (`TeleChain.readyRun_eq_one_of_live`), so only liveness is assumed: the data block of
every step and every block read at the end are alive.

## Main definitions

* `SingleShotBlocks.BlockCSS.Prep.frameReadOut`.
* `SingleShotCSS.CSSProtocol.BornBound`, `SingleShotCSS.CSSProtocol.InitBornBound`,
  `SingleShotCSS.CSSProtocol.BornGuarantee`.

## Main statements

* `SingleShotBlocks.BlockCSS.Prep.bornLaw_corrOut_eq_logicalBorn`.
* `SingleShotBlocks.BlockCSS.Prep.tvDist_frameReadOut_le_of_failure_le`,
  `SingleShotBlocks.BlockCSS.Prep.TeleCSSBound.tvDist_frameReadOut_le`.
* `SingleShotCSS.TeleTowerBound.tvDist_frameReadOut_init_le`.
* `SingleShotCSS.CSSProtocol.bornBound_of_failBound`,
  `SingleShotCSS.CSSProtocol.initBornBound_of_towerBound`,
  `SingleShotCSSFamily.constant_overhead_protocol_born`.

**Scope restriction (frame reading; `Z`-basis read-out; chains without links; live blocks; pivot
bases as data; paired initial blocks; Pauli tower faults):** the record of a noisy run is the record
of the noiseless circuit plus the decoded Pauli flips, with the tape of the circuit independent of
the noise sample; this frame reading is derived from the physical circuit in
`FTQCLean/FT/HGPSingleShotPhysLaw.lean`, and is a model here. The final read-out is in the `Z` basis
(a read-out `rd` that sees only `X` parts). The noiseless block circuit has no gate for the link of
a chain, so the chain has no link (`hl`), and the logical circuit is a product of logical CSS
circuits on single blocks moved between blocks, with no gate between two data blocks. Only blocks
alive at the end are read, and the data block of every step is alive. The pivot bases of the codes
`V i` and `A k` are supplied as data. In `SingleShotCSS.TeleTowerBound.tvDist_frameReadOut_init_le`
and `SingleShotCSS.CSSProtocol.InitBornBound` the initial data blocks are prepared by towers in
pairs `(i₁ j, i₂ j)` distinct from the ancilla blocks of the first step, and every other block
starts without error; in `SingleShotCSS.CSSProtocol.BornBound` and the statements before it they are
perfect. The faults of the towers are Pauli faults. For the family statement the remaining
restrictions of `SingleShotCSSFamily.constant_overhead_protocol` (rate bound, stored initial pairs
without noise, sequential gates, classical computation, abstract fault spreads) apply. See
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotBlocks.BlockCSS.Prep

open Relation SingleShot SingleShotPerc SingleShotCirc HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ComposableFT SingleShotCSS

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {S T B Nt : ℕ}

/-- The uniform law of the tape of the block circuit is a probability law. -/
theorem isProbDist_unifTape {Q : Type} [Fintype Q] [DecidableEq Q] (P : Prep B Nt Q) :
    IsProbDist P.unifTape where
  nonneg _ := by
    simp only [unifTape]
    positivity
  sum_eq_one := by
    simp only [unifTape, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_one_div_cancel (pow_ne_zero _ two_ne_zero)

variable {O : Type} [AddCommGroup O] [Module F2 O]

/-- A read-out that sees only `X` parts vanishes on the points with zero `X` part. -/
theorem rd_eq_zero_of_x_eq_zero {Q : Type} (rd : Symp Q F2 →ₗ[F2] O)
    (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) (v : Symp Q F2) (hv : Symp.x v = 0) :
    rd v = 0 := by
  rw [hrdx, hv, Symp.mk_zero, map_zero]

/-- **The Born law of the noiseless block circuit with corrected `Z` read-out is the Born law of
the logical circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 5–6, at zero
noise). Let every initial code satisfy `C_X ≤ V i ≤ C_Z^⊥` and every ancilla code be the CSS
state `(G k).anc` of its gate. Let `rd` be a read-out that sees only `X` parts (`hrdx`) and
vanishes on the stabilizers (`hrd`), on which gate `j` acts on vectors of zero syndrome by the
invertible logical action `Me j` (`hM`). If the data block of every step and every block read in
`fin` are alive, then the Born law on `|0…0⟩` of the noiseless block circuit, read out by the
final `Z` record of each block of `fin` corrected by the Pauli frame of its Bell records, is the
marginal on `fin` of the Born law of the logical circuit `logicalCirc Me Nt` applied to the
tensor product of the logical CSS states `|rd(V i)⟩`. -/
theorem bornLaw_corrOut_eq_logicalBorn [Fintype O] [DecidableEq O] (P : Prep B Nt (Qb κ ι))
    (C : TeleChain B T Nt) (hl : ∀ k, C.link k = none) (G : Fin Nt → HGPCSSGate H)
    (hV : ∀ i, (hgpEngineCode H).C_X ≤ P.V i ∧ P.V i ≤ (hgpEngineCode H).C_Z.dual)
    (hA : ∀ k, P.A k = (G k).anc) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0))
    (Me : Fin Nt → O ≃ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = Me j (rd v))
    (fin : Finset (Fin (T + 1) × Fin B))
    (hstep : ∀ k : Fin Nt, C.liveRun k (C.gate k).data = 1)
    (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    (P.circ C (P.corrOut C (fun j => (G j).frame) rd fin)).bornLaw 0 =
      pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (C.logicalCirc Me Nt)
          (LogicalCSS.cssVec (Submodule.pi Set.univ fun i => (cssPhase (P.V i)).map rd))
            y‖ ^ 2 := by
  rw [P.bornLaw_corrOut C hl _ rd hrdx fin
      (fun k => C.readyRun_eq_one_of_live hl _ (hstep k))
      (fun m hm => C.readyRun_eq_one_of_live hl _ (hlive m hm)),
    idealLaw_eq_logical C G rd hrd (rd_eq_zero_of_x_eq_zero rd hrdx)
      (fun j => (Me j).toLinearMap) hM P.unifTape P.initPt
      (P.hgpSympCheck_initPt hV) P.u₁ P.u₂ (P.frame_u₁_add_u₂_mem G hA) _ (P.pushforward_initPt rd)
      fin,
    C.logicalLaw_eq_born Me _ fin hlive]

/-- **The corrected read-out of a noisy run in the frame reading**: the record of the run is the
record `rec` of the noiseless block circuit plus the decoded Pauli flips of the sector errors
`(a, b)`; the final `Z` record of block `m.1.2` is corrected by the Pauli frame kept from the
Bell records of the run, and read by `rd` (`SingleShotCSS.teleOut`). -/
def frameReadOut (P : Prep B Nt (Qb κ ι)) (C : TeleChain B T Nt) (G : Fin Nt → HGPCSSGate H)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) (rec : P.Lab → Bool)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    (m : fin) : O :=
  teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) rd 0 (P.bellRec rec)
    (fun m => Symp.mk (P.finRec rec m.2) 0) a b m.1

/-- On the records of the noiseless block circuit, with the data block of every step and the
block read alive, the corrected read-out of the frame reading is `teleOut` of the ideal tape of
the initial points and ancilla pairs of the circuit. -/
theorem frameReadOut_record (P : Prep B Nt (Qb κ ι)) (C : TeleChain B T Nt)
    (hl : ∀ k, C.link k = none) (G : Fin Nt → HGPCSSGate H)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) (fin : Finset (Fin (T + 1) × Fin B))
    (hstep : ∀ k : Fin Nt, C.liveRun k (C.gate k).data = 1)
    (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) {Out : Type} (rdo : (P.Lab → Bool) → Out)
    (ω : P.Lab → Bool) (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T)
    (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) (m : fin) :
    P.frameReadOut C G τX τZ decS decS₁ rd fin ((P.circ C rdo).record 0 ω) a b m =
      teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) rd 0
        (C.idealRec TeleChain.linkSymp (P.initPt ω) (P.u₁ ω) (P.u₂ ω))
        (fun m => C.idealRun TeleChain.linkSymp (P.initPt ω) (P.u₂ ω) Nt m.2) a b m.1 := by
  have hb : P.bellRec ((P.circ C rdo).record 0 ω) =
      C.idealRec TeleChain.linkSymp (P.initPt ω) (P.u₁ ω) (P.u₂ ω) :=
    funext fun k => P.bellRec_record C ω hl _ k (C.readyRun_eq_one_of_live hl _ (hstep k))
  simp only [frameReadOut, teleOut]
  rw [hb, P.finRec_record C ω hl _ _ (C.readyRun_eq_one_of_live hl _ (hlive m.1 m.2))]
  simp only [map_add]
  rw [← hrdx]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The law of the corrected read-out of a noisy run is within its failure probability of the
Born law of the logical circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1), for one chain `C`
and one sequence of gates `G`, from the bound `hbound` on the probability that the run is not
correct at the level of Pauli frames. The run reads the record of the noiseless block circuit,
whose tape `ωr.2` is uniform and independent of the noise sample `ωr.1`, plus the decoded Pauli
flips of the sector errors of the noise sample (`frameReadOut`). The hypotheses on the codes, the
read-out and the alive blocks are those of `bornLaw_corrOut_eq_logicalBorn`, which identifies the
right-hand side with the Born law of the noiseless block circuit. -/
theorem tvDist_frameReadOut_le_of_failure_le {ℓ : ℕ} {p ε : ℝ} (P : Prep B Nt (Qb κ ι))
    (C : TeleChain B T Nt) (hl : ∀ k, C.link k = none) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (G : Fin Nt → HGPCSSGate H)
    (w : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1)
    (hbound : ∑ ω : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ¬ TeleFrameGood H C fin τX τZ decS decS₁ (fun k => (G k).frame)
          (teleErrX C G ℓ effX ω) (teleErrZ C G ℓ effZ ω)
          (fun k => towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k +
            supportedRep (G k).pairStab
              (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k)
              (pairRegion (towerReg (fun k => cssState (G k).anc) (fun _ => ℓ) ω k))),
        jointWeight w κ' ω ≤ ε)
    (hV : ∀ i, (hgpEngineCode H).C_X ≤ P.V i ∧ P.V i ≤ (hgpEngineCode H).C_Z.dual)
    (hA : ∀ k, P.A k = (G k).anc) [Fintype O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0))
    (Me : Fin Nt → O ≃ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = Me j (rd v))
    (hfin : ∀ m ∈ fin, C.period * Nt ≤ m.1)
    (hstep : ∀ k : Fin Nt, C.liveRun k (C.gate k).data = 1)
    (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              (P.Lab → Bool) =>
          fun m : fin => P.frameReadOut C G τX τZ decS decS₁ rd fin
            ((P.circ C (P.corrOut C (fun j => (G j).frame) rd fin)).record 0 ωr.2)
            (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m)
        fun ωr => jointWeight w κ' ωr.1 * P.unifTape ωr.2)
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (C.logicalCirc Me Nt)
          (LogicalCSS.cssVec (Submodule.pi Set.univ fun i => (cssPhase (P.V i)).map rd)) y‖ ^ 2) ≤
      ε := by
  simp_rw [P.frameReadOut_record C hl G τX τZ decS decS₁ rd hrdx fin hstep hlive]
  rw [← C.logicalLaw_eq_born Me _ fin hlive,
    ← idealLaw_eq_logical C G rd hrd (rd_eq_zero_of_x_eq_zero rd hrdx)
      (fun j => (Me j).toLinearMap) hM P.unifTape P.initPt
      (P.hgpSympCheck_initPt hV) P.u₁ P.u₂ (P.frame_u₁_add_u₂_mem G hA) _ (P.pushforward_initPt rd)
      fin]
  exact tvDist_le_of_failure_le C fin τX τZ decS decS₁ Λ effX effZ G w hw κ' hκ0 hκ1 hbound
    P.unifTape P.isProbDist_unifTape rd hrd (fun _ => 0)
    (fun r => C.idealRec TeleChain.linkSymp (P.initPt r) (P.u₁ r) (P.u₂ r))
    (fun r m => C.idealRun TeleChain.linkSymp (P.initPt r) (P.u₂ r) Nt m.2) hfin

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the corrected read-out of a noisy run of a chain of teleported logical CSS gates
is within `ε` of the Born law of the logical circuit in total variation** (Gottesman
`arXiv:1310.2984v3`, Theorem 1: the fault-tolerant simulation reproduces the output distribution
of the ideal circuit up to the failure probability). Under the hypotheses of `TeleCSSBound`: the
record of the run is the record of the noiseless block circuit `P.circ C`, run on a uniform tape
independent of the noise sample, plus the decoded Pauli flips of the run (`frameReadOut`). If the
initial codes lie between `C_X` and `C_Z^⊥`, the ancilla codes are the CSS states of the gates,
the read-out `rd` is a `Z`-basis read-out vanishing on the stabilizers on which the gates act by
invertible logical actions `Me j`, the read-outs in `fin` come after the last step, and the data
block of every step and every block read are alive, then the law of the corrected read-out is
within `ε` in total variation of the marginal on `fin` of the Born law of the logical circuit
`logicalCirc Me Nt` on the tensor product of the logical CSS states `|rd(V i)⟩`, which is the
Born law of the noiseless block circuit (`bornLaw_corrOut_eq_logicalBorn`). The scope
restriction of the module docstring applies. -/
theorem TeleCSSBound.tvDist_frameReadOut_le {s K' ℓ : ℕ} {p ε : ℝ}
    (h : TeleCSSBound H S T B s K' ℓ Nt p ε) (P : Prep B Nt (Qb κ ι)) (C : TeleChain B T Nt)
    (hl : ∀ k, C.link k = none) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (G : Fin Nt → HGPCSSGate H)
    (w : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1)
    (hV : ∀ i, (hgpEngineCode H).C_X ≤ P.V i ∧ P.V i ≤ (hgpEngineCode H).C_Z.dual)
    (hA : ∀ k, P.A k = (G k).anc) [Fintype O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0))
    (Me : Fin Nt → O ≃ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = Me j (rd v))
    (hfin : ∀ m ∈ fin, C.period * Nt ≤ m.1)
    (hstep : ∀ k : Fin Nt, C.liveRun k (C.gate k).data = 1)
    (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              (P.Lab → Bool) =>
          fun m : fin => P.frameReadOut C G τX τZ decS decS₁ rd fin
            ((P.circ C (P.corrOut C (fun j => (G j).frame) rd fin)).record 0 ωr.2)
            (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m)
        fun ωr => jointWeight w κ' ωr.1 * P.unifTape ωr.2)
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (C.logicalCirc Me Nt)
          (LogicalCSS.cssVec (Submodule.pi Set.univ fun i => (cssPhase (P.V i)).map rd)) y‖ ^ 2) ≤
      ε := by
  refine P.tvDist_frameReadOut_le_of_failure_le C hl fin τX τZ decS decS₁ Λ effX effZ G w hw κ' hκ0
    hκ1 ?_ hV hA rd hrd hrdx Me hM hfin hstep hlive
  have := h C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ G w hw κ' hκ0 hκ1
  convert this using 3
  exact Iff.rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law of the corrected read-out of a noisy run with tower-prepared initial blocks is
within `ε` of the Born law of the logical circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
Section 5). The tower bound has `Nt + Ni` towers: the first `Nt` prepare the ancilla pairs of the
gates `G k`, the last `Ni` prepare the initial pairs of blocks `(i₁ j, i₂ j)`, injected at round
`0` (`SingleShotCSS.initTeleErrX`, `SingleShotCSS.initTeleErrZ`), whose residual subspaces
`Sp0 j` have halves of zero syndrome whose joint read-out on the two blocks of the pair lies in
the product of the logical subspaces `rd (V i)` of the initial codes of the noiseless block
circuit `P`. The record of the run is the record of `P.circ C`, run
on a uniform tape independent of the noise sample, plus the decoded Pauli flips of the run
(`frameReadOut`), so the ideal tape of `SingleShotCSS.TeleTowerBound.tvDist_born_init_le` is the
tape of that circuit and its hypotheses hold (`Prep.hgpSympCheck_initPt`,
`Prep.frame_u₁_add_u₂_mem`, `Prep.pushforward_initPt`). The law of the corrected read-out is then
within `ε` in total variation of the marginal on `fin` of the Born law of the logical circuit
`logicalCirc Me Nt` on the tensor product of the logical CSS states `|rd(V i)⟩`, which is the
Born law of the noiseless block circuit (`bornLaw_corrOut_eq_logicalBorn`). The scope
restriction of the module docstring applies. -/
theorem _root_.SingleShotCSS.TeleTowerBound.tvDist_frameReadOut_init_le {Ni s K' Vd ℓ : ℕ}
    {p ε : ℝ} (h : TeleTowerBound H S T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd)
    (P : Prep B Nt (Qb κ ι)) (C : TeleChain B T Nt) (hl : ∀ k, C.link k = none) (hNt : 0 < Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (G : Fin Nt → HGPCSSGate H)
    (hV : ∀ i, (hgpEngineCode H).C_X ≤ P.V i ∧ P.V i ≤ (hgpEngineCode H).C_Z.dual)
    (hA : ∀ k, P.A k = (G k).anc) [Fintype O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0))
    (Me : Fin Nt → O ≃ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = Me j (rd v))
    (i₁ i₂ : Fin Ni → Fin B)
    (hI : ∀ j, i₁ j ≠ (C.gate ⟨0, hNt⟩).anc₁ ∧ i₁ j ≠ (C.gate ⟨0, hNt⟩).anc₂ ∧
      i₂ j ≠ (C.gate ⟨0, hNt⟩).anc₁ ∧ i₂ j ≠ (C.gate ⟨0, hNt⟩).anc₂)
    (hinj : Function.Injective (Sum.elim i₁ i₂))
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        (fun i => rd (initBlock i₁ i₂ (Pi.single j (fstBlock v)) (Pi.single j (sndBlock v)) i)) ∈
          Submodule.pi Set.univ fun i => (cssPhase (P.V i)).map rd)
    (h00 : ∀ j, ∀ v : Symp (cssState (V0 j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (V0 j)).out ((cssState (V0 j)).circ.frag.outFrame v 0)) ∈
        Sp0 j)
    (w : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers
          (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κ' Ψ x) (hκ1 : ∀ Ψ, ∑ x, κ' Ψ x = 1)
    (hfin : ∀ m ∈ fin, C.period * Nt ≤ m.1)
    (hstep : ∀ k : Fin Nt, C.liveRun k (C.gate k).data = 1)
    (hlive : ∀ m ∈ fin, C.liveRun Nt m.2 = 1) :
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers
            (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              (P.Lab → Bool) =>
          fun m : fin => P.frameReadOut C G τX τZ decS decS₁ rd fin
            ((P.circ C (P.corrOut C (fun j => (G j).frame) rd fin)).record 0 ωr.2)
            (initTeleErrX C hNt G V0 ℓ i₁ i₂ effX ωr.1)
            (initTeleErrZ C hNt G V0 ℓ i₁ i₂ effZ ωr.1) m)
        fun ωr => jointWeight w κ' ωr.1 * P.unifTape ωr.2)
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (C.logicalCirc Me Nt)
          (LogicalCSS.cssVec (Submodule.pi Set.univ fun i => (cssPhase (P.V i)).map rd)) y‖ ^ 2) ≤
      ε := by
  simp_rw [P.frameReadOut_record C hl G τX τZ decS decS₁ rd hrdx fin hstep hlive]
  exact h.tvDist_born_init_le hVd C hNt fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ
    hKX hKZ G rd hrd (rd_eq_zero_of_x_eq_zero rd hrdx) Me hM _ i₁ i₂ hI hinj V0 Sp0 hSp0 h00 w
    hw κ' hκ0 hκ1 P.unifTape P.isProbDist_unifTape P.initPt (P.hgpSympCheck_initPt hV) P.u₁ P.u₂
    (P.frame_u₁_add_u₂_mem G hA) (P.pushforward_initPt rd) hfin hlive

end SingleShotBlocks.BlockCSS.Prep

namespace SingleShotCSS.CSSProtocol

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The bound in total variation against the logical circuit for the chain of the protocol,
with perfect initial blocks** (Gottesman `arXiv:1310.2984v3`, Theorem 1): the initial blocks of
the noisy run taken without error, for every block circuit `P` whose initial codes lie
between `C_X` and `C_Z^⊥` and whose ancilla codes are the CSS states of the gates of the
protocol, with the data of `FailBound` (read-outs `fin`, schedules, stopped decoders, physical
circuit `Λ` with spreads at most `sc` and multiplicities at most `K'`, a law `w` local stochastic
of rate `p`, an adversary `κ'`), every `Z`-basis read-out `rd` vanishing on the stabilizers on
which the gates act by invertible logical actions `Me j`, read-outs after the last step, and the
data block of every step and every block read alive: the law of the corrected read-out of the
frame reading (`BlockCSS.Prep.frameReadOut`) is within `ε` in total variation of the Born law of
the logical circuit on the tensor product of the logical CSS states of the initial blocks. This
is `BlockCSS.Prep.tvDist_frameReadOut_le_of_failure_le` for the chain and gates of the
protocol. -/
def BornBound (sc K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ (P : BlockCSS.Prep B Nt (Qb κ ι)),
    (∀ i, (hgpEngineCode H).C_X ≤ P.V i ∧ P.V i ≤ (hgpEngineCode H).C_Z.dual) →
    (∀ k, P.A k = (Pr.gate k).anc) →
  ∀ (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin (Pr.s * Pr.S₀))
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin (Pr.s * Pr.S₀))
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (Pr.s * Pr.S₀) Pr.rounds))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (Pr.s * Pr.S₀) Pr.rounds)),
    (∀ l, #(effX l) ≤ sc) → (∀ l, #(effZ l) ≤ sc) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (w : Finset (JointLoc (steaneTowers (fun k => cssState (Pr.gate k).anc) fun _ => Pr.level)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (Pr.gate k).anc) fun _ => Pr.level)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) (Pr.s * Pr.S₀) Pr.rounds ×
        SectorErr (Fin B) (Qb κ ι) (ι × κ) (Pr.s * Pr.S₀) Pr.rounds) ×
        TowerChoice (steaneTowers (fun k => cssState (Pr.gate k).anc) fun _ => Pr.level) → ℝ),
    (∀ Ψ x, 0 ≤ κ' Ψ x) → (∀ Ψ, ∑ x, κ' Ψ x = 1) →
  ∀ (O : Type) [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O), (∀ s ∈ hgpSympStab H, rd s = 0) →
    (∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) →
  ∀ (Me : Fin Nt → O ≃ₗ[F2] O),
    (∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((Pr.gate j).frame v) = Me j (rd v)) →
    (∀ m ∈ fin, Pr.chain.period * Nt ≤ m.1) →
    (∀ k : Fin Nt, Pr.chain.liveRun k (Pr.chain.gate k).data = 1) →
    (∀ m ∈ fin, Pr.chain.liveRun Nt m.2 = 1) →
    tvDist
      (pushforward
        (fun ωr : JointSampleOf
            (steaneTowers (fun k => cssState (Pr.gate k).anc) fun _ => Pr.level)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) (Pr.s * Pr.S₀) Pr.rounds ×
              SectorErr (Fin B) (Qb κ ι) (ι × κ) (Pr.s * Pr.S₀) Pr.rounds) ×
              (P.Lab → Bool) =>
          fun m : fin => P.frameReadOut Pr.chain Pr.gate τX τZ decS decS₁ rd fin
            ((P.circ Pr.chain (P.corrOut Pr.chain (fun j => (Pr.gate j).frame) rd fin)).record
              0 ωr.2)
            (teleErrX Pr.chain Pr.gate Pr.level effX ωr.1)
            (teleErrZ Pr.chain Pr.gate Pr.level effZ ωr.1) m)
        fun ωr => jointWeight w κ' ωr.1 * P.unifTape ωr.2)
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (Pr.chain.logicalCirc Me Nt)
          (LogicalCSS.cssVec
            (Submodule.pi Set.univ fun i => (BlockCSS.cssPhase (P.V i)).map rd)) y‖ ^ 2) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The failure bound of the protocol gives the bound in total variation against the logical
circuit** (`BlockCSS.Prep.tvDist_frameReadOut_le_of_failure_le`). -/
theorem bornBound_of_failBound {sc K' : ℕ} {p ε : ℝ} (hf : Pr.FailBound sc K' p ε) :
    Pr.BornBound sc K' p ε := by
  intro P hV hA fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ w hw κ' hκ0
    hκ1 O _ _ _ _ rd hrd hrdx Me hM hfin hstep hlive
  refine P.tvDist_frameReadOut_le_of_failure_le Pr.chain (fun _ => rfl) fin τX τZ decS decS₁ Λ
    effX effZ Pr.gate
    w hw κ' hκ0 hκ1 ?_ hV hA rd hrd hrdx Me hM hfin hstep hlive
  have := hf fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ w hw κ' hκ0 hκ1
  convert this using 3
  exact Iff.rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The bound in total variation against the logical circuit for the protocol with
tower-prepared initial blocks** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5): the
noise acts on the locations of the engine, the read-out and the `Nt + Ni` towers `code` of the
protocol, and initial pair `j`, the output of its tower, is injected at round `0` on the blocks
`init₁ j`, `init₂ j` (`initTeleErrX`, `initTeleErrZ`). If there is a gate (`0 < Nt`), the
initial blocks are distinct and are not ancilla blocks of the first gate, then for every block
circuit `P` whose initial codes lie between `C_X` and `C_Z^⊥` and whose ancilla codes are the CSS
states of the gates, with the data of `FailBound` (read-outs `fin`, schedules, stopped decoders,
physical circuit `Λ` with spreads at most `sc` and multiplicities at most `K'`), every `Z`-basis
read-out `rd` vanishing on the stabilizers on which the gates act by invertible logical actions
`Me j`, residual subspaces `Sp0 j` of the initial towers whose halves have zero syndrome and whose
joint read-outs on the two blocks of the pair lie in the product of the logical subspaces of the
initial codes of `P`, every law `w` local stochastic of
rate `p` and every adversary `κ'`, with read-outs after the last step and the data block of every
step and every block read alive: the law of the corrected read-out of the frame reading
(`BlockCSS.Prep.frameReadOut`) is within `ε` in total variation of the Born law of the logical
circuit on the tensor product of the logical CSS states of the initial blocks. This is
`TeleTowerBound.tvDist_frameReadOut_init_le` for the chain, gates and initial pairs of the
protocol. -/
def InitBornBound (sc K' : ℕ) (p ε : ℝ) : Prop :=
  ∀ (hNt : 0 < Nt),
    (∀ j, Pr.init₁ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₁ ∧ Pr.init₁ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₂ ∧
      Pr.init₂ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₁ ∧ Pr.init₂ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₂) →
    Function.Injective (Sum.elim Pr.init₁ Pr.init₂) →
  ∀ (P : BlockCSS.Prep B Nt (Qb κ ι)),
    (∀ i, (hgpEngineCode H).C_X ≤ P.V i ∧ P.V i ≤ (hgpEngineCode H).C_Z.dual) →
    (∀ k, P.A k = (Pr.gate k).anc) →
  ∀ (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin (Pr.s * Pr.S₀))
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin (Pr.s * Pr.S₀))
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (Pr.s * Pr.S₀) Pr.rounds))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (Pr.s * Pr.S₀) Pr.rounds)),
    (∀ l, #(effX l) ≤ sc) → (∀ l, #(effZ l) ≤ sc) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (O : Type) [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O), (∀ s ∈ hgpSympStab H, rd s = 0) →
    (∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) →
  ∀ (Me : Fin Nt → O ≃ₗ[F2] O),
    (∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((Pr.gate j).frame v) = Me j (rd v)) →
  ∀ (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)),
    (∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        (fun i => rd (initBlock Pr.init₁ Pr.init₂ (Pi.single j (fstBlock v))
          (Pi.single j (sndBlock v)) i)) ∈
          Submodule.pi Set.univ fun i => (BlockCSS.cssPhase (P.V i)).map rd) →
    (∀ j, ∀ v : Symp (cssState (Pr.initCode j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (Pr.initCode j)).out
        ((cssState (Pr.initCode j)).circ.frag.outFrame v 0)) ∈ Sp0 j) →
  ∀ (w : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (Pr.gate k).anc) Pr.initCode k))
        fun _ => Pr.level) (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)) → ℝ),
    IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (Pr.gate k).anc) Pr.initCode k))
        fun _ => Pr.level) (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) (Pr.s * Pr.S₀) Pr.rounds ×
        SectorErr (Fin B) (Qb κ ι) (ι × κ) (Pr.s * Pr.S₀) Pr.rounds) ×
        TowerChoice (steaneTowers
          (fun k => cssState (Fin.append (fun k => (Pr.gate k).anc) Pr.initCode k))
            fun _ => Pr.level) → ℝ),
    (∀ Ψ x, 0 ≤ κ' Ψ x) → (∀ Ψ, ∑ x, κ' Ψ x = 1) →
    (∀ m ∈ fin, Pr.chain.period * Nt ≤ m.1) →
    (∀ k : Fin Nt, Pr.chain.liveRun k (Pr.chain.gate k).data = 1) →
    (∀ m ∈ fin, Pr.chain.liveRun Nt m.2 = 1) →
    tvDist
      (pushforward
        (fun ωr : JointSampleOf (steaneTowers
            (fun k => cssState (Fin.append (fun k => (Pr.gate k).anc) Pr.initCode k))
              fun _ => Pr.level)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) (Pr.s * Pr.S₀) Pr.rounds ×
              SectorErr (Fin B) (Qb κ ι) (ι × κ) (Pr.s * Pr.S₀) Pr.rounds) ×
              (P.Lab → Bool) =>
          fun m : fin => P.frameReadOut Pr.chain Pr.gate τX τZ decS decS₁ rd fin
            ((P.circ Pr.chain (P.corrOut Pr.chain (fun j => (Pr.gate j).frame) rd fin)).record
              0 ωr.2)
            (initTeleErrX Pr.chain hNt Pr.gate Pr.initCode Pr.level Pr.init₁ Pr.init₂ effX ωr.1)
            (initTeleErrZ Pr.chain hNt Pr.gate Pr.initCode Pr.level Pr.init₁ Pr.init₂ effZ ωr.1)
            m)
        fun ωr => jointWeight w κ' ωr.1 * P.unifTape ωr.2)
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (Pr.chain.logicalCirc Me Nt)
          (LogicalCSS.cssVec
            (Submodule.pi Set.univ fun i => (BlockCSS.cssPhase (P.V i)).map rd)) y‖ ^ 2) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The tower bound of the protocol gives the bound in total variation against the logical
circuit with tower-prepared initial blocks** (`TeleTowerBound.tvDist_frameReadOut_init_le`). -/
theorem initBornBound_of_towerBound {sc K' : ℕ} {p ε : ℝ} (h : Pr.TowerBound sc K' p ε) :
    Pr.InitBornBound sc K' p ε := by
  intro hNt hI hinj P hV hA fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ O
    _ _ _ _ rd hrd hrdx Me hM Sp0 hSp0 h00 w hw κ' hκ0 hκ1 hfin hstep hlive
  exact TeleTowerBound.tvDist_frameReadOut_init_le h (by norm_num) P Pr.chain (fun _ => rfl) hNt
    fin τX τZ decS
    hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ Pr.gate hV hA rd hrd hrdx Me hM Pr.init₁
    Pr.init₂ hI hinj Pr.initCode Sp0 hSp0 h00 w hw κ' hκ0 hκ1 hfin hstep hlive

/-- **The guarantees of a protocol with the bounds in total variation**: the guarantees
`Guarantee` together with the bounds `BornBound` (perfect initial blocks) and `InitBornBound`
(tower-prepared initial blocks) against the Born law of the logical circuit at every rate at
most `pT`. -/
structure BornGuarantee (space : ℝ) (C : ℕ) (C' : ℝ) (sc K' : ℕ) (pT ε : ℝ) : Prop
    extends Pr.Guarantee space C C' sc K' pT ε where
  bornBound : ∀ p, p ≤ pT → Pr.BornBound sc K' p ε
  initBornBound : ∀ p, p ≤ pT → Pr.InitBornBound sc K' p ε

/-- The guarantees of a protocol extend to the guarantees with the bounds in total variation,
through its failure bound (`bornBound_of_failBound`) and its tower bound
(`initBornBound_of_towerBound`). -/
theorem Guarantee.bornGuarantee {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (g : Pr.Guarantee space C C' sc K' pT ε) : Pr.BornGuarantee space C C' sc K' pT ε :=
  { g with
    bornBound := fun p hp => Pr.bornBound_of_failBound (g.failBound p hp)
    initBornBound := fun p hp => Pr.initBornBound_of_towerBound (g.towerBound p hp) }

end SingleShotCSS.CSSProtocol

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The constant-overhead protocol for sequences of logical CSS gates on tower-prepared initial
blocks, with the output law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections 5–8; the
code family in the single-shot form of Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Theorem 1
and Lemma 5). The statement of `constant_overhead_protocol`, with blocks of
`N ≤ K₀ (⌊log₂ W⌋ + 1) ^ 2` qubits, whose protocol
`F.protocol s hs S₀ βt W m B Nt Ni tele G i₁ i₂ V0`, for `Nt + Ni ≤ W ^ βt`, satisfies, besides
the guarantees `Guarantee` (width at most `η / R · W` with the `Ni` initial towers and the stored
initial pairs counted, the clock serving its locations, horizon at most
`(Ni + Nt + 1) C (⌊log₂ W⌋ + 1) ^ 13`, at most `(Ni + Nt + 1) C' W (⌊log₂ W⌋ + 1) ^ 13` counted
locations, the failure and tower bounds at every rate `p ≤ pT`), the bounds in total variation
at every rate `p ≤ pT`: `CSSProtocol.InitBornBound`, for the noise on the engine, the read-out
and all `Nt + Ni` towers, the initial pairs prepared by their towers and injected at round `0`,
and `CSSProtocol.BornBound`, for perfect initial blocks. For every noiseless block circuit
preparing code states of `hgp H_m H_m` and the ancilla pairs of the gates, the law of the
corrected `Z` read-out of a noisy run in the frame reading is within `ε` of the Born law of the
logical circuit on the tensor product of the logical CSS states of the initial blocks, on the
blocks alive at the end. The scope restriction of the module docstring applies. -/
theorem constant_overhead_protocol_born (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s), ∀ S₀ sc K' : ℕ, 0 < S₀ → 1 ≤ sc →
      ∃ pT : ℝ, 0 < pT ∧ ∀ ε : ℝ, 0 < ε → ∃ (C : ℕ) (C' : ℝ) (K₀ W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ W ^ βt →
        ∀ (tele : Fin Nt → TeleGate B) (G : Fin Nt → HGPCSSGate (F.H m)) (i₁ i₂ : Fin Ni → Fin B)
          (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))),
          (F.protocol s hs S₀ βt W m B Nt Ni tele G i₁ i₂ V0).BornGuarantee (η / R * W)
            (C * (Nat.log 2 W + 1) ^ 13) (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13) sc K' pT
            ε := by
  obtain ⟨s, hs, h⟩ := F.constant_overhead_protocol hη βt
  refine ⟨s, hs, fun S₀ sc K' hS₀ hsc => ?_⟩
  obtain ⟨pT, hpT, h2⟩ := h S₀ sc K' hS₀ hsc
  refine ⟨pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', K₀, W₀, h3⟩ := h2 ε hε
  refine ⟨C, C', K₀, W₀, fun W hW => ?_⟩
  obtain ⟨m, B, h4, hN, h5, h6⟩ := h3 W hW
  exact ⟨m, B, h4, hN, h5, fun Nt Ni hNi tele G i₁ i₂ V0 =>
    (h6 Nt Ni hNi tele G i₁ i₂ V0).bornGuarantee⟩

end SingleShotCSSFamily
