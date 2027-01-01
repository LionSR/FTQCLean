/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Frame

/-!
# Chains of teleported logical CSS gates: the capstone in one statement

Gottesman (`arXiv:1310.2984v3`, Theorem 1 and Sections 6–7, eqs. (28)–(29)) performs every
logical gate by teleporting a block through an encoded ancilla pair `(I ⊗ U)|Φ⟩`; the Pauli
correction of the output is the action of `U` on the Bell record (Section 6, lines 441–449). For
a logical CSS gate `U` (one mapping `X`-type operators to `X`-type and `Z`-type to `Z`-type
operators) this action is `cssFrame Lx Lz`, the ancilla pair is the CSS state `cssGate` on two
blocks, and the subspace of its residual errors is the graph subspace of the correction.

`SingleShotCSSFamily.staggered_overhead_tele_frame` of
`FTQCLean/FT/ConstantOverhead/HGP/Teleportation/Frame.lean` holds for arbitrary corrections `Γ k`,
towers of the quality of the Steane towers and pair subspaces `Sp k`, under hypotheses on them
(`Γ k` preserves the stabilizers and the vectors of zero syndrome, `Sp k` lies in the graph subspace
of `Γ k`, and tower `k` has its quality modulo `Sp k`). This file fixes these data to those of a
logical CSS gate (`SingleShotCSS.HGPCSSGate`), with the Steane tower over the preparation
`cssState` of its ancilla code, and discharges the hypotheses
(`SingleShotCSS.TeleFrameBound.teleCSSBound`; the quality by `SingleShotCSS.quality_steanePT`),
so that the capstone is stated for chains of logical CSS gates with no hypothesis on the
corrections (`SingleShotCSSFamily.staggered_overhead_tele_css`).

The identity (a memory step, or a move of the data to a fresh block) and the logical
controlled-NOT between two logical qubits of one block are logical CSS gates
(`SingleShotCSS.HGPCSSGate.identity`, `SingleShotCSS.HGPCSSGate.logicalCnot`).

## Main definitions

* `SingleShotCSS.HGPCSSGate`: a logical CSS gate of `hgp H H`, by its two correction maps.
* `SingleShotCSS.HGPCSSGate.anc`, `SingleShotCSS.HGPCSSGate.pairStab`: its ancilla code and the
  subspace of residual errors of its ancilla pair.
* `SingleShotCSS.TeleCSSBound`: the frame-level bound for chains of logical CSS gates.

## Main statements

* `SingleShotCSS.HGPCSSGate.mem_anc`: the ancilla code explicitly, `(c, d) ∈ anc` exactly when
  `c ∈ C_Z^⊥` and `d + Lx c ∈ C_X`.
* `SingleShotCSS.HGPCSSGate.h0`: the `Z`-type input errors of the preparation of the ancilla
  propagate into `pairStab`.
* `SingleShotCSS.TeleFrameBound.teleCSSBound`.
* `SingleShotCSSFamily.staggered_overhead_tele_css`: the capstone for chains of logical CSS gates.

**Scope restriction (frame level; CSS gates; perfect initial blocks; Pauli tower faults; rate
bound; sequential steps):** the conclusion is correctness of Pauli frames (`TeleFrameGood`), not
of states; only logical CSS gates whose `Z` action preserves the `Z`-type operators commuting
with the `X` stabilizers (`HGPCSSGate.lz_dual`, not part of `IsCSSFramePair`) are covered; the
data blocks start without error; tower faults are Pauli faults; `R` is the proven lower bound on
the rate of the family; the steps of a chain run one after the other. See
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **A logical CSS gate of `hgp H H`** (Gottesman `arXiv:1310.2984v3`, Section 6, lines
441–449, for gates mapping `X`-type to `X`-type and `Z`-type to `Z`-type operators): its action
`Lx` on `X`-type and `Lz` on `Z`-type operators, a frame pair of the CSS code of `hgp H H`, with
`Lz` preserving the `Z`-type operators commuting with the `X` stabilizers. -/
structure HGPCSSGate (H : Matrix κ ι F2) where
  /-- The action on `X`-type operators. -/
  Lx : (Qb κ ι → F2) →ₗ[F2] (Qb κ ι → F2)
  /-- The action on `Z`-type operators. -/
  Lz : (Qb κ ι → F2) →ₗ[F2] (Qb κ ι → F2)
  isFramePair : IsCSSFramePair (hgpEngineCode H) Lx Lz
  /-- `Lz` maps `Z`-type operators commuting with the `X` stabilizers to such operators. -/
  lz_dual : ∀ a ∈ (hgpEngineCode H).C_X.dual, Lz a ∈ (hgpEngineCode H).C_X.dual

namespace HGPCSSGate

variable {H : Matrix κ ι F2} (G : HGPCSSGate H)

/-- **The Pauli-frame correction of the gate**: `Lx` on the `X` part, `Lz` on the `Z` part. -/
def frame : Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2 :=
  cssFrame G.Lx G.Lz

/-- **The ancilla code of the gate**: the CSS state `cssGate` on two blocks, with `Z`
stabilizers the graph subspace of `Lz` (Gottesman `arXiv:1310.2984v3`, Section 6, lines
441–443). -/
def anc : LinearCode F2 (Qb κ ι ⊕ Qb κ ι) :=
  LinearCode.dual (graphStab (hgpHZ H H) (hgpEngineCode H).C_Z G.Lz)

/-- **The residual errors of the ancilla pair**: the graph subspace of the correction. -/
def pairStab : Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
  graphStab (hgpSympCheck H) (hgpSympStab H) G.frame

theorem frame_mem_hgpSympStab : ∀ v ∈ hgpSympStab H, G.frame v ∈ hgpSympStab H :=
  cssFrame_mem_hgpSympStab G.isFramePair

theorem hgpSympCheck_frame (v : Symp (Qb κ ι) F2) (hv : hgpSympCheck H *ᵥ v = 0) :
    hgpSympCheck H *ᵥ G.frame v = 0 :=
  hgpSympCheck_cssFrame G.isFramePair G.lz_dual v hv

/-- **The `Z`-type input errors of the preparation of the ancilla propagate into `pairStab`**
(`cssGate_h0_hgp`). -/
theorem h0 : ∀ v : Symp (cssState G.anc).circ.Q F2, Symp.x v = 0 →
    pairSymp (Symp.comap (cssState G.anc).out ((cssState G.anc).circ.frag.outFrame v 0)) ∈
      G.pairStab :=
  cssGate_h0_hgp G.isFramePair

/-- **The ancilla code of a logical CSS gate, explicitly** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–443): a word `(c, d)` on the two blocks lies in `anc`, the dual of the graph
subspace of `Lz`, exactly when `c ∈ C_Z^⊥` and `d + Lx c ∈ C_X`. So the `X` stabilizers of the
ancilla pair are the graph of the action `Lx` on `X`-type logical operators, up to `X`
stabilizers on the second block. The forward direction is `dual_graphStab_le`; the converse pairs
`(c, d)` with `(a, Lz a + s)`, `a ∈ C_X^⊥`, `s ∈ C_Z`, and uses `Lx c ⬝ Lz a = c ⬝ a`
(`IsCSSFramePair.form`), `Lx c ∈ C_Z^⊥` and `Lz a ∈ C_X^⊥` (`lz_dual`). -/
theorem mem_anc (c d : Qb κ ι → F2) :
    Sum.elim c d ∈ G.anc ↔
      c ∈ (hgpEngineCode H).C_Z.dual ∧ d + G.Lx c ∈ (hgpEngineCode H).C_X := by
  constructor
  · intro h
    have h' := dual_graphStab_le (hgpEngineCode H) (hgpHZ_mulVec_eq_zero_iff_mem_dual H)
      (hgpHX_mulVec_eq_zero_iff_mem_dual H) G.isFramePair h
    exact ⟨(hgpHX_mulVec_eq_zero_iff_mem_dual H c).1 h'.1, h'.2⟩
  · rintro ⟨hc, hd⟩
    refine LinearCode.mem_dual.2 fun p hp => ?_
    have ha : fstBlock p ∈ (hgpEngineCode H).C_X.dual :=
      (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).1 hp.1
    have hb := hp.2
    rw [CSSCode.dotProduct_blocks]
    change fstBlock p ⬝ᵥ c + sndBlock p ⬝ᵥ d = 0
    set a := fstBlock p
    set b := sndBlock p
    have h1 : (b + G.Lz a) ⬝ᵥ (d + G.Lx c) = 0 := (hgpEngineCode H).dotProduct_eq_zero' hd hb
    have h2 : (b + G.Lz a) ⬝ᵥ G.Lx c = 0 := LinearCode.mem_dual.1 (G.isFramePair.x_log c hc) _ hb
    have h3 : (d + G.Lx c) ⬝ᵥ G.Lz a = 0 := LinearCode.mem_dual.1 (G.lz_dual a ha) _ hd
    have h4 := G.isFramePair.form c hc a ha
    have h5 : (2 : F2) = 0 := rfl
    simp only [add_dotProduct, dotProduct_add] at h1 h2 h3
    rw [dotProduct_comm (G.Lz a) d, dotProduct_comm (G.Lz a) (G.Lx c), h4, dotProduct_comm c a]
      at h1
    rw [dotProduct_comm (G.Lz a) (G.Lx c), h4, dotProduct_comm c a] at h2
    rw [h4, dotProduct_comm c a] at h3
    linear_combination h1 - h2 - h3 + (a ⬝ᵥ c) * h5

/-- **The identity is a logical CSS gate**: a memory step, or a move of the data to a fresh
block. -/
def identity (H : Matrix κ ι F2) : HGPCSSGate H where
  Lx := LinearMap.id
  Lz := LinearMap.id
  isFramePair := isCSSFramePair_id _
  lz_dual _ ha := ha

/-- **The logical controlled-NOT between two logical qubits of one block is a logical CSS gate**
(Gottesman `arXiv:1310.2984v3`, Section 6, line 443): for a logical `X` operator `xt` of the
target and a logical `Z` operator `zc` of the control that commute (`isCSSFramePair_logicalCnot`);
`Lz a = a + (xt ⬝ a) zc` stays in `C_X^⊥` since `zc` does. -/
def logicalCnot {xt zc : Qb κ ι → F2} (hxt : xt ∈ (hgpEngineCode H).C_Z.dual)
    (hzc : zc ∈ (hgpEngineCode H).C_X.dual) (h : xt ⬝ᵥ zc = 0) : HGPCSSGate H where
  Lx := logicalCnotX xt zc
  Lz := logicalCnotZ xt zc
  isFramePair := isCSSFramePair_logicalCnot _ hxt hzc h
  lz_dual _ ha :=
    (hgpEngineCode H).C_X.dual.add_mem ha ((hgpEngineCode H).C_X.dual.smul_mem _ hzc)

end HGPCSSGate

variable {S T B Nt : ℕ}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The frame-level bound for chains of teleported logical CSS gates** (Gottesman
`arXiv:1310.2984v3`, Theorem `thm:main` and Sections 6–7, eqs. (28)–(29)). For every chain `C`
of `Nt` teleported gates on `B` blocks of `hgp H H` with `T` rounds, every set `fin` of final
read-outs, all schedules and stopped decoders, every physical circuit `Λ` with spreads of sizes
at most `s` and multiplicities at most `K'`, every sequence `G` of logical CSS gates, every law
`w` local stochastic of rate `p` and every adversary `κ'` given the fault path and the ideal
records of the towers: when step `k` teleports through the
ancilla pair of `G k` (the CSS state `(G k).anc` prepared in a Steane tower of level `ℓ`),
placed by the chain, the probability that the run is not correct at the level of Pauli frames
for the corrections `(G k).frame` (`TeleFrameGood`) is at most `ε`. -/
def TeleCSSBound (H : Matrix κ ι F2) (S T B s K' ℓ Nt : ℕ) (p ε : ℝ) : Prop :=
  ∀ (C : TeleChain B T Nt) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (G : Fin Nt → HGPCSSGate H)
    (w : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      TowerRec (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) → ℝ),
    (∀ Ψ r x, 0 ≤ κ' Ψ r x) → (∀ Ψ r, ∑ x, κ' Ψ r x = 1) →
    (∑ ω : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ¬ TeleFrameGood H C fin τX τZ decS decS₁ (fun k => (G k).frame)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
              ∑ k, pairInjX (C.pl k) (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k),
            readFlip ω.1.1.toLeft ω.1.2.1.1.2)
          (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
              ∑ k, pairInjZ (C.pl k) (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k),
            readFlip ω.1.1.toLeft ω.1.2.1.2.2)
          (fun k => towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k +
            supportedRep (G k).pairStab
              (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k)
              (pairRegion (towerReg (fun k => cssState (G k).anc) (fun _ => ℓ) ω k))),
        jointWeightRec w κ' ω) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The frame-level bound for logical CSS gates**: `TeleFrameBound` for the Steane towers of
quality `steaneTowerFail` at level `ℓ`, with `Γ k = (G k).frame`, the towers over
`cssState (G k).anc` and `Sp k = (G k).pairStab`, whose hypotheses hold for logical CSS gates
(`HGPCSSGate.frame_mem_hgpSympStab`, `HGPCSSGate.hgpSympCheck_frame`, `le_rfl`, and
`quality_steanePT` with `cssState_isTowerPrep` and `HGPCSSGate.h0`). -/
theorem TeleFrameBound.teleCSSBound {H : Matrix κ ι F2} {s K' ℓ : ℕ} {p ε : ℝ}
    (h : TeleFrameBound H S T B s K' Nt Steane.pairThreshold Steane.badConst
      (steaneTowerFail (Fintype.card (Qb κ ι)) ℓ) p ε) :
    TeleCSSBound H S T B s K' ℓ Nt p ε := by
  intro C fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ G w hw κ' hκ0 hκ1
  exact h C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ (fun k => (G k).frame)
    (fun k => (G k).frame_mem_hgpSympStab) (fun k => (G k).hgpSympCheck_frame)
    (fun k => Steane.steanePT (cssState (G k).anc) ℓ) (fun k => (G k).pairStab) (fun _ => le_rfl)
    (fun k => Steane.towerFail (cssState (G k).anc) ℓ)
    (fun k => quality_steanePT (cssState_isTowerPrep _) ℓ (G k).h0) w hw κ' hκ0 hκ1

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCirc HGPSSF FTQCLean ExtractionSchedule SingleShotSpace
open FTQCLean.Tower (OutCirc towerLevel)
open FTQCLean.Tower.Steane (tower)

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Chains of teleported logical CSS gates are correct at the level of Pauli frames, with
space overhead `η / R` for every `η > 1`** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and
Sections 6–7, eqs. (28)–(29), (34) and (39); the code family in the single-shot form of
Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Theorem 1 and Lemma 5).

In words: let `F` be a single-shot CSS family with rate bound `R`, let `η > 1`, let `βt` be a
tower exponent and `Vd ≥ 2` a placement degree. There is a stagger period `s ≥ 1` such that, for
every schedule depth `S₀ ≥ 1`, spread `sc ≥ 1` and multiplicity `K'`, the threshold
`injSteaneThreshold (pcompGate D 2 2 (s S₀) sc (K' + 1)) Vd` is positive, and for every physical
error rate `p` below it, every `A ≥ 0` and `β`, there are constants `K₀, c₀, e₀`, which do not
depend on the target `ε`, such that for every `ε > 0`, every scale `V` and every count `W` of
logical qubits with `Scale c₀ e₀ ε V W` (`W ≤ V`, `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ W` and
`c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ ε V`) there are a code `hgp H_m H_m` of the family and a number `B` of
blocks with

* `W ≤ B k_m`: the blocks hold the `W` logical qubits;
* block size `N ≤ K₀ (⌊log₂ V⌋ + 1)²`;
* for all ancilla pairs prepared by circuits `X k` fit for a tower (`OutCirc.IsTowerPrep`, such as
  the CSS states of the gates) in their Steane towers of level `towerLevel βt V` and run in
  pairwise disjoint time windows, the protocol occupies at most `η / R · W` qubits at any time;
* every chain of `Nt ≤ V ^ βt` teleported logical CSS gates `G k` on the blocks, of
  `T ≤ A V ^ β` single-shot rounds, whose step `k` teleports through the ancilla pair of `G k`
  prepared in its Steane tower, fails to be correct at the level of Pauli frames
  (`TeleFrameGood`) with probability at most `ε` under every adversarial local stochastic law of
  rate `p` on the locations of the engine, the read-out and the towers, with an adversary that
  sees the fault path and the ideal records of the towers (`TeleCSSBound`).

No hypothesis on the corrections, the ancilla codes or the pair subspaces remains: they are those
of the gates `G k` (`TeleFrameBound.teleCSSBound`).

The count `W` measures the logical qubits and the space, the scale `V` the block size, the tower
level and the rounds; as in the source, the block size does not depend on `ε` (arXiv:1310.2984,
Section 7, lines 597–602 and eq. (choosei)).

The time windows of the towers are a hypothesis here;
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/Count.lean` constructs them. -/
theorem staggered_overhead_tele_css (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (Vd : ℕ) (hVd : 2 ≤ Vd) :
    ∃ (s : ℕ) (hs : 0 < s),
      (∀ S₀ sc K' : ℕ, 0 < injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd) ∧
      ∀ (βt S₀ sc K' : ℕ) {p A β : ℝ}, 0 < S₀ → 1 ≤ sc → 0 ≤ p →
        p ≤ injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd → 0 ≤ A →
      ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        (∀ (Dh T D' : ℕ) {ιT : Type} [Fintype ιT]
          (X : ιT → OutCirc Unit (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))), (∀ k, (X k).IsTowerPrep) →
          ∀ (τT : ∀ k, Timeline (tower (X k) (towerLevel βt V)).circ.Q)
          {a b : ιT → ℕ},
          (∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k) →
          (Pairwise fun k l => b k < a l ∨ b l < a k) →
          (((protocolTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Dh T S₀ s
              (modSlot hs B) τT).width D' : ℕ) : ℝ) ≤ η / R * W) ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → ∀ Nt : ℕ, Nt ≤ V ^ βt →
          TeleCSSBound (F.H m) (s * S₀) T B sc K' (towerLevel βt V) Nt p ε := by
  obtain ⟨s, hs, hpos, hmain⟩ := F.staggered_overhead_tele_frame hη Vd hVd
  refine ⟨s, hs, hpos, fun βt S₀ sc K' p A β hS₀ hsc hp0 hp hA => ?_⟩
  obtain ⟨K₀, c₀, e₀, hK₀⟩ := hmain βt S₀ sc K' (A := A) (β := β) hS₀ hsc hp0 hp hA
  refine ⟨K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, h1, h2, h3, h4⟩ := hK₀ ε hε V W hVW
  exact ⟨m, B, h1, h2, h3, fun T hT Nt hNt => (h4 T hT Nt hNt).teleCSSBound⟩

end SingleShotCSSFamily
