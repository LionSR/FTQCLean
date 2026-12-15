/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordCompile

/-!
# Supplied logical states at the pairs of a protocol

Gottesman (`arXiv:1310.2984v3`, §6, lines 441–449) teleports every logical gate `U` through an
encoded ancilla `(I ⊗ U)|Φ̄⟩`; for a non-Clifford `U` this ancilla is a magic state, not a
stabilizer state (line 447), and the `π/8` gate needs a further Clifford correction chosen by the
teleportation outcome (lines 573–583). This file feeds logical states that need not be stabilizer
states to the physical circuit of a protocol, at a chosen set `Mg` of its pairs (ancilla pairs of
gates as well as initial pairs), with the final read-out bases chosen from earlier read-outs, and
proves the bound of Theorem 1 for the resulting law. The end theorems for compiled logical Clifford
circuits are in `FTQCLean/FT/HGPSingleShotAdaptiveCompile.lean`.

The delivered pair states (`SingleShotCSS.CSSProtocol.suppliedRho`) are the states of the
protocol, except at the pairs `c ∈ Mg`, which carry the encoding `cssPairInRho (σ c)` of an
arbitrary logical density matrix `σ c` of their two blocks. The law of the physical circuit is the
intermediate law with adaptive final bases `Phys.Spec.physAdaptLawIn` on these states: the engine
runs on the delivered states, each conjugated by the residual error of the tower of its pair.

The supply hypothesis (`SingleShotCSS.CSSProtocol.MagicSupply`) is that on every sample of the
joint noise of positive weight, the residual error of the tower of each supplied pair is
supported, up to the stabilizers of the code on both blocks (`SingleShotCSS.pairCodeStab`), in
the bad region of that tower. The bound `Phys.Spec.tvDist_physAdaptLawIn_le` is applied with
these stabilizers as the residual subspace of the supplied pairs: its tower-and-extraction bound
accepts, tower by tower, either the `Z`-type input errors of the preparation or such an almost
sure support condition, and on good samples it asks that the error of every tower plus its
representative on the bad region fix the state of its pair. For a supplied pair that element is
a stabilizer of the code on both blocks, which fixes the encoding of every logical matrix
(`SingleShotCSS.mem_stateStab_netRho_of_mem_pairCodeStab`). The residual subspaces of the
preparations of the protocol do not serve here: they receive the `Z`-type input errors of the
preparation and so contain logical operators fixing the scaffold state, such as a logical `X` on
a logical `|+⟩`, which do not fix a magic state. If the fault-set law gives no weight to fault
sets meeting the towers of the supplied pairs, those towers leave no error
(`SingleShotCirc.towerAnc_eq_zero_of_forall_notMem`) and the supply hypothesis holds
(`SingleShotCSS.CSSProtocol.MagicSupply.of_quiet`).

## Main statements

* `SingleShotCirc.towerAnc_eq_zero_of_forall_notMem`: a tower whose fault path is empty leaves
  no error.
* `FTQCLean.Tower.isDensity_cssPairInRho`: the encoding of a logical density matrix of a pair is
  a density matrix.
* `SingleShotBlocks.Phys.Spec.isProbDist_physAdaptLawIn`: on density matrices the intermediate
  law with adaptive final bases is a probability law.
* `SingleShotCSS.CSSProtocol.MagicSupply.of_quiet`: fault-free delivery satisfies the supply
  hypothesis.
* `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawG_suppliedRho_le`: the same with adaptively chosen
  branches (final bases, frame maps and supplied states), for a rule fixing the branch chosen on
  every record and a normalized law.
* `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawIn_suppliedRho_le`: under the tower bound and the
  supply hypothesis, the physical circuit on the delivered states, with final bases chosen by a
  causal rule, is within `ε` of the signed logical law of the delivered states read in the chosen
  bases.

**Scope restriction:** the supplied states are assumed, not produced. The hypothesis
`MagicSupply` assumes that each supplied state `σ c` arrives encoded by the two networks of its
pair at the output of the tower of its pair, with a Pauli error supported, up to the stabilizers
of the code on both blocks, in the bad region of that tower, on every sample of positive weight.
This is a condition on the fault-set law and the adversary's kernel jointly. The fault-free
delivery is the special case `MagicSupply.of_quiet`, and no other instance is exhibited. No
failure probability of the delivery is allowed. In Gottesman (`arXiv:1310.2984v3`, §6,
lines 447–449, and line 573) the magic ancilla is made by a noisy concatenated-code preparation
unencoded level by level, which fails with a small probability and otherwise leaves local
stochastic noise on it; that production is not formalised here. The towers of the supplied pairs
are still counted in the space and location bounds. The adaptive choices (final bases, frame maps
and supplied states, with the set of supplied pairs fixed) take no time step, location or noise.
The restrictions of `FTQCLean/FT/HGPSingleShotAdaptiveRead.lean` otherwise apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

/-! ### A tower without faults leaves no error -/

namespace SingleShotCirc

open CircuitMemory ConstantOverheadJointNoise FTQCLean.Tower FTQCLean.Tower.Steane

variable {Out P : Type} [Fintype P] [DecidableEq P] {N : ℕ} {α C : Type*}

/-- **A tower without faults leaves no error**: if the fault path of a sample contains no location
of the tower `k`, its residual error vanishes. -/
theorem towerAnc_eq_zero_of_forall_notMem {X : Fin N → OutCirc Out (P ⊕ P)} {n : Fin N → ℕ}
    {ω : JointSampleOf (steaneTowers X n) α C} {k : Fin N}
    (hk : ∀ l, (Sum.inr ⟨k, l⟩ : JointLoc (steaneTowers X n) α) ∉ ω.1.1) :
    towerAnc X n ω k = 0 := by
  have hp : towerPath ω.1.1 k = ∅ :=
    eq_empty_of_forall_notMem fun l hl => hk l (mem_towerPath.1 hl)
  have hF : towerFault ω.1.1 ω.1.2.2 k = 0 := funext fun l => by simp [towerFault, hp]
  rw [towerAnc, hF, OutCirc.residual, Frag.outFrame_zero_zero, Frag.flip_zero, add_zero,
    map_zero, zero_add, ZModModule.add_self, map_zero]

end SingleShotCirc

/-! ### The encoding of a logical density matrix is a density matrix -/

namespace FTQCLean.Tower

open scoped ComplexOrder

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The encoding of a logical state of a pair is a state**: for a density matrix `σ` of the
logical qubits of the two blocks, `cssPairInRho C σ` is a density matrix. -/
theorem isDensity_cssPairInRho (C : CSSCode Q)
    {σ : Matrix (cssLogPiv C ⊕ cssLogPiv C → F2) (cssLogPiv C ⊕ cssLogPiv C → F2) ℂ}
    (hσ : MTower.IsDensity σ) : MTower.IsDensity (cssPairInRho C σ) where
  psd := ((posSemidef_submatrix_equiv _).2 hσ.psd).mul_mul_conjTranspose_same _
  trace_eq := by
    rw [cssPairInRho, trace_netRho _ _ _ (netSplit_cssPair C).sub, ← hσ.trace_eq]
    exact Equiv.sum_comp _ fun u => σ u u

end FTQCLean.Tower

/-! ### The intermediate law with adaptive final bases is a probability law -/

namespace SingleShotBlocks.Phys.Spec

open CSSInput CSSTower ComposableFT ConstantOverheadJointNoise FTQCLean.Tower SingleShotCirc HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law with adaptive final bases on density matrices is a probability law**,
for a causal rule `χ`, a fault-set law `w` local stochastic of some rate and a kernel `κP` of
probability laws: it is a mixture of the adaptive laws of the engine on the residual-conjugated
pair states (`Spec.isProbDist_adaptLawI`). -/
theorem isProbDist_physAdaptLawIn
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] [Fintype O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {χ : (fin → O) → Fin B → Bool} {rk : Fin B → ℕ}
    (hχ : CausalRead χ rk) {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι))
    (n : Fin (Nt + Ni) → ℕ)
    {ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hρ : ∀ c, MTower.IsDensity (ρ c)) {p : ℝ}
    {w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    IsProbDist (E.physAdaptLawIn decS decS₁ Γ rd fin χ X n ρ w κP) :=
  isProbDist_mixture ⟨jointWeight_nonneg hw hκ0, sum_jointWeight hw hκ1⟩ fun _ =>
    E.isProbDist_adaptLawI decS decS₁ Γ rd fin hχ
      (isDensity_outExt E.pairIn (isDensity_conjSigma _ hρ)) _

end SingleShotBlocks.Phys.Spec

/-! ### Supplied states at the pairs -/

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc CSSInput

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The delivered pair states**: the states `(Pr.prep c).ρ` of the protocol, except at the
pairs `c ∈ M`, which receive the encoding `cssPairInRho (σ c)` of a supplied logical state `σ c`
of their two blocks. A pair `c` is either the ancilla pair `Fin.castAdd Ni k` of the gate `k` or
the initial pair `Fin.natAdd Nt j`; both kinds may be supplied. -/
noncomputable def suppliedRho (M : Finset (Fin (Nt + Ni)))
    (σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ) :
    Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  fun c => if c ∈ M then cssPairInRho (hgpEngineCode H) (σ c) else (Pr.prep c).ρ

/-- **The supply hypothesis** (Gottesman `arXiv:1310.2984v3`, §6, l.573: the ancilla arrives with
local stochastic noise): on every sample of the joint noise of nonzero weight under the fault-set
law `w` and the adversary's kernel `κP`, the residual error of the tower of every supplied pair
`c ∈ M` (a gate pair or an initial pair) is supported in the bad region of that tower modulo the
stabilizers of the code on both blocks (`pairCodeStab`). It constrains `w` and `κP` jointly. The
fault-free delivery is the case `MagicSupply.of_quiet`. -/
structure MagicSupply (M : Finset (Fin (Nt + Ni))) (w : Finset Pr.Loc → ℝ)
    (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ) : Prop where
  supported : ∀ ω : JointSampleOf Pr.jointTowers Pr.Cells (Pr.Cells → Fault),
    jointWeight (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
      (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)) ω ≠ 0 →
    ∀ c ∈ M, SmallSetFlip.IsSupportedMod (pairCodeStab H)
      (towerAnc (fun k => (Pr.prep k).X) (fun _ => Pr.level) ω c)
      (pairRegion (towerReg (fun k => (Pr.prep k).X) (fun _ => Pr.level) ω c))

/-- **Fault-free delivery is a supply**: if the fault-set law `w` gives weight `0` to every fault
set that contains a location of the tower of a supplied pair `c ∈ M`, then on every
sample of nonzero weight those towers leave no error (`towerAnc_eq_zero_of_forall_notMem`), and
the supply hypothesis holds for every kernel `κP`. -/
theorem MagicSupply.of_quiet {M : Finset (Fin (Nt + Ni))} {w : Finset Pr.Loc → ℝ}
    (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ)
    (h : ∀ Φ : Finset (JointLoc Pr.jointTowers Pr.Cells),
      w (Pr.protocolLocEquiv.finsetCongr Φ) ≠ 0 → ∀ c ∈ M, ∀ l,
        (Sum.inr ⟨c, l⟩ : JointLoc Pr.jointTowers Pr.Cells) ∉ Φ) :
    Pr.MagicSupply M w κP where
  supported ω hω c hc := by
    rw [towerAnc_eq_zero_of_forall_notMem
      (h _ (left_ne_zero_of_mul (left_ne_zero_of_mul hω)) c hc)]
    exact ⟨0, zero_mem _, fun q hq => absurd (by simp) hq⟩

/-- The delivered states are density matrices when the supplied logical states are. -/
theorem isDensity_suppliedRho {M : Finset (Fin (Nt + Ni))}
    {σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ}
    (hσ : ∀ c ∈ M, MTower.IsDensity (σ c)) (c : Fin (Nt + Ni)) :
    MTower.IsDensity (Pr.suppliedRho M σ c) := by
  rw [suppliedRho]
  split_ifs with hc
  · exact isDensity_cssPairInRho _ (hσ c hc)
  · exact (Pr.prep _).isDensity

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Relation SingleShot in
/-- **The physical circuit of a protocol on supplied states with adaptively chosen branches is
close to the signed logical law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, with the
states of the pairs `c ∈ Mg` supplied, and §6, l.441–449, with the correction chosen from earlier
outcomes). The hypotheses on the protocol, the tower bound and the supply are those of
`tvDist_physAdaptLawIn_suppliedRho_le`. Branch `b` has final bases `basb b`, frame maps `Γb b`
preserving the stabilizer with gate actions `M b` of the read-out, and supplied logical density
matrices `σ b c` at the pairs `c ∈ Mg`; the set `Mg`, the towers and the states of the other
pairs are the same in every branch. The branch `sel r` is chosen on every record `r`, the rule
`χ` on the read-outs of the controllers of the branches (`Phys.Spec.branchCtrl`) fixes it
(`hχ`), and the law with these branches is normalized on every sample (`hnorm`). Then the
intermediate law `Phys.Spec.physAdaptLawG` on the delivered states `Pr.suppliedRho Mg (σ b)` is
within `ε` in total variation of the law whose probability of the read-outs `o` is the signed
pushforward of the coefficients of the tensor product of the delivered states of the branch
`χ o` along its carried frames `Phys.Spec.pairFrameOut` and its shifted logical run
`Phys.Spec.pairLogicalOut`, each final read-out reduced to the component of the final basis of its
block in that branch; that law is a probability law. -/
theorem tvDist_physAdaptLawG_suppliedRho_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε) (hε : ε < 1)
    (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    (M : β → Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Γb b j v) = M b j ((logRead H).prod (logReadZ H) v))
    {χ : (Fin Nt → LogX H × LogZ H) × (fin → LogX H × LogZ H) → β}
    {sel : ((Pr.physSpec hs.1 d).Lab → Bool) → β}
    (hχ : IsRuleFix ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B) (ssfDecS₁ H)
      ((logRead H).prod (logReadZ H)) fin basb Γb) χ sel)
    (Mg : Finset (Fin (Nt + Ni)))
    (σ : β → Fin (Nt + Ni) →
      Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
        (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (hσ : ∀ b, ∀ c ∈ Mg, MTower.IsDensity (σ b c))
    (w : Finset Pr.Loc → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) (hq : Pr.MagicSupply Mg w κP)
    (hnorm : ∀ ω : JointSampleOf Pr.jointTowers Pr.Cells (Pr.Cells → Fault),
      ∑ o, (Pr.physSpec hs.1 d).adaptLawG ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B)
          (ssfDecS₁ H) ((logRead H).prod (logReadZ H)) fin basb Γb) basb sel
        (fun b => outExt (Pr.physSpec hs.1 d).pairIn (conjSigma
          ((Pr.physSpec hs.1 d).towerRes (fun k => (Pr.prep k).X) (fun _ => Pr.level) ω.1.1
            ω.1.2.2 ω.2) (Pr.suppliedRho Mg (σ b))))
        (fun l => (Pr.physSpec hs.1 d).faultOf ((Pr.physSpec hs.1 d).cellFault
          (fun k => (Pr.prep k).X) (fun _ => Pr.level) ω.1.1 ω.1.2.1) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg (σ (χ o)))) (fun x z =>
      (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
          (bitPairVec x z) k,
        fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
          ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physAdaptLawG (ssfDecS H B) (ssfDecS₁ H)
        ((logRead H).prod (logReadZ H)) fin basb Γb sel (fun k => (Pr.prep k).X)
        (fun _ => Pr.level) (fun b => Pr.suppliedRho Mg (σ b))
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg (σ (χ o)))) (fun x z =>
        (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
              TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ≤ ε := by
  have hd : (Pr.physSpec hs.1 d).DataLive :=
    (Pr.physSpec hs.1 d).dataLive_of_schedOcc fun k => (hs.2.1 k).1
  have hL : (Pr.physSpec hs.1 d).LinkLive :=
    (Pr.physSpec hs.1 d).linkLive_of_schedOcc hs.2.2
  -- The residual subspace of a pair: the stabilizers of the code on both blocks at a supplied
  -- pair, the residual subspace of its preparation otherwise.
  let Sp : Fin (Nt + Ni) → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
    fun c => if c ∈ Mg then pairCodeStab H else (Pr.prep c).Sp
  have hSp : ∀ c, ∀ v ∈ Sp c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := fun c => by
    simp only [Sp]
    split_ifs
    · exact fun _ hv => halves_of_mem_pairCodeStab hv
    · exact (hsyn _).halves
  have hSp0 : ∀ c, (∀ v : Symp (Pr.prep c).X.circ.Q F2, Symp.x v = 0 →
        pairSymp (Symp.comap (Pr.prep c).X.out ((Pr.prep c).X.circ.frag.outFrame v 0)) ∈ Sp c) ∨
      ∀ ω : JointSampleOf Pr.jointTowers Pr.Cells (Pr.Cells → Fault),
        jointWeight (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
          (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)) ω ≠ 0 →
          SmallSetFlip.IsSupportedMod (Sp c)
            (towerAnc (fun k => (Pr.prep k).X) (fun _ => Pr.level) ω c)
            (pairRegion (towerReg (fun k => (Pr.prep k).X) (fun _ => Pr.level) ω c)) :=
    fun c => by
      simp only [Sp]
      split_ifs with hc
      · exact Or.inr fun ω hω => hq.supported ω hω c hc
      · exact Or.inl (Pr.prep c).h0
  have hsupp : ∀ b c x z, ppCoef (Pr.suppliedRho Mg (σ b) c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 := by
    intro b c
    rw [suppliedRho]
    split_ifs with hc
    · exact fun x z hxz => halves_of_ppCoef_netRho_ne_zero _ hxz
    · exact (hsyn _).2
  refine (Pr.physSpec hs.1 d).tvDist_physAdaptLawG_le (h _ (by omega)) (by norm_num) hε rfl rfl hd
    hL (Pr.pairSynFree_physSpec hs.1 d hsyn) (ssfDecS H B) (ssfDecS_spec B)
    (ssfDecS₁ H) ssfDecS₁_spec
    (Pr.card_effXE_le hD hcn hrn hs.1 d) (Pr.card_effZE_le hD hcn hrn hs.1 d)
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effXE_le hs.1 d e))
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effZE_le hs.1 d e))
    basb Γb hΓS hΓ0 (logRead H) (logReadZ H)
    (fun s hs => Prod.ext (logRead_stab s hs) (logReadZ_stab s hs))
    (fun _ hv => logRead_eq_zero_of_x hv) (fun _ hv => logReadZ_eq_zero_of_z hv)
    TeleChain.linkXZ (TeleChain.prod_linkSymp _ _ (fun _ hv => logRead_eq_zero_of_x hv)
      (fun _ hv => logReadZ_eq_zero_of_z hv)) M hM fin
    (fun m hm => ⟨(hfin m hm).1, (Pr.physSpec hs.1 d).endLive_of_schedOcc (Nat.mul_add _ _ _) hNt
      (hfin m hm).2⟩) hχ
    (fun c => (Pr.prep c).X) (fun c => (Pr.prep c).isTowerPrep) (fun b => Pr.suppliedRho Mg (σ b))
    (fun b => Pr.isDensity_suppliedRho (hσ b)) (fun k => Sp (Fin.castAdd Ni k)) (fun k => hSp _)
    (fun j => Sp (Fin.natAdd Nt j)) (fun j => hSp _) hsupp
    _ (Pr.isLocalStochastic_protocolLoc hw) _ (fun Ψ x => hκ0 _ x) (fun Ψ => hκ1 _)
    (fun k => hSp0 _) (fun j => hSp0 _) ?_ hnorm
  intro ω hω hg b c
  have h1 := (hg (Γb b) (hΓS b)).1 c
  rw [Fin.append_castAdd_natAdd] at h1 ⊢
  simp only [Sp] at h1 ⊢
  rw [suppliedRho]
  split_ifs at h1 ⊢ with hc
  · exact mem_stateStab_netRho_of_mem_pairCodeStab _ h1
  · exact (Pr.prep _).fix _ h1

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Relation SingleShot in
/-- **The physical circuit of a protocol on supplied states at some pairs, with adaptive final
bases, is close to the signed logical law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7,
with the states of the pairs `c ∈ Mg`, gate pairs or initial pairs, supplied, and §6, l.441, with
the final bases chosen from earlier read-outs). Let the tower bound of the protocol hold at rate `p`
and target `ε < 1`, every bit and check of `H` having degree at most `D ≥ 1`, and let the schedule
be well formed with at least one gate and the preparations without syndrome. Let the pair states be
the delivered states `Pr.suppliedRho Mg σ`, with density matrices `σ c` of the logical qubits of the
supplied pairs, and let the residual error of the tower of every supplied pair be supported, up to
the stabilizers of the code on both blocks, in the bad region of that tower on every sample of
positive weight (`MagicSupply`). Let the final basis of every block be chosen by a rule `χ` on the
controller's read-outs, causal for the ranks `rk` (`Phys.CausalRead`). Then the intermediate law
`Phys.Spec.physAdaptLawIn` of the physical circuit on the delivered states, with the controller of
the protocol and the final bases chosen by `χ`, is within `ε` in total variation of the law whose
probability of the read-outs `o` is the signed pushforward of the phase-point coefficients of the
tensor product of the delivered states along the shifted logical run of the read-outs
(`Phys.Spec.pairLogicalOut`), each final read-out reduced to the component of the basis `χ o` of its
block; that law is a probability law. With the constant rule of the final bases of `d` this is the
law `Phys.Spec.physLawIn` (`Phys.Spec.physAdaptLawIn_const`). The ordinary pairs are handled as in
`physBoundIn_of_towerBound`; a supplied pair has the stabilizers of the code on both blocks as
residual subspace, which fix the encoding of `σ c` (`mem_stateStab_netRho_of_mem_pairCodeStab`), and
the encoding of `σ c` has halves of zero syndrome on its support
(`halves_of_ppCoef_netRho_ne_zero`). This holds at a gate pair as at an initial pair: the general
bound treats the residual subspaces of both kinds of pairs alike. This is the marginal of the
final read-outs of `tvDist_physAdaptLawG_suppliedRho_le` whose branches are the final bases chosen
by the rule (`Phys.Spec.adaptFinal`). -/
theorem tvDist_physAdaptLawIn_suppliedRho_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε) (hε : ε < 1)
    (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    {χ : (fin → LogX H × LogZ H) → Fin B → Bool} {rk : Fin B → ℕ} (hχ : CausalRead χ rk)
    (M : Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Pr.frame j v) = M j ((logRead H).prod (logReadZ H) v))
    (Mg : Finset (Fin (Nt + Ni)))
    (σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (hσ : ∀ c ∈ Mg, MTower.IsDensity (σ c))
    (w : Finset Pr.Loc → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) (hq : Pr.MagicSupply Mg w κP) :
    IsProbDist (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg σ)) (fun x z =>
      fun m : fin => LogicalCSS.selPair (χ o m.val.2)
        ((Pr.physSpec hs.1 d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
          TeleChain.linkXZ M (bitPairVec x z) m.val.2)) o) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physAdaptLawIn (ssfDecS H B) (ssfDecS₁ H) Pr.frame
        ((logRead H).prod (logReadZ H)) fin χ (fun k => (Pr.prep k).X) (fun _ => Pr.level)
        (Pr.suppliedRho Mg σ)
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg σ)) (fun x z =>
        fun m : fin => LogicalCSS.selPair (χ o m.val.2)
          ((Pr.physSpec hs.1 d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
            TeleChain.linkXZ M (bitPairVec x z) m.val.2)) o) ≤ ε :=
  (Pr.physSpec hs.1 d).tvDist_physAdaptLawIn_le_of_physAdaptLawG (ssfDecS H B) (ssfDecS₁ H)
    Pr.frame ((logRead H).prod (logReadZ H)) TeleChain.linkXZ M fin χ (fun k => (Pr.prep k).X)
    (fun _ => Pr.level) (Pr.suppliedRho Mg σ) _ _
    (Pr.tvDist_physAdaptLawG_suppliedRho_le hD hcn hrn h hε hs hNt hsyn d fin hfin id
      (fun _ => Pr.frame) (fun _ => Pr.frame_mem) (fun _ => Pr.frame_check) (fun _ => M)
      (fun _ => hM) (χ := fun o => χ o.2)
      ((Pr.physSpec hs.1 d).isRuleFix_adaptFinal (ssfDecS H B) (ssfDecS₁ H) Pr.frame
        ((logRead H).prod (logReadZ H)) fin hχ) Mg (fun _ => σ) (fun _ => hσ) w hw κP hκ0 hκ1 hq
      fun _ => (Pr.physSpec hs.1 d).sum_adaptLawG_adaptFinal (ssfDecS H B) (ssfDecS₁ H) Pr.frame
        _ fin hχ (isDensity_outExt _ (isDensity_conjSigma _ (Pr.isDensity_suppliedRho hσ))) _)

end CSSProtocol

end SingleShotCSS
