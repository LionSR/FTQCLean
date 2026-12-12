/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordCompile

/-!
# Supplied logical states at the initial pairs

Gottesman (`arXiv:1310.2984v3`, §6, lines 441–449) teleports every logical gate `U` through an
encoded ancilla `(I ⊗ U)|Φ̄⟩`; for a non-Clifford `U` this ancilla is a magic state, not a
stabilizer state (line 447), and the `π/8` gate needs a further Clifford correction chosen by the
teleportation outcome (lines 573–583). This file feeds logical states that need not be stabilizer
states to the protocol of a compiled logical Clifford circuit, at a chosen set `Mg` of its initial
pairs, and proves the bound of Theorem 1 for the resulting law.

The delivered pair states (`SingleShotCSS.CSSProtocol.suppliedRho`) are the states of the
protocol, except at the pairs `j ∈ Mg`, which carry the encoding `cssPairInRho (σ j)` of an
arbitrary logical density matrix `σ j` of their two blocks. The law of the physical circuit is the
intermediate law `Phys.Spec.physLawIn` on these states: the engine runs on the delivered states,
each conjugated by the residual error of the tower of its pair.

The supply hypothesis (`SingleShotCSS.CSSProtocol.MagicSupply`) is that the fault-set law gives no
weight to fault sets meeting the towers of the pairs of `Mg`. The bound
`Phys.Spec.tvDist_physLawIn_le` asks that on good samples of positive weight the error of every
tower plus its representative on the bad region fix the state of its pair. That element is some
member of the residual subspace of the pair, which receives the `Z`-type input errors of the
preparation and so, for the preparations of the protocol, contains the logical operators fixing
the scaffold state, such as a logical `X` on a logical `|+⟩`. A single tower fault can leave
such an operator on a good sample, and it does not fix a magic state. A preparation without
locations does not avoid this: its Steane tower still has locations, and the residual subspace
of a preparation of `|0⟩` contains single-qubit `Z` operators, which do not fix an encoded state.
Under the supply hypothesis the tower of a supplied pair has an empty fault path, hence no error
and an empty bad region (`SingleShotCirc.towerAnc_add_supportedRep_eq_zero`), and the condition
holds.

## Main statements

* `SingleShotCirc.towerAnc_add_supportedRep_eq_zero`: a tower whose fault path is empty leaves no
  error, and its representative on its bad region vanishes.
* `FTQCLean.Tower.isDensity_cssPairInRho`: the encoding of a logical density matrix of a pair is
  a density matrix.
* `SingleShotCSS.CSSProtocol.tvDist_physLawIn_suppliedRho_le`: under the tower bound and the
  supply hypothesis, the physical circuit on the delivered states is within `ε` of the signed
  logical law of the delivered states.
* `SingleShotCSSFamily.exists_protocol_of_cliffordCircuit_of_magicSupply`: for the protocol of a
  logical Clifford circuit with supplied logical states `σ j` at the initial pairs `j ∈ Mg`, the
  law of the read-out of the data blocks is within `ε` of the Born law `cliffLawOn` of the circuit
  on the tensor product of `σ j` at the pairs of `Mg` and of the logical `|0⟩`/`|+⟩` product
  states at the other pairs.

**Scope restriction:** the supplied states are assumed, not produced. The hypothesis
`MagicSupply` assumes that each supplied state `σ j` arrives exactly, encoded by the two networks
of its pair, at the output of the tower of its pair, and that the fault-set law gives weight `0` to
every fault set containing a location of those towers; the supplied states then carry no residual
error. In Gottesman (`arXiv:1310.2984v3`, §6, lines 447–449 and 573–583) the magic ancilla is
made by a noisy concatenated-code preparation unencoded level by level, which leaves local
stochastic errors on it; that production, like magic-state distillation, is not formalised here.
The towers of the supplied pairs are still counted in the space and location bounds. The logical
circuit is a Clifford circuit with one fixed read-out basis per data block: the adaptive
correction needed by a teleported non-Clifford gate is not covered. The restrictions of
`FTQCLean/FT/HGPSingleShotCliffordCompile.lean` otherwise apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

/-! ### Without faults the bad region of an unencoding gadget is empty -/

namespace FTQCLean.Tower.Gadgets.Unenc

variable {G : Gadgets} (t : ℕ) (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]
  (X : OutCirc Out O)

/-- Every member of the bad family of an output qubit is nonempty. -/
theorem nonempty_of_mem_regFam : ∀ (n : ℕ) (o : O), ∀ f ∈ U.regFam t X n o, f.Nonempty
  | 0, _, f, hf => by simp [regFam] at hf
  | n + 1, o, f, hf => by
    rcases mem_union.1 hf with hf | hf
    · obtain ⟨f₀, hf₀, hh⟩ := mem_biUnion.1 hf
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hh
      obtain ⟨i, hi⟩ := nonempty_of_mem_regFam n o f₀ hf₀
      obtain ⟨g, hg, hgc⟩ := mem_image.1 (mem_pi.1 (mem_filter.1 hc).1 i hi)
      obtain ⟨y, hy⟩ : (c i hi).Nonempty := Finset.card_pos.1 <|
        ((congrArg Finset.card hgc).symm.trans ((Finset.card_map _).trans
          (mem_powersetCard.1 hg).2)).symm ▸ Nat.succ_pos t
      exact ⟨y, mem_biUnion.2 ⟨⟨i, hi⟩, mem_attach _ _, hy⟩⟩
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hf
      exact singleton_nonempty _

/-- **Without faults the bad region of the unencoding gadget is empty.** -/
theorem region_unencodeGadget_empty (n : ℕ) : (U.unencodeGadget t X n).region ∅ = ∅ :=
  eq_empty_of_forall_notMem fun o ho => (mem_filter.1 ho).2 fun f hf hsub => by
    obtain ⟨x, hx⟩ := U.nonempty_of_mem_regFam t X n o f hf
    exact notMem_empty x (hsub hx)

end FTQCLean.Tower.Gadgets.Unenc

/-! ### A tower without faults leaves no error -/

namespace SingleShotCirc

open CircuitMemory ConstantOverheadJointNoise FTQCLean.Tower FTQCLean.Tower.Steane

variable {Out P : Type} [Fintype P] [DecidableEq P] {N : ℕ} {α C : Type*}

/-- **A tower without faults leaves no error**: if the fault path of a sample contains no location
of the tower `k`, its error plus its representative modulo any subspace on its (empty) bad region
vanishes. -/
theorem towerAnc_add_supportedRep_eq_zero {X : Fin N → OutCirc Out (P ⊕ P)} {n : Fin N → ℕ}
    {ω : JointSampleOf (steaneTowers X n) α C} {k : Fin N}
    (hk : ∀ l, (Sum.inr ⟨k, l⟩ : JointLoc (steaneTowers X n) α) ∉ ω.1.1)
    (S : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)) :
    towerAnc X n ω k + supportedRep S (towerAnc X n ω k) (pairRegion (towerReg X n ω k)) = 0 := by
  have hp : towerPath ω.1.1 k = ∅ :=
    eq_empty_of_forall_notMem fun l hl => hk l (mem_towerPath.1 hl)
  have hF : towerFault ω.1.1 ω.1.2.2 k = 0 := funext fun l => by simp [towerFault, hp]
  have hA : towerAnc X n ω k = 0 := by
    rw [towerAnc, hF, OutCirc.residual, Frag.outFrame_zero_zero, Frag.flip_zero, add_zero,
      map_zero, zero_add, ZModModule.add_self, map_zero]
  have hR : towerReg X n ω k = ∅ := by
    rw [towerReg, hp, Gadgets.Unenc.region_unencodeGadget_empty]
  rw [hA, hR, zero_add]
  funext q
  by_contra h
  have hq := supportedRep_ne_zero h
  simp [pairRegion, sympRegion] at hq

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

/-! ### The intermediate law on density matrices is a probability law -/

namespace SingleShotBlocks.Phys.Spec

open CSSInput CSSTower ComposableFT ConstantOverheadJointNoise FTQCLean.Tower SingleShotCirc

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Q ⊕ Q)) (n : Fin (Nt + Ni) → ℕ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law on density matrices is a probability law**, for a fault-set law `w`
local stochastic of some rate and a kernel `κP` of probability laws: it is a mixture of the
Born laws of the engine on the residual-conjugated pair states (`isProbDist_physLawIn_inner`). -/
theorem isProbDist_physLawIn {Out : Type} [DecidableEq Out] [Fintype Out]
    (rdo : (E.Lab → Bool) → Out) {ρ : Fin (Nt + Ni) → Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ}
    (hρ : ∀ c, MTower.IsDensity (ρ c)) {p : ℝ}
    {w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    IsProbDist (E.physLawIn X n rdo ρ w κP) :=
  isProbDist_mixture ⟨jointWeight_nonneg hw hκ0, sum_jointWeight hw hκ1⟩ fun _ =>
    E.isProbDist_physLawIn_inner _ _ _ _ hρ _ _ _ _

end SingleShotBlocks.Phys.Spec

/-! ### The tensor product of states of the pairs is a state -/

namespace CliffordWord

open CSSInput
open scoped ComplexOrder

variable {Np : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The tensor product of states of the pairs is a state**: if every `σin j` is a density
matrix, so is `pairTensor σin`. -/
theorem isDensity_pairTensor {σin : Fin Np → Matrix (K ⊕ K → F2) (K ⊕ K → F2) ℂ}
    (h : ∀ j, MTower.IsDensity (σin j)) : MTower.IsDensity (pairTensor σin) where
  psd := (posSemidef_submatrix_equiv _).2 (isDensity_sigmaTensor h).psd
  trace_eq := by
    rw [pairTensor, ← (isDensity_sigmaTensor h).trace_eq]
    exact Equiv.sum_comp _ fun u => sigmaTensor (B := fun _ : Fin Np => K ⊕ K) σin u u

end CliffordWord

/-! ### Supplied states at the initial pairs -/

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc CSSInput

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The delivered pair states**: the states `(Pr.prep c).ρ` of the protocol, except at the
initial pairs `j ∈ M`, which receive the encoding `cssPairInRho (σ j)` of a supplied logical
state `σ j` of their two blocks. -/
noncomputable def suppliedRho (M : Finset (Fin Ni))
    (σ : Fin Ni → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ) :
    Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  Fin.append (fun k => (Pr.prep (Fin.castAdd Ni k)).ρ) fun j =>
    if j ∈ M then cssPairInRho (hgpEngineCode H) (σ j) else (Pr.prep (Fin.natAdd Nt j)).ρ

/-- **The supply hypothesis**: the fault-set law `w` on the counted locations gives weight `0` to
every fault set that contains a location of the tower of a supplied initial pair `j ∈ M`. The
supplied states are thus delivered at the outputs of those towers without residual error. -/
structure MagicSupply (M : Finset (Fin Ni)) (w : Finset Pr.Loc → ℝ) : Prop where
  quiet : ∀ Φ : Finset (JointLoc Pr.jointTowers Pr.Cells),
    w (Pr.protocolLocEquiv.finsetCongr Φ) ≠ 0 → ∀ j ∈ M, ∀ l,
      (Sum.inr ⟨Fin.natAdd Nt j, l⟩ : JointLoc Pr.jointTowers Pr.Cells) ∉ Φ

/-- The delivered states are density matrices when the supplied logical states are. -/
theorem isDensity_suppliedRho {M : Finset (Fin Ni)}
    {σ : Fin Ni → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ}
    (hσ : ∀ j ∈ M, MTower.IsDensity (σ j)) (c : Fin (Nt + Ni)) :
    MTower.IsDensity (Pr.suppliedRho M σ c) := by
  induction c using Fin.addCases with
  | left k => rw [suppliedRho, Fin.append_left]; exact (Pr.prep _).isDensity
  | right j =>
    rw [suppliedRho, Fin.append_right]
    split_ifs with hj
    · exact isDensity_cssPairInRho _ (hσ j hj)
    · exact (Pr.prep _).isDensity

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Relation SingleShot in
/-- **The physical circuit of a protocol on supplied states at some initial pairs is close to the
signed logical law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, with the states of the
initial pairs `j ∈ M` supplied). Let the tower bound of the protocol hold at rate `p` and target
`ε < 1`, every bit and check of `H` having degree at most `D ≥ 1`, and let the schedule be well
formed with at least one gate and the preparations without syndrome. Let the pair states be the
delivered states `Pr.suppliedRho M σ`, with density matrices `σ j` of the logical qubits of the
supplied pairs, and let the fault-set law `w` give no weight to faults in the towers of the
supplied pairs (`MagicSupply`). Then the intermediate law `Phys.Spec.physLawIn` of the physical
circuit on the delivered states, with the controller of the protocol, is within `ε` in total
variation of the signed pushforward of the phase-point coefficients of the tensor product of the
delivered states along the shifted logical run of the read-outs (`Phys.Spec.pairLogicalOut`),
and that signed pushforward is a probability law. The ordinary pairs are handled as in
`physBoundIn_of_towerBound`; on a supplied pair the tower leaves no error
(`towerAnc_add_supportedRep_eq_zero`), and the encoding of `σ j` has halves of zero syndrome on
its support (`halves_of_ppCoef_netRho_ne_zero`). -/
theorem tvDist_physLawIn_suppliedRho_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε) (hε : ε < 1)
    (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    (M : Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Pr.frame j v) = M j ((logRead H).prod (logReadZ H) v))
    (Mg : Finset (Fin Ni))
    (σ : Fin Ni → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (hσ : ∀ j ∈ Mg, MTower.IsDensity (σ j))
    (w : Finset Pr.Loc → ℝ) (hw : IsLocalStochastic w (fun _ => p)) (hq : Pr.MagicSupply Mg w)
    (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    IsProbDist (ppPush (sigmaTensor (Pr.suppliedRho Mg σ)) fun x z =>
      fun m : fin => LogicalCSS.selPair ((Pr.physSpec hs.1 d).finalBasis m.1.2)
        ((Pr.physSpec hs.1 d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
          TeleChain.linkXZ M (bitPairVec x z) m.1.2)) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physLawIn (fun k => (Pr.prep k).X) (fun _ => Pr.level)
        ((Pr.physSpec hs.1 d).ctrl (ssfDecS H B) (ssfDecS₁ H) Pr.frame
          ((logRead H).prod (logReadZ H)) fin) (Pr.suppliedRho Mg σ)
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (ppPush (sigmaTensor (Pr.suppliedRho Mg σ)) fun x z =>
        fun m : fin => LogicalCSS.selPair ((Pr.physSpec hs.1 d).finalBasis m.1.2)
          ((Pr.physSpec hs.1 d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
            TeleChain.linkXZ M (bitPairVec x z) m.1.2)) ≤ ε := by
  have hd : (Pr.physSpec hs.1 d).DataLive :=
    (Pr.physSpec hs.1 d).dataLive_of_schedOcc fun k => (hs.2.1 k).1
  have hL : (Pr.physSpec hs.1 d).LinkLive :=
    (Pr.physSpec hs.1 d).linkLive_of_schedOcc hs.2.2
  have hsupp : ∀ c x z, ppCoef (Pr.suppliedRho Mg σ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 := by
    intro c
    induction c using Fin.addCases with
    | left k => rw [suppliedRho, Fin.append_left]; exact (hsyn _).2
    | right j =>
      rw [suppliedRho, Fin.append_right]
      split_ifs with hj
      · exact fun x z hxz => halves_of_ppCoef_netRho_ne_zero _ hxz
      · exact (hsyn _).2
  refine (Pr.physSpec hs.1 d).tvDist_physLawIn_le h (by norm_num) hε rfl rfl hd hL
    (Pr.pairSynFree_physSpec hs.1 d hsyn) (ssfDecS H B) (ssfDecS_spec B)
    (ssfDecS₁ H) ssfDecS₁_spec
    (Pr.card_effXE_le hD hcn hrn hs.1 d) (Pr.card_effZE_le hD hcn hrn hs.1 d)
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effXE_le hs.1 d e))
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effZE_le hs.1 d e))
    Pr.frame Pr.frame_mem Pr.frame_check (logRead H) (logReadZ H)
    (fun s hs => Prod.ext (logRead_stab s hs) (logReadZ_stab s hs))
    (fun _ hv => logRead_eq_zero_of_x hv) (fun _ hv => logReadZ_eq_zero_of_z hv)
    TeleChain.linkXZ (TeleChain.prod_linkSymp _ _ (fun _ hv => logRead_eq_zero_of_x hv)
      (fun _ hv => logReadZ_eq_zero_of_z hv)) M hM fin
    (fun m hm => ⟨(hfin m hm).1, (Pr.physSpec hs.1 d).endLive_of_schedOcc (Nat.mul_add _ _ _) hNt
      (hfin m hm).2⟩)
    (fun c => (Pr.prep c).X) (fun c => (Pr.prep c).isTowerPrep) (Pr.suppliedRho Mg σ)
    (Pr.isDensity_suppliedRho hσ)
    (fun k => (Pr.prep (Fin.castAdd Ni k)).Sp) (fun k => (hsyn _).halves)
    (fun k => (Pr.prep (Fin.castAdd Ni k)).h0)
    (fun j => (Pr.prep (Fin.natAdd Nt j)).Sp) (fun j => (hsyn _).halves)
    (fun j => (Pr.prep (Fin.natAdd Nt j)).h0) hsupp
    _ (Pr.isLocalStochastic_protocolLoc hw) _ (fun Ψ x => hκ0 _ x) (fun Ψ => hκ1 _) ?_
  intro ω hω hg c
  have hw0 : w (Pr.protocolLocEquiv.finsetCongr ω.1.1) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hω)
  induction c using Fin.addCases with
  | left k =>
    have h1 := hg.1 (Fin.castAdd Ni k)
    simp only [Fin.append_left] at h1 ⊢
    rw [suppliedRho, Fin.append_left]
    exact (Pr.prep _).fix _ h1
  | right j =>
    have h1 := hg.1 (Fin.natAdd Nt j)
    simp only [Fin.append_right] at h1 ⊢
    rw [suppliedRho, Fin.append_right]
    split_ifs with hj
    · rw [towerAnc_add_supportedRep_eq_zero (hq.quiet _ hw0 j hj), map_zero]
      exact zero_mem _
    · exact (Pr.prep _).fix _ h1

end CSSProtocol

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks SingleShotBlocks.Phys HGPSSF FTQCLean FTQCLean.Tower
  CliffordWord ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CSSInput

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford circuits on supplied logical states, with constant space
overhead** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154, for logical Clifford
circuits; gates teleported through encoded ancillas as in §6, lines 441–449; logical states that
need not be stabilizer states supplied at some initial pairs, as magic states are in §6).

In words: the stagger period `s`, threshold `pT`, constants and code member of
`exists_protocol_of_cliffordCircuit`, and for every `Np`, input pattern `inp` and circuit `Cl`
within the tower budget, the protocol `cliffCircuitProtocol` with the structural properties
listed there, satisfy in addition: at every rate `p ≤ pT`, for every choice `d` of the data of
the physical circuit, every fault-set law `w` local stochastic of rate `p`, every set `Mg` of
initial pairs, every family `σ` of density matrices of the logical qubits of the two blocks of
the pairs `j ∈ Mg`, under the supply hypothesis `MagicSupply Mg w` (no weight on faults in the
towers of the pairs of `Mg`), and every adversary's kernel `κP`: the law of the controller's
read-outs of the data blocks at the end, read by `CliffCompile.readFin`, of the physical circuit
on the delivered states `suppliedRho Mg σ` (the encodings of `σ j` at the pairs `j ∈ Mg`, the
prepared CSS input states elsewhere) is within `ε` in total variation of the Born law
`cliffLawOn` of `Cl` on the tensor product of the logical states of the pairs: `σ j` at the pairs
`j ∈ Mg`, the logical `|0⟩`/`|+⟩` product of `inp` at the other pairs, data block `i` measured
in the final basis of its block.
The scope restriction of the module docstring applies. -/
theorem exists_protocol_of_cliffordCircuit_of_magicSupply (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Cl : List (CliffStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Cl.length + 2 + Np ≤ W ^ βt →
          IsWellScheduled (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
              inp Cl).tele
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Cl).link
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Cl).init₁
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
              Cl).init₂ ∧
          (∀ c, ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
            Cl).prep c).SynFree) ∧
          Nonempty (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
            Cl).PhysData ∧
          (∀ x ∈ CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt
              W m B hNp hB inp Cl).rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (compileCliff (by omega) Cl))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (compileCliff (by omega) Cl).length) x.2 = 1) ∧
          (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Cl).Guarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ 13) (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε ∧
          ∀ p, p ≤ pT →
          ∀ (d : (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
              Cl).PhysData)
            (w : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
              inp Cl).Loc → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (Mg : Finset (Fin Np))
            (σ : Fin Np → Matrix
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2)
              (cssLogPiv (hgpEngineCode (F.H m)) ⊕ cssLogPiv (hgpEngineCode (F.H m)) → F2) ℂ),
            (∀ j ∈ Mg, MTower.IsDensity (σ j)) →
            (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
              Cl).MagicSupply Mg w →
          ∀ (κP : Finset (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB
              inp Cl).Loc →
            ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
              Cl).Cells → Fault) ×
              TowerChoice (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp
                hB inp Cl).jointTowers → ℝ),
            (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
            tvDist
              (pushforward (CliffCompile.readFin hB (F.cliffCircuitProtocol s hs
                  (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp Cl).rounds)
                (((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
                    Cl).physSpec (CnotCompile.injective_init hB) d).physLawIn
                  (fun k => ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp
                    hB inp Cl).prep k).X)
                  (fun _ => (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp
                    hB inp Cl).level)
                  (((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
                      Cl).physSpec (CnotCompile.injective_init hB) d).ctrl (ssfDecS (F.H m) B)
                    (ssfDecS₁ (F.H m))
                    (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
                      Cl).frame
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2)
                      βt W m B hNp hB inp Cl).rounds))
                  ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
                    Cl).suppliedRho Mg σ)
                  (fun Φ => w ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B
                    hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))
                  (fun Φ => κP ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B
                    hNp hB inp Cl).protocolLocEquiv.finsetCongr Φ))))
              (cliffLawOn (pairTensor fun j =>
                  if j ∈ Mg then σ j else cssRho (pairInCode inp j))
                (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Cl) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordCircuit hη βt
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', W₀, h2⟩ := h ε hε
  refine ⟨C, C', W₀, fun W hW => ?_⟩
  obtain ⟨m, B, hk, hBN, hB4, h3⟩ := h2 W hW
  refine ⟨m, B, hk, hBN, hB4, fun Np hNp hB inp Cl hbud => ?_⟩
  obtain ⟨hsch, hsyn, hd, hocc, g, -⟩ := h3 Np hNp hB inp Cl hbud
  refine ⟨hsch, hsyn, hd, hocc, g, fun p hp d w hw Mg σ hσ hq κP hκ0 hκ1 => ?_⟩
  have hBd : 0 < 2 * Np := by omega
  have hprep : (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
      Cl).prep = CSSProtocol.cliffPrep
      (fun k => EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k))
      (hgs_compileCliff F m hBd Cl) (CliffCompile.initCode inp) := rfl
  have hσd : ∀ j, MTower.IsDensity (if j ∈ Mg then σ j else cssRho (pairInCode inp j)) :=
    fun j => by
      split_ifs with hj
      · exact hσ j hj
      · exact isDensity_cssRho _
  by_cases hε1 : ε < 1
  · have hb := ((F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B hNp hB inp
      Cl).tvDist_physLawIn_suppliedRho_le F.one_le_deg (F.card_cn_le m)
      (F.card_rn_le m) (g.towerBound p hp) hε1 hsch (budget_compileCliff hBd Cl Np).2 hsyn d
      (CnotCompile.finData hB (F.cliffCircuitProtocol s hs (2 * (D + D + D - 1) + 2) βt W m B
        hNp hB inp Cl).rounds) (CliffCompile.finData_occ hB _ _)
      (fun k => cliffLogAct (F.H m) (EncGate.encOfCirc (outPairGate (compileCliff hBd Cl) k)))
      (fun _ _ hv => logRead_prod_cssCliffFrame _ hv) Mg σ hσ w hw hq κP hκ0 hκ1).2
    rw [← CliffCompile.pushforward_readFin_cliffProtocolOn hB hBd Cl _ _ _ (fun k => ?_)
      (fun j => ?_) rfl rfl rfl rfl rfl (CnotCompile.injective_init hB) d]
    · exact (tvDist_pushforward_le _ _ _).trans hb
    · rw [CSSProtocol.suppliedRho, Fin.append_left, hprep, CSSProtocol.cliffPrep,
        Fin.append_left]
      rfl
    · rw [CSSProtocol.suppliedRho, Fin.append_right]
      split_ifs with hj
      · rfl
      · rw [hprep, CSSProtocol.cliffPrep, Fin.append_right]
        exact (cssRho_pairCode_cssInCode _ _ _).trans (congrArg _ (cssRho_logInPair _ _))
  · refine (tvDist_le_one (isProbDist_pushforward _ ?_)
      (isProbDist_cliffLawOn (isDensity_pairTensor hσd) _ _)).trans (not_lt.1 hε1)
    exact Spec.isProbDist_physLawIn _ _ _ _ (CSSProtocol.isDensity_suppliedRho _ hσ)
      (CSSProtocol.isLocalStochastic_protocolLoc _ hw) (fun Ψ x => hκ0 _ x) fun Ψ => hκ1 _

end SingleShotCSSFamily
