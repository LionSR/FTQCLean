/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysLaw
import FTQCLean.FT.SingleShotPhysEff

/-!
# The physical circuit of the constant-overhead protocol

Gottesman (`arXiv:1310.2984v3`, Theorem 1 and §§5–7) claims that the output distribution of the
fault-tolerant simulation under local stochastic noise is close to the output distribution of the
ideal circuit. `SingleShotBlocks.Phys.Spec.tvDist_physLaw_le` proves this for one physical circuit
of the single-shot engine (`SingleShotBlocks.Phys.Spec`), under the tower-and-extraction bound
`SingleShotCSS.TeleTowerBound` and a long list of hypotheses. This file reads that circuit off a
protocol `SingleShotCSS.CSSProtocol`, proves the hypotheses that follow from the structure of the
protocol, and states the result at the level of the constant-overhead family
(`SingleShotCSSFamily.constant_overhead_protocol_phys`).

## The circuit of a protocol

The physical circuit of a protocol `Pr` (`CSSProtocol.physSpec`) has the chain of teleported
gates, the codes of the pairs, the initial pairs and the slots of `Pr`, the checks of `hgp H H`,
and the data `CSSProtocol.PhysData`: a pivot basis of the code of every pair (the encoding
network) and an extraction slot of `Pr.S₀` steps with the `X` checks first
(`ExtractionSchedule.XFirst`). Every protocol of the family at the slot length
`S₀ = 2 (3 D - 1) + 2` has such data (`SingleShotCSSFamily.constant_overhead_protocol_phys`).

## The noise

The fault-set law of `tvDist_physLaw_le` lives on the joint locations of the `Nt + Ni` towers of
`Pr.code` (ancilla pairs of the gates first) and of the counted cells of the engine and the
read-out. These are the counted locations `Pr.Loc` of the protocol, whose towers run in the order
of the clock (`finAddFlip`), through `CSSProtocol.protocolLocEquiv`; the counts agree exactly
(`CSSProtocol.card_jointLoc_eq_card_loc`). The fault-set law `w` and the adversary's kernel `κP`
of `CSSProtocol.PhysBound` are given on `Pr.Loc` and read along that equivalence. The labels of
the encoding networks, the injection waits and the initial preparations of the physical circuit
carry no counted location; the cells of the engine that host no operation of the circuit are
counted but their faults do not act.

## Main definitions

* `SingleShotCSS.CSSProtocol.PhysData`, `SingleShotCSS.CSSProtocol.physSpec`: the physical
  circuit of a protocol.
* `SingleShotCSS.CSSProtocol.InitSynFree`: the codes of the initial pairs have no syndrome on
  either block.
* `SingleShotCSS.CSSProtocol.PhysBound`: the bound in total variation of the law of the
  controller's read-outs of the physical circuit against the logical Born law, for every local
  stochastic law on the counted locations.
* `SingleShotCSS.CSSProtocol.PhysGuarantee`: `Guarantee` with `PhysBound`.

## Main statements

* `SingleShotCSS.HGPCSSGate.pairSynFree_anc`: the ancilla pair of a logical CSS gate has no
  syndrome on either block.
* `SingleShotCSS.CSSProtocol.pairSynFree_physSpec`, `card_effXE_le`, `card_effZE_le`,
  `mult_effXE_le`, `mult_effZE_le`: the hypotheses of `tvDist_physLaw_le` that follow from the
  protocol, with spreads at most `2 D` and multiplicities at most `S₀`.
* `SingleShotCSS.CSSProtocol.card_jointLoc_eq_card_loc`.
* `SingleShotCSS.CSSProtocol.physBound_of_towerBound`: the tower bound of the protocol with
  spreads `2 D` and multiplicities `S₀` gives `PhysBound`.
* `SingleShotCSSFamily.constant_overhead_protocol_phys`.

**Scope restriction:** compared with Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, the
statements here differ as follows.

* The faults are Pauli faults, and the adversary's kernel depends only on the set of faulty
  locations.
* The ancilla pairs come from ideal encoding networks, and the residual error of each tower is
  injected on the injection waits; the junction between the outputs of the towers and the
  physical pairs is open (`docs/paper-gaps/gottesman_unencoding.tex`).
* Only logical CSS gates (`HGPCSSGate`) are covered, and the logical circuit acts block by block
  through the maps `Me`.
* The gates and the towers run one after the other.
* The syndromes are extracted with bare ancillas, the `X` checks first
  (`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`).
* The final read-out is in the `Z` basis.
* Conditions on the live blocks are hypotheses (`DataLive`, the read-out points live at the end
  and in the logical run).
* The logical state of the initial blocks is a product over the blocks (`Wlog`), and the codes of
  the initial pairs have no syndrome (`InitSynFree`).
* The output pairs of the initial towers wait for round `0` without locations and without noise.
* Classical computation (decoding, frame updates) takes no time step and no location.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix CSSTower ExtractionSchedule SingleShotSpace SingleShotCirc
  ConstantOverheadCircuit SingleShotBlocks SingleShotBlocks.Phys

namespace SingleShotCSS

open HGPSSF CircuitMemory

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- **The ancilla pair of a logical CSS gate has no syndrome on either block** (Gottesman
`arXiv:1310.2984v3`, §6): the `X` words of `G.anc` are annihilated blockwise by the `Z`-type
checks `hgpHX H H`, and the words of its dual blockwise by the `X`-type checks `hgpHZ H H`. -/
theorem HGPCSSGate.pairSynFree_anc (G : HGPCSSGate H) :
    (∀ y ∈ G.anc, hgpHX H H *ᵥ (fun q => y (.inl q)) = 0 ∧
      hgpHX H H *ᵥ (fun q => y (.inr q)) = 0) ∧
    ∀ z ∈ G.anc.dual, hgpHZ H H *ᵥ (fun q => z (.inl q)) = 0 ∧
      hgpHZ H H *ᵥ (fun q => z (.inr q)) = 0 := by
  have hmem : ∀ x, x ∈ graphStab (hgpHZ H H) (hgpEngineCode H).C_Z G.Lz ↔
      hgpHZ H H *ᵥ fstBlock x = 0 ∧ sndBlock x + G.Lz (fstBlock x) ∈ (hgpEngineCode H).C_Z :=
    fun _ => Iff.rfl
  have hdot : ∀ (a b : Qb κ ι → F2) (y : Qb κ ι ⊕ Qb κ ι → F2),
      Sum.elim a b ⬝ᵥ y = a ⬝ᵥ (fun q => y (.inl q)) + b ⬝ᵥ (fun q => y (.inr q)) := by
    intro a b y
    simp [dotProduct, Fintype.sum_sum_type]
  have hf : ∀ a b : Qb κ ι → F2, fstBlock (Sum.elim a b) = a := fun _ _ => rfl
  have hs : ∀ a b : Qb κ ι → F2, sndBlock (Sum.elim a b) = b := fun _ _ => rfl
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · rw [HGPCSSGate.anc, LinearCode.mem_dual] at hy
    have hR : (fun q => y (.inr q)) ∈ (hgpEngineCode H).C_Z.dual := by
      refine LinearCode.mem_dual.2 fun s hs' => ?_
      have h := hy (Sum.elim 0 s) ((hmem _).2 ⟨by rw [hf, mulVec_zero], by
        rw [hf, hs, map_zero, add_zero]; exact hs'⟩)
      rwa [hdot, zero_dotProduct, zero_add] at h
    have hL : (fun q => y (.inl q)) ∈ (hgpEngineCode H).C_Z.dual := by
      refine LinearCode.mem_dual.2 fun s hs' => ?_
      have hLs := G.isFramePair.z_stab s hs'
      have h := hy (Sum.elim s (G.Lz s)) ((hmem _).2 ⟨by
        rw [hf, hgpHZ_mulVec_eq_zero_iff_mem_dual]
        exact (hgpEngineCode H).C_Z_le_C_X_dual hs', by
        rw [hf, hs]; exact (hgpEngineCode H).C_Z.add_mem hLs hLs⟩)
      rwa [hdot, LinearCode.mem_dual.1 hR _ hLs, add_zero] at h
    exact ⟨(hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hL,
      (hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hR⟩
  · rw [HGPCSSGate.anc, LinearCode.dual_dual] at hz
    obtain ⟨h1, h2⟩ := (hmem z).1 hz
    refine ⟨h1, (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 ?_⟩
    have e : (fun q => z (.inr q)) =
        (sndBlock z + G.Lz (fstBlock z)) - G.Lz (fstBlock z) := by
      rw [add_sub_cancel_right]
      rfl
    rw [e]
    exact (hgpEngineCode H).C_X.dual.sub_mem ((hgpEngineCode H).C_Z_le_C_X_dual h2)
      (G.lz_dual _ ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).1 h1))

namespace CSSProtocol

open FTQCLean FTQCLean.Tower ConstantOverheadJointNoise ComposableFT Relation SingleShot

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-! ### The physical circuit of a protocol -/

/-- **The data of the physical circuit of a protocol not fixed by the protocol**: a pivot basis
of the code of every pair, which fixes its encoding network, and an extraction slot of `Pr.S₀`
steps with every `CNOT` of the `Z`-type checks `hgpHX H H` before every `CNOT` of the `X`-type
checks `hgpHZ H H` (`ExtractionSchedule.XFirst`). -/
structure PhysData where
  /-- A pivot basis of the code of each pair. -/
  enc : ∀ c, PivotBasis (Pr.code c)
  /-- The steps of the `CNOT`s of the checks `hgpHX H H` in a slot. -/
  τX : κ × ι → Qb κ ι → Fin Pr.S₀
  /-- The steps of the `CNOT`s of the checks `hgpHZ H H` in a slot. -/
  τZ : ι × κ → Qb κ ι → Fin Pr.S₀
  xFirst : XFirst (hgpHX H H) (hgpHZ H H) τX τZ

/-- The two blocks of an initial pair are distinct when the initial blocks are distinct. -/
theorem init_ne_of_injective (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (j : Fin Ni) : Pr.init₁ j ≠ Pr.init₂ j := fun h =>
  Sum.inl_ne_inr (hinj (a₁ := .inl j) (a₂ := .inr j) h)

/-- **The physical circuit of a protocol** (Gottesman `arXiv:1310.2984v3`, §§3–6): the chain of
teleported gates, the initial pairs and the codes of the pairs of `Pr` (the ancilla pairs of the
gates, then the initial pairs), the checks of `hgp H H`, the `s` slots of `S₀` steps of `Pr`
assigned to the blocks by `modSlot`, and the encoding networks and extraction slot of `d`. The
initial blocks are distinct (`hinj`). -/
def physSpec (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData) :
    Phys.Spec B Pr.rounds Nt Ni (Qb κ ι) (κ × ι) (ι × κ) where
  chain := Pr.chain
  init₁ := Pr.init₁
  init₂ := Pr.init₂
  init_ne := Pr.init_ne_of_injective hinj
  code := Pr.code
  enc := d.enc
  HX := hgpHX H H
  HZ := hgpHZ H H
  s := Pr.s
  S₀ := Pr.S₀
  slot := modSlot Pr.s_pos B
  τX := d.τX
  τZ := d.τZ
  xFirst := d.xFirst

/-- **The codes of the initial pairs have no syndrome on either block**: the `X` words of every
initial code are annihilated blockwise by `hgpHX H H`, the words of its dual blockwise by
`hgpHZ H H` (Gottesman `arXiv:1310.2984v3`, §5: the initial blocks are code blocks). This is the
part of `Phys.Spec.PairSynFree` not implied by the gates (`HGPCSSGate.pairSynFree_anc`). -/
def InitSynFree : Prop :=
  ∀ j, (∀ y ∈ Pr.initCode j, hgpHX H H *ᵥ (fun q => y (.inl q)) = 0 ∧
      hgpHX H H *ᵥ (fun q => y (.inr q)) = 0) ∧
    ∀ z ∈ (Pr.initCode j).dual, hgpHZ H H *ᵥ (fun q => z (.inl q)) = 0 ∧
      hgpHZ H H *ᵥ (fun q => z (.inr q)) = 0

/-- `InitSynFree` holds when every initial pair is the ancilla pair of a logical CSS gate, for
instance the encoded Bell pair of the identity gate. -/
theorem initSynFree_of_eq_anc (G : Fin Ni → HGPCSSGate H)
    (hG : ∀ j, Pr.initCode j = (G j).anc) : Pr.InitSynFree := fun j => by
  rw [hG j]
  exact (G j).pairSynFree_anc

/-- The ancilla pairs of the gates are the first `Nt` pairs of the circuit. -/
theorem physSpec_code_castAdd (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (k : Fin Nt) :
    (Pr.physSpec hinj d).code (Fin.castAdd Ni k) = (Pr.gate k).anc :=
  Fin.append_left (fun k => (Pr.gate k).anc) Pr.initCode k

/-- The initial pairs are the last `Ni` pairs of the circuit. -/
theorem physSpec_code_natAdd (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (j : Fin Ni) :
    (Pr.physSpec hinj d).code (Fin.natAdd Nt j) = Pr.initCode j :=
  Fin.append_right (fun k => (Pr.gate k).anc) Pr.initCode j

/-- **The codes of the pairs of the circuit have no syndrome on either block**, from
`InitSynFree` and `HGPCSSGate.pairSynFree_anc`. -/
theorem pairSynFree_physSpec (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (h : Pr.InitSynFree) : (Pr.physSpec hinj d).PairSynFree := by
  intro c
  induction c using Fin.addCases with
  | left k =>
    rw [Pr.physSpec_code_castAdd hinj d k]
    exact (Pr.gate k).pairSynFree_anc
  | right j =>
    rw [Pr.physSpec_code_natAdd hinj d j]
    exact h j

/-! ### The spreads and multiplicities of the counted cells -/

/-- **The `X` spreads of the counted cells are at most `2 D`** (`PhysEff.card_effX_le`). -/
theorem card_effXE_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s) :
    #((Pr.physSpec hinj d).effXE l) ≤ 2 * D :=
  (PhysEff.card_effX_le d.xFirst (PhysEff.card_row_hgpHZ_le hcn hrn) l).trans
    (le_of_eq (by omega))

/-- **The `Z` spreads of the counted cells are at most `2 D`** (`PhysEff.card_effZ_le`). -/
theorem card_effZE_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s) :
    #((Pr.physSpec hinj d).effZE l) ≤ 2 * D :=
  (PhysEff.card_effZ_le d.xFirst (card_row_hgpHX_le hcn hrn) l).trans (le_of_eq (by omega))

/-- The size of a filter of `univ` does not depend on the instances used to form it. -/
theorem card_filter_univ_congr {α : Type*} (p : α → Prop) (f₁ f₂ : Fintype α)
    (i₁ i₂ : DecidablePred p) :
    #(@filter α p i₁ (@univ α f₁)) = #(@filter α p i₂ (@univ α f₂)) := by
  rw [Subsingleton.elim f₁ f₂, Subsingleton.elim i₁ i₂]

open Classical in
/-- **The `X` multiplicities of the counted cells are at most `S₀`** (`PhysEff.mult_effX_le`,
`Phys.Spec.partner_injective`). -/
theorem mult_effXE_le (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (e : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι))
      ((Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀) Pr.rounds) :
    #(univ.filter fun l => e ∈ (Pr.physSpec hinj d).effXE l) ≤ Pr.S₀ :=
  (card_filter_univ_congr _ _ _ _ _).trans_le
    (PhysEff.mult_effX_le (slot := modSlot Pr.s_pos B) (live := (Pr.physSpec hinj d).live)
      (isTgt := (Pr.physSpec hinj d).isTgt) d.xFirst (Pr.physSpec hinj d).partner_injective e)

open Classical in
/-- **The `Z` multiplicities of the counted cells are at most `S₀`**. -/
theorem mult_effZE_le (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (e : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ))
      ((Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀) Pr.rounds) :
    #(univ.filter fun l => e ∈ (Pr.physSpec hinj d).effZE l) ≤ Pr.S₀ :=
  (card_filter_univ_congr _ _ _ _ _).trans_le
    (PhysEff.mult_effZ_le (slot := modSlot Pr.s_pos B) (live := (Pr.physSpec hinj d).live)
      (isTgt := (Pr.physSpec hinj d).isTgt) d.xFirst (Pr.physSpec hinj d).partner_injective e)

/-! ### The counted locations -/

/-- **The towers of the pairs** in the order of `Pr.code`: the ancilla pairs of the gates, then
the initial pairs. -/
noncomputable abbrev jointTowers : Fin (Nt + Ni) → Circ Unit :=
  steaneTowers (fun k => cssState (Pr.code k)) fun _ => Pr.level

/-- **The counted cells of the physical circuit**: the engine cells and the read-outs. -/
abbrev Cells : Type :=
  EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕ RLoc (Fin B) (Qb κ ι) Pr.rounds

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The noise model of the physical circuit has exactly the counted locations of the
protocol**: the joint locations of the towers `jointTowers` and of the counted cells are as many
as `Pr.Loc` (`protocolLocEquiv`). -/
theorem card_jointLoc_eq_card_loc :
    Fintype.card (JointLoc Pr.jointTowers Pr.Cells) = Fintype.card Pr.Loc :=
  Fintype.card_congr Pr.protocolLocEquiv

/-! ### The bound of the physical circuit -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The bound in total variation of the physical circuit of the protocol** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7): if there is a gate, the initial blocks are distinct
and avoid the ancilla blocks of the first gate, and the initial codes have no syndrome
(`InitSynFree`), then for every physical circuit `Pr.physSpec hinj d` whose data block of every
gate is live when the gate starts (`DataLive`), every pair of stopped decoders, every `Z`-basis
read-out `rd` vanishing on the stabilizers on which the gates act by invertible logical actions
`Me j`, every product `Wlog` of logical subspaces which is the set of logical read-outs of the
initial pairs, every family of residual subspaces `Sp0 j` of the initial towers whose halves have
zero syndrome and logical read-outs in `Wlog`, every set `fin` of read-out points at the end on
blocks live at the end and live in the logical run, every fault-set law `w` on the counted
locations `Pr.Loc` local stochastic of rate `p`, and every adversary's kernel `κP` choosing Pauli
faults on the faulty cells and tower faults from the fault set: the law of the controller's final
read-outs at `fin` of the physical circuit, under the noise `w` and `κP` read along
`protocolLocEquiv`, is within `ε` in total variation of the Born law, on `fin`, of the logical
circuit on the logical CSS state of `Wlog`. -/
def PhysBound (p ε : ℝ) : Prop :=
  ∀ (hNt : 0 < Nt),
    (∀ j, Pr.init₁ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₁ ∧ Pr.init₁ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₂ ∧
      Pr.init₂ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₁ ∧ Pr.init₂ j ≠ (Pr.chain.gate ⟨0, hNt⟩).anc₂) →
  ∀ (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)), Pr.InitSynFree →
  ∀ (d : Pr.PhysData), (Pr.physSpec hinj d).DataLive →
  ∀ (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (O : Type) [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O), (∀ s ∈ hgpSympStab H, rd s = 0) →
    (∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) →
  ∀ (Me : Fin Nt → O ≃ₗ[F2] O),
    (∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((Pr.gate j).frame v) = Me j (rd v)) →
  ∀ (Wlog : Fin B → Submodule F2 O),
    (∀ y : Fin B → O, y ∈ Submodule.pi Set.univ Wlog ↔
      ∃ p : Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2,
        (∀ j, p j ∈ BlockCSS.cssPhase (Pr.initCode j)) ∧
          y = fun i => rd (initBlock Pr.init₁ Pr.init₂ (fun j => halfL (p j))
            (fun j => halfR (p j)) i)) →
  ∀ (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)),
    (∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        rd (fstBlock v) ∈ Wlog (Pr.init₁ j) ∧ rd (sndBlock v) ∈ Wlog (Pr.init₂ j)) →
    (∀ j, ∀ v : Symp (cssState (Pr.initCode j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (Pr.initCode j)).out
        ((cssState (Pr.initCode j)).circ.frag.outFrame v 0)) ∈ Sp0 j) →
  ∀ (fin : Finset (Fin (Pr.rounds + 1) × Fin B)),
    (∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ (Pr.physSpec hinj d).EndLive m.2) →
    (∀ m ∈ fin, Pr.chain.liveRun Nt m.2 = 1) →
  ∀ (w : Finset Pr.Loc → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ),
    (∀ Ψ x, 0 ≤ κP Ψ x) → (∀ Ψ, ∑ x, κP Ψ x = 1) →
    tvDist
      ((Pr.physSpec hinj d).physLaw (fun k => cssState (Pr.code k)) (fun _ => Pr.level)
        ((Pr.physSpec hinj d).ctrl decS decS₁ (fun k => (Pr.gate k).frame) rd fin)
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (Pr.chain.logicalCirc Me Nt)
          (LogicalCSS.cssVec (Submodule.pi Set.univ Wlog)) y‖ ^ 2) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The tower bound of the protocol gives the bound of its physical circuit**
(`Phys.Spec.tvDist_physLaw_le`), when every bit and every check of `H` has degree at most
`D ≥ 1`: the spreads of the counted cells are at most `2 D` and their multiplicities at most
`S₀` (`card_effXE_le`, `mult_effXE_le`), the pairs have no syndrome (`pairSynFree_physSpec`),
and the local stochastic law on `Pr.Loc` is one on the locations of the noise model
(`isLocalStochastic_protocolLoc`). -/
theorem physBound_of_towerBound {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(cn H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε) :
    Pr.PhysBound p ε := by
  intro hNt hI hinj hsyn d hd decS hdecS decS₁ hdecS₁ O _ _ _ _ rd hrd hrdx Me hM Wlog hW Sp0
    hSp0 h00 fin hfinL hlive w hw κP hκ0 hκ1
  have hW' : ∀ y : Fin B → O, y ∈ Submodule.pi Set.univ Wlog ↔
      ∃ p : Fin Ni → Symp (Qb κ ι ⊕ Qb κ ι) F2,
        (∀ j, p j ∈ BlockCSS.cssPhase ((Pr.physSpec hinj d).code (Fin.natAdd Nt j))) ∧
          y = fun i => rd (initBlock Pr.init₁ Pr.init₂ (fun j => halfL (p j))
            (fun j => halfR (p j)) i) := by
    intro y
    simp only [hW y, Pr.physSpec_code_natAdd hinj d]
  exact (Pr.physSpec hinj d).tvDist_physLaw_le h (by norm_num) hNt rfl rfl hd
    (Pr.pairSynFree_physSpec hinj d hsyn) hI hinj decS hdecS decS₁ hdecS₁
    (Pr.card_effXE_le hD hcn hrn hinj d) (Pr.card_effZE_le hD hcn hrn hinj d)
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effXE_le hinj d e))
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effZE_le hinj d e)) Pr.gate
    (Pr.physSpec_code_castAdd hinj d) rd hrd hrdx Me hM Wlog hW' Pr.initCode Sp0 hSp0 h00 fin
    hfinL hlive _ (Pr.isLocalStochastic_protocolLoc hw) _ (fun Ψ x => hκ0 _ x)
    (fun Ψ => hκ1 _)

/-- **The guarantees of a protocol with the bound of its physical circuit**: `Guarantee` and
`PhysBound` at every rate at most `pT`. -/
structure PhysGuarantee (space : ℝ) (C : ℕ) (C' : ℝ) (sc K' : ℕ) (pT ε : ℝ) : Prop
    extends Pr.Guarantee space C C' sc K' pT ε where
  physBound : ∀ p, p ≤ pT → Pr.PhysBound p ε

end CSSProtocol

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS HGPSSF FTQCLean FTQCLean.Tower

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The constant-overhead protocol for sequences of logical CSS gates, with the law of its
physical circuit** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–8; the code family in the
single-shot form of Fawzi–Grospellier–Leverrier `arXiv:1808.03821`, Theorem 1 and Lemma 5).

In words: let `F` be a single-shot CSS family of degree at most `D` with rate bound `R`, let
`η > 1` and let `βt` be the exponent of the number of towers. Take the extraction slot of
`S₀ = 2 (3 D - 1) + 2` steps with the `X` checks first. There are a stagger period `s ≥ 1` and a
threshold `pT > 0` such that for every target `ε > 0` there are constants `C`, `C'` and `W₀` such
that for every number `W ≥ W₀` of logical qubits there are a code `hgp H_m H_m` of the family and
a number `B` of blocks with `W ≤ B k_m` and `B N ≤ η / R · W`, and for every sequence of `Nt`
logical CSS gates and every family of `Ni` initial pairs with `Nt + Ni ≤ W ^ βt`, the protocol
`F.protocol s hs S₀ βt W m B Nt Ni tele G i₁ i₂ V0` has data for its physical circuit (encoding
networks and an `X`-first slot) and satisfies:

* the guarantees `CSSProtocol.Guarantee` of `constant_overhead_protocol` with spreads `2 D` and
  multiplicities `S₀`: at most `η / R · W` qubits alive at every time step, the clock serving the
  counted locations, horizon at most `(Ni + Nt + 1) C (⌊log₂ W⌋ + 1) ^ 13`, at most
  `(Ni + Nt + 1) C' W (⌊log₂ W⌋ + 1) ^ 13` counted locations (as many as the locations of the
  noise model of the physical circuit, `CSSProtocol.card_jointLoc_eq_card_loc`), and the failure
  and tower bounds at every rate `p ≤ pT`;
* the bound of the physical circuit `CSSProtocol.PhysBound` at every rate `p ≤ pT`: under every
  local stochastic law of rate `p` on the counted locations and every admissible adversary, the
  law of the controller's read-outs of the physical circuit is within `ε` in total variation of
  the Born law of the logical circuit, under the hypotheses listed there.

The scope restriction of the module docstring applies. -/
theorem constant_overhead_protocol_phys (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℕ) (C' : ℝ) (W₀ : ℕ), ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ W ^ βt →
        ∀ (tele : Fin Nt → TeleGate B) (G : Fin Nt → HGPCSSGate (F.H m)) (i₁ i₂ : Fin Ni → Fin B)
          (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))),
          Nonempty (F.protocol s hs (2 * (D + D + D - 1) + 2) βt W m B Nt Ni tele G i₁ i₂
            V0).PhysData ∧
          (F.protocol s hs (2 * (D + D + D - 1) + 2) βt W m B Nt Ni tele G i₁ i₂ V0).PhysGuarantee
            (η / R * W) (C * (Nat.log 2 W + 1) ^ 13) (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ 13)
            (2 * D) (2 * (D + D + D - 1) + 2) pT ε := by
  have hD := F.one_le_deg
  obtain ⟨s, hs, h⟩ := F.constant_overhead_protocol hη βt
  obtain ⟨pT, hpT, h2⟩ := h (2 * (D + D + D - 1) + 2) (2 * D) (2 * (D + D + D - 1) + 2)
    (by omega) (by omega)
  refine ⟨s, hs, pT, hpT, fun ε hε => ?_⟩
  obtain ⟨C, C', W₀, h3⟩ := h2 ε hε
  refine ⟨C, C', W₀, fun W hW => ?_⟩
  obtain ⟨m, B, h4, h5, h6⟩ := h3 W hW
  refine ⟨m, B, h4, h5, fun Nt Ni hNi tele G i₁ i₂ V0 => ⟨?_, ?_⟩⟩
  · obtain ⟨τX, τZ, -, -, hx⟩ := exists_xfirst_hgp hD (F.card_cn_le m) (F.card_rn_le m)
    exact ⟨{ enc := fun _ => Classical.choice (PivotBasis.nonempty _)
             τX := slotFst τX
             τZ := slotSnd τZ
             xFirst := hx }⟩
  · have g := h6 Nt Ni hNi tele G i₁ i₂ V0
    exact { g with
      physBound := fun p hp => CSSProtocol.physBound_of_towerBound _ hD (F.card_cn_le m)
        (F.card_rn_le m) (g.towerBound p hp) }

end SingleShotCSSFamily
