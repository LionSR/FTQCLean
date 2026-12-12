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
ideal circuit. `SingleShotBlocks.Phys.Spec.tvDist_towerLaw_le` proves this for one run of the
single-shot engine (`SingleShotBlocks.Phys.Spec`) whose pairs are the outputs of faulted Steane
towers, under the tower-and-extraction bound `SingleShotCSS.TeleTowerBound` and a list of
hypotheses. This file reads that circuit off a
protocol `SingleShotCSS.CSSProtocol` and proves the hypotheses that follow from the structure of
the protocol. The bound for the protocol and its family form are stated in
`FTQCLean/FT/HGPSingleShotPhysGuarantee.lean`, where the remaining hypotheses are discharged.

## The circuit of a protocol

The physical circuit of a protocol `Pr` (`CSSProtocol.physSpec`) has the chain of teleported
gates, the codes of the pairs, the initial pairs and the slots of `Pr`, the checks of `hgp H H`,
and the data `CSSProtocol.PhysData`: a pivot basis of the code of every pair (the encoding
network of the intermediate circuit `Spec.circ`, which the composite circuit does not run), an
extraction slot of `Pr.S₀` steps with the `X` checks first (`ExtractionSchedule.XFirst`), and the
basis of the final measurement of every block.

## The noise

The fault-set law of `tvDist_towerLaw_le` lives on the joint locations of the `Nt + Ni` towers of
`Pr.code` (ancilla pairs of the gates first) and of the counted cells of the engine and the
read-out. These are the counted locations `Pr.Loc` of the protocol, whose towers run in the order
of the clock (`finAddFlip`), through `CSSProtocol.protocolLocEquiv`; the counts agree exactly
(`CSSProtocol.card_jointLoc_eq_card_loc`). The initial preparations of the data qubits carry no
counted location, and neither do the encoding networks and injection waits of the intermediate
circuit `Spec.circ`, which are not part of the composite circuit; the cells of the engine that
host no operation of the circuit are counted but their faults do not act.

## Main definitions

* `SingleShotCSS.CSSProtocol.PhysData`, `SingleShotCSS.CSSProtocol.physSpec`: the physical
  circuit of a protocol.
* `SingleShotCSS.CSSProtocol.InitSynFree`: the codes of the initial pairs have no syndrome on
  either block.

## Main statements

* `SingleShotCSS.HGPCSSGate.pairSynFree_anc`: the ancilla pair of a logical CSS gate has no
  syndrome on either block.
* `SingleShotCSS.CSSProtocol.initSynFree_of_eq_anc`: initial pairs that are ancilla pairs of
  logical CSS gates, such as encoded Bell pairs, have no syndrome.
* `SingleShotCSS.CSSProtocol.pairSynFree_physSpec`, `card_effXE_le`, `card_effZE_le`,
  `mult_effXE_le`, `mult_effZE_le`: the hypotheses of `tvDist_towerLaw_le` that follow from the
  protocol, with spreads at most `2 D` and multiplicities at most `S₀`.
* `SingleShotCSS.CSSProtocol.card_jointLoc_eq_card_loc`.

**Scope restriction:** the circuit is the composite of `SingleShotBlocks.Phys.Spec.towerLaw`,
with the restrictions of `FTQCLean/FT/HGPSingleShotTowerLaw.lean`: Pauli faults with an
adversary's kernel that depends on the fault set only, the Pauli frames of the towers applied as
a shift of the controller's record, syndromes extracted with bare ancillas, the `X` checks first
(`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`), only logical CSS gates, the gates run
one after the other, the outputs of the towers are the qubits of the blocks without transfer
locations, and classical computation takes no time step
and no location; in addition, the initial preparations of the data qubits carry no counted location
(`docs/paper-gaps/gottesman_unencoding.tex`).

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
of the code of every pair, which fixes its encoding network, an extraction slot of `Pr.S₀`
steps with every `CNOT` of the `Z`-type checks `hgpHX H H` before every `CNOT` of the `X`-type
checks `hgpHZ H H` (`ExtractionSchedule.XFirst`), and the basis of the final measurement of every
block (`false`: the `Z` basis, `true`: the `X` basis). -/
structure PhysData where
  /-- A pivot basis of the code of each pair. -/
  enc : ∀ c, PivotBasis (Pr.code c)
  /-- The steps of the `CNOT`s of the checks `hgpHX H H` in a slot. -/
  τX : κ × ι → Qb κ ι → Fin Pr.S₀
  /-- The steps of the `CNOT`s of the checks `hgpHZ H H` in a slot. -/
  τZ : ι × κ → Qb κ ι → Fin Pr.S₀
  xFirst : XFirst (hgpHX H H) (hgpHZ H H) τX τZ
  /-- The basis of the final measurement of each block: `false` for `Z`, `true` for `X`. -/
  finalBasis : Fin B → Bool

/-- **The physical circuit of a protocol** (Gottesman `arXiv:1310.2984v3`, §§3–6): the chain of
teleported gates, the initial pairs and the codes of the pairs of `Pr` (the ancilla pairs of the
gates, then the initial pairs), the checks of `hgp H H`, the `s` slots of `S₀` steps of `Pr`
assigned to the blocks by `modSlot`, and the encoding networks, extraction slot and final bases
of `d`. The initial blocks are distinct (`hinj`), and initial pair `j` is injected at round
`period j`, before the first gate starts at round `period Ni`. -/
def physSpec (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData) :
    Phys.Spec B Pr.rounds Nt Ni (Qb κ ι) (κ × ι) (ι × κ) where
  chain := Pr.chain
  init₁ := Pr.init₁
  init₂ := Pr.init₂
  init_inj := hinj
  init_le := le_rfl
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
  finalBasis := d.finalBasis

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

end CSSProtocol

end SingleShotCSS

