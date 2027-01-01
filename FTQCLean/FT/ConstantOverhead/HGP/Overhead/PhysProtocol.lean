/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.PhysLaw
import FTQCLean.FT.ConstantOverhead.SingleShot.PhysEff

/-!
# The physical circuit of the constant-overhead protocol

Gottesman (`arXiv:1310.2984v3`, Theorem 1 and §§5–7) claims that the output distribution of the
fault-tolerant simulation under local stochastic noise is close to the output distribution of the
ideal circuit. `SingleShotBlocks.Phys.Spec.tvDist_towerLawIn_le` proves this for one run of the
single-shot engine (`SingleShotBlocks.Phys.Spec`) whose pairs are the outputs of faulted Steane
towers, under the tower-and-extraction bound `SingleShotCSS.TeleTowerBound` and a list of
hypotheses. This file reads that circuit off a
protocol `SingleShotCSS.CSSProtocol` and proves the hypotheses that follow from the structure of
the protocol. The bound for the protocol and its family form are stated in
`FTQCLean/FT/ConstantOverhead/HGP/Overhead/PhysGuarantee.lean`, where the remaining hypotheses are
discharged.

## The circuit of a protocol

The physical circuit of a protocol `Pr` (`CSSProtocol.physSpec`) has the chain of teleported gates,
the scaffold codes of the pairs, the initial pairs and the slots of `Pr`, the checks of `hgp H H`,
and the data `CSSProtocol.PhysData`: a pivot basis of the scaffold code of every pair (the encoding
network of the intermediate circuit `Spec.circ`, which the composite circuit does not run), an
extraction slot of `Pr.S₀` steps with even-overlap ordering (`ExtractionSchedule.EvenOrder`), and
the basis of the final measurement of every block.

## The noise

The fault-set law of `tvDist_towerLawIn_le` lives on the joint locations of the `Nt + Ni` towers of
the preparations `Pr.prep` (ancilla pairs of the gates first) and of the counted cells of the engine
and the read-out. These are the counted locations `Pr.Loc` of the protocol, whose towers run in the
order of the clock (`finAddFlip`), through `CSSProtocol.protocolLocEquiv`; the counts agree exactly
(`CSSProtocol.card_jointLoc_eq_card_loc`). The initial preparations of the data qubits carry no
counted location, and neither do the encoding networks and injection waits of the intermediate
circuit `Spec.circ`, which are not part of the composite circuit; the cells of the engine that host
no operation of the circuit are counted but their faults do not act.

## Main definitions

* `SingleShotCSS.CSSProtocol.PhysData`, `SingleShotCSS.CSSProtocol.physSpec`: the physical
  circuit of a protocol.
* `SingleShotCSS.CSSProtocol.InitSynFree`: the scaffold codes of the initial pairs have no
  syndrome on either block.

## Main statements

* `SingleShotCSS.CSSProtocol.initSynFree_of_eq_anc`: initial pairs that are ancilla pairs of
  logical CSS gates, such as encoded Bell pairs, have no syndrome.
* `SingleShotCSS.CSSProtocol.pairSynFree_physSpec`, `card_effXC_le`, `card_effZC_le`,
  `mult_effXC_le`, `mult_effZC_le`: the hypotheses of `tvDist_towerLawIn_le` that follow from the
  protocol, with spreads at most `2 D` and multiplicities at most `S₀`, for the effects of the
  counted locations, the boundary waits included (`card_effXE_le`, `card_effZE_le`,
  `mult_effXE_le`, `mult_effZE_le` for the engine cells).
* `SingleShotCSS.CSSProtocol.card_jointLoc_eq_card_loc`.

**Scope restriction:** the circuit is the composite of `SingleShotBlocks.Phys.Spec.towerLaw`
(`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/LawMenu.lean`), with the restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/Law.lean`: Pauli faults with an adversary's
kernel that depends on the fault set only, the Pauli frames of the towers applied as a shift of the
controller's record, syndromes extracted with bare ancillas under any even-overlap ordering
schedule (`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`), the gates run one after the
other, the outputs of the towers are the qubits of the blocks without transfer locations, and
classical computation takes no time step and no location; in addition, the initial preparations of
the data qubits carry no counted location (`docs/paper-gaps/gottesman_unencoding.tex`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix CSSTower ExtractionSchedule SingleShotSpace SingleShotCirc
  ConstantOverheadCircuit SingleShotBlocks SingleShotBlocks.Phys

namespace SingleShotCSS

open HGPSSF CircuitMemory

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

namespace CSSProtocol

open FTQCLean FTQCLean.Tower ConstantOverheadJointNoise ComposableFT Relation SingleShot

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-! ### The physical circuit of a protocol -/

/-- **The data of the physical circuit of a protocol not fixed by the protocol**: a pivot basis
of the scaffold code of every pair, which fixes its encoding network, an even-overlap bare-ancilla
extraction slot of `Pr.S₀` steps (`ExtractionSchedule.EvenOrder`, subsuming `X`-first, `Z`-first,
and layered schedules), and the basis of the final measurement of every block (`false`: the `Z`
basis, `true`: the `X` basis). -/
structure PhysData where
  /-- A pivot basis of the code of each pair. -/
  enc : ∀ c, PivotBasis (Pr.code c)
  /-- The steps of the `CNOT`s of the checks `hgpHX H H` in a slot. -/
  τX : κ × ι → Qb κ ι → Fin Pr.S₀
  /-- The steps of the `CNOT`s of the checks `hgpHZ H H` in a slot. -/
  τZ : ι × κ → Qb κ ι → Fin Pr.S₀
  evenOrder : EvenOrder (hgpHX H H) (hgpHZ H H) τX τZ
  /-- The basis of the final measurement of each block: `false` for `Z`, `true` for `X`. -/
  finalBasis : Fin B → Bool

/-- **The physical circuit of a protocol** (Gottesman `arXiv:1310.2984v3`, §§3–6): the chain of
teleported gates, the initial pairs and the scaffold codes of the pairs of `Pr` (the ancilla pairs
of the gates, then the initial pairs), the checks of `hgp H H`, the `s` slots of `S₀` steps of `Pr`
assigned to the blocks by `modSlot`, and the encoding networks, extraction slot and final bases of
`d`. The initial blocks are distinct (`hinj`), and initial pair `j` is injected at round `period j`,
before the first gate starts at round `period Ni`. -/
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
  evenOrder := d.evenOrder
  finalBasis := d.finalBasis

/-- **The codes of the initial pairs have no syndrome on either block**: the `X` words of the
code of every initial pair are annihilated blockwise by `hgpHX H H`, the words of its dual
blockwise by `hgpHZ H H` (Gottesman `arXiv:1310.2984v3`, §5: the initial blocks are code
blocks). -/
def InitSynFree : Prop :=
  ∀ j, PairCodeSynFree H (Pr.code (Fin.natAdd Nt j))

/-- `InitSynFree` holds when the code of every initial pair is the ancilla pair of a logical CSS
gate, for instance the encoded Bell pair of the identity gate. -/
theorem initSynFree_of_eq_anc (G : Fin Ni → HGPCSSGate H)
    (hG : ∀ j, Pr.code (Fin.natAdd Nt j) = (G j).anc) : Pr.InitSynFree := fun j => by
  rw [hG j]
  exact (G j).pairSynFree_anc

/-- **The codes of the pairs of the circuit have no syndrome on either block** when every
preparation of the protocol has no syndrome (`PairPrep.SynFree`). -/
theorem pairSynFree_physSpec (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (h : ∀ c, (Pr.prep c).SynFree) : (Pr.physSpec hinj d).PairSynFree :=
  fun c => (h c).1

/-! ### The spreads and multiplicities of the counted cells -/

/-- **The `X` spreads of the counted cells are at most `2 D`**
(`PhysEff.card_effX_le_of_evenOrder`). -/
theorem card_effXE_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s) :
    #((Pr.physSpec hinj d).effXE l) ≤ 2 * D :=
  (PhysEff.card_effX_le_of_evenOrder d.evenOrder (PhysEff.card_row_hgpHZ_le hcn hrn) l).trans
    (le_of_eq (by omega))

/-- **The `Z` spreads of the counted cells are at most `2 D`**
(`PhysEff.card_effZ_le_of_evenOrder`). -/
theorem card_effZE_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s) :
    #((Pr.physSpec hinj d).effZE l) ≤ 2 * D :=
  (PhysEff.card_effZ_le_of_evenOrder d.evenOrder (card_row_hgpHX_le hcn hrn) l).trans
    (le_of_eq (by omega))

/-- The size of a filter of `univ` does not depend on the instances used to form it. -/
theorem card_filter_univ_congr {α : Type*} (p : α → Prop) (f₁ f₂ : Fintype α)
    (i₁ i₂ : DecidablePred p) :
    #(@filter α p i₁ (@univ α f₁)) = #(@filter α p i₂ (@univ α f₂)) := by
  rw [Subsingleton.elim f₁ f₂, Subsingleton.elim i₁ i₂]

open Classical in
/-- **The `X` multiplicities of the counted cells are at most `S₀`**
(`PhysEff.mult_effX_le_of_evenOrder`, `Phys.Spec.partner_injective`). -/
theorem mult_effXE_le (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (e : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι))
      ((Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀) Pr.rounds) :
    #(univ.filter fun l => e ∈ (Pr.physSpec hinj d).effXE l) ≤ Pr.S₀ :=
  (card_filter_univ_congr _ _ _ _ _).trans_le
    (PhysEff.mult_effX_le_of_evenOrder (slot := modSlot Pr.s_pos B)
      (live := (Pr.physSpec hinj d).live) (isTgt := (Pr.physSpec hinj d).isTgt)
      d.evenOrder (Pr.physSpec hinj d).partner_injective e)

open Classical in
/-- **The `Z` multiplicities of the counted cells are at most `S₀`**. -/
theorem mult_effZE_le (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (e : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ))
      ((Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀) Pr.rounds) :
    #(univ.filter fun l => e ∈ (Pr.physSpec hinj d).effZE l) ≤ Pr.S₀ :=
  (card_filter_univ_congr _ _ _ _ _).trans_le
    (PhysEff.mult_effZ_le_of_evenOrder (slot := modSlot Pr.s_pos B)
      (live := (Pr.physSpec hinj d).live) (isTgt := (Pr.physSpec hinj d).isTgt)
      d.evenOrder (Pr.physSpec hinj d).partner_injective e)

/-- **The `X` spreads of the counted locations are at most `2 D`**: those of the engine cells
(`card_effXE_le`) and of the boundary waits, a single data flip
(`Phys.Spec.card_elim_bwEff_le`). -/
theorem card_effXC_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData)
    (l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds) :
    #((Pr.physSpec hinj d).effXC l) ≤ 2 * D :=
  (Pr.physSpec hinj d).card_elim_bwEff_le _ (Pr.card_effXE_le hD hcn hrn hinj d) (by omega) l

/-- **The `Z` spreads of the counted locations are at most `2 D`**. -/
theorem card_effZC_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData)
    (l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B Pr.rounds Pr.S₀ Pr.s ⊕
      RLoc (Fin B) (Qb κ ι) Pr.rounds) :
    #((Pr.physSpec hinj d).effZC l) ≤ 2 * D :=
  (Pr.physSpec hinj d).card_elim_bwEff_le _ (Pr.card_effZE_le hD hcn hrn hinj d) (by omega) l

open Classical in
/-- **The `X` multiplicities of the counted locations are at most `S₀`**: those of the engine
cells (`mult_effXE_le`); a data flip at the last index of a round is reached from the wait at the
last step of the round (`PhysEff.card_eff_last_le_one`) and from the boundary wait of its qubit,
two locations, and `2 ≤ S₀` (`Phys.Spec.card_filter_elim_bwEff_le`). -/
theorem mult_effXC_le (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (e : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι))
      ((Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀) Pr.rounds) :
    #(univ.filter fun l => e ∈ (Pr.physSpec hinj d).effXC l) ≤ Pr.S₀ :=
  (card_filter_univ_congr _ _ _ _ _).trans_le
    ((Pr.physSpec hinj d).card_filter_elim_bwEff_le (Pr.physSpec hinj d).effXE
      (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effXE_le hinj d e))
      (fun i q t => (card_filter_univ_congr _ _ _ _ _).trans_le
        (PhysEff.card_eff_last_le_one d.evenOrder.compatX id i q t)) d.evenOrder.two_le e)

open Classical in
/-- **The `Z` multiplicities of the counted locations are at most `S₀`**. -/
theorem mult_effZC_le (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂))
    (d : Pr.PhysData) (e : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ))
      ((Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀) Pr.rounds) :
    #(univ.filter fun l => e ∈ (Pr.physSpec hinj d).effZC l) ≤ Pr.S₀ :=
  (card_filter_univ_congr _ _ _ _ _).trans_le
    ((Pr.physSpec hinj d).card_filter_elim_bwEff_le (Pr.physSpec hinj d).effZE
      (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effZE_le hinj d e))
      (fun i q t => (card_filter_univ_congr _ _ _ _ _).trans_le
        (PhysEff.card_eff_last_le_one d.evenOrder.compatZ Sum.swap i q t)) d.evenOrder.two_le e)

/-! ### The counted locations -/

/-- **The towers of the pairs** in the order of `Pr.prep`: the ancilla pairs of the gates, then
the initial pairs. -/
noncomputable abbrev jointTowers : Fin (Nt + Ni) → Circ Unit :=
  steaneTowers (fun k => (Pr.prep k).X) fun _ => Pr.level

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

