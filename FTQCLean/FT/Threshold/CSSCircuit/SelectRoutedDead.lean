/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedUnion
import FTQCLean.FT.Threshold.CSSCircuit.SelectSwitchFirst
import FTQCLean.FT.ExRec.Hilbert.Memory.PauliDead

/-!
# Faults on the attempts that a switch does not use

In the circuit with classical control of a circuit with selected attempts
(`CSSTower.SelectCircuit.routedCM`), the switch of a slot qubit `s` exchanges `s` with the qubit
`a` at the position of `s` in the attempt chosen on the records. Over all the records, its
qubits are `s` and the qubits at the position of `s` in every attempt
(`CSSTower.SelectCircuit.unionBlk`). The class of these constant blocks, which contains the noise
of Definition 14.1 on the circuit (`CSSTower.SelectCircuit.noisySharedM_realizedIn_union`), lets a
fault at the switch act on the attempts that the records do not choose.

These qubits are **dead after the switch** in a circuit of the shape of the simulation
(`CSSTower.SelectCircuit.IsSwitched`, `CSSTower.SelectCircuit.ChoiceGap`): after its choice the
qubit of an attempt is used once, by its placeholder, a wait
(`CSSTower.SelectCircuit.eq_wait_of_mem_blk`), and no later switch exchanges it
(`CSSTower.SelectCircuit.dead_of_mem_movesInto`). So the Pauli operators on them commute with the
instruments of the later locations (`CSSTower.SelectCircuit.commute_gate_routedCM`), and
Kraus-form correctness against the class of `unionBlk` follows from that of the Pauli branches
with faults on the qubits the locations act on, up to a Pauli operator on the qubits of the
attempts (`CSSTower.SelectCircuit.exists_kron_of_unionBlk`). This is the step from the class of
`unionBlk`, used inside the proof of the threshold, back to the faults of Definition 14.1.

## Main definitions

* `CSSTower.SelectCircuit.attemptQubits`: the qubits of the attempts of the choices.

## Main statements

* `CSSTower.SelectCircuit.eq_wait_of_mem_blk`: the qubit of an attempt is used once after its
  choice, by its placeholder.
* `CSSTower.SelectCircuit.dead_of_mem_movesInto`: **the qubits of the attempts at a switch are
  not used after it, except by their placeholders, and no later switch exchanges them.**
* `CSSTower.SelectCircuit.commute_gate_routedCM`: the Pauli operators on the attempts that a
  switch does not use commute with the later locations.
* `CSSTower.SelectCircuit.exists_kron_of_unionBlk`,
  `CSSTower.SelectCircuit.map_pOp_eq_zero_of_unionBlk`: **Kraus-form correctness against the
  class of `unionBlk` from that of the Pauli branches on the qubits of the locations**, up to a
  Pauli operator on the qubits of the attempts.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1, Section 14.3.3; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

open Finset
open scoped Kronecker

namespace CSSTower

namespace SelectCircuit

open BitTower HilbertStrip HilbertStrip.CMCircuit PauliLift

variable {Out : Type} {D : SelectCircuit Out}

/-! ### The qubits of the attempts after their choice -/

/-- A qubit is in the block of one attempt of a switched choice. -/
theorem eq_of_mem_blk (hS : D.IsSwitched) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {g : Select D.Q D.L} (hg : g ∈ D.sel x.1) {i i' : Fin (g.N + 1)} {u : D.Q}
    (hu : u ∈ g.blk i) (hu' : u ∈ g.blk i') : i = i' :=
  eq_of_pairwise_disjoint (List.nodup_flatMap.mp (List.nodup_append.mp (hS x hx g hg).2.1).2.1).2
    (List.mem_finRange i) (List.mem_finRange i') hu hu'

/-- A qubit of an attempt of a switched choice is at the position of one qubit of the slot. -/
theorem fst_eq_of_mem_zip (hS : D.IsSwitched) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {g : Select D.Q D.L} (hg : g ∈ D.sel x.1) {i i' : Fin (g.N + 1)} {s s' u : D.Q}
    (h : (s, u) ∈ g.slot.zip (g.blk i)) (h' : (s', u) ∈ g.slot.zip (g.blk i')) : s = s' := by
  obtain rfl := eq_of_mem_blk hS hx hg (List.of_mem_zip h).2 (List.of_mem_zip h').2
  exact eq_of_mem_zip_of_nodup
    ((List.nodup_flatMap.mp (List.nodup_append.mp (hS x hx g hg).2.1).2.1).1 i
      (List.mem_finRange i)) h h'

/-- **The qubit of an attempt is used once after its choice**: by its placeholder, a wait on
it (AGP, arXiv:quant-ph/0504218, §8.3). -/
theorem eq_wait_of_mem_blk (hS : D.IsSwitched) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {g : Select D.Q D.L} (hg : g ∈ D.sel x.1) {i : Fin (g.N + 1)} {u : D.Q} (hu : u ∈ g.blk i) :
    ∃ j, D.time x.1 < D.time j ∧ (j, Op.wait u) ∈ D.prog ∧
      ∀ z ∈ D.prog, u ∈ z.2.supp → D.time x.1 < D.time z.1 → z = (j, Op.wait u) := by
  obtain ⟨j, hj, hjw, hjn⟩ := (hS x hx g hg).2.2.1 i u hu
  obtain ⟨hlt, -, hmin⟩ := Circuit.nextUse_eq_some_iff.mp hj
  refine ⟨j, hlt, hjw, fun z hz hzu hxz => ?_⟩
  have e : z.1 = j := Circuit.eq_of_time_eq
    (le_antisymm (Circuit.nextUse_eq_none_iff.mp hjn z hz hzu) (hmin z hz hzu hxz))
  have hz' : (j, z.2) ∈ D.prog := by
    rw [← e]
    exact hz
  exact Prod.ext e (Circuit.op_eq_of_mem hz' hjw)

/-- The moves into a location: made after a location whose next use of the slot qubit is it. -/
theorem mem_movesInto {c : Choice D.Q D.L} {j : D.L} {p : D.Q × D.Q} :
    p ∈ D.movesInto c j ↔
      ∃ x ∈ D.prog, p ∈ D.movesAt c x ∧ nextUse (skel D.prog) x.1 p.1 = some j := by
  simp only [movesInto, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]

/-- **The qubits of the attempts at a switch are dead after it** (AGP, arXiv:quant-ph/0504218,
§8.3): in a switched circuit whose choices have disjoint qubits until they are used, a qubit `a`
of an attempt at the position of the slot qubit of a switch `x` is used after `x` only by its
placeholder, a wait on it, and no later switch exchanges it, at any choices. -/
theorem dead_of_mem_movesInto (hS : D.IsSwitched) (hG : D.ChoiceGap) {c : Choice D.Q D.L}
    {x y : D.L × Op D.Q} (hy : y ∈ D.prog) (hxy : D.time x.1 < D.time y.1)
    {p : D.Q × D.Q} (hp : p ∈ D.movesInto c x.1) :
    (p.2 ∈ y.2.supp → y.2 = Op.wait p.2) ∧
      ∀ (c' : Choice D.Q D.L), ∀ p' ∈ D.movesInto c' y.1, p.2 ≠ p'.1 ∧ p.2 ≠ p'.2 := by
  obtain ⟨x0, hx0, hpm, hnx⟩ := mem_movesInto.mp hp
  obtain ⟨g, hg, hpg⟩ := (mem_movesAt c).mp hpm
  have hu : p.2 ∈ g.blk (c g) := (List.of_mem_zip hpg).2
  have hq := (Select.mem_qubits_of_mem_zip hpg).2
  obtain ⟨j, hj0, hjw, hju⟩ := eq_wait_of_mem_blk hS hx0 hg hu
  have h0x := (Circuit.nextUse_eq_some_iff.mp hnx).1
  refine ⟨fun hyu => congrArg Prod.snd (hju y hy hyu (by omega)), fun c' p' hp' => ?_⟩
  obtain ⟨x1, hx1, hpm', hnx'⟩ := mem_movesInto.mp hp'
  obtain ⟨g', hg', hpg'⟩ := (mem_movesAt c').mp hpm'
  obtain ⟨h1y, ⟨op, hop, hsupp⟩, hmin'⟩ := Circuit.nextUse_eq_some_iff.mp hnx'
  have hyop : op = y.2 := Circuit.op_eq_of_mem hop hy
  subst hyop
  have hq' := Select.mem_qubits_of_mem_zip hpg'
  have hG' := (choiceGap_iff.mp hG).2
  constructor
  · intro e
    rw [← e] at hsupp hq' hmin'
    have hyj := hju y hy hsupp (by omega)
    rcases lt_trichotomy (D.time x0.1) (D.time x1.1) with h | h | h
    · obtain ⟨z, hz, hzu, h1, h2⟩ := hG' x0 hx0 x1 hx1 h g hg g' hg' _ hq hq'.1
      have hzj := hju z hz hzu h1
      have : D.time z.1 = D.time y.1 := by rw [hzj, hyj]
      omega
    · have e1 := Circuit.eq_of_time_eq h
      rw [← e1] at hg'
      obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx0
      obtain rfl := eq_of_mem_qubits hG hs hg hg' hq hq'.1
      have hsl : p.2 ∈ g.slot := by
        rw [e]
        exact (List.of_mem_zip hpg').1
      exact (List.nodup_append.mp (hS x0 hx0 g hg).2.1).2.2 _ hsl _
        (List.mem_flatMap.mpr ⟨c g, List.mem_finRange _, hu⟩) rfl
    · obtain ⟨z, hz, hzu, h1, h2⟩ := hG' x1 hx1 x0 hx0 h g' hg' g hg _ hq'.1 hq
      have := hmin' z hz hzu h1
      omega
  · intro e
    have hu' : p.2 ∈ g'.blk (c' g') := by
      rw [e]
      exact (List.of_mem_zip hpg').2
    obtain ⟨j', hj0', hjw', hju'⟩ := eq_wait_of_mem_blk hS hx1 hg' hu'
    have hw : p.2 ∈ (Op.wait p.2 : Op D.Q).supp := by simp [Op.supp]
    rcases lt_trichotomy (D.time x0.1) (D.time x1.1) with h | h | h
    · obtain ⟨z, hz, hzu, h1, h2⟩ := hG' x0 hx0 x1 hx1 h g hg g' hg' _ hq
        (List.mem_append_right _ (Select.blk_subset_blocks g' _ hu'))
      have hzj := hju z hz hzu h1
      have hjj := hju _ hjw' hw (by simp only; omega)
      have e1 : D.time j = D.time j' := by rw [Prod.mk.inj hjj |>.1]
      have e2 : D.time z.1 = D.time j := by rw [hzj]
      omega
    · have e1 := Circuit.eq_of_time_eq h
      rw [← e1] at hg' hnx'
      obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx0
      have hgg := eq_of_mem_qubits hG hs hg hg' hq
        (List.mem_append_right _ (Select.blk_subset_blocks g' _ hu'))
      subst hgg
      have hpg'' : (p'.1, p.2) ∈ g.slot.zip (g.blk (c' g)) := by
        rw [e]
        exact hpg'
      have es := fst_eq_of_mem_zip hS hx0 hg hpg hpg''
      rw [← es, hnx] at hnx'
      have := congrArg D.time (Option.some_inj.mp hnx')
      omega
    · obtain ⟨z, hz, hzu, h1, h2⟩ := hG' x1 hx1 x0 hx0 h g' hg' g hg _
        (List.mem_append_right _ (Select.blk_subset_blocks g' _ hu')) hq
      have hzj := hju' z hz hzu h1
      have hjj := hju' _ hjw hw (by simp only; omega)
      have e1 : D.time j = D.time j' := by rw [Prod.mk.inj hjj |>.1]
      have e2 : D.time z.1 = D.time j' := by rw [hzj]
      omega

/-! ### The circuit with classical control -/

variable (D) (h2 : 2 ≤ D.prog.length)

/-- **The qubits of the attempts** of the choices of `D`. -/
def attemptQubits : Set D.Q :=
  {u | ∃ x ∈ D.prog, ∃ g ∈ D.sel x.1, u ∈ g.blocks}

variable {D}

theorem locAt_mem (j : Fin (D.prog.length - 2 + 2)) : D.locAt h2 j ∈ D.prog :=
  List.getElem_mem _

/-- Later locations have later time steps. -/
theorem time_locAt_lt {x y : Fin (D.prog.length - 2 + 2)} (hxy : x < y) :
    D.time (D.locAt h2 x).1 < D.time (D.locAt h2 y).1 := by
  have hx := lt_length_of_two h2 x
  have hy := lt_length_of_two h2 y
  have hxy' : x.val < y.val := hxy
  refine Circuit.time_lt_of_precedes ⟨D.prog.take (x.val + 1), D.prog.drop (x.val + 1),
    (List.take_append_drop _ _).symm, List.mem_map_of_mem ?_, List.mem_map_of_mem ?_⟩
  · exact List.mem_iff_getElem.mpr ⟨x.val, by simp; omega, by simp [locAt]⟩
  · refine List.mem_iff_getElem.mpr ⟨y.val - (x.val + 1), by simp; omega, ?_⟩
    simp only [List.getElem_drop, locAt]
    congr 1
    omega

/-- **The qubits of a switch over the records that the memory does not choose** are qubits of
attempts at the position of its slot qubit. -/
theorem exists_movesInto_of_mem_sdiff {x : Fin (D.prog.length - 2 + 2)} {m : D.L → Bool}
    {u : D.Q} (hu : u ∈ D.unionBlk h2 x \ D.routedBlk h2 x m) :
    ∃ c, ∃ p ∈ D.movesInto c (D.locAt h2 x).1, p.2 = u := by
  obtain ⟨hU, hR⟩ := mem_sdiff.mp hu
  obtain ⟨m', -, hm'⟩ := mem_biUnion.mp hU
  rcases mem_union.mp hm' with hs | hs
  · exact absurd (mem_union_left _ hs) hR
  · unfold switchBlk at hs
    split at hs
    · rename_i p hhead
      have hp := List.mem_of_mem_head? hhead
      rcases mem_insert.mp hs with rfl | hs
      · obtain ⟨x0, -, -, hnx⟩ := mem_movesInto.mp hp
        obtain ⟨-, ⟨op, hop, hsupp⟩, -⟩ := Circuit.nextUse_eq_some_iff.mp hnx
        rw [Circuit.op_eq_of_mem hop (locAt_mem h2 x)] at hsupp
        exact absurd (mem_union_left _ (List.mem_toFinset.mpr hsupp)) hR
      · exact ⟨_, p, hp, (mem_singleton.mp hs).symm⟩
    · exact absurd hs (notMem_empty u)

/-- The qubits of a switch that the memory does not choose are qubits of attempts. -/
theorem mem_attemptQubits_of_mem_sdiff {x : Fin (D.prog.length - 2 + 2)} {m : D.L → Bool}
    {u : D.Q} (hu : u ∈ D.unionBlk h2 x \ D.routedBlk h2 x m) : u ∈ D.attemptQubits := by
  obtain ⟨c, p, hp, rfl⟩ := exists_movesInto_of_mem_sdiff h2 hu
  obtain ⟨x0, hx0, hpm, -⟩ := mem_movesInto.mp hp
  obtain ⟨g, hg, hpg⟩ := (mem_movesAt c).mp hpm
  exact ⟨x0, hx0, g, hg, Select.blk_subset_blocks g _ (List.of_mem_zip hpg).2⟩

/-- **The attempts that a switch does not use are dead after it** (AGP, arXiv:quant-ph/0504218,
§8.3): in a switched circuit whose choices have disjoint qubits until they are used, the Pauli
operators on the qubits of the switch `x` over the records that the memory `m` does not choose
commute with the instruments of every later location, at every memory and outcome. -/
theorem commute_gate_routedCM (hS : D.IsSwitched) (hG : D.ChoiceGap)
    {x y : Fin (D.prog.length - 2 + 2)} (hxy : x < y) (m m' : D.L → Bool)
    (o : (D.routedCM h2).O y) {Q : Pauli D.Q}
    (hQ : Q ∈ (GenPauli.supportedOn (↑(D.unionBlk h2 x \ D.routedBlk h2 x m) : Set D.Q) :
      Subgroup (Pauli D.Q))) :
    Commute ((D.routedCM h2).gate y m' o) (Pauli.toMatrix Q) := by
  have hsupp : ∀ u ∈ Q.support, ∃ c, ∃ p ∈ D.movesInto c (D.locAt h2 x).1, p.2 = u :=
    fun u hu => exists_movesInto_of_mem_sdiff h2
      (mem_coe.mp (GenPauli.mem_supportedOn_iff_support.mp hQ (mem_coe.mpr hu)))
  have hdead := fun c (p : D.Q × D.Q) (hp : p ∈ D.movesInto c (D.locAt h2 x).1) =>
    dead_of_mem_movesInto hS hG (locAt_mem h2 y) (time_locAt_lt h2 hxy) hp
  refine Commute.mul_left ?_ ?_
  · by_cases hw : ∃ a, (D.locAt h2 y).2 = Op.wait a
    · obtain ⟨a, ha⟩ := hw
      have key : ∀ (op : Op D.Q) (β b : Bool), op = Op.wait a →
          Commute (baseKraus β op b) (Pauli.toMatrix Q) := by
        rintro _ β b rfl
        simp only [baseKraus]
        split_ifs
        · exact Commute.zero_left _
        · exact Commute.one_left _
      exact key _ _ _ ha
    · refine commute_toMatrix_of_disjoint (isSupportedOn_baseKraus _ _ _)
        (disjoint_left.mpr fun u hu hQu => ?_)
      obtain ⟨c, p, hp, rfl⟩ := hsupp u hQu
      exact hw ⟨_, (hdead c p hp).1 (List.mem_toFinset.mp hu)⟩
  · refine commute_toMatrix_of_disjoint (D.isSupportedOn_switchOp _ _)
      (disjoint_left.mpr fun u hu hQu => ?_)
    obtain ⟨c, p, hp, rfl⟩ := hsupp u hQu
    unfold switchBlk at hu
    split at hu
    · rename_i p' hhead
      have hne := (hdead c p hp).2 _ p' (List.mem_of_mem_head? hhead)
      rcases mem_insert.mp hu with e | e
      · exact hne.1 e
      · exact hne.2 (mem_singleton.mp e)
    · exact notMem_empty _ hu

/-- **The attempts that a switch does not use are dead after it**, along every list of locations
in increasing order. -/
theorem deadAfter_routedCM (hS : D.IsSwitched) (hG : D.ChoiceGap)
    {l : List (Fin (D.prog.length - 2 + 2))} (hl : l.Pairwise (· < ·)) :
    (D.routedCM h2).DeadAfter (fun x m => ↑(D.unionBlk h2 x \ D.routedBlk h2 x m)) l :=
  deadAfter_of_pairwise (fun _ _ hxy m m' o _ hQ => commute_gate_routedCM h2 hS hG hxy m m' o hQ)
    hl

variable {R : Type} [Fintype R] [DecidableEq R]
  {F : Finset (Fin (D.prog.length - 2 + 2))}

/-- **Kraus-form correctness against the class of `unionBlk`** (Gottesman, Definition 14.1,
Section 14.3.3; AGP, arXiv:quant-ph/0504218, §8.3): for a realization of Definition 14.1 on the
circuit with classical control of a switched circuit with the constant blocks `unionBlk`,
confined to `F`, along a list of locations in increasing order, if a linear map `f` sends
`(P t) ⊗ E` to `g o ⊗ Z` for every Pauli branch `t` with the faults on the qubits the locations
act on (`routedBlk`) reporting `o` and every Pauli operator `P` on the qubits of the attempts, it
sends the operator of every path to `g` of its outcomes times some `Z`. A fault of the class of
`unionBlk` at a switch acts in addition on the attempts that the records do not choose; these are
dead after the switch, and the Pauli operators on them pass to the end. -/
theorem exists_kron_of_unionBlk (hS : D.IsSwitched) (hG : D.ChoiceGap)
    (r : (D.routedCM h2).ViewRealization R univ)
    (hr : r.Meets F ((D.routedCM h2).idealCond R) ((D.routedCM h2).regCond (D.unionBlk h2) R))
    {l : List (Fin (D.prog.length - 2 + 2))} (hl : l.Pairwise (· < ·)) {m : D.L → Bool}
    {A S : Type}
    (f : Matrix ((D.Q → F2) × R) ((D.Q → F2) × R) ℂ →ₗ[ℂ] Matrix (A × S) (A × S) ℂ)
    (g : (D.routedCM h2).OPath l → Matrix A A ℂ)
    (h : ∀ o, ∀ t ∈ (D.routedCM h2).branchSet F (fun x m => pauliMats (D.routedBlk h2 x m)) l m o,
      ∀ P ∈ (GenPauli.supportedOn D.attemptQubits : Subgroup (Pauli D.Q)),
        ∀ E : Matrix R R ℂ, ∃ Z, f ((Pauli.toMatrix P * t) ⊗ₖ E) = g o ⊗ₖ Z)
    (p : r.PIdx l) : ∃ Z, f (r.pOp l m p) = g (r.pOut l m p) ⊗ₖ Z :=
  r.exists_kron_of_deadBranch (U := fun x _ => D.unionBlk h2 x) hr (D.gateLocal_unionBlk h2)
    (fun _ _ _ hU hB => mem_coe.mpr (mem_sdiff.mpr ⟨hU, hB⟩))
    (fun _ _ _ hu => mem_attemptQubits_of_mem_sdiff h2 (mem_coe.mp hu))
    (deadAfter_routedCM h2 hS hG hl) f g h p

/-- **A linear identity against the class of `unionBlk`** (Gottesman, Section 14.3.3; AGP,
arXiv:quant-ph/0504218, §8.3): if a linear map vanishes on `(P t) ⊗ E` for every Pauli branch
`t` with the faults on the qubits the locations act on and every Pauli operator `P` on the qubits
of the attempts, it vanishes on the operator of every path of every realization of Definition
14.1 on the circuit with classical control with the constant blocks `unionBlk`, confined to `F`,
along a list of locations in increasing order. -/
theorem map_pOp_eq_zero_of_unionBlk (hS : D.IsSwitched) (hG : D.ChoiceGap)
    (r : (D.routedCM h2).ViewRealization R univ)
    (hr : r.Meets F ((D.routedCM h2).idealCond R) ((D.routedCM h2).regCond (D.unionBlk h2) R))
    {l : List (Fin (D.prog.length - 2 + 2))} (hl : l.Pairwise (· < ·)) {m : D.L → Bool}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Matrix ((D.Q → F2) × R) ((D.Q → F2) × R) ℂ →ₗ[ℂ] V)
    (h : ∀ o, ∀ t ∈ (D.routedCM h2).branchSet F (fun x m => pauliMats (D.routedBlk h2 x m)) l m o,
      ∀ P ∈ (GenPauli.supportedOn D.attemptQubits : Subgroup (Pauli D.Q)),
        ∀ E : Matrix R R ℂ, f ((Pauli.toMatrix P * t) ⊗ₖ E) = 0)
    (p : r.PIdx l) : f (r.pOp l m p) = 0 :=
  r.map_pOp_eq_zero_of_deadBranch (U := fun x _ => D.unionBlk h2 x) hr (D.gateLocal_unionBlk h2)
    (fun _ _ _ hU hB => mem_coe.mpr (mem_sdiff.mpr ⟨hU, hB⟩))
    (fun _ _ _ hu => mem_attemptQubits_of_mem_sdiff h2 (mem_coe.mp hu))
    (deadAfter_routedCM h2 hS hG hl) f h p

end SelectCircuit

end CSSTower
