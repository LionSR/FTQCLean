/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Cells
import FTQCLean.FT.Tower.SingleShotEngine.EngineNames

/-!
# The engine uses the outputs of the towers in place

In Gottesman (`arXiv:1310.2984v3`) the ancilla blocks are used where they are prepared. New
physical qubits are introduced by a preparation location at any point (line 113 of the source,
*Fresh ancilla qubits*), and gates may interact arbitrary pairs of qubits, "no matter where the two
qubits are physically located" (line 124, *Long-range gates*). The data is teleported through the
ancilla and "ends up in what was originally the second block of the ancilla" (line 441), by a
transversal Bell measurement "between corresponding physical qubits of the first ancilla block and
the former data block" (line 445); the ancilla is produced by a fault-tolerant simulation whose
concatenated blocks are "decoded level-by-level, resulting in an unencoded copy" of the ancilla
state (line 449). No location moves a prepared qubit to another place.

The physical program of the engine with the pairs as inputs (`Spec.progJ`) names the qubits of a
pair by fresh names `Spec.pairName c o` on the qubits `Fin B × Q` of a block register. This file
places the names on the qubits of the clock so that the engine acts on the output qubits of the
towers in place:

* `Spec.placeQ outQ` sends the name of qubit `o` of pair `c` to the output qubit `outQ c o` of a
  tower, and every other name to the qubit of its cell (`SingleShotSpace.cellQubit`).
* A counted operation of `Spec.progJ`, so placed, acts on no qubit of the block register: only on
  output qubits of towers and on syndrome ancillas (`Spec.placeQ_ne_inl`). The block register
  carries only the initial preparations, which are inert (`Spec.eq_l0_of_mem_supp_progJ`).
* Distinct operations at one time step act on disjoint placed qubits, for `outQ` injective
  (`Spec.disjoint_placeQ_of_clockTime_eq`).
* On a branch of the menu (a choice `u` of alternates), with `outQ` the output qubits of the
  chosen towers (`CSSProtocol.branchOutQ`), every location of the tower chosen for slot `c` is at
  the time step `t₀` of the slot or before, every operation of the engine on the placed qubit of a
  pair qubit of `c` is counted and after `t₀`, every location of the tower acting on an output
  qubit has the placed qubit among its qubits on the clock of the menu, and the disjointness holds
  (`CSSProtocol.menuLayout_inPlace`).

## Main statements

* `SingleShotBlocks.Phys.Spec.placeQ_ne_inl`
* `SingleShotBlocks.Phys.Spec.disjoint_placeQ_of_clockTime_eq`
* `SingleShotCSS.CSSProtocol.menuLayout_inPlace`

## Not covered

* The engine is placed here along `Spec.placeQ`, which is not injective on all names but is
  injective on the names the engine acts on (`SingleShotBlocks.Phys.Spec.injOn_placeQ`); the Born
  form of the composite law folds the engine onto the clock along it
  (`SingleShotBlocks.Phys.Spec.towerLawM_eq_jointBorn`,
  `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`), with one family of operators per
  branch; there is no single adaptive circuit of the towers and the engine on the clock.
* That a location of the chosen tower acts on each of its output qubits is a premise of the
  clause on the output qubits of `CSSProtocol.menuLayout_inPlace`, as the existence of one is a
  property of the tower (`FTQCLean.Tower.OutCirc.OutLocated`, the field
  `FTQCLean.Tower.OutCirc.IsTowerPrep.out_mem` for the preparations of the Steane towers). It is
  discharged for every tower of the menus of the protocols
  (`SingleShotCSS.CSSProtocol.outLocated_menuPT`,
  `SingleShotCSS.CSSProtocol.menuLayout_inPlace_outLocated`,
  `SingleShotCSSFamily.ctTeleProtocol_menu_out_located`); the clause here carries the premise,
  and the clause on the output qubits of the headline asserts the location and carries none.
* The space bound is proved for the in-place placement
  (`FTQCLean/FT/Tower/SingleShotEngine/Clock/InPlaceWidth.lean`), and it is a conjunct of the
  headline: the timeline in place (`SingleShotCSS.CSSProtocol.inPlaceTimeline`), in which the block
  register is never alive and an output qubit of a chosen tower lives on after the window of its
  tower up to the last operation of the engine on its pair qubit, serves the towers and the placed
  engine (`SingleShotCSS.CSSProtocol.inPlaceTimeline_serves`) and is no wider than the clock of the
  menu (`SingleShotCSS.CSSProtocol.inPlace_width_le_menu`,
  `SingleShotCSSFamily.ctTeleProtocol_inPlace_width_le`). Its limits: there is no joint layout
  of the towers and the placed engine, the initial preparations of the register stay at the time
  step `0` (uncounted, inert, and not in the timeline in place), and the candidate tower not
  chosen on a branch still runs in its window; its output qubits are then discarded.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, lines 113, 124, 441, 445 and 449
of the source, and Sections 5–7.
-/

open Finset CSSTower SingleShotCirc SingleShotSpace

namespace SingleShotSpace

/-- The qubit of the clock of a qubit of the engine is not a qubit of a tower. -/
theorem cellQubit_ne_inr_inr {B T : ℕ} {Q CX CZ ιT Out : Type}
    {X : ιT → FTQCLean.Tower.Circ Out} (r : SingleShotBlocks.Phys.Qubit B T Q CX CZ)
    (s : Σ k, (X k).Q) : cellQubit r ≠ .inr (.inr s) := by
  rcases r with a | a <;> simp [cellQubit]

end SingleShotSpace

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {ιT Out' : Type} {X : ιT → FTQCLean.Tower.Circ Out'}
  (outQ : Fin (Nt + Ni) → Q ⊕ Q → Σ k, (X k).Q)

/-- **The qubit of the clock of a name of the engine, used in place**: the name
`Spec.pairName c o` of qubit `o` of pair `c` is placed on the qubit `outQ c o` (an output qubit
of the tower that delivers pair `c`); every other name is placed on the qubit of its cell. -/
noncomputable def placeQ : E.Name → (Fin B × Q) ⊕ (Fin T × Fin B × (CX ⊕ CZ)) ⊕ Σ k, (X k).Q :=
  Function.extend E.pairIn (fun p => .inr (.inr (outQ p.1 p.2))) fun n => cellQubit n.1

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- Qubit `o` of pair `c` is placed on the output qubit `outQ c o`. -/
theorem placeQ_pairName (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    E.placeQ outQ (E.pairName c o) = .inr (.inr (outQ c o)) :=
  E.pairIn.injective.extend_apply _ _ ⟨c, o⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- A name that is not the name of a pair qubit is placed on the qubit of its cell. -/
theorem placeQ_of_notMem_range {n : E.Name} (hn : n ∉ Set.range E.pairIn) :
    E.placeQ outQ n = cellQubit n.1 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hn ⟨p, hp⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- A name on a syndrome ancilla is placed on that ancilla. -/
theorem placeQ_of_fst_eq_inr {n : E.Name} {a : Fin T × Fin B × (CX ⊕ CZ)} (h : n.1 = .inr a) :
    E.placeQ outQ n = .inr (.inl a) := by
  rw [E.placeQ_of_notMem_range outQ, h]
  · rfl
  rintro ⟨⟨c, o⟩, rfl⟩
  rw [pairIn_apply, pairName_apply, pairEmb_eq] at h
  cases h

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **Placed names on one qubit are names of one physical qubit**: for `outQ` injective, two
names placed on the same qubit of the clock are names of the same qubit of the engine. -/
theorem fst_eq_of_placeQ_eq
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    {n n' : E.Name} (h : E.placeQ outQ n = E.placeQ outQ n') : n.1 = n'.1 := by
  by_cases hn : n ∈ Set.range E.pairIn <;> by_cases hn' : n' ∈ Set.range E.pairIn
  · obtain ⟨⟨c, o⟩, rfl⟩ := hn
    obtain ⟨⟨c', o'⟩, rfl⟩ := hn'
    rw [pairIn_apply, pairIn_apply, placeQ_pairName, placeQ_pairName] at h
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1
      (hout (a₁ := ⟨c, o⟩) (a₂ := ⟨c', o'⟩) (Sum.inr_injective (Sum.inr_injective h)))
    rfl
  · obtain ⟨⟨c, o⟩, rfl⟩ := hn
    rw [pairIn_apply, placeQ_pairName, E.placeQ_of_notMem_range outQ hn'] at h
    exact absurd h.symm (cellQubit_ne_inr_inr _ _)
  · obtain ⟨⟨c', o'⟩, rfl⟩ := hn'
    rw [pairIn_apply, placeQ_pairName, E.placeQ_of_notMem_range outQ hn] at h
    exact absurd h (cellQubit_ne_inr_inr _ _)
  · rw [E.placeQ_of_notMem_range outQ hn, E.placeQ_of_notMem_range outQ hn'] at h
    exact cellQubit_injective h

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The names placed on an output qubit**: for `outQ` injective, the only name placed on the
output qubit `outQ c o` is the name of qubit `o` of pair `c`. -/
theorem eq_pairName_of_placeQ_eq
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    {n : E.Name} {c : Fin (Nt + Ni)} {o : Q ⊕ Q}
    (h : E.placeQ outQ n = E.placeQ outQ (E.pairName c o)) : n = E.pairName c o := by
  rw [placeQ_pairName] at h
  by_cases hn : n ∈ Set.range E.pairIn
  · obtain ⟨⟨c', o'⟩, rfl⟩ := hn
    rw [pairIn_apply, placeQ_pairName] at h
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.1
      (hout (a₁ := ⟨c', o'⟩) (a₂ := ⟨c, o⟩) (Sum.inr_injective (Sum.inr_injective h)))
    rfl
  · rw [E.placeQ_of_notMem_range outQ hn] at h
    exact absurd h (cellQubit_ne_inr_inr _ _)

/-- **The engine does not act on the qubits of the blocks**: placed in place, a counted operation
of `Spec.progJ` acts on output qubits of towers and on syndrome ancillas only, never on a qubit
`(i, q)` of the block register. -/
theorem placeQ_ne_inl {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) (cx : E.Counted x.1)
    {n : E.Name} (hn : n ∈ x.2.supp) (iq : Fin B × Q) : E.placeQ outQ n ≠ .inl iq := by
  rcases E.name_cases_of_mem_progJ hx hn with ⟨c, o, rfl⟩ | ⟨a, ha⟩ | ⟨iq', rfl, -⟩
  · rw [placeQ_pairName]
    exact Sum.inr_ne_inl
  · rw [E.placeQ_of_fst_eq_inr outQ ha]
    exact Sum.inr_ne_inl
  · exact absurd cx (E.not_counted_l0 iq')

/-- **Operations at one time step act on disjoint qubits, in place** (Gottesman
`arXiv:1310.2984v3`, line 111: no qubit is involved in more than one gate at a time): with the
engine starting at a positive round `P₀` of the clock and `outQ` injective, two distinct
operations of `Spec.progJ` at the same time step act on disjoint placed qubits. -/
theorem disjoint_placeQ_of_clockTime_eq {P₀ : ℕ} (hP₀ : 0 < P₀)
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    {x y : E.Lab × Op E.Name} (hx : x ∈ E.progJ) (hy : y ∈ E.progJ) (hxy : x ≠ y)
    (ht : E.clockTime P₀ x.1 = E.clockTime P₀ y.1) :
    (x.2.supp.map (E.placeQ outQ)).Disjoint (y.2.supp.map (E.placeQ outQ)) := by
  intro r hrx hry
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hrx
  obtain ⟨n', hn', he⟩ := List.mem_map.1 hry
  refine E.disjoint_fst_of_clockTime_eq hP₀ hx hy hxy ht (List.mem_map_of_mem hn) ?_
  rw [E.fst_eq_of_placeQ_eq outQ hout he.symm]
  exact List.mem_map_of_mem hn'

end SingleShotBlocks.Phys.Spec

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The output qubits of the towers of a branch**: on the choice `u` of alternates, qubit `o`
of pair `c` is the output qubit `o` of the tower `menuPick Ni u c` chosen for slot `c`. -/
noncomputable def branchOutQ (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (u : Fin Nt → Bool) (c : Fin (Nt + Ni))
    (o : Qb κ ι ⊕ Qb κ ι) :
    Σ k, (Pr.menuTowers alt Zs k).Q :=
  ⟨menuPick Ni u c, (Pr.menuPT alt Zs (menuPick Ni u c)).out.out o⟩

/-- Distinct pair qubits of a branch have distinct output qubits: the chosen towers of distinct
slots are distinct, and the output qubits of one tower are distinct. -/
theorem branchOutQ_injective (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (u : Fin Nt → Bool) :
    Function.Injective fun p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι =>
      Pr.branchOutQ alt Zs u p.1 p.2 := by
  rintro ⟨c, o⟩ ⟨c', o'⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := (menuPick Ni u).injective h₁
  obtain rfl := (Pr.menuPT alt Zs (menuPick Ni u c)).out.out.injective (eq_of_heq h₂)
  rfl

/-- **A branch of the menu as one schedule on the output qubits of its towers, used in place**
(Gottesman `arXiv:1310.2984v3`, lines 113, 124, 441, 445 and 449: the ancilla blocks are used
where they are prepared, by gates between arbitrary qubits; line 111: no qubit in two gates at
one time step). For the choice `u` of alternates, place the engine with `outQ = branchOutQ u`
(qubit `o` of pair `c` on the output qubit `o` of the tower `menuPick Ni u c` chosen for slot
`c`), and let `t₀ c = (finAddFlip c + 1) period (s S₀ + 2)` be the first time step of the protocol
step in which pair `c` is injected. Under the guarantees of the menu:
* (a) every location of the tower chosen for slot `c` is at the time step `t₀ c` or before;
* (b) every operation of `Spec.progJ` acting on a name placed on the placed qubit of qubit `o` of
  pair `c` is a counted operation at a time step after `t₀ c` on the clock of the menu;
* (c) every location of the tower chosen for slot `c` that acts on its output qubit `o` has the
  placed qubit of qubit `o` of pair `c` among its qubits on the clock of the menu;
* (d) two distinct operations of `Spec.progJ` at one time step act on disjoint placed qubits.

Statement (c) is conditional on a location acting on the output qubit; its existence is a
property of the tower (`OutCirc.IsTowerPrep.out_mem`), not of the menu. -/
theorem menuLayout_inPlace {alt : Fin Nt → PairPrep H}
    {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)} {C : ℕ} {C' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C C') (u : Fin Nt → Bool) :
    (∀ c (l : (Pr.menuTowers alt Zs (menuPick Ni u c)).Loc),
        (Pr.menuLayout alt Zs).time (.inr (.inr ⟨menuPick Ni u c, l⟩)) ≤
          ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2))) ∧
      (∀ c o, ∀ x ∈ (Pr.physSpec hinj d).progJ, ∀ n ∈ x.2.supp,
        (Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u) n =
          (Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u)
            ((Pr.physSpec hinj d).pairName c o) →
        ∃ c', x.1 = .inl c' ∧ ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) <
          (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c'))) ∧
      (∀ c o (l : (Pr.menuTowers alt Zs (menuPick Ni u c)).Loc),
        (Pr.menuPT alt Zs (menuPick Ni u c)).out.out o ∈
            ((Pr.menuTowers alt Zs (menuPick Ni u c)).frag.op l).support →
          (Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u)
              ((Pr.physSpec hinj d).pairName c o) ∈
            (Pr.menuLayout alt Zs).qubits (.inr (.inr ⟨menuPick Ni u c, l⟩))) ∧
      ∀ x ∈ (Pr.physSpec hinj d).progJ, ∀ y ∈ (Pr.physSpec hinj d).progJ, x ≠ y →
        (Pr.physSpec hinj d).clockTime Pr.period x.1 =
          (Pr.physSpec hinj d).clockTime Pr.period y.1 →
        (x.2.supp.map ((Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u))).Disjoint
          (y.2.supp.map ((Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u))) := by
  have hst : ∀ c, (menuStep Nt Ni (menuPick Ni u c) : ℕ) = finAddFlip c := fun c => by
    rw [menuStep, menuSlot_menuPick]
  have hout := Pr.branchOutQ_injective alt Zs u
  refine ⟨fun c l => ?_, fun c o x hx n hn he => ?_, fun c o l hl => ?_,
    fun x hx y hy hxy ht => (Pr.physSpec hinj d).disjoint_placeQ_of_clockTime_eq _ Pr.period_pos
      hout hx hy hxy ht⟩
  · have h₁ := h.tower_end (menuPick Ni u c)
    have h₂ := (Pr.menuPT alt Zs (menuPick Ni u c)).sched.time_lt_depth l
    change Pr.menuTowerStart alt Zs (menuPick Ni u c) +
      (Pr.menuPT alt Zs (menuPick Ni u c)).sched.time l ≤ _
    rw [← hst c]
    omega
  · rw [← hst c]
    have hmem := (Pr.physSpec hinj d).eq_pairName_of_placeQ_eq _ hout he ▸ hn
    rw [← menuSlot_menuPick u c] at hmem
    exact (Pr.menu_time_pairName hinj d h (menuPick Ni u c) o).2 x hx hmem
  · rw [SingleShotBlocks.Phys.Spec.placeQ_pairName]
    exact Finset.mem_map.2 ⟨_, Finset.mem_map.2 ⟨_, hl, rfl⟩, rfl⟩

end SingleShotCSS.CSSProtocol
