/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysClockInPlace
import FTQCLean.FT.Tower.PhysClockComplete
import FTQCLean.FT.Tower.PhysClockOrder
import FTQCLean.FT.HGPSingleShotMenuWidth
import FTQCLean.FT.SingleShotPairTowerOutLocated

/-!
# The space of the engine used in place

In Gottesman (`arXiv:1310.2984v3`) the ancilla blocks are used where they are prepared (lines
113, 124, 441, 445 and 449 of the source), and the space bound of Theorem 1 (line 150; eq.
(totalqubits), line 627) counts the qubits that exist at one time. `SingleShotCSS.CSSProtocol.
menuLayout_inPlace` places the engine on the output qubits of the chosen towers of a branch. This
file gives the timeline of that placement and shows that it is no wider than the clock of the
menu (`CSSProtocol.menuTimeline`), so the space bound proved for the clock holds in place.

* **The timeline in place** (`CSSProtocol.inPlaceTimeline`): the qubits of the block register are
  never alive (the engine does not act on them, `Spec.placeQ_ne_inl`; their initial preparations,
  which are not counted locations and carry no fault, are inert, `Spec.eq_l0_of_mem_supp_progJ`);
  the syndrome ancillas are alive as on the clock; a qubit of a tower is alive in the window of
  the tower, and an output qubit of a chosen tower beyond it, up to the last time step of an
  operation of the engine on the pair qubit placed on it (`Spec.pairLast`).
* **It serves the placed program** (`CSSProtocol.inPlaceTimeline_serves`): every location of a
  tower acts on qubits alive at its time step, every counted operation of the engine acts on
  placed qubits alive at its time step, and distinct operations at one time step act on disjoint
  placed qubits.
* **It is no wider than the clock** (`CSSProtocol.inPlace_width_le_menu`): at every time step the
  qubits alive in place map injectively to qubits alive on the clock, an output qubit beyond its
  window to the data qubit of the block register on which its pair qubit lives. Two pair qubits
  on one data qubit are not both alive past their windows at one time step: at that time step
  each carries a counted operation (`Spec.exists_progJ_of_lt_of_le`), and distinct operations at
  one time step act on distinct physical qubits (`Spec.disjoint_fst_of_clockTime_eq`), while one
  operation acts on at most one lifetime of each qubit (`Spec.eq_of_mem_supp_progJ_of_fst_eq`).
* **The space bound in place** (`CSSProtocol.menu_inPlace_width_le`): with the hypotheses of
  `CSSProtocol.menu_width_le`, at most `space` qubits are alive in place at every time step.
* **The located clause without premise** (`CSSProtocol.menuLayout_inPlace_outLocated`): for towers
  acting on every output qubit, every output qubit of a chosen tower has a location of the tower
  that carries the placed qubit of its pair qubit.

## Main definitions

* `SingleShotBlocks.Phys.Spec.pairLast`
* `SingleShotCSS.CSSProtocol.inPlaceTimeline`

## Main statements

* `FTQCLean.Timeline.width_le_of_injOn`
* `SingleShotCSS.CSSProtocol.inPlaceTimeline_serves`
* `SingleShotCSS.CSSProtocol.inPlace_width_le_menu`
* `SingleShotCSS.CSSProtocol.menu_inPlace_width_le`
* `SingleShotCSS.CSSProtocol.menuLayout_inPlace_outLocated`

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1, lines 95, 111, 113,
124, 150, 441, 445, 449 and 627 of the source.
-/

open Finset CSSTower SingleShotCirc SingleShotSpace

namespace FTQCLean.Timeline

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Fewer qubits alive by an injection**: if a map sends the qubits alive at the time step `t`
in `τ'` injectively to qubits alive at `t` in `τ`, then at most as many qubits are alive at `t`
in `τ'` as in `τ`. -/
theorem card_alive_le_of_injOn (τ : Timeline α) (τ' : Timeline β) {t : ℕ} (f : β → α)
    (hf : ∀ q ∈ τ'.alive t, f q ∈ τ.alive t) (hinj : Set.InjOn f (τ'.alive t)) :
    #(τ'.alive t) ≤ #(τ.alive t) :=
  card_le_card_of_injOn f (fun q hq => hf q hq) hinj

/-- **A narrower timeline by injections**: if at every time step `t ≤ D` some map sends the
qubits alive in `τ'` injectively to qubits alive in `τ`, the width of `τ'` up to `D` is at most
that of `τ`. -/
theorem width_le_of_injOn (τ : Timeline α) (τ' : Timeline β) (D : ℕ)
    (h : ∀ t ≤ D, ∃ f : β → α, (∀ q ∈ τ'.alive t, f q ∈ τ.alive t) ∧ Set.InjOn f (τ'.alive t)) :
    τ'.width D ≤ τ.width D :=
  τ'.width_le_iff.2 fun t ht =>
    let ⟨f, hf, hinj⟩ := h t ht
    (card_alive_le_of_injOn τ τ' f hf hinj).trans (τ.card_alive_le_width ht)

end FTQCLean.Timeline

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **Every label is on the clock no later than the last read-out**: with the engine starting at
round `P₀`, the clock time of a label is at most the time step `(P₀ + T) (s S₀ + 2)` of the
read-out at the end of the last round. -/
theorem clockTime_le (P₀ : ℕ) (l : E.Lab) : E.clockTime P₀ l ≤ (P₀ + T) * (E.s * E.S₀ + 2) := by
  rcases l with (l | ⟨b, i, q⟩) | l
  · have h₁ := (E.clockTime_engine_lt P₀ l).2
    have h₂ := Nat.mul_le_mul_right (E.s * E.S₀ + 2) (show P₀ + l.1 + 1 ≤ P₀ + T by omega)
    omega
  · have hb := b.isLt
    exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.zero_le _

/-- **One operation acts on one lifetime of each qubit**: two names that an operation of
`Spec.progJ` acts on and that name the same physical qubit are equal (the unfolded program tags
every qubit of an operation with its current lifetime, `CSSTower.mem_unfoldL`). -/
theorem eq_of_mem_supp_progJ_of_fst_eq {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ)
    {n n' : E.Name} (hn : n ∈ x.2.supp) (hn' : n' ∈ x.2.supp) (h : n.1 = n'.1) : n = n' := by
  obtain ⟨x₀, -, g, rfl⟩ := mem_unfoldL (List.mem_filter.1 hx).1
  simp only [Op.supp_tagged, List.mem_map] at hn hn'
  obtain ⟨r, -, rfl⟩ := hn
  obtain ⟨r', -, rfl⟩ := hn'
  obtain rfl : r = r' := h
  rfl

open Classical in
/-- **The last time step of a pair qubit**: the largest clock time, with the engine starting at
round `P₀`, of an operation of `Spec.progJ` acting on the fresh name `Spec.pairName c o` of qubit
`o` of pair `c` (`0` if there is none). -/
noncomputable def pairLast (P₀ : ℕ) (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : ℕ :=
  (((E.progJ.filter fun x => E.pairName c o ∈ x.2.supp).map fun x =>
    E.clockTime P₀ x.1).toFinset).sup id

/-- An operation on a pair qubit is no later than its last time step. -/
theorem clockTime_le_pairLast (P₀ : ℕ) {c : Fin (Nt + Ni)} {o : Q ⊕ Q}
    {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) (hn : E.pairName c o ∈ x.2.supp) :
    E.clockTime P₀ x.1 ≤ E.pairLast P₀ c o := by
  classical
  refine le_sup (f := id) (List.mem_toFinset.2 (List.mem_map.2 ⟨x, ?_, rfl⟩))
  exact List.mem_filter.2 ⟨hx, decide_eq_true hn⟩

/-- **A positive time step up to the last one is reached by an operation on the pair qubit.** -/
theorem exists_le_clockTime_of_le_pairLast (P₀ : ℕ) {c : Fin (Nt + Ni)} {o : Q ⊕ Q} {u : ℕ}
    (hu : 0 < u) (h : u ≤ E.pairLast P₀ c o) :
    ∃ x ∈ E.progJ, E.pairName c o ∈ x.2.supp ∧ u ≤ E.clockTime P₀ x.1 := by
  classical
  obtain ⟨b, hb, hub⟩ := (Finset.le_sup_iff (f := id) hu).1 h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
  obtain ⟨hx, hn⟩ := List.mem_filter.1 hx
  exact ⟨x, hx, of_decide_eq_true hn, hub⟩

/-- The last time step of a pair qubit is no later than the last read-out (`clockTime_le`). -/
theorem pairLast_le (P₀ : ℕ) (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    E.pairLast P₀ c o ≤ (P₀ + T) * (E.s * E.S₀ + 2) :=
  Finset.sup_le fun b hb => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
    exact E.clockTime_le P₀ x.1

/-- **Two pair qubits on one data qubit are not both in use at one time step** (Gottesman
`arXiv:1310.2984v3`, line 111: no qubit is involved in more than one gate at a time). With the
engine starting at a positive round `P₀`, let qubit `o` of pair `c` and qubit `o'` of pair `c'`
live on the same data qubit (`Spec.pairEmb c o = Spec.pairEmb c' o'`), and let the time step `u`
be after the read-out time step of the injection round of each pair and no later than the last
time step of each pair qubit. Then the two pair qubits are equal: at `u` a counted operation acts
on each (`exists_progJ_of_lt_of_le`), distinct operations at one time step act on distinct
physical qubits (`disjoint_fst_of_clockTime_eq`), and one operation acts on one lifetime of each
qubit (`eq_of_mem_supp_progJ_of_fst_eq`). -/
theorem eq_of_pairEmb_eq_of_le_pairLast {P₀ : ℕ} (hP₀ : 0 < P₀) {c c' : Fin (Nt + Ni)}
    {o o' : Q ⊕ Q} {u : ℕ} (h₁ : (P₀ + E.pairRound c) * (E.s * E.S₀ + 2) < u)
    (h₂ : u ≤ E.pairLast P₀ c o) (h₁' : (P₀ + E.pairRound c') * (E.s * E.S₀ + 2) < u)
    (h₂' : u ≤ E.pairLast P₀ c' o') (he : E.pairEmb c o = E.pairEmb c' o') :
    c = c' ∧ o = o' := by
  obtain ⟨x, hx, hn, hxu⟩ := E.exists_le_clockTime_of_le_pairLast P₀ (by omega) h₂
  obtain ⟨y, hy, -, hny, hyu⟩ := E.exists_progJ_of_lt_of_le P₀ hx hn h₁ hxu
  obtain ⟨x', hx', hn', hxu'⟩ := E.exists_le_clockTime_of_le_pairLast P₀ (by omega) h₂'
  obtain ⟨y', hy', -, hny', hyu'⟩ := E.exists_progJ_of_lt_of_le P₀ hx' hn' h₁' hxu'
  by_cases hyy : y = y'
  · subst hyy
    exact E.eq_of_pairName_eq (E.eq_of_mem_supp_progJ_of_fst_eq hy hny hny' he)
  · have hm := List.mem_map_of_mem (f := Prod.fst) hny'
    rw [show (E.pairName c' o').1 = (E.pairName c o).1 from he.symm] at hm
    exact (E.disjoint_fst_of_clockTime_eq hP₀ hy hy' hyy (hyu.trans hyu'.symm)
      (List.mem_map_of_mem (f := Prod.fst) hny) hm).elim

end SingleShotBlocks.Phys.Spec

namespace SingleShotCSS.CSSProtocol

open HGPSSF FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)
  (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)

/-- **The output qubits of the chosen towers on the clock of the menu**: on the choice `u` of
alternates, the qubit of the clock of the output qubit `o` of the tower chosen for slot `c`
(`branchOutQ`). -/
noncomputable def branchClockQ (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (u : Fin Nt → Bool)
    (p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) :
    (Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
      Σ k, (Pr.menuTowers alt Zs k).Q :=
  .inr (.inr (Pr.branchOutQ alt Zs u p.1 p.2))

/-- Distinct pair qubits of a branch have distinct output qubits on the clock
(`branchOutQ_injective`). -/
theorem branchClockQ_injective (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (u : Fin Nt → Bool) :
    Function.Injective (Pr.branchClockQ alt Zs u) := fun _ _ h =>
  Pr.branchOutQ_injective alt Zs u (Sum.inr_injective (Sum.inr_injective h))

/-- **The timeline of a branch used in place** (Gottesman `arXiv:1310.2984v3`, lines 113, 124,
441, 445 and 449: the ancilla blocks are used where they are prepared; Sections 6–7: ancillas and
factory qubits exist only while they are used). For the choice `u` of alternates, with the engine
`Pr.physSpec hinj d` placed on the output qubits of the chosen towers
(`menuLayout_inPlace`), on the qubits of the clock of the menu:
* a qubit of the block register is never alive (birth `1`, death `0`, as in
  `CircuitLayout.lifetime`): no counted operation acts on it (`Spec.placeQ_ne_inl`), and its
  initial preparation, which is not a counted location and carries no fault, is inert
  (`Spec.eq_l0_of_mem_supp_progJ`);
* a syndrome ancilla is alive as on the clock of the menu (`menuTimeline`);
* a qubit of a tower is born at the start of the window of the tower, and dies at the end of the
  window, or, for the output qubit `o` of the tower chosen for slot `c`, at the later of the end
  of the window and the last time step of an operation of the engine on qubit `o` of pair `c`
  (`Spec.pairLast`). -/
noncomputable def inPlaceTimeline (alt : Fin Nt → PairPrep H)
    (Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)) (u : Fin Nt → Bool) :
    Timeline ((Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
      Σ k, (Pr.menuTowers alt Zs k).Q) where
  birth := Sum.elim (fun _ => 1) fun y => (Pr.menuTimeline alt Zs).birth (.inr y)
  death := Function.extend (Pr.branchClockQ alt Zs u)
    (fun p => max ((Pr.menuTimeline alt Zs).death (Pr.branchClockQ alt Zs u p))
      ((Pr.physSpec hinj d).pairLast Pr.period p.1 p.2))
    (Sum.elim (fun _ => 0) fun y => (Pr.menuTimeline alt Zs).death (.inr y))

variable {Pr hinj d} {alt : Fin Nt → PairPrep H} {Zs : Fin (Nt + Ni) → PairTower Unit (Qb κ ι)}
  {u : Fin Nt → Bool}

/-- **The death of an output qubit of a chosen tower**: the later of the end of the window and
the last time step of the pair qubit placed on it. -/
theorem inPlaceTimeline_death_branchClockQ (p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) :
    (Pr.inPlaceTimeline hinj d alt Zs u).death (Pr.branchClockQ alt Zs u p) =
      max ((Pr.menuTimeline alt Zs).death (Pr.branchClockQ alt Zs u p))
        ((Pr.physSpec hinj d).pairLast Pr.period p.1 p.2) := by
  dsimp only [inPlaceTimeline]
  exact (Pr.branchClockQ_injective alt Zs u).extend_apply _ _ p

/-- The death of a qubit that is not an output qubit of a chosen tower. -/
theorem inPlaceTimeline_death_of_notMem
    {x : (Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
      Σ k, (Pr.menuTowers alt Zs k).Q} (hx : ∀ p, Pr.branchClockQ alt Zs u p ≠ x) :
    (Pr.inPlaceTimeline hinj d alt Zs u).death x =
      Sum.elim (fun _ => 0) (fun y => (Pr.menuTimeline alt Zs).death (.inr y)) x := by
  dsimp only [inPlaceTimeline]
  exact Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx p hp

/-- **No qubit of the block register is alive in place.** -/
theorem notMem_inPlaceTimeline_alive_inl (t : ℕ) (iq : Fin B × Qb κ ι) :
    .inl iq ∉ (Pr.inPlaceTimeline hinj d alt Zs u).alive t := by
  intro h
  have hb := ((Pr.inPlaceTimeline hinj d alt Zs u).mem_alive.1 h)
  rw [inPlaceTimeline_death_of_notMem fun p => Sum.inr_ne_inl] at hb
  exact absurd (hb.1.trans hb.2) (by simp [inPlaceTimeline])

/-- A qubit outside the block register dies no earlier in place than on the clock of the menu. -/
theorem le_inPlaceTimeline_death
    (y : (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ Σ k, (Pr.menuTowers alt Zs k).Q) :
    (Pr.menuTimeline alt Zs).death (.inr y) ≤
      (Pr.inPlaceTimeline hinj d alt Zs u).death (.inr y) := by
  by_cases hy : ∃ p, Pr.branchClockQ alt Zs u p = .inr y
  · obtain ⟨p, hp⟩ := hy
    rw [← hp, inPlaceTimeline_death_branchClockQ]
    exact le_max_left _ _
  · rw [inPlaceTimeline_death_of_notMem fun p hp => hy ⟨p, hp⟩]
    rfl

/-- **Alive in place up to the death on the clock means alive on the clock.** -/
theorem mem_menuTimeline_alive_of_le {t : ℕ}
    {x : (Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
      Σ k, (Pr.menuTowers alt Zs k).Q}
    (hx : x ∈ (Pr.inPlaceTimeline hinj d alt Zs u).alive t)
    (ht : t ≤ (Pr.menuTimeline alt Zs).death x) : x ∈ (Pr.menuTimeline alt Zs).alive t := by
  rcases x with iq | y
  · exact absurd hx (notMem_inPlaceTimeline_alive_inl t iq)
  · exact (Pr.menuTimeline alt Zs).mem_alive.2
      ⟨((Pr.inPlaceTimeline hinj d alt Zs u).mem_alive.1 hx).1, ht⟩

/-- **Alive in place beyond the death on the clock**: the qubit is the output qubit of a chosen
tower, and the time step is no later than the last time step of the pair qubit placed on it. -/
theorem exists_branchClockQ_of_lt {t : ℕ}
    {x : (Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
      Σ k, (Pr.menuTowers alt Zs k).Q}
    (hx : x ∈ (Pr.inPlaceTimeline hinj d alt Zs u).alive t)
    (ht : (Pr.menuTimeline alt Zs).death x < t) :
    ∃ p, x = Pr.branchClockQ alt Zs u p ∧ t ≤ (Pr.physSpec hinj d).pairLast Pr.period p.1 p.2 := by
  have hd := ((Pr.inPlaceTimeline hinj d alt Zs u).mem_alive.1 hx).2
  by_cases hp : ∃ p, Pr.branchClockQ alt Zs u p = x
  · obtain ⟨p, rfl⟩ := hp
    rw [inPlaceTimeline_death_branchClockQ] at hd
    exact ⟨p, rfl, (le_max_iff.1 hd).resolve_left (by omega)⟩
  · rw [inPlaceTimeline_death_of_notMem fun p h => hp ⟨p, h⟩] at hd
    rcases x with iq | y
    · exact absurd hx (notMem_inPlaceTimeline_alive_inl t iq)
    · exact absurd hd (by simpa using ht)

/-- **The timeline in place serves the placed program** (Gottesman `arXiv:1310.2984v3`, line 95:
a location acts on its qubits at its time step; line 111: no qubit is involved in more than one
gate at a time). Under the guarantees of the menu, for the choice `u` of alternates:
* (a) every location of a tower of the menu acts on qubits alive in place at its time step on the
  clock of the menu;
* (b) every counted operation of the engine `Spec.progJ` acts on placed qubits
  (`Spec.placeQ (branchOutQ u)`) alive in place at its time step on the clock;
* (c) two distinct operations of `Spec.progJ` at one time step act on disjoint placed qubits
  (`Spec.disjoint_placeQ_of_clockTime_eq`).
The initial preparations of the block register, which are not counted, are not served: they are
inert (`Spec.eq_l0_of_mem_supp_progJ`). -/
theorem inPlaceTimeline_serves {C : ℕ} {C' : ℝ} (h : Pr.MenuGuarantee alt Zs C C') :
    (∀ k (l : (Pr.menuTowers alt Zs k).Loc),
      ∀ x ∈ (Pr.menuLayout alt Zs).qubits (.inr (.inr ⟨k, l⟩)),
        (Pr.inPlaceTimeline hinj d alt Zs u).birth x ≤
            (Pr.menuLayout alt Zs).time (.inr (.inr ⟨k, l⟩)) ∧
          (Pr.menuLayout alt Zs).time (.inr (.inr ⟨k, l⟩)) ≤
            (Pr.inPlaceTimeline hinj d alt Zs u).death x) ∧
      (∀ x ∈ (Pr.physSpec hinj d).progJ, (Pr.physSpec hinj d).Counted x.1 → ∀ n ∈ x.2.supp,
        (Pr.inPlaceTimeline hinj d alt Zs u).birth
            ((Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u) n) ≤
          (Pr.physSpec hinj d).clockTime Pr.period x.1 ∧
        (Pr.physSpec hinj d).clockTime Pr.period x.1 ≤
          (Pr.inPlaceTimeline hinj d alt Zs u).death
            ((Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u) n)) ∧
      ∀ x ∈ (Pr.physSpec hinj d).progJ, ∀ y ∈ (Pr.physSpec hinj d).progJ, x ≠ y →
        (Pr.physSpec hinj d).clockTime Pr.period x.1 =
          (Pr.physSpec hinj d).clockTime Pr.period y.1 →
        (x.2.supp.map ((Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u))).Disjoint
          (y.2.supp.map ((Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u))) := by
  have hsS : (Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀ = Pr.s * Pr.S₀ := rfl
  refine ⟨fun k l x hx => ?_, fun x hx cx n hn => ?_, fun x hx y hy hxy ht =>
    (Pr.physSpec hinj d).disjoint_placeQ_of_clockTime_eq _ Pr.period_pos
      (Pr.branchOutQ_injective alt Zs u) hx hy hxy ht⟩
  · have hs := h.serves.alive _ x hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact ⟨hs.1, hs.2.trans (le_inPlaceTimeline_death _)⟩
  rcases (Pr.physSpec hinj d).name_cases_of_mem_progJ hx hn with
    ⟨c, o, rfl⟩ | ⟨a, ha⟩ | ⟨iq, rfl, -⟩
  · rw [SingleShotBlocks.Phys.Spec.placeQ_pairName]
    have hlt := ((Pr.physSpec hinj d).counted_of_mem_progJ_pairName Pr.period hx hn).2
    rw [pairRound_physSpec, hsS] at hlt
    have hst : (menuStep Nt Ni (menuPick Ni u c) : ℕ) = finAddFlip c := by
      rw [menuStep, menuSlot_menuPick]
    have hK : ((finAddFlip c : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) =
        (Pr.period + Pr.period * (finAddFlip c : ℕ)) * (Pr.s * Pr.S₀ + 2) := by ring
    have hb : (Pr.inPlaceTimeline hinj d alt Zs u).birth
        (.inr (.inr (Pr.branchOutQ alt Zs u c o))) = Pr.menuTowerWindow (menuPick Ni u c) := rfl
    refine ⟨?_, ((Pr.physSpec hinj d).clockTime_le_pairLast Pr.period hx hn).trans
      ((le_max_right _ _).trans_eq (inPlaceTimeline_death_branchClockQ ⟨c, o⟩).symm)⟩
    rw [hb, menuTowerWindow, stepEnd, hst]
    omega
  · obtain ⟨c₀, hc₀⟩ := cx
    rw [(Pr.physSpec hinj d).placeQ_of_fst_eq_inr _ ha]
    obtain ⟨c', hq, ht⟩ := (Pr.exists_menuCell_of_mem_progJ hinj d alt Zs hx hc₀).2 n hn
    have hs := h.serves.alive _ (cellQubit n.1) (by rw [hq]; exact mem_singleton_self _)
    have htc : (Pr.menuLayout alt Zs).time (Equiv.sumAssoc _ _ _ (.inl c')) =
        (Pr.physSpec hinj d).clockTime Pr.period x.1 :=
      ht.trans ((Pr.menuLayout_time_eq_clockTime hinj d alt Zs c₀).trans (by rw [hc₀]))
    rw [htc, ha] at hs
    exact ⟨hs.1, hs.2.trans (le_inPlaceTimeline_death _)⟩
  · exact absurd cx ((Pr.physSpec hinj d).not_counted_l0 iq)

/-- **An output qubit of a chosen tower is alive on the clock up to the injection of its pair**
(Gottesman `arXiv:1310.2984v3`, line 95): under the guarantees of a menu whose towers have
wait-complete schedules and act on every output qubit, the output qubit `o` of the tower chosen
for slot `c` dies on the clock of the menu no earlier than the first time step
`(finAddFlip c + 1) period (s S₀ + 2)` of the protocol step in which pair `c` is injected: a
location of the menu acts on it at that time step (`MenuGuarantee.exists_out_located`). -/
theorem le_menuTimeline_death_branchClockQ {C : ℕ} {C' : ℝ} (h : Pr.MenuGuarantee alt Zs C C')
    (hwc : ∀ t, (Pr.menuPT alt Zs t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zs t).out.out))
    (hloc : ∀ t, (Pr.menuPT alt Zs t).out.OutLocated) (p : Σ _ : Fin (Nt + Ni), Qb κ ι ⊕ Qb κ ι) :
    ((finAddFlip p.1 : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) ≤
      (Pr.menuTimeline alt Zs).death (Pr.branchClockQ alt Zs u p) := by
  obtain ⟨c, o⟩ := p
  have hst : (menuStep Nt Ni (menuPick Ni u c) : ℕ) = finAddFlip c := by
    rw [menuStep, menuSlot_menuPick]
  obtain ⟨l₀, -, hall⟩ := MenuGuarantee.exists_out_located Pr h hwc hloc (menuPick Ni u c) o
  have htime : (Pr.menuLayout alt Zs).time (.inr (.inr ⟨menuPick Ni u c, l₀⟩)) ≤
      ((menuStep Nt Ni (menuPick Ni u c) : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) := by
    have h₁ := h.tower_end (menuPick Ni u c)
    have h₂ := (Pr.menuPT alt Zs (menuPick Ni u c)).sched.time_lt_depth l₀
    change Pr.menuTowerStart alt Zs (menuPick Ni u c) +
      (Pr.menuPT alt Zs (menuPick Ni u c)).sched.time l₀ ≤ _
    omega
  obtain ⟨l, hl, hlt⟩ := hall _ htime le_rfl
  have hd := (h.serves.alive l _ hl).2
  rw [hlt, hst] at hd
  exact hd

/-- **The width in place is at most the width of the clock of the menu** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, line 150, and eq. (totalqubits), line 627: the space counts the
qubits that exist at one time). Under the guarantees of a menu whose towers have wait-complete
schedules and act on every output qubit, for every choice `u` of alternates and every horizon
`D`, the width of the timeline in place (`inPlaceTimeline`) is at most the width of the clock of
the menu (`menuTimeline`). At every time step the qubits alive in place map injectively to qubits
alive on the clock: every qubit to itself, except an output qubit of a chosen tower beyond its
death on the clock, which goes to the data qubit `Spec.pairEmb c o` of the block register on
which its pair qubit lives (`Spec.eq_of_pairEmb_eq_of_le_pairLast`). -/
theorem inPlace_width_le_menu {C : ℕ} {C' : ℝ} (h : Pr.MenuGuarantee alt Zs C C')
    (hwc : ∀ t, (Pr.menuPT alt Zs t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zs t).out.out))
    (hloc : ∀ t, (Pr.menuPT alt Zs t).out.OutLocated) (D : ℕ) :
    (Pr.inPlaceTimeline hinj d alt Zs u).width D ≤ (Pr.menuTimeline alt Zs).width D := by
  have hsS : (Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀ = Pr.s * Pr.S₀ := rfl
  -- the data qubit of the block register of a pair qubit
  set g := Function.extend (Pr.branchClockQ alt Zs u)
    (fun p => (.inl ((Pr.physSpec hinj d).pairBlock p.1 p.2, Sum.elim id id p.2) :
      (Fin B × Qb κ ι) ⊕ (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕
        Σ k, (Pr.menuTowers alt Zs k).Q)) id
  have hgp : ∀ p, g (Pr.branchClockQ alt Zs u p) =
      .inl ((Pr.physSpec hinj d).pairBlock p.1 p.2, Sum.elim id id p.2) := fun p =>
    (Pr.branchClockQ_injective alt Zs u).extend_apply _ _ p
  refine Timeline.width_le_of_injOn _ _ D fun t _ =>
    ⟨fun x => if t ≤ (Pr.menuTimeline alt Zs).death x then x else g x, fun x hx => ?_,
      fun x hx y hy hxy => ?_⟩
  · dsimp only
    split_ifs with ht
    · exact mem_menuTimeline_alive_of_le hx ht
    · obtain ⟨p, rfl, hp⟩ := exists_branchClockQ_of_lt hx (not_le.1 ht)
      rw [hgp]
      exact (Pr.menuTimeline alt Zs).mem_alive.2
        ⟨Nat.zero_le _, hp.trans ((Pr.physSpec hinj d).pairLast_le Pr.period p.1 p.2)⟩
  · simp only at hxy
    split_ifs at hxy with hx' hy' hy'
    · exact hxy
    · obtain ⟨p, rfl, -⟩ := exists_branchClockQ_of_lt hy (not_le.1 hy')
      rw [hgp] at hxy
      rcases x with iq | z
      · exact absurd hx (notMem_inPlaceTimeline_alive_inl t iq)
      · exact absurd hxy Sum.inr_ne_inl
    · obtain ⟨p, rfl, -⟩ := exists_branchClockQ_of_lt hx (not_le.1 hx')
      rw [hgp] at hxy
      rcases y with iq | z
      · exact absurd hy (notMem_inPlaceTimeline_alive_inl t iq)
      · exact absurd hxy.symm Sum.inr_ne_inl
    · obtain ⟨⟨c, o⟩, rfl, hp⟩ := exists_branchClockQ_of_lt hx (not_le.1 hx')
      obtain ⟨⟨c', o'⟩, rfl, hp'⟩ := exists_branchClockQ_of_lt hy (not_le.1 hy')
      rw [hgp, hgp] at hxy
      have he : (Pr.physSpec hinj d).pairEmb c o = (Pr.physSpec hinj d).pairEmb c' o' := by
        rw [SingleShotBlocks.Phys.Spec.pairEmb_eq, SingleShotBlocks.Phys.Spec.pairEmb_eq,
          Sum.inl_injective hxy]
      have h₀ := le_menuTimeline_death_branchClockQ (u := u) h hwc hloc ⟨c, o⟩
      have h₀' := le_menuTimeline_death_branchClockQ (u := u) h hwc hloc ⟨c', o'⟩
      have hK : ∀ c'' : Fin (Nt + Ni), ((finAddFlip c'' : ℕ) + 1) *
          (Pr.period * (Pr.s * Pr.S₀ + 2)) =
          (Pr.period + (Pr.physSpec hinj d).pairRound c'') *
            ((Pr.physSpec hinj d).s * (Pr.physSpec hinj d).S₀ + 2) := fun c'' => by
        rw [pairRound_physSpec, hsS]
        ring
      rw [hK] at h₀ h₀'
      obtain ⟨rfl, rfl⟩ := (Pr.physSpec hinj d).eq_of_pairEmb_eq_of_le_pairLast Pr.period_pos
        (by omega) hp (by omega) hp' he
      rfl

/-- **The space bound in place** (Gottesman `arXiv:1310.2984v3`, Theorem 1, line 150, and eq.
(totalqubits), line 627). Let `Pr` satisfy the guarantees with space bound `space`, let the menu
with alternates `alt` and slot towers `Zs` satisfy its guarantees, have wait-complete schedules
and towers acting on every output qubit, let the towers of every protocol step have at most
`towerLen > 0` qubits together, let a protocol step hold a window of length `towerLen`, and
`S₀ > 0`. Then for every choice `u` of alternates, at every time step at most `space` qubits are
alive with the engine used in place (`inPlace_width_le_menu`, `menu_width_le`). -/
theorem menu_inPlace_width_le {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (hG : Pr.Guarantee space C C' sc K' pT ε) {C₁ : ℕ} {C₁' : ℝ}
    (h : Pr.MenuGuarantee alt Zs C₁ C₁')
    (hwc : ∀ t, (Pr.menuPT alt Zs t).sched.IsWaitComplete (univ.map (Pr.menuPT alt Zs t).out.out))
    (hloc : ∀ t, (Pr.menuPT alt Zs t).out.OutLocated)
    (hfit : ∀ c, ∑ t with menuStep Nt Ni t = c, Fintype.card (Pr.menuTowers alt Zs t).Q ≤
      Pr.towerLen)
    (hL0 : 0 < Pr.towerLen) (hLP : Pr.towerLen ≤ Pr.period * (Pr.s * Pr.S₀ + 2))
    (hS₀ : 0 < Pr.S₀) (D' : ℕ) :
    ((Pr.inPlaceTimeline hinj d alt Zs u).width D' : ℝ) ≤ space :=
  (Nat.cast_le.2 (inPlace_width_le_menu h hwc hloc D')).trans
    (CSSProtocol.menu_width_le hG alt Zs hfit hL0 hLP hS₀ D')

/-- **The located clause in place, without premise** (Gottesman `arXiv:1310.2984v3`, lines 113,
441, 445 and 449: the ancilla blocks are used where they are prepared). Under the guarantees of a
menu whose towers act on every output qubit, for every choice `u` of alternates, slot `c` and
qubit `o`, some location of the tower chosen for slot `c` acts on its output qubit `o`, and it has
the placed qubit of qubit `o` of pair `c` among its qubits on the clock of the menu: clause (c)
of `menuLayout_inPlace` with its premise discharged by `hloc` (for the menus of the protocols,
`outLocated_menuPT`). -/
theorem menuLayout_inPlace_outLocated {C : ℕ} {C' : ℝ} (h : Pr.MenuGuarantee alt Zs C C')
    (hloc : ∀ t, (Pr.menuPT alt Zs t).out.OutLocated) (c : Fin (Nt + Ni))
    (o : Qb κ ι ⊕ Qb κ ι) :
    ∃ l : (Pr.menuTowers alt Zs (menuPick Ni u c)).Loc,
      (Pr.menuPT alt Zs (menuPick Ni u c)).out.out o ∈
          ((Pr.menuTowers alt Zs (menuPick Ni u c)).frag.op l).support ∧
        (Pr.physSpec hinj d).placeQ (Pr.branchOutQ alt Zs u) ((Pr.physSpec hinj d).pairName c o) ∈
          (Pr.menuLayout alt Zs).qubits (.inr (.inr ⟨menuPick Ni u c, l⟩)) :=
  let ⟨l, hl⟩ := hloc (menuPick Ni u c) o
  ⟨l, hl, (Pr.menuLayout_inPlace hinj d h u).2.2.1 c o l hl⟩

end SingleShotCSS.CSSProtocol
