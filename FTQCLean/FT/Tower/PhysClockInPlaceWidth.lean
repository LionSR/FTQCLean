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

/-- A qubit outside the block register is born as on the clock of the menu. -/
theorem inPlaceTimeline_birth_inr
    (y : (Fin Pr.rounds × Fin B × ((κ × ι) ⊕ (ι × κ))) ⊕ Σ k, (Pr.menuTowers alt Zs k).Q) :
    (Pr.inPlaceTimeline hinj d alt Zs u).birth (.inr y) = (Pr.menuTimeline alt Zs).birth (.inr y) :=
  rfl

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

end SingleShotCSS.CSSProtocol
