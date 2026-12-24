/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianSchedule
import FTQCLean.FT.Generic.Lemma157Records
import FTQCLean.FT.RoutedCP.Hamiltonian

/-!
# Hamiltonian models of the circuits on a local architecture with their own time steps

Gottesman, Definitions 10.1 and 15.2. The threshold theorem for Hamiltonian noise on a local
architecture (`FTQCLean.FT.RoutedCP.Hamiltonian`) holds for every Hamiltonian model of the circuit.
Here such models are shown to exist with the time steps of the circuit itself: all locations of a
step, wait locations included, are performed at the same time. The condition to prove is that the
control is causal: a location reads only outcomes of earlier steps, since it does not read the
outcomes of the locations of its own step.

## Main statements

* `SteaneKit.selAt_congr_of_isSched`: the control of a scheduled circuit is causal.
* `MemTower.SiteSpec.exists_hamModel_listed`: **Hamiltonian models with the time steps of the
  circuit exist**, with any bounded coupling at each location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Section 15.8.3, Definition 15.2 (p. 308).
-/

open Finset

namespace HilbertMB

open HilbertStrip SteaneCh Kit QHam MemEC CoherentTower NonMarkovianModel MemTower ACircuit

namespace SteaneKit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A location that reads neither the slots outside `s` nor those outside `s'` reads only the slots
of both. -/
theorem readsOn_inter {a : QK Q} {s s' : Set Q} (h : a.ReadsOn s) (h' : a.ReadsOn s') :
    a.ReadsOn (s ∩ s') := by
  classical
  intro m m' hm
  refine (h m (fun x => if x ∈ s then m x else m' x) fun x hx => (ite_eq_left hx).symm).trans
    (h' _ m' fun x hx => ?_)
  by_cases hs : x ∈ s
  · exact (ite_eq_left hs).trans (hm x ⟨hs, hx⟩)
  · exact ite_eq_right hs

/-- A location that reads none of the sets `w j` reads only the slots outside all of them. -/
theorem readsOn_forall {a : QK Q} {J : Type} (w : J → Finset Q) (s : Finset J)
    (h : ∀ j ∈ s, a.ReadsOn {x | x ∉ w j}) : a.ReadsOn {x | ∀ j ∈ s, x ∉ w j} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact fun m m' hm => congrArg _ (funext fun x => hm x fun j hj => absurd hj (notMem_empty j))
  | insert j s _ ih =>
    refine (readsOn_inter (h j (mem_insert_self j s))
      (ih fun j' hj' => h j' (mem_insert_of_mem hj'))).mono fun x hx j' hj' => ?_
    rcases mem_insert.1 hj' with rfl | hj'
    · exact hx.1
    · exact hx.2 j' hj'

omit [Fintype Q] in
/-- Runs that show the same bits, except at locations writing into `s`, have the same memory
outside `s`. -/
theorem runMem_congr_off {I : Type} (k : I → QK Q) {b b' : I → F2} {s : Set Q} :
    ∀ {l : List I}, (∀ j ∈ l, b j = b' j ∨ ∀ x ∈ (k j).wr, x ∈ s) → ∀ {r r' : Q → F2},
      (∀ x ∉ s, r x = r' x) → ∀ x ∉ s,
        runMem (l.map fun j => ((k j).op, False, b j)) r x =
          runMem (l.map fun j => ((k j).op, False, b' j)) r' x
  | [], _, _, _, hr, x, hx => hr x hx
  | j :: l, hl, r, r', hr, x, hx => by
    refine runMem_congr_off k (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')) (fun y hy => ?_)
      x hx
    by_cases hw : y ∈ (k j).wr
    · rcases hl j List.mem_cons_self with hb | hb
      · change (k j).op.next r (b j) y = (k j).op.next r' (b' j) y
        rw [hb]
        exact next_congr hw _ _ _
      · exact absurd (hb y hw) hy
    · exact (QK.next_apply_of_notMem _ _ _ hw).trans
        ((hr y hy).trans (QK.next_apply_of_notMem _ _ _ hw).symm)

/-- **The parameter of a location is determined by its gate.** -/
theorem selOf_eq_of_gate_eq {u : Prop} {a : QK Q} (h : InjOK u a.op) {m m' : Q → F2}
    (hg : a.op.gate m = a.op.gate m') : selOf a.op h m = selOf a.op h m' := by
  cases a with
  | pauli q f => exact pauli_eq_of_gate_eq rfl hg
  | phase q f => exact phase_eq_of_gate_eq rfl hg
  | _ => rfl

variable {n : ℕ} {Out : Type}

/-- **The control of a scheduled circuit is causal** (Definition 15.2): if the list is in the order
of the steps, the parameter of a location is determined by the outcomes of the earlier steps. -/
theorem selAt_congr_of_isSched {u : Prop} {S : QSpec Q n Out} (h : ∀ j, InjOK u (S.kind j).op)
    {τ : Fin (n + 2) → ℕ} (hS : S.IsSched τ) (i : Fin (n + 2)) {o o' : (circOf S h).Rec}
    (ho : ∀ j, τ j < τ i → o j = o' j) : (circOf S h).selAt i o = (circOf S h).selAt i o' := by
  have hrun : ∀ o : (circOf S h).Rec, (circOf S h).prog.runTo 0 ((circOf S h).visR o) i =
      runMem (((List.finRange (n + 2)).take i).map fun j => ((S.kind j).op, False,
        ovb _ ((circOf S h).visR o j))) 0 := fun o => memL_circOf S h (fun _ => False) _ _ _
  refine selOf_eq_of_gate_eq (h i) ?_
  refine readsOn_forall (fun j => (S.kind j).wr) (univ.filter fun j => j < i ∧ τ i ≤ τ j)
    (fun j hj => (hS j i (mem_filter.1 hj).2.1 (mem_filter.1 hj).2.2).2.2) _ _ fun x hx => ?_
  refine (congrFun (hrun o) x).trans (Eq.trans ?_ (congrFun (hrun o') x).symm)
  refine runMem_congr_off S.kind
    (s := {x | ∃ j ∈ univ.filter fun j => j < i ∧ τ i ≤ τ j, x ∈ (S.kind j).wr}) (fun j hj => ?_)
    (fun _ _ => rfl) x fun ⟨j, hj, hw⟩ => hx j hj hw
  rcases lt_or_ge (τ j) (τ i) with hlt | hge
  · exact Or.inl (congrArg (fun a => ovb _ ((alphabet u).vis _ a)) (ho j hlt))
  · exact Or.inr fun y hy => ⟨j, mem_filter.2 ⟨mem_univ j, lt_of_mem_take_finRange hj, hge⟩, hy⟩

end SteaneKit

namespace MemTower

open SteaneKit

variable {S Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Hamiltonian models with the time steps of the circuit exist** (Definitions 10.1 and 15.2): for
a scheduled circuit listed in the order of its steps, every initial value of the cells, every
bounded self-adjoint Hamiltonian `HB` of the bath and every bounded self-adjoint coupling `V i` at
each location `i`, there is a Hamiltonian model on the data of the circuit in which every location
is performed in its time step, with the coupling `V i` during the step of the location `i` and one
coupling term at each location. -/
theorem SiteSpec.exists_hamModel_listed {u : Prop} {T : SiteSpec S Q Out}
    (hT : T.spec.IsSched T.time) (h : ∀ j, InjOK u (T.listed.spec.kind j).op)
    (b : (T.listed.kitCirc h).Rec) {HB : H →L[ℂ] H} (hHB : IsSelfAdjoint HB)
    {V : Fin (T.listed.n + 2) → CoherentTower.Op ((T.listed.kitCirc h).Rec × (Q → F2)) H}
    (hV : ∀ i, IsSelfAdjoint (V i))
    (hVm : ∀ i, V i ∈ tensAlg H ((T.listed.kitCirc h).locAlg T.listed.time b i)) :
    ∃ M : HamNoise.HamModel (HamNoise.kitData (T.listed.kitCirc h) b) H (T.listed.n + 1),
      M.IsStepwise ∧ M.time = T.listed.time ∧ (∀ s, M.HB s = HB) ∧
      (∀ i, ∀ s ∈ Set.Ico (0 : ℝ) 1, M.hSB i (T.listed.time i + s) = V i) ∧
      (∀ η : ℝ, 0 ≤ η → (∀ i, ‖V i‖ ≤ η) → ∀ a s, ‖M.hSB a s‖ ≤ η) ∧
      ∀ i, locCount M.cloc M.steps (some i) ≤ 1 := by
  have hS := SiteSpec.isSched_listed hT
  have hd : ∀ i j, i < j → T.listed.time i = T.listed.time j →
      Disjoint ((T.listed.kitCirc h).blk i) ((T.listed.kitCirc h).blk j) := fun i j hij he => by
    have h1 := (hS i j hij he.ge).1
    rwa [← show (T.listed.kitCirc h).blk i = T.listed.spec.blk i from progOf_blk _ _ _ i,
      ← show (T.listed.kitCirc h).blk j = T.listed.spec.blk j from progOf_blk _ _ _ j] at h1
  obtain ⟨Mh, rfl, -, ht, h1, h2, h3, h4⟩ := (T.listed.kitCirc h).exists_hamModel_of_schedule
    (time := T.listed.time) (N := univ.sup T.listed.time + 1)
    (fun i => Nat.lt_succ_of_le (le_sup (mem_univ i))) T.monotone_listed
    (fun i j hij he => by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hd i j hlt he
      · exact (hd j i hlt he.symm).symm)
    (fun i o o' ho => selAt_congr_of_isSched _ hS i ho) b hHB hV hVm
  exact ⟨(HamNoise.ofKit _ H _ Mh).2.val, (HamNoise.ofKit _ H _ Mh).2.property, ht, h1, h2, h3, h4⟩

end MemTower

end HilbertMB
