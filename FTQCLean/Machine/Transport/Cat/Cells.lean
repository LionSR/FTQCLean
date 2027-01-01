/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Spectators

/-!
# Covering every array atom at every matching

A cell is a group of qubits that can share a perturbation. During
preparation a matching never connects different cells. In particular,
a flag being written by an output is then grouped with the output,
while other flags stay with their reference. During contacts a data
qubit and its incident arms form one group. Unused arms and all the
flags remain covered. The same groups can be used throughout transport
before and after the physical pulses.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Cat.Cells

noncomputable section

open Contacts Spectators
open Perturbations (Cut charge area cell)

variable {J K Q U V : Type} {s nx nz : ℕ}

abbrev Index (Q U : Type) := (Bool × U) ⊕ Q

section Pre

variable (p : Fin (s + 1) → Perm U)

/-- Assign the wires to the active pairs, with idle flags staying at
their reference. At the last pulse the reference itself is a target. -/
def owner : Cut s → W U s → Bool × U
  | none, .inl i => (false, i)
  | none, .inr (.inl i) => (false, i)
  | none, .inr (.inr (_, i)) => (false, i)
  | some j, .inl i => (true, (p j).symm i)
  | some j, .inr (.inl i) => (decide (j = Fin.last s), i)
  | some j, .inr (.inr (k, i)) => (decide (j = k.castSucc), i)

variable [Fintype U] [Fintype Q] [DecidableEq U] [DecidableEq Q]

def pre (c : Cut s) : Index Q U → Finset (Q ⊕ W U s)
  | .inl i => (∅ : Finset Q).disjSum (univ.filter (fun w => owner p c w = i))
  | .inr q => ({q} : Finset Q).disjSum ∅

omit [Fintype Q] [DecidableEq Q] in
theorem pre_cover (c : Cut s) (w : Q ⊕ W U s) : ∃ i, w ∈ pre p c i := by
  cases w with
  | inl q => exact ⟨.inr q, by simp [pre]⟩
  | inr x => exact ⟨.inl (owner p c x), by simp [pre]⟩

/-- A union of selected cells has exactly the required matching closure,
even if the full area authorized by the charges is larger. -/
def inside (c : Cut s) (G : Finset (Loc U (s + 1))) : Finset (W U s) :=
  univ.filter (fun w => charge c (owner p c w) ∈ G)

theorem owner_mem {c : Cut s} {G : Finset (Loc U (s + 1))} (w : W U s)
    (h : charge c (owner p c w) ∈ G) : w ∈ area p c G := by
  classical
  cases c with
  | none =>
    rcases w with i | i | ⟨k,i⟩ <;> exact mem_filter.mpr ⟨mem_univ _, h⟩
  | some j =>
    rw [area, sites, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases w with i | i | ⟨k,i⟩
    · exact h
    · by_cases hi : j = Fin.last s
      · exact Or.inr ⟨hi, by simpa only [owner, hi, decide_true, charge] using h⟩
      · exact Or.inl (by simpa [owner, hi, charge] using h)
    · by_cases hi : j = k.castSucc
      · right
        simpa [owner, hi, charge] using h
      · exact Or.inl (by simpa [owner, hi, charge] using h)

theorem inside_subset (c : Cut s) (G : Finset (Loc U (s + 1))) :
    inside p c G ⊆ area p c G := fun w hw => owner_mem p w (mem_filter.mp hw).2

variable (τ : Perm (Fin s))

omit [DecidableEq U] in
theorem common (hτ : ∀ j, τ j ≠ j) (j : Fin (s + 1))
    (g : W U s × W U s) (hg : g ∈ Cat.Array.matching p τ j) :
    owner p (some j) g.1 = owner p (some j) g.2 := by
  cases j using Fin.lastCases with
  | last =>
    rw [Cat.Array.matching, Fin.snoc_last] at hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    simp [owner]
  | cast j =>
    rw [Cat.Array.matching, Fin.snoc_castSucc, comparePairs, List.mem_append] at hg
    rcases hg with hg | hg <;> obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    · simp [owner]
    · simp [owner, Ne.symm (hτ j)]

theorem closed_pre (hτ : ∀ j, τ j ≠ j) (c : Cut s) (G : Finset (Loc U (s + 1)))
    (S : Finset Q) : Closed (S.disjSum (inside p c G)) (stage p τ Q c) := by
  cases c with
  | none =>
    refine Closed.append (closed_hadamards _ _) (closed_controlled ?_)
    intro g hg
    obtain ⟨g, hh, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
    simp only [inr_mem_disjSum]
    rw [inside, mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
    rfl
  | some j =>
    refine closed_controlled ?_
    intro g hg
    obtain ⟨g, hh, rfl⟩ := List.mem_map.mp hg
    simp only [inr_mem_disjSum, inside, mem_filter, mem_univ, common p τ hτ j g hh]

end Pre

-- `Register` is a nested sum of the data and two ancillary banks.
set_option synthInstance.maxSize 1024

section Post

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} (D : Quantum.Design C J K V (s + 1))

/-- An idle wire has no interaction partner throughout the contacts. -/
def idle : Finset (W (Tips J K V) s) :=
  open Classical in univ.filter fun w => Sum.inr w ∉ region D.a D.b (fun _ => False) _

def rest (G : Finset (Loc (Tips J K V) (s + 1))) :=
  inside (Batch.parallel (J ⊕ K) D.p) (some (Fin.last s)) G ∩ idle D

def post : Index Q (Tips J K V) → Finset (Register J K Q V s)
  | .inl i => (∅ : Finset Q).disjSum ((idle D).filter (fun w =>
      owner (Batch.parallel (J ⊕ K) D.p) (some (Fin.last s)) w = i))
  | .inr q => Perturbations.neighbors D q

theorem post_cover (w : Register J K Q V s) : ∃ i, w ∈ post D i := by
  cases w with
  | inl q => exact ⟨.inr q, by simp [post, Perturbations.neighbors]⟩
  | inr w =>
    by_cases h : w ∈ idle D
    · exact ⟨.inl (owner (Batch.parallel (J ⊕ K) D.p) (some (Fin.last s)) w), by simp [post, h]⟩
    have hw : Sum.inr w ∈ region D.a D.b (fun _ => False) _ := by
      simpa [idle] using h
    rcases w with ⟨j | k,v⟩ | i
    · obtain ⟨q, hq, hv, _⟩ := (mem_x _ _).mp hw
      exact ⟨.inr q, (mem_x _ _).mpr ⟨q,hq,hv,not_not.mpr rfl⟩⟩
    · obtain ⟨q, hq, hv, _⟩ := (mem_z _ _).mp hw
      exact ⟨.inr q, (mem_z _ _).mpr ⟨q,hq,hv,not_not.mpr rfl⟩⟩
    · exact (flag_notMem _ hw).elim

variable (G : Finset (Loc (Tips J K V) (s + 1))) (ok : Q → Prop)

def covered : Finset (Register J K Q V s) :=
  region D.a D.b ok _ ∪ (∅ : Finset Q).disjSum (rest D G)

theorem unused {w : W (Tips J K V) s} (h : w ∈ idle D) :
    Sum.inr w ∉ region D.a D.b ok _ := by
  have hn := (mem_filter.mp h).2
  intro hw
  apply hn
  rcases w with ⟨j | k,v⟩ | i
  · obtain ⟨q,hq,hv,_⟩ := (mem_x _ _).mp hw
    exact (mem_x _ _).mpr ⟨q,hq,hv,not_false⟩
  · obtain ⟨q,hq,hv,_⟩ := (mem_z _ _).mp hw
    exact (mem_z _ _).mpr ⟨q,hq,hv,not_false⟩
  · exact (flag_notMem _ hw).elim

theorem separate : Disjoint (region D.a D.b ok _) ((∅ : Finset Q).disjSum (rest D G)) := by
  rw [disjoint_left]
  rintro (q | w) h g
  · simp at g
  · exact unused D ok (mem_inter.mp (inr_mem_disjSum.mp g)).2 h

theorem covered_active {w : Register J K Q V s}
    (hw : w ∈ region D.a D.b (fun _ => False) _) :
    w ∈ covered D G ok ↔ w ∈ region D.a D.b ok _ := by
  rw [covered, mem_union]
  refine or_iff_left ?_
  rcases w with q | w
  · simp
  · intro h
    exact (mem_filter.mp (mem_inter.mp (inr_mem_disjSum.mp h)).2).2 hw

theorem closed_post (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz)) :
    Closed (covered D G ok) (Contacts.circuit D.a D.b cx cz _) := by
  refine Closed.append (closed_schedule cx (fun j q h => ?_) _)
    (closed_schedule cz (fun k q h => ?_) _)
  · change Sum.inr (Sum.inl (.inl j, D.a.arm j q)) ∈ covered D G ok ↔ _
    rw [covered_active _ _ _ (by simp [affected_arm _ _ h]),
      covered_active _ _ _ (by simp), mem_x, mem_data, affected_arm _ _ h]
  · change Sum.inr (Sum.inl (.inr k, D.b.arm k q)) ∈ covered D G ok ↔ _
    rw [covered_active _ _ _ (by simp [affected_arm _ _ h]),
      covered_active _ _ _ (by simp), mem_z, mem_data, affected_arm _ _ h]

end Post

section Round

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} (D : Quantum.Design C J K V (s + 1))
  (τ : Perm (Fin s)) (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

/-- The last interval comprises all contacts and the local rotations
into the measurement basis. -/
def finish : FlatCircuit (Register J K Q V s) :=
  Contacts.circuit D.a D.b cx cz _ ++
    hadamards (xSites Q (Tips J K V) (Record (Tips J K V) s))

def gates : Fin (s + 3) → FlatCircuit (Register J K Q V s) :=
  Fin.snoc (fun t => stage (Batch.parallel (J ⊕ K) D.p) τ Q (finSuccEquiv (s + 1) t))
    (finish D cx cz)

theorem gates_eq : Cat.layers (gates D τ cx cz) =
    Cat.Array.unitaryPart D.p τ D.a D.b cx cz := by
  rw [layers, List.ofFn_succ', List.concat_eq_append, List.flatten_append]
  simp only [gates, Fin.snoc_castSucc, Fin.snoc_last, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [← layers, stages_eq, finish, Cat.Array.unitaryPart, List.append_assoc]

def locations : Fin (s + 3) → Index Q (Tips J K V) → Finset (Register J K Q V s) :=
  Fin.snoc (fun t => pre (Batch.parallel (J ⊕ K) D.p) (finSuccEquiv (s + 1) t)) (post D)

theorem cover (t : Fin (s + 3)) (w : Register J K Q V s) :
    ∃ i, w ∈ locations D t i := by
  cases t using Fin.lastCases with
  | cast t => rw [locations, Fin.snoc_castSucc]; exact pre_cover _ _ _
  | last => rw [locations, Fin.snoc_last]; exact post_cover _ _

/-- The contact interval uses the last comparison's charge for idle
arms. It uses data charges for the data and every interacting arm. -/
def cut : Fin (s + 3) → Cut s :=
  Fin.snoc (finSuccEquiv (s + 1)) (some (Fin.last s))

def damaged (ok : Q → Prop) : Finset Q :=
  open Classical in univ.filter fun q => ¬ ok q

omit [DecidableEq Q] in
theorem mem_damaged (ok : Q → Prop) (q : Q) : q ∈ damaged ok ↔ ¬ ok q := by
  classical
  simp [damaged]

variable (G : Finset (Loc (Tips J K V) (s + 1))) (ok : Q → Prop)

def marked : Fin (s + 3) → Finset (Register J K Q V s) :=
  Fin.snoc (fun t => (damaged ok).disjSum
    (inside (Batch.parallel (J ⊕ K) D.p) (finSuccEquiv (s + 1) t) G)) (covered D G ok)

def paid (t : Fin (s + 3)) : Index Q (Tips J K V) → Prop
  | .inl i => charge (cut t) i ∈ G
  | .inr q => ¬ ok q

theorem subset_marked {t : Fin (s + 3)} {i : Index Q (Tips J K V)} (h : paid G ok t i) :
    locations D t i ⊆ marked D G ok t := by
  cases t using Fin.lastCases with
  | cast t =>
    rw [locations, Fin.snoc_castSucc, marked, Fin.snoc_castSucc]
    cases i with
    | inl i =>
      rw [paid, cut, Fin.snoc_castSucc] at h
      rintro (q | w) hw
      · simp [pre] at hw
      · rw [pre, inr_mem_disjSum, mem_filter] at hw
        rw [inr_mem_disjSum, inside, mem_filter, hw.2]
        exact ⟨mem_univ _,h⟩
    | inr q =>
      rintro (x | w) hw
      · simp only [pre, inl_mem_disjSum, mem_singleton] at hw
        subst x
        exact inl_mem_disjSum.mpr ((mem_damaged _ _).mpr h)
      · simp [pre] at hw
  | last =>
    rw [locations, Fin.snoc_last, marked, Fin.snoc_last]
    cases i with
    | inr q => exact Subset.trans (Perturbations.neighbors_subset D h) subset_union_left
    | inl i =>
      rw [paid, cut, Fin.snoc_last] at h
      rintro (q | w) hw
      · simp [post] at hw
      · rw [post, inr_mem_disjSum, mem_filter] at hw
        refine mem_union_right _ (inr_mem_disjSum.mpr (mem_inter.mpr ⟨?_, hw.1⟩))
        rw [inside, mem_filter, hw.2]
        exact ⟨mem_univ _,h⟩

theorem closed (hτ : ∀ j, τ j ≠ j) (t : Fin (s + 3)) :
    Closed (marked D G ok t) (gates D τ cx cz t) := by
  cases t using Fin.lastCases with
  | cast t =>
    rw [gates, Fin.snoc_castSucc, marked, Fin.snoc_castSucc]
    exact closed_pre _ _ hτ _ _ _
  | last =>
    rw [gates, Fin.snoc_last, marked, Fin.snoc_last]
    exact (closed_post D G ok cx cz).append (closed_hadamards _ _)

end Round

end

end AtomArray.Transport.Cat.Cells
