/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailAllocation
import FTQCLean.Machine.Transport.CatBudget

/-!
# A dual-rail round on one physical array

Every atom is exposed at every time slice. A cell has a current group
of primary wires and a fixed set of partners that includes the dormant
ones. Each cell can couple to a common environment. Reusing a partner
does not introduce an additional location in the logical decoder.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve)
open PersistentEnv (Joint envBlock envBlockLM)
open scoped MatrixOrder Kronecker ComplexOrder

namespace AtomArray.Transport.Rail

noncomputable section

open Cat Cat.Contacts Cat.Cells
open Cat.Timeline (Tag label charges shot)
open Cat.Perturbations (Raw read)

variable {J K Q V E : Type} {s T nx nz : ℕ} {η : ℝ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype E]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}

/-- A finite stock of atoms indexed by reuse class, with a
preassigned computational word. Several atoms may share a class. -/
structure Supply (Q U : Type) (s : ℕ) where
  Atom : Type
  finite : Fintype Atom
  eq : DecidableEq Atom
  key : Atom → Stock Q U s
  fresh : Atom → F2

attribute [instance] Supply.finite Supply.eq

namespace Supply

variable {Q U : Type} {s : ℕ} [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U]

abbrev dual (Q U : Type) (s : ℕ) [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U] :
    Supply Q U s := ⟨Stock Q U s, inferInstance, inferInstance, id, 1⟩

def owns (σ : Supply Q U s) (Z : Finset (Stock Q U s)) : Finset σ.Atom :=
  open scoped Classical in univ.filter fun i => σ.key i ∈ Z

omit [Fintype Q] [Fintype U] [DecidableEq Q] [DecidableEq U] in
theorem mem_owns {σ : Supply Q U s} {Z : Finset (Stock Q U s)} {i : σ.Atom} :
    i ∈ σ.owns Z ↔ σ.key i ∈ Z := by simp [owns]

end Supply

set_option synthInstance.maxSize 2048

variable (σ : Supply Q (Tips J K V) s)

local notation "A" => Register J K Q V s
local notation "B" => σ.Atom
local notation "R" => A ⊕ B
local notation "I" => Tag J K Q V s
local notation "X" => Reading (W (Tips J K V) s) B

section Groups

open Cat.Perturbations (address bankIndex charge)

/-- A single charge for a primary cell, exactly as in the single-rail
analysis. -/
def bill (v₀ : V) (t : Fin (s + 3)) : Index Q (Tips J K V) → I
  | .inl i =>
    let x := address (charge (cut t) i)
    (bankIndex Q x.1, x.2)
  | .inr q => (.inr (.inl q), .inl v₀)

variable (D : Quantum.Design C J K V (s + 1)) (v₀ : V)

def live (t : Fin (s + 3)) (l : I) : Finset A :=
  (univ.filter fun i => bill v₀ t i = l).biUnion (locations D t)

def cell (t : Fin (s + 3)) (l : I) : Finset R :=
  (live D v₀ t l).disjSum (σ.owns (reserve allocate fun u => live D v₀ u l))

theorem live_cover (t : Fin (s + 3)) (w : A) : ∃ l, w ∈ live D v₀ t l := by
  obtain ⟨i,hi⟩ := cover D t w
  exact ⟨bill v₀ t i,mem_biUnion.mpr ⟨i,by simp,hi⟩⟩

theorem cell_cover (t : Fin (s + 3)) (w : R) : ∃ l, w ∈ cell σ D v₀ t l := by
  rcases w with i | b
  · obtain ⟨l,hl⟩ := live_cover D v₀ t i
    exact ⟨l,inl_mem_disjSum.mpr hl⟩
  · obtain ⟨u, i, hi⟩ := used (σ.key b)
    obtain ⟨l,hl⟩ := live_cover D v₀ u i
    refine ⟨l, inr_mem_disjSum.mpr (Supply.mem_owns.mpr ?_)⟩
    rw [← hi]
    exact mem_biUnion.mpr ⟨u, mem_univ _, mem_map_of_mem _ hl⟩

variable (o : Quantum.Record J K V (s + 1) T)
  {F : Finset (Site J K Q V (s + 1) T)} {t : Fin T} {l : Tag J K Q V s}

theorem live_subset (h : label (t, l) ∈ F) (u : Fin (s + 3)) :
    live D v₀ u l ⊆ marked D (charges (o.round F t)) (o.round F t).ok u := by
  intro w hw
  obtain ⟨i,hi,hw'⟩ := mem_biUnion.mp hw
  obtain rfl := (mem_filter.mp hi).2
  refine subset_marked D _ _ (i := i) ?_ hw'
  rcases i with i | q
  · exact Perturbations.charged (o := o) (charge (cut u) i) h
  · intro hok
    have ha : Sum.inl v₀ ∈ localSet F (t, Sum.inr (Sum.inl q)) := mem_localSet.mpr h
    exact notMem_empty _ (hok ▸ ha)

/-- The same set of paid partners works for **all** stages. -/
def held (c : Quantum.Round J K Q V (s + 1)) : Finset B :=
  σ.owns (reserve allocate (marked D (charges c) c.ok))

def regionAt (c : Quantum.Round J K Q V (s + 1)) (u : Fin (s + 3)) : Finset R :=
  (marked D (charges c) c.ok u).disjSum (held σ D c)

theorem cell_subset (h : label (t, l) ∈ F) (u : Fin (s + 3)) :
    cell σ D v₀ u l ⊆ regionAt σ D (o.round F t) u := by
  refine disjSum_mono (live_subset D v₀ o h u) ?_
  intro b hb
  apply Supply.mem_owns.mpr
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp (Supply.mem_owns.mp hb)
  exact mem_biUnion.mpr ⟨j,hj,map_subset_map.mpr (live_subset D v₀ o h j) hb⟩

theorem held_iff (c : Quantum.Round J K Q V (s + 1)) (t : Fin (s + 3)) (w : A) (b : B)
    (h : σ.key b = allocate t w) :
    b ∈ held σ D c ↔ w ∈ marked D (charges c) c.ok t := by
  rw [held, Supply.mem_owns, h]
  exact (compatible D _ _).matching t w

end Groups

/-- The return sequence is appended virtually to the final stage. -/
def ending {Y : Type} (s : ℕ) (L : List Y) : Fin (s + 3) → List Y :=
  Fin.snoc (fun _ => []) L

/-- Certificates for each deterministic control sequence. -/
structure Program (D : Quantum.Design C J K V (s + 1)) (τ : Perm (Fin s))
    (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))
    (σ : Supply Q (Tips J K V) s := Supply.dual Q (Tips J K V) s) where
  stage : Fin (s + 3) → List (Quantum.Op (A ⊕ σ.Atom))
  back : List (Quantum.Op (A ⊕ σ.Atom))
  unitary : ∀ t, Clean (stage t)
  returned : Clean back
  ideal : ∀ t, Carries (zeroOp (gates D τ cx cz t))
    (stage t ++ ending s back t) σ.fresh
  stable : ∀ t S Z, Closed S (gates D τ cx cz t) →
    (∀ w b, σ.key b = allocate t w → (b ∈ Z ↔ w ∈ S)) → Preserves (S.disjSum Z) (stage t)
  localBack : ∀ (S : Finset A) (Z : Finset σ.Atom),
    (∀ w b, σ.key b = allocate (Fin.last (s + 2)) w → (b ∈ Z ↔ w ∈ S)) →
    Preserves (S.disjSum Z) back
  commutes : ∀ y, Commute (total back) (detector Q σ.Atom y)

namespace Program

variable {σ} (L : Program D τ cx cz σ)

abbrev Tick := ((t : Fin (s + 3)) × Fin (L.stage t).length) ⊕ Fin L.back.length

abbrev Slot := L.Tick × I

def ticks := (∑ t, (L.stage t).length) + L.back.length

theorem card_tick : Fintype.card L.Tick = L.ticks := by simp [Tick, ticks]

theorem before (hτ : ∀ i, τ i ≠ i) (c : Quantum.Round J K Q V (s + 1))
    (t : Fin (s + 3)) : Preserves (regionAt σ D c t) (L.stage t) :=
  L.stable t _ _ (Cells.closed D τ cx cz _ _ hτ t) (held_iff σ D c t)

theorem after (c : Quantum.Round J K Q V (s + 1)) :
    Preserves (regionAt σ D c (Fin.last (s + 2))) L.back :=
  L.localBack _ _ (held_iff σ D c _)

theorem last (c : Quantum.Round J K Q V (s + 1))
    (t : Fin (s + 3)) : Preserves (regionAt σ D c t) (ending s L.back t) := by
  cases t using Fin.lastCases with
  | last => simpa only [ending, Fin.snoc_last] using L.after c
  | cast => simp [ending, Preserves]

end Program

end

end AtomArray.Transport.Rail
