/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Local rules of Toom type for toric codes in dimension `d`

The toric code on the lattice `(ℤ/L)^d` with qubits on the 2-faces and checks on the edges, with
errors of the qubits and of the measurements in every round, and a deterministic local rule without
memory.

* `Cell`, `boundary`: cells of all dimensions, given by a corner and a set of directions, and one
  boundary operator for all of them. The syndrome of a set of faces is its boundary.
* `IsEroding`: **the class of rules.** A face is flipped only if both of its forward edges are
  marked, and a vertex whose marked edges are all forward loses all of them.
* `toomRule`: a face is flipped if and only if both of its forward edges are marked. This is
  Definition 6.2 of N. Drechsler, Y. Oreg and D. Aharonov, arXiv:2610.05589, who attribute it to
  C. Ahn (thesis, 2004). We did not have access to the thesis.
* `isEroding_toomRule`: the rule `toomRule` is in the class.
* `errors`: the noisy process.

The isotropic random rule of E. Dennis, A. Kitaev, A. Landahl and J. Preskill,
arXiv:quant-ph/0110143, Section X, is not in the class.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-- The vertices of the periodic lattice. -/
abbrev Vertex (d L : ℕ) := Fin d → ZMod L

/-- The unit vector `i`. -/
def e (i : Fin d) : Vertex d L := Pi.single i 1

/-- A cell: the corner with the smallest coordinates, and the set of its directions. Cells with one
direction are edges, those with two directions are faces. -/
abbrev Cell (d L : ℕ) := Vertex d L × Finset (Fin d)

/-- The boundary of a chain. -/
def boundary (E : Cell d L → F2) (c : Cell d L) : F2 :=
  ∑ i ∈ c.2ᶜ, (E (c.1, insert i c.2) + E (c.1 - e i, insert i c.2))

/-- All cells of the chain have dimension `k`. -/
def IsChain (k : ℕ) (E : Cell d L → F2) : Prop := ∀ c, E c ≠ 0 → #c.2 = k

/-- The number of marked edges at `v`, modulo 2. -/
def parity (s : Cell d L → F2) (v : Vertex d L) : F2 := ∑ i, (s (v, {i}) + s (v - e i, {i}))

/-- **The class of rules.** `φ s v S = 1` if the vertex `v` flips its face with the directions `S`
when the record is `s`. The conditions are only for vertices with an even number of marked edges.
An odd number occurs only with measurement errors, and then any behaviour is allowed. -/
structure IsEroding (φ : (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2) : Prop where
  /-- Both forward edges of a flipped face are marked. -/
  marked : ∀ s v, parity s v = 0 → ∀ S, #S = 2 → φ s v S ≠ 0 → ∀ i ∈ S, s (v, {i}) ≠ 0
  /-- If no backward edge is marked, all forward edges are cleared. -/
  cleared : ∀ s v, parity s v = 0 → (∀ i, s (v - e i, {i}) = 0) →
    ∀ i, s (v, {i}) + ∑ j ∈ {i}ᶜ, φ s v (insert j {i}) = 0

/-- The faces that are flipped for the record `s`. -/
def correction (φ : (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2) (s : Cell d L → F2)
    (c : Cell d L) : F2 := if #c.2 = 2 then φ s c.1 c.2 else 0

/-- **The errors after `t` rounds**: in every round new errors `N t`, then a measurement of every
check with the errors `M t`, then the rule `φ t`. -/
def errors (φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2)
    (N M : ℕ → Cell d L → F2) : ℕ → Cell d L → F2
  | 0 => 0
  | t + 1 => errors φ N M t + N t + correction (φ t) (boundary (errors φ N M t + N t) + M t)

/-! ### Toom's rule -/

/-- A face is flipped if and only if both of its forward edges are marked. -/
def toomRule (s : Cell d L → F2) (v : Vertex d L) (S : Finset (Fin d)) : F2 :=
  ∏ i ∈ S, s (v, {i})

/-- **Toom's rule is in the class.** -/
theorem isEroding_toomRule : IsEroding (toomRule (d := d) (L := L)) where
  marked s v _ S _ h i hi := fun h0 => h (prod_eq_zero hi h0)
  cleared s v hp hb i := by
    have h1 : ∑ j, s (v, {j}) = 0 := by simpa [parity, hb] using hp
    have h2 : ∑ j ∈ {i}ᶜ, toomRule s v (insert j {i}) =
        (∑ j ∈ {i}ᶜ, s (v, {j})) * s (v, {i}) := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ∉ ({i} : Finset (Fin d)) := mem_compl.1 hj
      rw [toomRule, prod_insert hj', prod_singleton]
    rw [← sum_add_sum_compl {i}, sum_singleton] at h1
    rw [h2]
    clear h2 hb hp
    generalize s (v, {i}) = a at *
    generalize ∑ j ∈ {i}ᶜ, s (v, {j}) = b at *
    revert a b
    decide

/-! ### Chains -/

theorem F2.add_self (x : F2) : x + x = 0 := by revert x; decide

theorem F2.eq_of_add {x y : F2} (h : x + y = 0) : x = y := by revert x y; decide

theorem boundary_add (E E' : Cell d L → F2) :
    boundary (E + E') = boundary E + boundary E' := by
  funext c
  simp only [boundary, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The boundary as a homomorphism. -/
def boundaryHom : (Cell d L → F2) →+ (Cell d L → F2) where
  toFun := boundary
  map_zero' := by funext c; simp [boundary]
  map_add' := boundary_add

theorem boundary_zero : boundary (0 : Cell d L → F2) = 0 := map_zero boundaryHom

/-- The boundary of a boundary is zero. -/
theorem boundary_boundary (E : Cell d L → F2) : boundary (boundary E) = 0 := by
  funext ⟨v, S⟩
  -- the sum over ordered pairs of different directions
  let f : Fin d → Fin d → F2 := fun i j => if i ∈ Sᶜ ∧ j ∈ Sᶜ ∧ i ≠ j then
    E (v, insert j (insert i S)) + E (v - e j, insert j (insert i S)) +
      (E (v - e i, insert j (insert i S)) + E (v - e i - e j, insert j (insert i S))) else 0
  have h1 : boundary (boundary E) (v, S) = ∑ i, ∑ j, f i j := by
    simp only [boundary, ← sum_add_distrib]
    rw [← sum_subset (subset_univ Sᶜ) fun i _ hi =>
      sum_eq_zero fun j _ => ite_eq_right fun h => hi h.1]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_subset (subset_univ (insert i S)ᶜ) fun j _ hj => ?_]
    · refine sum_congr rfl fun j hj => ?_
      simp only [mem_compl, mem_insert, not_or] at hi hj
      exact (ite_eq_left ⟨by simpa using hi, by simpa using hj.2, Ne.symm hj.1⟩).symm
    · simp only [mem_compl, mem_insert, not_not] at hj
      refine ite_eq_right fun h => ?_
      rcases hj with hj | hj
      exacts [h.2.2 hj.symm, (mem_compl.1 h.2.1) hj]
  have h2 : ∀ i j, f i j = f j i := fun i j => by
    simp only [f, insert_comm j i S, sub_right_comm v (e j) (e i)]
    by_cases h : i ∈ Sᶜ ∧ j ∈ Sᶜ ∧ i ≠ j
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2.symm⟩]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩]
  have h3 : ∀ i, f i i = 0 := fun i => ite_eq_right fun h => h.2.2 rfl
  rw [h1, ← sum_product', Pi.zero_apply]
  refine sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp h => ?_)
    (fun _ _ => mem_product.2 ⟨mem_univ _, mem_univ _⟩) fun _ _ => rfl
  · change f p.1 p.2 + f p.2 p.1 = 0
    rw [h2 p.2 p.1]
    exact F2.add_self _
  · have h4 : p.2 = p.1 := congrArg Prod.fst h
    exact hp (by rw [h4]; exact h3 p.1)

theorem IsChain.boundary {k : ℕ} {E : Cell d L → F2} (h : IsChain (k + 1) E) :
    IsChain k (boundary E) := fun c hc => by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
  have : #(insert i c.2) = k + 1 := by
    by_cases h1 : E (c.1, insert i c.2) = 0
    · rw [h1, zero_add] at hne
      exact h _ hne
    · exact h _ h1
  rw [card_insert_of_notMem (mem_compl.1 hi)] at this
  omega

theorem IsChain.add {k : ℕ} {E E' : Cell d L → F2} (h : IsChain k E) (h' : IsChain k E') :
    IsChain k (E + E') := fun c hc => by
  by_cases h1 : E c = 0
  · exact h' c fun h2 => hc (by rw [Pi.add_apply, h1, h2, add_zero])
  · exact h c h1

theorem isChain_correction (φ : (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2)
    (s : Cell d L → F2) : IsChain 2 (correction φ s) := fun c hc => by
  by_contra h
  exact hc (ite_eq_right h)

theorem isChain_errors {φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2}
    {N M : ℕ → Cell d L → F2} (hN : ∀ t, IsChain 2 (N t)) (t : ℕ) :
    IsChain 2 (errors φ N M t) := by
  induction t with
  | zero => exact fun c hc => absurd rfl hc
  | succ t ih => exact (ih.add (hN t)).add (isChain_correction _ _)

end SweepRule.Dim
