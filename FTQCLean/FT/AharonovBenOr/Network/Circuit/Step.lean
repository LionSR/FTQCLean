/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Blocks
import FTQCLean.FT.AharonovBenOr.Foundation.Sparse

/-!
# Substitution of a physical recipe at every vertex

The only obligation on a recipe is a one-rectangle calculation.
This file derives the path inclusion for a network of arbitrary
size, including every overlap along its internal wires. Bad children
act on precisely the original marked ports.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m k : ℕ} {J : Type}

/-- A finite slot alphabet bounds the number of child occurrences.
An unused slot does not insert an operation. In particular each
rectangle is itself a circuit over exactly the same gate alphabet. -/
structure Book (G : Alphabet Q) (S : Ports) (m : ℕ) where
  recipe : ∀ g, Net G (Fin m) (grid (G.input g) S) (grid (G.output g) S)

namespace Book

variable (P : Book G S m)

/-- Explicit, strictly local obligation, on every matrix on the
marked ports. It contains no depth, computation, or probabilities. -/
def LocalRule (b : Boundary Q (words S Q)) (k : ℕ) : Prop :=
  ∀ g (h : Fin m → Bool), tally h ≤ k →
    grouping ((P.recipe g).path h) ≤
      b.through (Clean (G.input g)) (Clean (G.output g)) (alphabetSpace G g)

def grow : {A B : Ports} → Net G J A B → Net G (J × Fin m) (grid A S) (grid B S)
  | _, _, .gate j g => (P.recipe g).index (Prod.mk j)
  | _, _, .thenDo u v => .thenDo (grow u) (grow v)
  | _, _, .both u v => .wires (.both (grow u) (grow v)) (splitGrid _ _ S) (splitGrid _ _ S)
  | _, _, .wires u i o => .wires (grow u) (gridMove S i) (gridMove S o)

def promote (k : ℕ) (h : J × Fin m → Bool) (j : J) : Bool :=
  decide (k < tally (h ∘ Prod.mk j))

variable {P} {b : Boundary Q (words S Q)}

def LocalRule.fit (r : P.LocalRule b k) (q : Q) (h : J × Fin m → Bool) (c : Net G J A B) :
    Fits b (c.path (promote k h)) (grouping ((P.grow c).path h)) := by
  induction c with
  | gate j g =>
    rw [grow, Net.path_index, Net.path, promote]
    by_cases hj : k < tally (h ∘ Prod.mk j)
    · rw [decide_eq_true hj, ite_eq_left rfl]
      exact Fits.bad b q _
    rw [decide_eq_false hj, ite_eq_right (by decide)]
    exact Fits.good (r g _ (le_of_not_gt hj))
  | thenDo u v hu hv =>
    rw [grow, Net.path, Net.path]
    exact (hv.compose hu).restrict (grouping_serial _)
  | both u v hu hv =>
    rw [grow, Net.path, Net.path, Net.path]
    exact (hu.tensor hv).restrict (grouping_parallel _)
  | wires u i o hu =>
    rw [grow, Net.path, Net.path]
    exact (hu.reroute o i).restrict (grouping_route o i)

/-- Eliminate one physical level on a fixed, arbitrary path. The
logical fault positions are exactly the thresholded child labels.
No independence along time, between wires, or between levels is used. -/
theorem LocalRule.reduce (r : P.LocalRule b k) (q : Q) (h : J × Fin m → Bool)
    (c : Net G J A B) {M : Act Q (grid B S) (grid A S)} (hm : M ∈ (P.grow c).path h)
    {L : B → Mat Q (words S Q)} {R : A → Mat (words S Q) Q}
    (hl : ∀ j, b.read (L j)) (hr : ∀ i, b.write (R i)) :
    bank L * blocks M * bank R ∈ c.path (promote k h) :=
  (r.fit q h c).remove hl hr (blocks_mem hm)

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
