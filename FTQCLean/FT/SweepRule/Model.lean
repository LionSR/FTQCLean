/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# The sweep rule on the periodic cubic lattice with noisy measurements

The three-dimensional toric code with qubits on faces and `X` checks on edges, and the sweep rule of
A. Kubica and J. Preskill (arXiv:1809.10145, Definition 1), applied once in every round. The noise
is that of M. Vasmer, D. E. Browne and A. Kubica (arXiv:2004.07247, Definition 2): new `Z` errors,
then one measurement of every check with errors, then the rule. The sweep direction may change from
round to round. This file has only the definitions.
-/

namespace SweepRule

/-- The vertices of the periodic cubic lattice. -/
abbrev Vertex (L : ℕ) := Fin 3 → ZMod L

variable {L : ℕ}

/-- The unit vector `i`. -/
def e (i : Fin 3) : Vertex L := Pi.single i 1

/-- An edge `(v, i)` goes from `v` to `v + e i`. A face `(v, k)` has the corners `v`, `v + e (k+1)`,
`v + e (k+2)` and `v + e (k+1) + e (k+2)`. -/
abbrev Cell (L : ℕ) := Vertex L × Fin 3

/-- The syndrome of the `Z` errors `E` on the faces: the sum over the four faces at an edge. -/
def syndrome (E : Cell L → F2) (c : Cell L) : F2 :=
  E (c.1, c.2 + 1) + E (c.1 - e (c.2 + 2), c.2 + 1) + E (c.1, c.2 + 2) +
    E (c.1 - e (c.2 + 1), c.2 + 2)

/-- The faces of a set of cubes. Errors of this form are stabilizers. -/
def cubeBoundary (C : Vertex L → F2) (c : Cell L) : F2 := C c.1 + C (c.1 - e c.2)

/-- The edge at `v` in the direction `i`, forward for the sweep direction `ω`. -/
def fwd (ω : Fin 3 → Bool) (v : Vertex L) (i : Fin 3) : Cell L :=
  (if ω i then v else v - e i, i)

/-- The edge at `v` in the direction `i`, backward for the sweep direction `ω`. -/
def bwd (ω : Fin 3 → Bool) (v : Vertex L) (i : Fin 3) : Cell L :=
  (if ω i then v - e i else v, i)

/-- The vertex to which the face `c` belongs: the first corner in the sweep direction. -/
def owner (ω : Fin 3 → Bool) (c : Cell L) : Vertex L :=
  c.1 + (if ω (c.2 + 1) then 0 else e (c.2 + 1)) + (if ω (c.2 + 2) then 0 else e (c.2 + 2))

/-- **The sweep rule.** `φ s v k = 1` if the vertex `v` flips its face `k` when the record is `s`.
If the number of marked edges at `v` is even, `v` flips the face between two marked forward edges
if these are the only marked edges. If the number is odd, which happens only with measurement
errors, any behaviour is allowed. -/
def IsSweep (ω : Fin 3 → Bool) (φ : (Cell L → F2) → Vertex L → Fin 3 → F2) : Prop :=
  ∀ s v, ∑ i, (s (fwd ω v i) + s (bwd ω v i)) = 0 → ∀ k,
    φ s v k = if (∀ i, s (bwd ω v i) = 0) ∧ s (fwd ω v k) = 0 ∧ s (fwd ω v (k + 1)) = 1 ∧
      s (fwd ω v (k + 2)) = 1 then 1 else 0

/-- **The errors after `t` rounds**, with new errors `N t` on the faces, measurement errors `M t` on
the edges, the sweep directions `ω t` and the rules `φ t`. -/
def errors (ω : ℕ → Fin 3 → Bool) (φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2)
    (N M : ℕ → Cell L → F2) : ℕ → Cell L → F2
  | 0 => 0
  | t + 1 => fun c => errors ω φ N M t c + N t c +
      φ t (syndrome (errors ω φ N M t + N t) + M t) (owner (ω t) c) c.2

end SweepRule
