/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small

/-!
# Shor's code from a cellulation of the real projective plane

Breuckmann and Eberhardt (arXiv:2103.06309v2, §2.2.3, main.tex L290–295, Fig. 4; primary source
Freedman–Meyer, quant-ph/9810055) obtain Shor's `[[9, 1, 3]]` code from a cellulation of the real
projective plane `ℝP²` with `3` vertices, `9` edges and `7` faces, with `X`-checks at the
vertices, qubits on the edges and `Z`-checks at the faces.

The cellulation is the following. The edges are `Fin 3 × Fin 3`: block `b` consists of three
parallel edges `(b, 0), (b, 1), (b, 2)` joining the two vertices `blockEnds b`. Six faces are
bigons between consecutive parallel edges, `(b, 0)(b, 1)` and `(b, 1)(b, 2)`; the seventh is a
hexagon through the outer edges `(b, 0)` and `(b, 2)` of all three blocks. Every edge lies on
exactly two faces, every vertex has degree `6`, and the Euler characteristic is
`3 - 9 + 7 = 1`, that of `ℝP²`.

**Local fix (E1):** the review says that *four* of the faces are adjacent to two edges; there
are six of them (`6 · 2 + 6 = 18 = 2 · 9`), as `card_faces_weight_two` records. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

## Main statements

* `ShorProjectivePlane.starCheck_mul_faceCheck_transpose`: `∂₁ ∂₂ = 0`.
* `ShorProjectivePlane.card_faces_of_edge`, `ShorProjectivePlane.ends_ne`,
  `ShorProjectivePlane.eulerChar`: the cellulation is a closed surface of Euler characteristic
  `1`.
* `ShorProjectivePlane.code_eq_shor`: its code is the library's Shor code `Shor913.css`.
* `ShorProjectivePlane.numLogical_code`, `ShorProjectivePlane.distance_code`: `[[9, 1, 3]]`.
-/

open Finset Matrix

namespace ShorProjectivePlane

/-- The vertices joined by the three edges of block `b`: block `0` joins `0` and `2`, block `1`
joins `0` and `1`, block `2` joins `1` and `2`. -/
def blockEnds : Fin 3 → Fin 3 × Fin 3 := ![(0, 2), (0, 1), (1, 2)]

/-- The faces: six bigons `(b, k)`, the bigon between the edges `(b, k)` and `(b, k + 1)`, and
one hexagon. -/
abbrev Face : Type := (Fin 3 × Fin 2) ⊕ Unit

/-- Vertex–edge incidence, `∂₁`: the vertex `X`-checks. -/
def starCheck : Matrix (Fin 3) (Fin 3 × Fin 3) F2 := fun v e =>
  if v = (blockEnds e.1).1 ∨ v = (blockEnds e.1).2 then 1 else 0

/-- Face–edge incidence, `∂₂ᵀ`: the face `Z`-checks. The bigons are the `Z`-checks of
`Shor913.HZ`, and the hexagon contains the outer edges `(b, 0)` and `(b, 2)`. -/
def faceCheck : Matrix Face (Fin 3 × Fin 3) F2
  | .inl r, e => Shor913.HZ r e
  | .inr _, e => if e.2 = 0 ∨ e.2 = 2 then 1 else 0

theorem starCheck_mul_faceCheck_transpose : starCheck * faceCheckᵀ = 0 := by
  decide

/-- The surface code of the cellulation (Breuckmann–Eberhardt, arXiv:2103.06309v2, §2.2.3,
L290–295): `X`-checks at the vertices, `Z`-checks at the faces.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/real_projective_plane> -/
def code : CSSCode (Fin 3 × Fin 3) :=
  CSSCode.ofCheck starCheck faceCheck starCheck_mul_faceCheck_transpose

/-- There are `3` vertices, `9` edges and `7` faces. -/
theorem card_cells : Fintype.card (Fin 3) = 3 ∧ Fintype.card (Fin 3 × Fin 3) = 9 ∧
    Fintype.card Face = 7 := by
  decide

/-- Euler characteristic `3 - 9 + 7 = 1`, that of the projective plane. -/
theorem eulerChar : (Fintype.card (Fin 3) : ℤ) - Fintype.card (Fin 3 × Fin 3) +
    Fintype.card Face = 1 := by
  decide

/-- Every edge has two distinct ends. -/
theorem ends_ne : ∀ b, (blockEnds b).1 ≠ (blockEnds b).2 := by decide

/-- Every edge lies on exactly two faces: the surface is closed. -/
theorem card_faces_of_edge : ∀ e, (univ.filter fun f => faceCheck f e = 1).card = 2 := by
  decide

/-- Every face meets every vertex in an even number of edges: the faces are closed walks. -/
theorem even_card_face_edges_at_vertex :
    ∀ f v, Even (univ.filter fun e => faceCheck f e = 1 ∧ starCheck v e = 1).card := by
  decide

/-- **Erratum E1** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §2.2.3, L293): six faces, not
four, are adjacent to exactly two edges, and the remaining face to six. -/
theorem card_faces_weight_two :
    (univ.filter fun f : Face => (univ.filter fun e => faceCheck f e = 1).card = 2).card = 6 ∧
      ∀ u : Unit, (univ.filter fun e => faceCheck (.inr u) e = 1).card = 6 := by
  decide

/-- All three vertex `X`-checks have weight `6` (Breuckmann–Eberhardt, §2.2.3, L294). -/
theorem card_edges_at_vertex : ∀ v, (univ.filter fun e => starCheck v e = 1).card = 6 := by
  decide

private theorem ofGenerator_le_of_rows {κ κ' ι : Type*} [Fintype κ'] {G : Matrix κ ι F2}
    {G' : Matrix κ' ι F2} (h : ∀ i, ∃ c : κ' → F2, c ᵥ* G' = G.row i) :
    LinearCode.ofGenerator G ≤ LinearCode.ofGenerator G' :=
  Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact LinearCode.mem_ofGenerator.2 (h i))

/-- **Shor's code from `ℝP²`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §2.2.3, L290–295,
Fig. 4; Freedman–Meyer, quant-ph/9810055): the surface code of the cellulation is Shor's
`[[9, 1, 3]]` code, with the edge `(b, q)` the qubit `q` of block `b`. -/
theorem code_eq_shor : code = Shor913.css := by
  ext1
  · refine le_antisymm (ofGenerator_le_of_rows ?_) (ofGenerator_le_of_rows ?_) <;> decide
  · refine le_antisymm (ofGenerator_le_of_rows ?_) (ofGenerator_le_of_rows ?_) <;> decide

/-- The code of the cellulation encodes one logical qubit. -/
theorem numLogical_code : code.toStabCode.numLogical = 1 := by
  rw [code_eq_shor]
  exact Shor913.numLogical_code

/-- The code of the cellulation has distance `3`. -/
theorem distance_code : code.toStabCode.distance = 3 := by
  rw [code_eq_shor]
  exact Shor913.distance_code

end ShorProjectivePlane
