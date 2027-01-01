/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.PlanarHoles

/-!
# Planar codes with several holes: `m` holes encode `m + 1` qubits

Trivedi, NAT3045 (2026), Part 2, §5.3 (lines 1015–1061 of the `pdftotext -layout` text):
"Consider a lattice with `m` holes with smooth boundaries. Suppose the lattice has `L_x × L_y`
vertices and that each hole has `a_x × a_y` vertices, as illustrated in Fig. 5." The notes then
count

* `n = (L_x + 1) L_y + (L_y - 1) L_x - m ((a_x + 1) a_y + (a_y + 1) a_x)` qubits,
* `m_x = L_x L_y - m a_x a_y` independent `X` stabilizers,
* `m_z = (L_y - 1)(L_x + 1) - m (a_x + 1)(a_y + 1)` independent `Z` stabilizers,

and conclude that the code encodes `n - m_x - m_z = m + 1` qubits.

We work in the planar code `planarCode m n` of Example 2 (vertices `Fin (m + 1) × Fin n`, faces
`Fin m × Fin (n + 1)`, dangling edges at the two rough ends of the second coordinate), so the
notes' `L_x × L_y` lattice of §5.3, whose `(L_x + 1) L_y` edges include the dangling ones, is the
case `L_x = n`, `L_y = m + 1`. A hole is a `PlanarHole.RectHole m n`: a block of
`(a_x + 1) × (a_y + 1)` faces, together with the `a_x a_y` vertices and the
`(a_x + 1) a_y + a_x (a_y + 1)` edges inside it. A family of holes `H : RectHoles m n ι` (the
holes `H.hole i`, no face belonging to two of them) gives the code
`PlanarHole.RectHoles.planarRectHolesCode H`, with all these vertices, edges and faces removed.
The holes may have different sizes; the notes' statement is the case of equal sizes.

The proof is a rank count. The face checks of the planar code are independent and the kept
faces vanish on the removed edges, so the kept face checks stay independent. For the vertex
checks, a nonzero sum of kept vertex checks vanishing on the kept edges is ruled out by its
lowest vertex in the second coordinate (the leftmost among those): either the edge below that
vertex is kept, and then the vertex below is also in the sum (or the edge dangles and the sum
does not vanish on it), or it lies on the top side of a hole, and then the edge to its left is
kept and the vertex to its left is in the sum. Each hole contributes
`((a_x + 1) a_y + a_x (a_y + 1)) - a_x a_y - (a_x + 1)(a_y + 1) = -1` to `n - m_x - m_z`, and the
planar code without holes encodes one qubit.

**Local fix (hole placement):** the notes do not say how the `m` holes are placed; Fig. 5 draws
them apart, and the count `m (a_x + 1)(a_y + 1)` of removed faces presupposes that no face
belongs to two holes. This reading is built into `RectHoles` (the field `unique_face`); two
overlapping blocks of faces are not two holes, and for them the printed counts fail. The holes may
touch each other along an edge or touch the rough boundaries, and `a_x`, `a_y` may be `0`. The
printed counts are symmetric in `a_x` and `a_y`, so it does not matter which direction of the
lattice is called `x`. Documented in `docs/paper-gaps/trivedi_separated_holes.tex`.

## Main definitions

* `PlanarHole.RectHoles`: a family of rectangular holes, no face belonging to two of them.
* `PlanarHole.RectHoles.IsHoleFace`, `PlanarHole.RectHoles.IsHoleVertex`,
  `PlanarHole.RectHoles.IsHoleQubit`: the faces, vertices and edges removed by some hole.
* `PlanarHole.RectHoles.planarRectHolesCode`: the planar code of Example 2 with the holes `H`.

## Main statements

* `PlanarHole.RectHoles.rank_xChecks`, `PlanarHole.RectHoles.rank_zChecks`: the kept vertex
  and face checks are independent.
* `PlanarHole.RectHoles.card_isHoleQubit`, `PlanarHole.RectHoles.card_isHoleVertex`,
  `PlanarHole.RectHoles.card_isHoleFace`: the numbers of removed edges, vertices and faces.
* `PlanarHole.RectHoles.numLogical_planarRectHolesCode`: **`m` holes give `k = m + 1`**.
* `PlanarHole.RectHoles.counts_planarRectHolesCode`: the notes' counts of `n`, `m_x`, `m_z` and
  `k = m + 1` for `m` holes of `a_x × a_y` vertices each.
-/

open Matrix

namespace PlanarHole

variable {m n : ℕ}

/-- The number of elements satisfying a predicate that is the disjunction of a family of
pairwise exclusive predicates is the sum of the numbers satisfying each one. Used for Trivedi,
NAT3045 (2026), Part 2, §5.3. -/
theorem card_subtype_of_iff_exists_unique {α ι : Type*} [Fintype α] [Fintype ι]
    (P : ι → α → Prop) [∀ i, DecidablePred (P i)] (Q : α → Prop) [DecidablePred Q]
    (hQ : ∀ a, Q a ↔ ∃ i, P i a) (hP : ∀ a i j, P i a → P j a → i = j) :
    Fintype.card {a // Q a} = ∑ i, Fintype.card {a // P i a} := by
  classical
  have h : (Finset.univ.filter Q) = Finset.univ.biUnion fun i ↦ Finset.univ.filter (P i) := by
    ext a
    simp [hQ]
  rw [Fintype.card_subtype, h, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ (Fintype.card_subtype (P i)).symm
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_filter]
    exact fun a _ hi hj ↦ hij (hP a i j hi hj)

namespace RectHole

/-- Two holes removing the same edge share a removed face: one of the two faces beside the edge.
Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
theorem exists_isFace_of_isQubit (H H' : RectHole m n)
    {q : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))} (hq : H.IsQubit q)
    (hq' : H'.IsQubit q) : ∃ f, H.IsFace f ∧ H'.IsFace f := by
  rcases q with ⟨a, j⟩ | ⟨i, b⟩
  · simp only [IsQubit] at hq hq'
    exact ⟨(a, j.castSucc), by simp only [IsFace, Fin.val_castSucc]; omega,
      by simp only [IsFace, Fin.val_castSucc]; omega⟩
  · simp only [IsQubit] at hq hq'
    have := H.ha
    exact ⟨(⟨i.val - 1, by omega⟩, b), by simp only [IsFace]; omega,
      by simp only [IsFace]; omega⟩

/-- Two holes removing the same vertex share a removed face: the face below and to the left of
the vertex. Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
theorem exists_isFace_of_isVertex (H H' : RectHole m n) {v : Fin (m + 1) × Fin n}
    (hv : H.IsVertex v) (hv' : H'.IsVertex v) : ∃ f, H.IsFace f ∧ H'.IsFace f := by
  obtain ⟨i, j⟩ := v
  simp only [IsVertex] at hv hv'
  have := H.ha
  exact ⟨(⟨i.val - 1, by omega⟩, j.castSucc), by simp only [IsFace, Fin.val_castSucc]; omega,
    by simp only [IsFace, Fin.val_castSucc]; omega⟩

end RectHole

/-- **A family of separated rectangular holes** in the planar code of Example 2 (Trivedi,
NAT3045 (2026), Part 2, §5.3, Fig. 5): the holes `hole i`, indexed by `ι`, no face belonging to
two of them (see the **Local fix (hole placement)** of the module docstring). -/
structure RectHoles (m n : ℕ) (ι : Type*) where
  /-- The holes. -/
  hole : ι → RectHole m n
  /-- No face belongs to two holes. -/
  unique_face : ∀ i j f, (hole i).IsFace f → (hole j).IsFace f → i = j

namespace RectHoles

variable {ι : Type*} [Fintype ι]

/-- The faces removed by some hole of the family `H` (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
def IsHoleFace (H : RectHoles m n ι) (f : Fin m × Fin (n + 1)) : Prop :=
  ∃ i, (H.hole i).IsFace f

/-- The vertices removed by some hole of the family `H` (Trivedi, NAT3045 (2026), Part 2,
§5.3). -/
def IsHoleVertex (H : RectHoles m n ι) (v : Fin (m + 1) × Fin n) : Prop :=
  ∃ i, (H.hole i).IsVertex v

/-- The edges (qubits) removed by some hole of the family `H` (Trivedi, NAT3045 (2026), Part 2,
§5.3). -/
def IsHoleQubit (H : RectHoles m n ι) (q : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))) :
    Prop :=
  ∃ i, (H.hole i).IsQubit q

/-- Decidability of the removed faces. Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
instance instDecidablePredIsHoleFace (H : RectHoles m n ι) : DecidablePred (IsHoleFace H) :=
  fun _ ↦ by unfold IsHoleFace; infer_instance

/-- Decidability of the removed vertices. Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
instance instDecidablePredIsHoleVertex (H : RectHoles m n ι) :
    DecidablePred (IsHoleVertex H) :=
  fun _ ↦ by unfold IsHoleVertex; infer_instance

/-- Decidability of the removed edges. Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
instance instDecidablePredIsHoleQubit (H : RectHoles m n ι) :
    DecidablePred (IsHoleQubit H) :=
  fun _ ↦ by unfold IsHoleQubit; infer_instance

omit [Fintype ι] in
/-- A face outside every hole meets no removed edge. Used for Trivedi, NAT3045 (2026), Part 2,
§5.3. -/
theorem faceCheck_eq_zero (H : RectHoles m n ι) {f : Fin m × Fin (n + 1)}
    (hf : ¬ IsHoleFace H f) {q : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))}
    (hq : IsHoleQubit H q) : faceCheck m n f q = 0 := by
  obtain ⟨i, hi⟩ := hq
  exact (H.hole i).faceCheck_eq_zero (fun h ↦ hf ⟨i, h⟩) hi

/-- **The planar code with several smooth holes.** The planar code of Example 2 with the
vertices, edges and faces of every hole of the family `H` removed (Trivedi, NAT3045 (2026),
Part 2, §5.3, Fig. 5). For a single hole this is `planarRectHoleCode`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/surface> -/
def planarRectHolesCode (H : RectHoles m n ι) : CSSCode {q // ¬ IsHoleQubit H q} :=
  CSSCode.ofCheck
    ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
      (Subtype.val : {v // ¬ IsHoleVertex H v} → _) Subtype.val)
    ((faceCheck m n).submatrix (Subtype.val : {f // ¬ IsHoleFace H f} → _) Subtype.val)
    (by
      ext v f
      simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.zero_apply]
      have hs := Fintype.sum_subtype_add_sum_subtype (IsHoleQubit H)
        (fun q ↦ hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v.val q * faceCheck m n f.val q)
      rw [Finset.sum_eq_zero
          (fun q _ ↦ by rw [faceCheck_eq_zero H f.property q.property, mul_zero]),
        zero_add] at hs
      rw [hs]
      have := congrFun (congrFun (hgpHX_mul_faceCheck_transpose m n) v.val) f.val
      simpa [Matrix.mul_apply] using this)

/-- A sum of vertex checks on a horizontal edge `(a, j)`: the vertices `(a, j)` and
`(a + 1, j)`. Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
theorem vecMul_hgpHX_inl (g : Fin (m + 1) × Fin n → F2) (a : Fin m) (j : Fin n) :
    (g ᵥ* hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ) (Sum.inl (a, j)) =
      g (a.castSucc, j) + g (a.succ, j) := by
  have h : (g ᵥ* hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ) (Sum.inl (a, j)) =
      (openRepCheck m *ᵥ fun i ↦ g (i, j)) a := by
    simp [vecMul, mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]
  rw [h, openRepCheck_mulVec_apply]

/-- **The kept vertex checks are independent** (Trivedi, NAT3045 (2026), Part 2, §5.3:
`m_x = L_x L_y - m a_x a_y`), when no face belongs to two holes. -/
theorem rank_xChecks (H : RectHoles m n ι) :
    ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
      (Subtype.val : {v // ¬ IsHoleVertex H v} → _)
      (Subtype.val : {q // ¬ IsHoleQubit H q} → _)).rank =
        Fintype.card {v // ¬ IsHoleVertex H v} := by
  refine LinearIndependent.rank_matrix (Fintype.linearIndependent_iff.2 fun g hg ↦ ?_)
  let g' : Fin (m + 1) × Fin n → F2 := fun v ↦ if h : IsHoleVertex H v then 0 else g ⟨v, h⟩
  have hg' : ∀ q, ¬ IsHoleQubit H q →
      (g' ᵥ* hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ) q = 0 := by
    intro q hq
    have h := congrFun hg ⟨q, hq⟩
    simp only [Finset.sum_apply, Pi.smul_apply, row_apply, submatrix_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [← h, vecMul, dotProduct]
    have hs := Fintype.sum_subtype_add_sum_subtype (IsHoleVertex H)
      (fun v ↦ g' v * hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v q)
    rw [Finset.sum_eq_zero (fun v _ ↦ by simp [g', v.property]), zero_add] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [g', v.property]
  have key : ∀ x y : F2, x + y = 0 → y ≠ 0 → x ≠ 0 := by decide
  have hzero : g' = 0 := by
    by_contra hne
    obtain ⟨v₀, hv₀⟩ : ∃ v, g' v ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨⟨i₁, j⟩, hj, hjmin⟩ := (Finset.univ.filter fun v ↦ g' v ≠ 0).exists_min_image
      (fun v ↦ v.2.val) ⟨v₀, by simpa using hv₀⟩
    obtain ⟨⟨i, j'⟩, hi, himin⟩ :=
      (Finset.univ.filter fun v : Fin (m + 1) × Fin n ↦ g' v ≠ 0 ∧ v.2 = j).exists_min_image
        (fun v ↦ v.1.val) ⟨(i₁, j), by simpa using hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hjmin hi himin
    obtain ⟨hgv, rfl⟩ := hi
    have hkept : ¬ IsHoleVertex H (i, j') := fun h ↦ hgv (by simp [g', h])
    by_cases hq₁ : IsHoleQubit H (Sum.inr (i, j'.castSucc))
    · -- the edge below `(i, j')` is removed: `(i, j')` is on the top side of a hole
      obtain ⟨h, hh⟩ := hq₁
      simp only [RectHole.IsQubit, Fin.val_castSucc] at hh
      have hnv : ¬ (H.hole h).IsVertex (i, j') := fun hv ↦ hkept ⟨h, hv⟩
      simp only [RectHole.IsVertex, not_and, not_le] at hnv
      have htop : j'.val = (H.hole h).b₀ + (H.hole h).ay := by
        by_contra hne'
        exact absurd (hnv hh.1 hh.2.1 hh.2.2.1) (by omega)
      have := (H.hole h).ha
      let a : Fin m := ⟨i.val - 1, by omega⟩
      have hq₂ : ¬ IsHoleQubit H (Sum.inl (a, j')) := by
        rintro ⟨h', hh'⟩
        simp only [RectHole.IsQubit, a] at hh'
        have hface : h = h' := H.unique_face h h' (⟨i.val - 1, by omega⟩, j'.castSucc)
          (by simp only [RectHole.IsFace, Fin.val_castSucc]; omega)
          (by simp only [RectHole.IsFace, Fin.val_castSucc]; omega)
        subst hface
        omega
      have h2 := hg' _ hq₂
      rw [vecMul_hgpHX_inl] at h2
      have hsucc : a.succ = i := Fin.ext (by simp only [a, Fin.val_succ]; omega)
      rw [hsucc] at h2
      have hleft := himin (a.castSucc, j') ⟨key _ _ h2 hgv, rfl⟩
      simp only [a, Fin.val_castSucc] at hleft
      omega
    · -- the edge below `(i, j')` is kept
      have h1 := hg' _ hq₁
      rw [vecMul_hgpHX_inr, openRepCheck_transpose_mulVec_apply] at h1
      simp only [Fin.val_castSucc, j'.isLt, dite_true, Fin.eta] at h1
      by_cases hj0 : 0 < j'.val
      · simp only [hj0, ↓reduceDIte] at h1
        have hbelow := hjmin (i, ⟨j'.val - 1, by omega⟩) (key _ _ h1 hgv)
        simp only at hbelow
        omega
      · simp only [hj0, ↓reduceDIte, zero_add] at h1
        exact hgv h1
  intro v
  have := congrFun hzero v.val
  simpa [g', v.property] using this

/-- **The kept face checks are independent** (Trivedi, NAT3045 (2026), Part 2, §5.3:
`m_z = (L_y - 1)(L_x + 1) - m (a_x + 1)(a_y + 1)`). -/
theorem rank_zChecks (H : RectHoles m n ι) :
    ((faceCheck m n).submatrix (Subtype.val : {f // ¬ IsHoleFace H f} → _)
      (Subtype.val : {q // ¬ IsHoleQubit H q} → _)).rank =
        Fintype.card {f // ¬ IsHoleFace H f} := by
  have hli : LinearIndependent F2 (faceCheck m n).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      Matrix.finrank_span_range_row, faceCheck, rank_hgpHZ_planarCode]
    simp
  refine LinearIndependent.rank_matrix (Fintype.linearIndependent_iff.2 fun g hg ↦ ?_)
  let g' : Fin m × Fin (n + 1) → F2 := fun f ↦ if h : IsHoleFace H f then 0 else g ⟨f, h⟩
  have hsum : ∑ f, g' f • (faceCheck m n).row f = 0 := by
    change ∑ f, g' f • faceCheck m n f = 0
    rw [← vecMul_eq_sum]
    funext q
    by_cases hq : IsHoleQubit H q
    · rw [vecMul, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      by_cases hf : IsHoleFace H f
      · simp [g', hf]
      · rw [faceCheck_eq_zero H hf hq, mul_zero]
    · have h := congrFun hg ⟨q, hq⟩
      simp only [Finset.sum_apply, Pi.smul_apply, row_apply, submatrix_apply, smul_eq_mul,
        Pi.zero_apply] at h
      rw [Pi.zero_apply, ← h, vecMul, dotProduct]
      have hs := Fintype.sum_subtype_add_sum_subtype (IsHoleFace H)
        (fun f ↦ g' f * faceCheck m n f q)
      rw [Finset.sum_eq_zero (fun f _ ↦ by simp [g', f.property]), zero_add] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp [g', f.property]
  intro f
  have := Fintype.linearIndependent_iff.1 hli g' hsum f.val
  simpa [g', f.property] using this

/-- The holes remove `∑ (a_x + 1)(a_y + 1)` faces (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem card_isHoleFace (H : RectHoles m n ι) :
    Fintype.card {f // IsHoleFace H f} = ∑ i, ((H.hole i).ax + 1) * ((H.hole i).ay + 1) := by
  rw [card_subtype_of_iff_exists_unique (fun i ↦ (H.hole i).IsFace) (IsHoleFace H) (fun _ ↦ Iff.rfl)
    (fun f i j hi hj ↦ H.unique_face i j f hi hj)]
  exact Finset.sum_congr rfl fun i _ ↦ (H.hole i).card_isFace

/-- The holes remove `∑ a_x a_y` vertices (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem card_isHoleVertex (H : RectHoles m n ι) :
    Fintype.card {v // IsHoleVertex H v} = ∑ i, (H.hole i).ax * (H.hole i).ay := by
  rw [card_subtype_of_iff_exists_unique (fun i ↦ (H.hole i).IsVertex) (IsHoleVertex H)
    (fun _ ↦ Iff.rfl) (fun v i j hi hj ↦ ?_)]
  · exact Finset.sum_congr rfl fun i _ ↦ (H.hole i).card_isVertex
  · obtain ⟨f, hf, hf'⟩ := (H.hole i).exists_isFace_of_isVertex (H.hole j) hi hj
    exact H.unique_face i j f hf hf'

/-- The holes remove `∑ ((a_x + 1) a_y + a_x (a_y + 1))` edges (Trivedi, NAT3045 (2026),
Part 2, §5.3). -/
theorem card_isHoleQubit (H : RectHoles m n ι) :
    Fintype.card {q // IsHoleQubit H q} =
      ∑ i, (((H.hole i).ax + 1) * (H.hole i).ay + (H.hole i).ax * ((H.hole i).ay + 1)) := by
  rw [card_subtype_of_iff_exists_unique (fun i ↦ (H.hole i).IsQubit) (IsHoleQubit H)
    (fun _ ↦ Iff.rfl) (fun q i j hi hj ↦ ?_)]
  · exact Finset.sum_congr rfl fun i _ ↦ (H.hole i).card_isQubit
  · obtain ⟨f, hf, hf'⟩ := (H.hole i).exists_isFace_of_isQubit (H.hole j) hi hj
    exact H.unique_face i j f hf hf'

/-- The number of kept edges, kept vertices and kept faces, with the removed ones added back
(Trivedi, NAT3045 (2026), Part 2, §5.3): `n + ∑ ((a_x + 1) a_y + a_x (a_y + 1)) =
(L_x + 1) L_y + (L_y - 1) L_x`, `m_x + ∑ a_x a_y = L_x L_y` and
`m_z + ∑ (a_x + 1)(a_y + 1) = (L_y - 1)(L_x + 1)`, with `L_x = n`, `L_y = m + 1`. -/
theorem card_kept (H : RectHoles m n ι) :
    Fintype.card {q // ¬ IsHoleQubit H q} +
        ∑ i, (((H.hole i).ax + 1) * (H.hole i).ay + (H.hole i).ax * ((H.hole i).ay + 1)) =
      (n + 1) * (m + 1) + m * n ∧
    Fintype.card {v // ¬ IsHoleVertex H v} + ∑ i, (H.hole i).ax * (H.hole i).ay = n * (m + 1) ∧
    Fintype.card {f // ¬ IsHoleFace H f} + ∑ i, ((H.hole i).ax + 1) * ((H.hole i).ay + 1) =
      m * (n + 1) := by
  have hQ := Fintype.card_subtype_compl (IsHoleQubit H)
  have hV := Fintype.card_subtype_compl (IsHoleVertex H)
  have hF := Fintype.card_subtype_compl (IsHoleFace H)
  have hQ' := Fintype.card_subtype_le (IsHoleQubit H)
  have hV' := Fintype.card_subtype_le (IsHoleVertex H)
  have hF' := Fintype.card_subtype_le (IsHoleFace H)
  rw [card_isHoleQubit H] at hQ hQ'
  rw [card_isHoleVertex H] at hV hV'
  rw [card_isHoleFace H] at hF hF'
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hQ hV hF hQ' hV' hF'
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ, Nat.sub_add_cancel hQ']
    ring
  · rw [hV, Nat.sub_add_cancel hV']
    ring
  · rw [hF, Nat.sub_add_cancel hF']

/-- **`m` holes encode `m + 1` qubits** (Trivedi, NAT3045 (2026), Part 2, §5.3, line 1061:
"# of encoded qubits = `n - m_x - m_z = m + 1`"). The planar code of Example 2 with a family of
`|ι|` smooth rectangular holes, no face belonging to two holes, encodes `|ι| + 1` logical
qubits; the holes may have different sizes. -/
theorem numLogical_planarRectHolesCode (H : RectHoles m n ι) :
    (planarRectHolesCode H).toStabCode.numLogical = Fintype.card ι + 1 := by
  have h : (planarRectHolesCode H).toStabCode.numLogical +
      ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
        (Subtype.val : {v // ¬ IsHoleVertex H v} → _)
        (Subtype.val : {q // ¬ IsHoleQubit H q} → _)).rank +
      ((faceCheck m n).submatrix (Subtype.val : {f // ¬ IsHoleFace H f} → _)
        (Subtype.val : {q // ¬ IsHoleQubit H q} → _)).rank =
        Fintype.card {q // ¬ IsHoleQubit H q} :=
    CSSCode.numLogical_ofCheck_add _ _ _
  rw [rank_xChecks H, rank_zChecks H] at h
  obtain ⟨hQ, hV, hF⟩ := card_kept H
  have hsum : ∑ i, (((H.hole i).ax + 1) * (H.hole i).ay + (H.hole i).ax * ((H.hole i).ay + 1)) +
      Fintype.card ι =
      ∑ i, (H.hole i).ax * (H.hole i).ay + ∑ i, ((H.hole i).ax + 1) * ((H.hole i).ay + 1) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htot : (n + 1) * (m + 1) + m * n = n * (m + 1) + m * (n + 1) + 1 := by ring
  rw [htot] at hQ
  omega

/-- **The counts of §5.3** (Trivedi, NAT3045 (2026), Part 2, §5.3, lines 1050–1061): on the
`L_x × L_y` lattice (`L_x = n`, `L_y = m + 1`) with `M` smooth holes of `a_x × a_y` vertices
each, no face belonging to two holes,
`n = (L_x + 1) L_y + (L_y - 1) L_x - M ((a_x + 1) a_y + (a_y + 1) a_x)`,
`m_x = L_x L_y - M a_x a_y` and `m_z = (L_y - 1)(L_x + 1) - M (a_x + 1)(a_y + 1)` (stated with
the subtracted terms moved to the left), and the code encodes `M + 1` qubits. -/
theorem counts_planarRectHolesCode {M : ℕ} (H : RectHoles m n (Fin M)) {ax ay : ℕ}
    (hax : ∀ i, (H.hole i).ax = ax) (hay : ∀ i, (H.hole i).ay = ay) :
    Fintype.card {q // ¬ IsHoleQubit H q} + M * ((ax + 1) * ay + (ay + 1) * ax) =
        (n + 1) * (m + 1) + m * n ∧
      ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
        (Subtype.val : {v // ¬ IsHoleVertex H v} → _)
        (Subtype.val : {q // ¬ IsHoleQubit H q} → _)).rank + M * (ax * ay) = n * (m + 1) ∧
      ((faceCheck m n).submatrix (Subtype.val : {f // ¬ IsHoleFace H f} → _)
        (Subtype.val : {q // ¬ IsHoleQubit H q} → _)).rank + M * ((ax + 1) * (ay + 1)) =
        m * (n + 1) ∧
      (planarRectHolesCode H).toStabCode.numLogical = M + 1 := by
  obtain ⟨hQ, hV, hF⟩ := card_kept H
  simp only [hax, hay, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    at hQ hV hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hQ]
    ring
  · rw [rank_xChecks H, hV]
  · rw [rank_zChecks H, hF]
  · rw [numLogical_planarRectHolesCode H, Fintype.card_fin]

end RectHoles

end PlanarHole
