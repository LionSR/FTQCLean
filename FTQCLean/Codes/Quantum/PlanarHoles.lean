/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Planar

/-!
# Distance of planar codes with holes

Trivedi, NAT3045 (2026), Part 2, §5.3–§5.5. A hole with smooth boundary in the planar code of
Example 2 (`planarCode m n`, with `L_x = m + 1` vertex columns, rough left and right
boundaries and smooth top and bottom boundaries) creates a new logical qubit: its logical `Z`
operator is the `Z`-loop around the hole, of length the perimeter of the hole, and its logical
`X` operator is an `X`-string from the hole to a rough boundary. The notes state that the
distance "can be computed on a case by case basis" and "would depend on lattice size,
circumference of defect and distance between defect boundaries".

The notes' hole (Fig. 5) removes `a_x × a_y` vertices, the `(a_x + 1) a_y + a_x (a_y + 1)` edges
at them and the `(a_x + 1)(a_y + 1)` faces around them. For `a_x = a_y = 0` this removes a single
face, the hole of `planarHoleCode m n {p}`.

* For a single removed face `p = (a, b)` we compute the distances exactly: the `X`-distance is
  `min (a + 1) (m - a)`, the length of the shortest `X`-string from the hole to a rough boundary,
  and the `Z`-distance is `min (n + 1) (2 + |faceNeighbors b|)`, the minimum of the `Z`-distance
  of the planar code and the length of the `Z`-loop around the face (`4` away from the smooth
  boundaries). The lower bounds are proved by projecting onto the repetition codes of the
  hypergraph product: summing an `X`-operator over each column of vertical edges gives a vector
  on `0, …, m` that jumps exactly at the hole, and a sum of faces containing the hole has at least
  two vertical edges in each of its rows.
* For a rectangular hole `RectHole m n` we define the code `planarRectHoleCode` of Fig. 5 and
  exhibit its new logical operators: the `Z`-loop around the hole and the `X`-strings to the left
  and right rough boundaries, which commute with all checks and anticommute with each other.
  A rank count gives `k = 2`, as the notes assert (§5.3: `m` holes give `m + 1` logical qubits).
  The distances are exact: `d_X = min (a₀ + 1) (m - a₀ - a_x)` and
  `d_Z = min (n + 1) zLoopMin`, where
  `zLoopMin = 2 (a_y + 1) + min (2 b₀) (a_x + 1) + min (2 (n - b₀ - a_y)) (a_x + 1)`. Away from
  the smooth boundaries `zLoopMin = 2 (a_x + 1) + 2 (a_y + 1)` is the perimeter of the hole;
  near a smooth boundary the loop is cheaper when opened onto that boundary, so the perimeter
  alone is an upper bound, not the distance. The lower bounds use the dimension count `k = 2`:
  an operator commuting with both logical operators of one type is a stabilizer
  (`CSSCode.mem_C_X_of_numLogical_eq_two`); then column sums of an `X`-operator jump at the
  hole, and a `Z`-operator extends to the planar code, where it is either a logical operator of
  weight at least `n + 1` or a sum of faces covering the hole, counted row by row.

## Main definitions

* `PlanarHole.leftString`, `PlanarHole.rightString`: the `X`-strings from a face to the rough
  boundaries.
* `PlanarHole.faceNeighbors`: the horizontal edges of a face.
* `PlanarHole.RectHole`, `PlanarHole.planarRectHoleCode`: the rectangular hole of Fig. 5 and the
  code with that hole.
* `PlanarHole.RectHole.zLoop`, `PlanarHole.RectHole.xLeft`, `PlanarHole.RectHole.xRight`: its
  logical operators.
* `PlanarHole.RectHole.zLoopMin`: the length of the shortest `Z`-loop around the hole, possibly
  opened onto a smooth boundary.

## Main statements

* `PlanarHole.xDistance_planarHoleCode_singleton`,
  `PlanarHole.zDistance_planarHoleCode_singleton`,
  `PlanarHole.distance_planarHoleCode_singleton`: the distances of the code with one removed face.
* `PlanarHole.hammingNorm_faceCheck_row`, `PlanarHole.card_faceNeighbors`: the length of the
  `Z`-loop around one face.
* `PlanarHole.RectHole.logical_pair`: the logical operators of a rectangular hole.
* `PlanarHole.RectHole.xDistance_le_and_zDistance_le`: the distance upper bounds for a rectangular
  hole.
* `CSSCode.mem_C_X_of_numLogical_eq_two`, `CSSCode.mem_C_Z_of_numLogical_eq_two`: in a CSS code
  with two logical qubits, an operator commuting with a dual pair of logical operators is a
  stabilizer.
* `PlanarHole.RectHole.numLogical_planarRectHoleCode`,
  `PlanarHole.RectHole.xDistance_planarRectHoleCode`,
  `PlanarHole.RectHole.zDistance_planarRectHoleCode`,
  `PlanarHole.RectHole.distance_planarRectHoleCode`: `k = 2` and the exact distances of the code
  with a rectangular hole.
-/

open Matrix

namespace PlanarHole

variable {m n : ℕ}

/-- The face checks of `planarCode m n` (Trivedi, NAT3045 (2026), Part 2, §5.1, Example 2). -/
abbrev faceCheck (m n : ℕ) : Matrix (Fin m × Fin (n + 1))
    ((Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))) F2 :=
  hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ

/-- `(openRepCheck k *ᵥ x) i = x i + x (i + 1)`. Used for Trivedi, NAT3045 (2026), Part 2,
§5. -/
theorem openRepCheck_mulVec_apply' (k : ℕ) (x : Fin (k + 1) → F2) (i : Fin k) :
    (openRepCheck k *ᵥ x) i = x i.castSucc + x i.succ := by
  simp only [Matrix.mulVec, dotProduct, openRepCheck, Matrix.of_apply]
  have hne : i.castSucc ≠ i.succ := fun h ↦ by simpa using congrArg Fin.val h
  rw [← Finset.sum_subset (Finset.subset_univ {i.castSucc, i.succ}) (fun j _ hj ↦ ?_),
    Finset.sum_pair hne]
  · simp
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : j.val ≠ i.val := fun h ↦ hj.1 (Fin.ext h)
    have h2 : j.val ≠ i.val + 1 := fun h ↦ hj.2 (Fin.ext h)
    simp [h1, h2]

/-- Every row of `openRepCheck k` has two entries `1`, so `openRepCheck k` kills the all-ones
vector. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem openRepCheck_mulVec_one (k : ℕ) : openRepCheck k *ᵥ (fun _ ↦ (1 : F2)) = 0 := by
  funext i
  rw [openRepCheck_mulVec_apply']
  rfl

/-- The entries of `(openRepCheck k)ᵀ *ᵥ g` add up to `0`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem sum_openRepCheck_transpose_mulVec (k : ℕ) (g : Fin k → F2) :
    ∑ i, ((openRepCheck k)ᵀ *ᵥ g) i = 0 := by
  have h := dotProduct_mulVec (fun _ ↦ (1 : F2)) (openRepCheck k)ᵀ g
  rw [vecMul_transpose, openRepCheck_mulVec_one, zero_dotProduct] at h
  simpa [dotProduct] using h

/-- A nonzero vector of the form `(openRepCheck k)ᵀ *ᵥ g` has weight at least `2`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem two_le_hammingNorm_openRepCheck_transpose_mulVec (k : ℕ) {g : Fin k → F2}
    (hg : g ≠ 0) : 2 ≤ hammingNorm ((openRepCheck k)ᵀ *ᵥ g) := by
  set v := (openRepCheck k)ᵀ *ᵥ g with hv
  have hv0 : v ≠ 0 := by
    intro h
    have hmem : g ∈ LinearCode.ofCheck (openRepCheck k)ᵀ := LinearCode.mem_ofCheck.2 h
    rw [ofCheck_openRepCheck_transpose_eq_bot, Submodule.mem_bot] at hmem
    exact hg hmem
  by_contra hlt
  push Not at hlt
  have h1 : hammingNorm v = 1 := by
    have := hammingNorm_pos_iff.2 hv0
    omega
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  have hsupp : ∀ j, j ≠ i → v j = 0 := by
    intro j hji
    by_contra hj
    have hsub : ({i, j} : Finset (Fin (k + 1))) ⊆ Finset.univ.filter (fun l ↦ v l ≠ 0) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simpa
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hji)] at this
    change 2 ≤ hammingNorm v at this
    omega
  have hs := sum_openRepCheck_transpose_mulVec k g
  rw [← hv, Finset.sum_eq_single i (fun j _ hj ↦ hsupp j hj) (by simp),
    F2.eq_one_of_ne_zero hi] at hs
  exact one_ne_zero hs

/-- The face check `(a, b)` of a vector: its two horizontal and two vertical edges. Used for
Trivedi, NAT3045 (2026), Part 2, §5. -/
theorem faceCheck_mulVec_apply (x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2)
    (a : Fin m) (b : Fin (n + 1)) :
    (faceCheck m n *ᵥ x) (a, b) = ((openRepCheck n)ᵀ *ᵥ fun j ↦ x (Sum.inl (a, j))) b +
      (openRepCheck m *ᵥ fun i ↦ x (Sum.inr (i, b))) a := by
  simp [faceCheck, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul]

/-- A sum of faces on a horizontal edge `(a, j)`: the faces `(a, j)` and `(a, j + 1)`. Used for
Trivedi, NAT3045 (2026), Part 2, §5. -/
theorem vecMul_faceCheck_inl (c : Fin m × Fin (n + 1) → F2) (a : Fin m) (j : Fin n) :
    (c ᵥ* faceCheck m n) (Sum.inl (a, j)) = (openRepCheck n *ᵥ fun b ↦ c (a, b)) j := by
  simp [faceCheck, vecMul, mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]

/-- A sum of faces on a vertical edge `(i, b)`: the faces `(i - 1, b)` and `(i, b)`. Used for
Trivedi, NAT3045 (2026), Part 2, §5. -/
theorem vecMul_faceCheck_inr (c : Fin m × Fin (n + 1) → F2) (i : Fin (m + 1))
    (b : Fin (n + 1)) :
    (c ᵥ* faceCheck m n) (Sum.inr (i, b)) = ((openRepCheck m)ᵀ *ᵥ fun a ↦ c (a, b)) i := by
  simp [faceCheck, vecMul, mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]

/-! ### Membership in the codes with holes -/

/-- Removing faces does not change the `X`-stabilizers (Trivedi, NAT3045 (2026), Part 2,
§5.3). -/
theorem planarHoleCode_C_X (S : Finset (Fin m × Fin (n + 1))) :
    (planarHoleCode m n S).C_X = (planarCode m n).C_X :=
  rfl

/-- The `X`-type operators commuting with the remaining faces (Trivedi, NAT3045 (2026), Part 2,
§5.3). -/
theorem mem_planarHoleCode_C_Z_dual {S : Finset (Fin m × Fin (n + 1))}
    {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2} :
    x ∈ (planarHoleCode m n S).C_Z.dual ↔ ∀ f, f ∉ S → (faceCheck m n *ᵥ x) f = 0 := by
  rw [planarHoleCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  constructor
  · intro h f hf
    exact congrFun h ⟨f, hf⟩
  · intro h
    funext f
    exact h f.val f.property

/-- The `X`-type operators commuting with all faces of the planar code (Trivedi, NAT3045 (2026),
Part 2, §5.2). -/
theorem mem_planarCode_C_Z_dual {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2} :
    x ∈ (planarCode m n).C_Z.dual ↔ faceCheck m n *ᵥ x = 0 := by
  rw [planarCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]

/-- A sum of faces avoiding the removed faces is a `Z`-stabilizer of the code with holes
(Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem mem_planarHoleCode_C_Z_of_vecMul {S : Finset (Fin m × Fin (n + 1))}
    {c : Fin m × Fin (n + 1) → F2} (hc : ∀ f ∈ S, c f = 0) :
    c ᵥ* faceCheck m n ∈ (planarHoleCode m n S).C_Z := by
  rw [planarHoleCode, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  refine ⟨fun f ↦ c f.val, funext fun q ↦ ?_⟩
  have h := Fintype.sum_subtype_add_sum_subtype (fun f ↦ f ∈ S)
    (fun f ↦ c f * faceCheck m n f q)
  rw [Finset.sum_eq_zero (fun f _ ↦ by rw [hc f.val f.property, zero_mul]), zero_add] at h
  exact h

/-! ### The `X`-strings from a removed face to the rough boundary -/

/-- The `X`-string along the row `b` of vertical edges from the left rough boundary to the face
`(a, b)`: the edges `(i, b)` with `i ≤ a`. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def leftString (a : Fin m) (b : Fin (n + 1)) :
    (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2 :=
  Sum.elim 0 fun q ↦ if q.2 = b ∧ q.1.val ≤ a.val then 1 else 0

/-- The `X`-string along the row `b` of vertical edges from the face `(a, b)` to the right rough
boundary: the edges `(i, b)` with `a < i`. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def rightString (a : Fin m) (b : Fin (n + 1)) :
    (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2 :=
  Sum.elim 0 fun q ↦ if q.2 = b ∧ a.val < q.1.val then 1 else 0

/-- The left `X`-string anticommutes with the face `(a, b)` only (Trivedi, NAT3045 (2026),
Part 2, §5.4). -/
theorem faceCheck_mulVec_leftString (a : Fin m) (b : Fin (n + 1)) :
    faceCheck m n *ᵥ leftString a b = Pi.single (a, b) 1 := by
  funext ⟨a', b'⟩
  rw [faceCheck_mulVec_apply, openRepCheck_mulVec_apply']
  simp only [leftString, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Fin.val_castSucc,
    Fin.val_succ]
  rw [show (fun _ : Fin n ↦ (0 : F2)) = 0 from rfl, mulVec_zero, Pi.zero_apply, zero_add]
  simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The right `X`-string anticommutes with the face `(a, b)` only (Trivedi, NAT3045 (2026),
Part 2, §5.4). -/
theorem faceCheck_mulVec_rightString (a : Fin m) (b : Fin (n + 1)) :
    faceCheck m n *ᵥ rightString a b = Pi.single (a, b) 1 := by
  funext ⟨a', b'⟩
  rw [faceCheck_mulVec_apply, openRepCheck_mulVec_apply']
  simp only [rightString, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Fin.val_castSucc,
    Fin.val_succ]
  rw [show (fun _ : Fin n ↦ (0 : F2)) = 0 from rfl, mulVec_zero, Pi.zero_apply, zero_add]
  simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The left `X`-string has length at most `a + 1` (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem hammingNorm_leftString_le (a : Fin m) (b : Fin (n + 1)) :
    hammingNorm (leftString a b) ≤ a.val + 1 := by
  refine (hammingNorm_le_card_of_forall_notMem (S := (Finset.univ : Finset (Fin (a.val + 1))).image
    fun k ↦ Sum.inr (⟨k.val, by omega⟩, b)) fun q hq ↦ ?_).trans
    (Finset.card_image_le.trans (by simp))
  rcases q with q | ⟨i, b'⟩
  · rfl
  · simp only [leftString, Sum.elim_inr]
    split_ifs with h
    · obtain ⟨rfl, hi⟩ := h
      exact absurd (Finset.mem_image.2 ⟨(⟨i.val, by omega⟩ : Fin (a.val + 1)), Finset.mem_univ _,
        rfl⟩) hq
    · rfl

/-- The right `X`-string has length at most `m - a` (Trivedi, NAT3045 (2026), Part 2,
§5.4). -/
theorem hammingNorm_rightString_le (a : Fin m) (b : Fin (n + 1)) :
    hammingNorm (rightString a b) ≤ m - a.val := by
  refine (hammingNorm_le_card_of_forall_notMem (S := (Finset.univ : Finset (Fin (m - a.val))).image
    fun k ↦ Sum.inr (⟨a.val + 1 + k.val, by omega⟩, b)) fun q hq ↦ ?_).trans
    (Finset.card_image_le.trans (by simp))
  rcases q with q | ⟨i, b'⟩
  · rfl
  · simp only [rightString, Sum.elim_inr]
    split_ifs with h
    · obtain ⟨rfl, hi⟩ := h
      refine absurd (Finset.mem_image.2 ⟨(⟨i.val - (a.val + 1), by omega⟩ : Fin (m - a.val)),
        Finset.mem_univ _,
        ?_⟩) hq
      simp only [Sum.inr.injEq, Prod.mk.injEq, and_true]
      ext
      simp only
      omega
    · rfl

/-! ### The `X`-distance of a code with one removed face -/

private theorem f2_add_eq_zero_iff {u v : F2} : u + v = 0 ↔ u = v := by
  revert u v; decide

/-- A vector on `0, …, m` that is constant except for one jump between `a` and `a + 1` has weight
at least `min (a + 1) (m - a)`. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem min_le_hammingNorm_of_jump (y : Fin (m + 1) → F2) (a : Fin m)
    (hy : ∀ a' : Fin m, y a'.castSucc + y a'.succ = if a' = a then 1 else 0) :
    min (a.val + 1) (m - a.val) ≤ hammingNorm y := by
  have h1 : ∀ k (hk : k ≤ a.val), y ⟨k, by omega⟩ = y 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h := hy ⟨k, by omega⟩
      rw [ite_eq_right (fun h' ↦ by have := congrArg Fin.val h'; simp at this; omega)] at h
      have h' : y ⟨k, by omega⟩ = y ⟨k + 1, by omega⟩ := by
        have := f2_add_eq_zero_iff.1 h
        exact this
      rw [← h', ih (by omega)]
  have h2 : ∀ d (hd : a.val + 1 + d ≤ m), y ⟨a.val + 1 + d, by omega⟩ = y a.succ := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h := hy ⟨a.val + 1 + d, by omega⟩
      rw [ite_eq_right (fun h' ↦ by have := congrArg Fin.val h'; simp at this; omega)] at h
      have h' := f2_add_eq_zero_iff.1 h
      exact h'.symm.trans (ih (by omega))
  have hjump := hy a
  rw [ite_eq_left rfl] at hjump
  rcases F2.eq_zero_or_eq_one (y 0) with h0 | h0
  · have hs : y a.succ = 1 := by
      have := h1 a.val le_rfl
      rw [show (⟨a.val, _⟩ : Fin (m + 1)) = a.castSucc from rfl, h0] at this
      rw [this, zero_add] at hjump
      exact hjump
    refine (min_le_right _ _).trans ?_
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (m - a.val))))
      (t := Finset.univ.filter fun i ↦ y i ≠ 0)
      (fun k ↦ (⟨a.val + 1 + k.val, by omega⟩ : Fin (m + 1)))
      (fun k _ ↦ by simp [h2 k.val (by omega), hs])
      (fun k _ k' _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  · refine (min_le_left _ _).trans ?_
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (a.val + 1))))
      (t := Finset.univ.filter fun i ↦ y i ≠ 0)
      (fun k ↦ (⟨k.val, by omega⟩ : Fin (m + 1)))
      (fun k _ ↦ by simp [h1 k.val (by omega), h0])
      (fun k _ k' _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this

/-- Summing a vector on the vertical edges over each row of edges does not increase its
weight. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem hammingNorm_rowSum_le (x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2) :
    hammingNorm (fun i ↦ ∑ b, x (Sum.inr (i, b))) ≤ hammingNorm x := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.filter fun q ↦ x q ≠ 0).image fun q ↦
    match q with | Sum.inl _ => 0 | Sum.inr p => p.1) fun i hi ↦ ?_).trans Finset.card_image_le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact Finset.mem_image.2 ⟨Sum.inr (i, b), by simpa using hb, rfl⟩

/-- The face checks of a vector commuting with all faces of `planarCode m n` except `p`, but not
with `p`, form the indicator of `p`. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem faceCheck_mulVec_eq_single {p : Fin m × Fin (n + 1)}
    {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
    (hx : x ∈ (planarHoleCode m n {p}).C_Z.dual) (hne : faceCheck m n *ᵥ x ≠ 0) :
    faceCheck m n *ᵥ x = Pi.single p 1 := by
  rw [mem_planarHoleCode_C_Z_dual] at hx
  have hp : (faceCheck m n *ᵥ x) p ≠ 0 := fun h ↦ hne (funext fun f ↦ by
    by_cases hf : f = p
    · rw [hf, h]; rfl
    · exact hx f (by simpa using hf))
  funext f
  by_cases hf : f = p
  · subst hf; rw [Pi.single_eq_same]; exact F2.eq_one_of_ne_zero hp
  · rw [Pi.single_eq_of_ne hf]; exact hx f (by simpa using hf)

/-- **`X`-distance lower bound for one removed face.** A logical `X` operator of the code with
the face `(a, b)` removed has weight at least `min (a + 1) (m - a)` (Trivedi, NAT3045 (2026),
Part 2, §5.4). -/
theorem min_le_hammingNorm_of_mem_planarHoleCode {a : Fin m} {b : Fin (n + 1)}
    {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
    (hx : x ∈ (planarHoleCode m n {(a, b)}).C_Z.dual)
    (hxX : x ∉ (planarHoleCode m n {(a, b)}).C_X) :
    min (a.val + 1) (m - a.val) ≤ hammingNorm x := by
  by_cases h0 : faceCheck m n *ᵥ x = 0
  · have hge : m + 1 ≤ hammingNorm x := by
      by_contra hlt
      push Not at hlt
      have hd := (CSSCode.le_xDistance_iff.1 (xDistance_planarCode m n).ge) x
        (mem_planarCode_C_Z_dual.2 h0) hlt
      exact hxX hd
    omega
  · have hsingle := faceCheck_mulVec_eq_single hx h0
    refine (min_le_hammingNorm_of_jump (fun i ↦ ∑ b', x (Sum.inr (i, b'))) a fun a' ↦ ?_).trans
      (hammingNorm_rowSum_le x)
    have hsum : ∑ b', (faceCheck m n *ᵥ x) (a', b') = if a' = a then 1 else 0 := by
      rw [hsingle]
      by_cases ha : a' = a
      · subst ha; simp [Pi.single_apply]
      · simp [ha]
    simp only [faceCheck_mulVec_apply, Finset.sum_add_distrib,
      sum_openRepCheck_transpose_mulVec, zero_add, openRepCheck_mulVec_apply'] at hsum
    exact hsum

/-- **The `X`-distance of a code with one removed face.** Removing the face `(a, b)` of the
planar code with `L_x = m + 1` creates a smooth hole; the shortest new logical `X` operator is an
`X`-string from the hole to the nearer rough boundary, of length `min (a + 1) (m - a)`, and this
is the `X`-distance (Trivedi, NAT3045 (2026), Part 2, §5.4 and §5.5). -/
theorem xDistance_planarHoleCode_singleton (a : Fin m) (b : Fin (n + 1)) :
    (planarHoleCode m n {(a, b)}).xDistance = (min (a.val + 1) (m - a.val) : ℕ) := by
  have hmem : ∀ {x}, faceCheck m n *ᵥ x = Pi.single (a, b) 1 →
      x ∈ (planarHoleCode m n {(a, b)}).C_Z.dual ∧ x ∉ (planarHoleCode m n {(a, b)}).C_X :=
    fun {x} h ↦ ⟨mem_planarHoleCode_C_Z_dual.2 fun f hf ↦ by
      rw [h, Pi.single_eq_of_ne (by simpa using hf)], fun hX ↦ by
      have := mem_planarCode_C_Z_dual.1 ((planarCode m n).orth hX)
      rw [h] at this
      simpa using congrFun this (a, b)⟩
  refine le_antisymm ?_ ?_
  · have hl := iInf_le (fun x : {x // x ∈ (planarHoleCode m n {(a, b)}).C_Z.dual ∧
      x ∉ (planarHoleCode m n {(a, b)}).C_X} ↦ (hammingNorm x.val : ℕ∞))
      ⟨leftString a b, hmem (faceCheck_mulVec_leftString a b)⟩
    have hr := iInf_le (fun x : {x // x ∈ (planarHoleCode m n {(a, b)}).C_Z.dual ∧
      x ∉ (planarHoleCode m n {(a, b)}).C_X} ↦ (hammingNorm x.val : ℕ∞))
      ⟨rightString a b, hmem (faceCheck_mulVec_rightString a b)⟩
    rw [← CSSCode.xDistance] at hl hr
    have hl' := hl.trans (Nat.cast_le.2 (hammingNorm_leftString_le a b))
    have hr' := hr.trans (Nat.cast_le.2 (hammingNorm_rightString_le a b))
    rcases le_total (a.val + 1) (m - a.val) with h | h
    · rw [min_eq_left h]; exact hl'
    · rw [min_eq_right h]; exact hr'
  · rw [CSSCode.le_xDistance_iff]
    intro x hx hlt
    by_contra hX
    exact absurd (min_le_hammingNorm_of_mem_planarHoleCode hx hX) (by omega)

/-! ### The `Z`-distance of a code with one removed face -/

/-- The horizontal edges `j` on the boundary of a face in row `b`: `j = b - 1` (if `b ≠ 0`) and
`j = b` (if `b ≠ n`). Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def faceNeighbors (b : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ b.val = j.val ∨ b.val = j.val + 1

/-- The row of faces on the other side of the horizontal edge `j` from row `b`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def otherRow (b : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.castSucc = b then j.succ else j.castSucc

/-- A face has a horizontal edge below unless it is in the bottom row, and one above unless it
is in the top row (Trivedi, NAT3045 (2026), Part 2, §5.1). -/
theorem card_faceNeighbors (b : Fin (n + 1)) :
    (faceNeighbors b).card = (if 0 < b.val then 1 else 0) + (if b.val < n then 1 else 0) := by
  have h : faceNeighbors b = (Finset.univ.filter fun j : Fin n ↦ j.val + 1 = b.val) ∪
      (Finset.univ.filter fun j : Fin n ↦ j.val = b.val) := by
    ext j; simp [faceNeighbors]; omega
  rw [h, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun j _ h1 h2 ↦ by omega)]
  congr 1
  · split_ifs with hb
    · rw [Finset.card_eq_one]
      exact ⟨⟨b.val - 1, by omega⟩, by ext j; simp [Fin.ext_iff]; omega⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; omega
  · split_ifs with hb
    · rw [Finset.card_eq_one]
      exact ⟨⟨b.val, hb⟩, by ext j; simp [Fin.ext_iff]⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; have := j.isLt; omega

/-- The length of the `Z`-loop around a removed face `(a, b)`, its boundary, is
`2 + |faceNeighbors b|`: `4` for a face away from the smooth boundaries.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem hammingNorm_faceCheck_row (a : Fin m) (b : Fin (n + 1)) :
    hammingNorm ((faceCheck m n).row (a, b)) = 2 + (faceNeighbors b).card := by
  rw [faceCheck, hammingNorm_row_hgpHZ, add_comm]
  congr 1
  · have h : (Finset.univ.filter fun i ↦ ((openRepCheck m)ᵀ.col a) i ≠ 0) =
        {a.castSucc, a.succ} := by
      ext i; simp [openRepCheck, Fin.ext_iff]; omega
    change (Finset.univ.filter _).card = 2
    rw [h, Finset.card_pair (fun h ↦ by simpa using congrArg Fin.val h)]
  · change (Finset.univ.filter _).card = _
    congr 1
    ext j
    simp only [faceNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.row_apply,
      transpose_apply, openRepCheck, of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not]

private theorem hammingNorm_sum (z : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2) :
    hammingNorm z = hammingNorm (fun q ↦ z (Sum.inl q)) +
      ∑ b', hammingNorm (fun i ↦ z (Sum.inr (i, b'))) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  rw [Fintype.sum_prod_type_right]

/-- **`Z`-distance lower bound for one removed face.** A vector of `C_Zᗮ`-type outside the
`Z`-stabilizers of the code with the face `(a, b)` removed, written as a sum `c ᵥ* faceCheck` of
faces of the planar code with `c (a, b) = 1`, has weight at least the length of the loop around
`(a, b)` (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem two_add_card_le_hammingNorm_vecMul {a : Fin m} {b : Fin (n + 1)}
    {c : Fin m × Fin (n + 1) → F2} (hc : c (a, b) = 1) :
    2 + (faceNeighbors b).card ≤ hammingNorm (c ᵥ* faceCheck m n) := by
  set z := c ᵥ* faceCheck m n with hz
  set r : Fin (n + 1) → ℕ := fun b' ↦ hammingNorm (fun i ↦ z (Sum.inr (i, b'))) with hr
  have hrow : ∀ b', (fun i ↦ z (Sum.inr (i, b'))) =
      (openRepCheck m)ᵀ *ᵥ fun a' ↦ c (a', b') := fun b' ↦ funext fun i ↦
    vecMul_faceCheck_inr c i b'
  have hr2 : ∀ b', c (a, b') ≠ 0 → 2 ≤ r b' := fun b' h ↦ by
    rw [hr]; dsimp only; rw [hrow]
    exact two_le_hammingNorm_openRepCheck_transpose_mulVec m fun h' ↦ h (congrFun h' a)
  have hother : ∀ j ∈ faceNeighbors b, otherRow b j ≠ b := fun j hj ↦ by
    simp only [faceNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [otherRow, ne_eq, Fin.ext_iff]
    split_ifs with h <;> simp at h ⊢ <;> omega
  have hinj : Set.InjOn (otherRow b) (faceNeighbors b) := fun j hj j' hj' h ↦ by
    simp only [faceNeighbors, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hj hj'
    simp only [otherRow, Fin.ext_iff] at h
    ext
    split_ifs at h with h1 h2 h2 <;> simp at h h1 h2 <;> omega
  have hz_inl : ∀ j ∈ faceNeighbors b, z (Sum.inl (a, j)) = 1 + c (a, otherRow b j) := by
    intro j hj
    simp only [faceNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hz, vecMul_faceCheck_inl, openRepCheck_mulVec_apply', otherRow]
    split_ifs with h
    · rw [h, hc]
    · have : j.succ = b := Fin.ext (by simp [Fin.ext_iff] at h; simp; omega)
      rw [this, hc, add_comm]
  -- Claim C.
  have hC : r b + ∑ j ∈ faceNeighbors b, r (otherRow b j) ≤ ∑ b', r b' := by
    rw [← Finset.sum_image hinj, ← Finset.sum_insert (fun h ↦ by
      obtain ⟨j, hj, hjb⟩ := Finset.mem_image.1 h
      exact hother j hj hjb)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  -- Claim B.
  have hB : ∑ j ∈ faceNeighbors b, (if z (Sum.inl (a, j)) ≠ 0 then 1 else 0) ≤
      hammingNorm (fun q ↦ z (Sum.inl q)) := by
    rw [← Finset.card_filter]
    exact Finset.card_le_card_of_injOn (fun j ↦ (a, j)) (fun j hj ↦ by simpa using
      (Finset.mem_filter.1 hj).2) (fun j _ j' _ h ↦ by simpa using h)
  -- Claim E.
  have hE : ∀ j ∈ faceNeighbors b,
      1 ≤ (if z (Sum.inl (a, j)) ≠ 0 then 1 else 0) + r (otherRow b j) := by
    intro j hj
    rw [hz_inl j hj]
    rcases F2.eq_zero_or_eq_one (c (a, otherRow b j)) with h | h
    · rw [h]; simp
    · have := hr2 _ (by rw [h]; exact one_ne_zero)
      omega
  have hsum := Finset.sum_le_sum hE
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [hammingNorm_sum]
  have h2 := hr2 b (by rw [hc]; exact one_ne_zero)
  change _ ≤ _ + ∑ b', r b'
  omega

/-- **`Z`-distance lower bound for one removed face.** A logical `Z` operator of the code with
the face `(a, b)` removed has weight at least `min (n + 1) (2 + |faceNeighbors b|)` (Trivedi,
NAT3045 (2026), Part 2, §5.4). -/
theorem min_le_hammingNorm_of_mem_planarHoleCode_dual {a : Fin m} {b : Fin (n + 1)}
    {z : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
    (hz : z ∈ (planarHoleCode m n {(a, b)}).C_X.dual)
    (hzZ : z ∉ (planarHoleCode m n {(a, b)}).C_Z) :
    min (n + 1) (2 + (faceNeighbors b).card) ≤ hammingNorm z := by
  by_cases hZ : z ∈ (planarCode m n).C_Z
  · rw [planarCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator] at hZ
    obtain ⟨c, rfl⟩ := hZ
    have hc : c (a, b) = 1 := by
      refine F2.eq_one_of_ne_zero fun h ↦ hzZ (mem_planarHoleCode_C_Z_of_vecMul fun f hf ↦ ?_)
      rw [Finset.mem_singleton.1 hf, h]
    exact (min_le_right _ _).trans (two_add_card_le_hammingNorm_vecMul hc)
  · have hge : n + 1 ≤ hammingNorm z := by
      by_contra hlt
      push Not at hlt
      exact hZ ((CSSCode.le_zDistance_iff.1 (zDistance_planarCode m n).ge) z hz hlt)
    omega

/-- **The `Z`-distance of a code with one removed face.** Removing the face `(a, b)` creates a
smooth hole; the new logical `Z` operator is the `Z`-loop around the hole, of length
`2 + |faceNeighbors b|` (the perimeter of the face: `4` away from the smooth boundaries), and
the `Z`-distance is the minimum of this and the `Z`-distance `n + 1` of the planar code
(Trivedi, NAT3045 (2026), Part 2, §5.4 and §5.5). -/
theorem zDistance_planarHoleCode_singleton (a : Fin m) (b : Fin (n + 1)) :
    (planarHoleCode m n {(a, b)}).zDistance = (min (n + 1) (2 + (faceNeighbors b).card) : ℕ) := by
  refine le_antisymm ?_ ?_
  · have hloop : (planarHoleCode m n {(a, b)}).zDistance ≤
        ((2 + (faceNeighbors b).card : ℕ) : ℕ∞) := by
      rw [← hammingNorm_faceCheck_row]
      refine iInf_le (fun z : {z // z ∈ (planarHoleCode m n {(a, b)}).C_X.dual ∧
        z ∉ (planarHoleCode m n {(a, b)}).C_Z} ↦ (hammingNorm z.val : ℕ∞))
        ⟨(faceCheck m n).row (a, b), ?_, fun hmem ↦ ?_⟩
      · rw [planarHoleCode_C_X]
        exact (planarCode m n).C_Z_le_C_X_dual (LinearCode.row_mem_ofGenerator _ _)
      · have hx := (mem_planarHoleCode_C_Z_dual (S := {(a, b)})).2 fun f hf ↦ by
          rw [faceCheck_mulVec_leftString, Pi.single_eq_of_ne (by simpa using hf)]
        have h := LinearCode.mem_dual.1 hx _ hmem
        have h1 : (faceCheck m n).row (a, b) ⬝ᵥ leftString a b = 1 := by
          have := congrFun (faceCheck_mulVec_leftString (n := n) a b) (a, b)
          rwa [Pi.single_eq_same] at this
        rw [h1] at h
        exact one_ne_zero h
    have hplanar : (planarHoleCode m n {(a, b)}).zDistance ≤ ((n + 1 : ℕ) : ℕ∞) := by
      rw [← zDistance_planarCode m n]
      refine le_iInf fun z ↦ iInf_le_of_le ⟨z.val, ?_, fun hmem ↦ z.property.2 ?_⟩ le_rfl
      · rw [planarHoleCode_C_X]; exact z.property.1
      · refine Submodule.span_mono ?_ hmem
        rintro _ ⟨f, rfl⟩
        exact ⟨f.val, rfl⟩
    rcases le_total (n + 1) (2 + (faceNeighbors b).card) with h | h
    · rw [min_eq_left h]; exact hplanar
    · rw [min_eq_right h]; exact hloop
  · rw [CSSCode.le_zDistance_iff]
    intro z hz hlt
    by_contra hZ
    exact absurd (min_le_hammingNorm_of_mem_planarHoleCode_dual hz hZ) (by omega)

/-- **The distance of a code with one removed face** (Trivedi, NAT3045 (2026), Part 2, §5.4 and
§5.5): the minimum of the `X`-string to the nearer rough boundary, `min (a + 1) (m - a)`, the
`Z`-loop around the hole, `2 + |faceNeighbors b|`, and the `Z`-distance `n + 1` of the planar
code. -/
theorem distance_planarHoleCode_singleton (a : Fin m) (b : Fin (n + 1)) :
    (planarHoleCode m n {(a, b)}).toStabCode.distance =
      min ((min (a.val + 1) (m - a.val) : ℕ) : ℕ∞)
        ((min (n + 1) (2 + (faceNeighbors b).card) : ℕ) : ℕ∞) := by
  rw [CSSCode.distance_toStabCode, xDistance_planarHoleCode_singleton,
    zDistance_planarHoleCode_singleton]

/-! ### Rectangular holes -/

/-- `((openRepCheck k)ᵀ *ᵥ g) i = g (i - 1) + g i`, the terms present when `1 ≤ i` and `i < k`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem openRepCheck_transpose_mulVec_apply (k : ℕ) (g : Fin k → F2) (i : Fin (k + 1)) :
    ((openRepCheck k)ᵀ *ᵥ g) i = (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val < k then g ⟨i.val, h⟩ else 0) := by
  simp only [mulVec, dotProduct, transpose_apply, openRepCheck, of_apply, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter fun a : Fin k ↦ i.val = a.val ∨ i.val = a.val + 1) =
      (if h : 0 < i.val then {(⟨i.val - 1, by omega⟩ : Fin k)} else ∅) ∪
        (if h : i.val < k then {(⟨i.val, h⟩ : Fin k)} else ∅) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  rw [hfilter, Finset.sum_union]
  · split_ifs <;> simp
  · split_ifs <;> simp [Fin.ext_iff]
    omega

/-- A rectangular hole in the planar code of Example 2: the `(a_x + 1) × (a_y + 1)` block of
faces `a₀ ≤ a ≤ a₀ + a_x`, `b₀ ≤ b ≤ b₀ + a_y`, which surrounds the `a_x × a_y` vertices
`a₀ < i ≤ a₀ + a_x`, `b₀ ≤ j < b₀ + a_y` (Trivedi, NAT3045 (2026), Part 2, §5.3, Fig. 5). -/
structure RectHole (m n : ℕ) where
  /-- The column of the first removed face. -/
  a₀ : ℕ
  /-- The row of the first removed face. -/
  b₀ : ℕ
  /-- The number `a_x` of removed vertex columns. -/
  ax : ℕ
  /-- The number `a_y` of removed vertex rows. -/
  ay : ℕ
  /-- The hole lies inside the lattice. -/
  ha : a₀ + ax < m
  /-- The hole lies inside the lattice. -/
  hb : b₀ + ay ≤ n

namespace RectHole

variable (H : RectHole m n)

/-- The removed faces. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def IsFace (f : Fin m × Fin (n + 1)) : Prop :=
  H.a₀ ≤ f.1.val ∧ f.1.val ≤ H.a₀ + H.ax ∧ H.b₀ ≤ f.2.val ∧ f.2.val ≤ H.b₀ + H.ay

/-- The removed vertices, the `a_x × a_y` vertices inside the hole.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def IsVertex (v : Fin (m + 1) × Fin n) : Prop :=
  H.a₀ < v.1.val ∧ v.1.val ≤ H.a₀ + H.ax ∧ H.b₀ ≤ v.2.val ∧ v.2.val + 1 ≤ H.b₀ + H.ay

/-- The removed qubits, the `(a_x + 1) a_y + a_x (a_y + 1)` edges at the removed vertices.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def IsQubit : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → Prop
  | Sum.inl (a, j) => H.a₀ ≤ a.val ∧ a.val ≤ H.a₀ + H.ax ∧ H.b₀ ≤ j.val ∧ j.val + 1 ≤ H.b₀ + H.ay
  | Sum.inr (i, b) => H.a₀ < i.val ∧ i.val ≤ H.a₀ + H.ax ∧ H.b₀ ≤ b.val ∧ b.val ≤ H.b₀ + H.ay

/-- Decidability of the removed faces. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
instance : DecidablePred H.IsFace := fun _ ↦ by unfold IsFace; infer_instance

/-- Decidability of the removed vertices. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
instance : DecidablePred H.IsVertex := fun _ ↦ by unfold IsVertex; infer_instance

/-- Decidability of the removed qubits. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
instance : DecidablePred H.IsQubit := fun q ↦ by
  rcases q with ⟨a, j⟩ | ⟨i, b⟩ <;> unfold IsQubit <;> infer_instance

/-- The first removed face `(a₀, b₀)`. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def corner : Fin m × Fin (n + 1) := (⟨H.a₀, by have := H.ha; omega⟩, ⟨H.b₀, by have := H.hb; omega⟩)

/-- The last removed face of the bottom row, `(a₀ + a_x, b₀)`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def corner' : Fin m × Fin (n + 1) :=
  (⟨H.a₀ + H.ax, H.ha⟩, ⟨H.b₀, by have := H.hb; omega⟩)

/-- The face `(a₀, b₀)` is removed (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem isFace_corner : H.IsFace H.corner := by
  simp [IsFace, corner]

/-- The face `(a₀ + a_x, b₀)` is removed (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem isFace_corner' : H.IsFace H.corner' := by
  simp [IsFace, corner']

/-- An edge inside the hole meets only faces of the hole.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem faceCheck_eq_zero {f : Fin m × Fin (n + 1)} (hf : ¬ H.IsFace f)
    {q : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))} (hq : H.IsQubit q) :
    faceCheck m n f q = 0 := by
  obtain ⟨a', b'⟩ := f
  rcases q with ⟨a, j⟩ | ⟨i, b⟩ <;>
    simp only [IsQubit, IsFace, not_and, not_le] at hq hf <;>
    simp only [faceCheck, hgpHZ_apply_inl, hgpHZ_apply_inr, transpose_apply, openRepCheck,
      of_apply, Fin.ext_iff] <;> split_ifs <;> first | rfl | omega

end RectHole

/-- The vertex and face checks of the planar code commute. Used for Trivedi, NAT3045 (2026),
Part 2, §5. -/
theorem hgpHX_mul_faceCheck_transpose (m n : ℕ) :
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ * (faceCheck m n)ᵀ = 0 :=
  hgpHX_mul_hgpHZ_transpose _ _

/-- A sum over the kept qubits of a product vanishing on the removed qubits is the sum over all
qubits. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem RectHole.sum_kept (H : RectHole m n)
    (g : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2)
    (hg : ∀ q, H.IsQubit q → g q = 0) : ∑ q : {q // ¬ H.IsQubit q}, g q.val = ∑ q, g q := by
  have h := Fintype.sum_subtype_add_sum_subtype H.IsQubit g
  rw [Finset.sum_eq_zero (fun q _ ↦ hg q.val q.property), zero_add] at h
  exact h

/-- **The planar code with a rectangular hole.** The `a_x × a_y` vertices inside the block of
faces of `H` are removed together with their `(a_x + 1) a_y + a_x (a_y + 1)` edges and the
`(a_x + 1)(a_y + 1)` faces around them, which leaves a smooth hole (Trivedi, NAT3045 (2026),
Part 2, §5.3, Fig. 5). For `a_x = a_y = 0` no qubit and no vertex is removed and only the
face `(a₀, b₀)` is,
as in `planarHoleCode m n {(a₀, b₀)}`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/surface> -/
def planarRectHoleCode (H : RectHole m n) : CSSCode {q // ¬ H.IsQubit q} :=
  CSSCode.ofCheck
    ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
      (Subtype.val : {v // ¬ H.IsVertex v} → _) Subtype.val)
    ((faceCheck m n).submatrix (Subtype.val : {f // ¬ H.IsFace f} → _) Subtype.val)
    (by
      ext v f
      simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.zero_apply]
      rw [H.sum_kept
          (fun q ↦ hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v.val q * faceCheck m n f.val q)
        (fun q hq ↦ by rw [H.faceCheck_eq_zero f.property hq, mul_zero])]
      have := congrFun (congrFun (hgpHX_mul_faceCheck_transpose m n) v.val) f.val
      simpa [Matrix.mul_apply] using this)

namespace RectHole

variable (H : RectHole m n)

/-- The indicator of the removed faces. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def faceInd : Fin m × Fin (n + 1) → F2 := fun f ↦ if H.IsFace f then 1 else 0

/-- The `Z`-loop around the hole on the full lattice: the boundary of the block of removed
faces. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def zLoopFull : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2 :=
  H.faceInd ᵥ* faceCheck m n

/-- The boundary of the block of removed faces vanishes on the removed edges (Trivedi, NAT3045
(2026), Part 2, §5.4). -/
theorem zLoopFull_eq_zero {q} (hq : H.IsQubit q) : H.zLoopFull q = 0 := by
  rcases q with ⟨a, j⟩ | ⟨i, b⟩
  · rw [zLoopFull, vecMul_faceCheck_inl, openRepCheck_mulVec_apply']
    simp only [IsQubit] at hq
    simp only [faceInd, IsFace, Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl
  · rw [zLoopFull, vecMul_faceCheck_inr, openRepCheck_transpose_mulVec_apply]
    simp only [IsQubit] at hq
    have := H.ha
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    simp only [faceInd, IsFace]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl

/-- The `Z`-loop around the hole, `Z` on the boundary edges of the hole.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def zLoop : {q // ¬ H.IsQubit q} → F2 := fun q ↦ H.zLoopFull q.val

/-- The `X`-string from the hole to the left rough boundary.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def xLeft : {q // ¬ H.IsQubit q} → F2 := fun q ↦ leftString H.corner.1 H.corner.2 q.val

/-- The `X`-string from the hole to the right rough boundary.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def xRight : {q // ¬ H.IsQubit q} → F2 := fun q ↦ rightString H.corner'.1 H.corner'.2 q.val

/-- The left `X`-string avoids the removed edges (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem leftString_eq_zero {q} (hq : H.IsQubit q) : leftString H.corner.1 H.corner.2 q = 0 := by
  rcases q with ⟨a, j⟩ | ⟨i, b⟩
  · rfl
  · simp only [IsQubit] at hq
    simp only [leftString, Sum.elim_inr, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro _
    simp only [corner]
    omega

/-- The right `X`-string avoids the removed edges (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem rightString_eq_zero {q} (hq : H.IsQubit q) :
    rightString H.corner'.1 H.corner'.2 q = 0 := by
  rcases q with ⟨a, j⟩ | ⟨i, b⟩
  · rfl
  · simp only [IsQubit] at hq
    simp only [rightString, Sum.elim_inr, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro _
    simp only [corner']
    omega

/-- The `Z`-loop around the hole commutes with the `X`-checks (Trivedi, NAT3045 (2026), Part 2,
§5.4). -/
theorem zLoop_mem_C_X_dual : H.zLoop ∈ (planarRectHoleCode H).C_X.dual := by
  rw [planarRectHoleCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext v
  simp only [mulVec, dotProduct, submatrix_apply, zLoop, Pi.zero_apply]
  rw [H.sum_kept (fun q ↦ hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v.val q * H.zLoopFull q)
    (fun q hq ↦ by rw [H.zLoopFull_eq_zero hq, mul_zero])]
  have h : hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ *ᵥ H.zLoopFull = 0 := by
    rw [zLoopFull, ← mulVec_transpose, mulVec_mulVec, hgpHX_mul_faceCheck_transpose,
      zero_mulVec]
  exact congrFun h v.val

/-- An `X`-string avoiding the removed edges and anticommuting only with one removed face
commutes with the remaining `Z`-checks (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem mem_C_Z_dual_of {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
    (hx : ∀ q, H.IsQubit q → x q = 0) {p : Fin m × Fin (n + 1)} (hp : H.IsFace p)
    (hxp : faceCheck m n *ᵥ x = Pi.single p 1) :
    (fun q : {q // ¬ H.IsQubit q} ↦ x q.val) ∈ (planarRectHoleCode H).C_Z.dual := by
  rw [planarRectHoleCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext f
  simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
  rw [H.sum_kept (fun q ↦ faceCheck m n f.val q * x q) (fun q hq ↦ by rw [hx q hq, mul_zero])]
  have h := congrFun hxp f.val
  rw [Pi.single_eq_of_ne (fun h' ↦ f.property (by rw [h']; exact hp))] at h
  exact h

/-- The left `X`-string commutes with the `Z`-checks (Trivedi, NAT3045 (2026), Part 2,
§5.4). -/
theorem xLeft_mem_C_Z_dual : H.xLeft ∈ (planarRectHoleCode H).C_Z.dual :=
  H.mem_C_Z_dual_of (fun _ hq ↦ H.leftString_eq_zero hq) H.isFace_corner
    (faceCheck_mulVec_leftString _ _)

/-- The right `X`-string commutes with the `Z`-checks (Trivedi, NAT3045 (2026), Part 2,
§5.4). -/
theorem xRight_mem_C_Z_dual : H.xRight ∈ (planarRectHoleCode H).C_Z.dual :=
  H.mem_C_Z_dual_of (fun _ hq ↦ H.rightString_eq_zero hq) H.isFace_corner'
    (faceCheck_mulVec_rightString _ _)

/-- An `X`-string anticommuting only with one removed face anticommutes with the `Z`-loop
(Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem zLoop_dotProduct_of {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
    (hx : ∀ q, H.IsQubit q → x q = 0) {p : Fin m × Fin (n + 1)} (hp : H.IsFace p)
    (hxp : faceCheck m n *ᵥ x = Pi.single p 1) :
    H.zLoop ⬝ᵥ (fun q : {q // ¬ H.IsQubit q} ↦ x q.val) = 1 := by
  simp only [dotProduct, zLoop]
  rw [H.sum_kept (fun q ↦ H.zLoopFull q * x q) (fun q hq ↦ by rw [hx q hq, mul_zero])]
  change H.zLoopFull ⬝ᵥ x = 1
  rw [zLoopFull, ← dotProduct_mulVec, hxp]
  simp [dotProduct, Pi.single_apply, faceInd, hp]

/-- **The logical operators of a rectangular hole.** The `Z`-loop around the hole commutes with
all `X`-checks, the `X`-strings from the hole to the left and right rough boundaries commute with
all `Z`-checks, and each of them anticommutes with the loop; hence none of them is a stabilizer
(Trivedi, NAT3045 (2026), Part 2, §5.4, Fig. 5.4). -/
theorem logical_pair :
    H.zLoop ∈ (planarRectHoleCode H).C_X.dual ∧ H.zLoop ∉ (planarRectHoleCode H).C_Z ∧
      H.xLeft ∈ (planarRectHoleCode H).C_Z.dual ∧ H.xLeft ∉ (planarRectHoleCode H).C_X ∧
      H.xRight ∈ (planarRectHoleCode H).C_Z.dual ∧ H.xRight ∉ (planarRectHoleCode H).C_X := by
  have hl : H.zLoop ⬝ᵥ H.xLeft = 1 :=
    H.zLoop_dotProduct_of (fun _ hq ↦ H.leftString_eq_zero hq) H.isFace_corner
    (faceCheck_mulVec_leftString _ _)
  have hr : H.zLoop ⬝ᵥ H.xRight = 1 :=
    H.zLoop_dotProduct_of (fun _ hq ↦ H.rightString_eq_zero hq) H.isFace_corner'
    (faceCheck_mulVec_rightString _ _)
  refine ⟨H.zLoop_mem_C_X_dual, fun hmem ↦ ?_, H.xLeft_mem_C_Z_dual, fun hmem ↦ ?_,
    H.xRight_mem_C_Z_dual, fun hmem ↦ ?_⟩
  · have := LinearCode.mem_dual.1 H.xLeft_mem_C_Z_dual _ hmem
    change H.zLoop ⬝ᵥ H.xLeft = 0 at this
    rw [hl] at this
    exact one_ne_zero this
  · have := LinearCode.mem_dual.1 H.zLoop_mem_C_X_dual _ hmem
    rw [dotProduct_comm] at this
    change H.zLoop ⬝ᵥ H.xLeft = 0 at this
    rw [hl] at this
    exact one_ne_zero this
  · have := LinearCode.mem_dual.1 H.zLoop_mem_C_X_dual _ hmem
    rw [dotProduct_comm] at this
    change H.zLoop ⬝ᵥ H.xRight = 0 at this
    rw [hr] at this
    exact one_ne_zero this

/-- Restricting a vector to a subset of the coordinates does not increase its weight.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem hammingNorm_subtype_le {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (x : ι → F2) : hammingNorm (fun q : {q // P q} ↦ x q.val) ≤ hammingNorm x :=
  Finset.card_le_card_of_injOn Subtype.val (fun q hq ↦ by simpa using hq)
    Subtype.val_injective.injOn

private theorem card_filter_fin_le_of_val_mem {k : ℕ} (p : Fin k → Prop) [DecidablePred p]
    (T : Finset ℕ) (h : ∀ i, p i → i.val ∈ T) : (Finset.univ.filter p).card ≤ T.card :=
  Finset.card_le_card_of_injOn Fin.val (fun i hi ↦ h i (by simpa using hi))
    (fun _ _ _ _ h ↦ Fin.ext h)

/-- The `Z`-loop around the hole has at most `2 (a_x + 1) + 2 (a_y + 1)` edges, the perimeter
of the hole (with equality away from the smooth boundaries).
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem hammingNorm_zLoopFull_le :
    hammingNorm H.zLoopFull ≤ 2 * (H.ax + 1) + 2 * (H.ay + 1) := by
  let SA : Finset (Fin m) := Finset.univ.filter fun a ↦ H.a₀ ≤ a.val ∧ a.val ≤ H.a₀ + H.ax
  let SJ : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val + 1 = H.b₀ ∨ j.val = H.b₀ + H.ay
  let SI : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i ↦ i.val = H.a₀ ∨ i.val = H.a₀ + H.ax + 1
  let SB : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun b ↦ H.b₀ ≤ b.val ∧ b.val ≤ H.b₀ + H.ay
  have hA : SA.card ≤ H.ax + 1 := (card_filter_fin_le_of_val_mem _ (Finset.Icc H.a₀
    (H.a₀ + H.ax)) fun i hi ↦ Finset.mem_Icc.2 hi).trans (by simp; omega)
  have hJ : SJ.card ≤ 2 := (card_filter_fin_le_of_val_mem _ {H.b₀ - 1, H.b₀ + H.ay}
    fun j hj ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega).trans
    Finset.card_le_two
  have hI : SI.card ≤ 2 := (card_filter_fin_le_of_val_mem _ {H.a₀, H.a₀ + H.ax + 1}
    fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega).trans
    Finset.card_le_two
  have hB : SB.card ≤ H.ay + 1 := (card_filter_fin_le_of_val_mem _ (Finset.Icc H.b₀
    (H.b₀ + H.ay)) fun i hi ↦ Finset.mem_Icc.2 hi).trans (by simp; omega)
  refine (hammingNorm_le_card_of_forall_notMem (S := (SA ×ˢ SJ).disjSum (SI ×ˢ SB))
    fun q hq ↦ ?_).trans ?_
  · rcases q with ⟨a, j⟩ | ⟨i, b⟩
    · simp only [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, SA, SJ] at hq
      rw [zLoopFull, vecMul_faceCheck_inl, openRepCheck_mulVec_apply']
      simp only [faceInd, IsFace, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, SI, SB] at hq
      rw [zLoopFull, vecMul_faceCheck_inr, openRepCheck_transpose_mulVec_apply]
      simp only [faceInd, IsFace]
      have := i.isLt
      have := H.ha
      split_ifs <;> first | rfl | omega
  · rw [Finset.card_disjSum, Finset.card_product, Finset.card_product]
    nlinarith

/-- **Distance upper bounds for a rectangular hole.** The `X`-distance is at most the length of
the `X`-strings from the hole to the rough boundaries, `min (a₀ + 1) (m - a₀ - a_x)`, and the
`Z`-distance is at most the length of the `Z`-loop around the hole, at most its perimeter
`2 (a_x + 1) + 2 (a_y + 1)` (Trivedi, NAT3045 (2026), Part 2, §5.4: "the code distance … would
depend on lattice size, circumference of defect and distance between defect boundaries"). -/
theorem xDistance_le_and_zDistance_le :
    (planarRectHoleCode H).xDistance ≤ (min (H.a₀ + 1) (m - (H.a₀ + H.ax)) : ℕ) ∧
      (planarRectHoleCode H).zDistance ≤ (2 * (H.ax + 1) + 2 * (H.ay + 1) : ℕ) := by
  obtain ⟨hz1, hz2, hl1, hl2, hr1, hr2⟩ := H.logical_pair
  refine ⟨?_, ?_⟩
  · have hl := (iInf_le (fun x : {x // x ∈ (planarRectHoleCode H).C_Z.dual ∧
      x ∉ (planarRectHoleCode H).C_X} ↦ (hammingNorm x.val : ℕ∞)) ⟨H.xLeft, hl1, hl2⟩).trans
      (Nat.cast_le.2 ((hammingNorm_subtype_le _ _).trans (hammingNorm_leftString_le _ _)))
    have hr := (iInf_le (fun x : {x // x ∈ (planarRectHoleCode H).C_Z.dual ∧
      x ∉ (planarRectHoleCode H).C_X} ↦ (hammingNorm x.val : ℕ∞)) ⟨H.xRight, hr1, hr2⟩).trans
      (Nat.cast_le.2 ((hammingNorm_subtype_le _ _).trans (hammingNorm_rightString_le _ _)))
    rw [← CSSCode.xDistance] at hl hr
    rcases le_total (H.a₀ + 1) (m - (H.a₀ + H.ax)) with h | h
    · rw [min_eq_left h]; exact hl
    · rw [min_eq_right h]; exact hr
  · have h := (iInf_le (fun z : {z // z ∈ (planarRectHoleCode H).C_X.dual ∧
      z ∉ (planarRectHoleCode H).C_Z} ↦ (hammingNorm z.val : ℕ∞)) ⟨H.zLoop, hz1, hz2⟩).trans
      (Nat.cast_le.2 ((hammingNorm_subtype_le _ _).trans H.hammingNorm_zLoopFull_le))
    rw [← CSSCode.zDistance] at h
    exact h


/-! ### The number of logical qubits of a rectangular hole -/

/-- The number of `i : Fin K` with `lo ≤ i < hi` is `hi - lo`, for `hi ≤ K`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
theorem _root_.PlanarHole.card_filter_fin_Ico {K : ℕ} (p : Fin K → Prop) [DecidablePred p]
    (lo hi : ℕ) (hhi : hi ≤ K) (hp : ∀ a : Fin K, p a ↔ lo ≤ a.val ∧ a.val < hi) :
    (Finset.univ.filter p).card = hi - lo := by
  rw [← Nat.card_Ico lo hi, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_Ico, hp]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    exact ⟨⟨x, by omega⟩, hx, rfl⟩

/-- The hole removes `(a_x + 1)(a_y + 1)` faces (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem card_isFace : Fintype.card {f // H.IsFace f} = (H.ax + 1) * (H.ay + 1) := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter H.IsFace) =
      (Finset.univ.filter fun a : Fin m ↦ H.a₀ ≤ a.val ∧ a.val < H.a₀ + H.ax + 1) ×ˢ
        (Finset.univ.filter fun b : Fin (n + 1) ↦ H.b₀ ≤ b.val ∧ b.val < H.b₀ + H.ay + 1) := by
    ext ⟨a, b⟩
    simp only [IsFace, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    omega
  have := H.ha
  have := H.hb
  rw [h, Finset.card_product, card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl,
    card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl]
  congr 1 <;> omega

/-- The hole removes `a_x a_y` vertices (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem card_isVertex : Fintype.card {v // H.IsVertex v} = H.ax * H.ay := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter H.IsVertex) =
      (Finset.univ.filter fun i : Fin (m + 1) ↦ H.a₀ + 1 ≤ i.val ∧ i.val < H.a₀ + H.ax + 1) ×ˢ
        (Finset.univ.filter fun j : Fin n ↦ H.b₀ ≤ j.val ∧ j.val < H.b₀ + H.ay) := by
    ext ⟨i, j⟩
    simp only [IsVertex, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    omega
  have := H.ha
  have := H.hb
  rw [h, Finset.card_product, card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl,
    card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl]
  congr 1 <;> omega

/-- The hole removes `(a_x + 1) a_y + a_x (a_y + 1)` qubits (Trivedi, NAT3045 (2026), Part 2,
§5.3). -/
theorem card_isQubit :
    Fintype.card {q // H.IsQubit q} = (H.ax + 1) * H.ay + H.ax * (H.ay + 1) := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter H.IsQubit) =
      ((Finset.univ.filter fun a : Fin m ↦ H.a₀ ≤ a.val ∧ a.val < H.a₀ + H.ax + 1) ×ˢ
        (Finset.univ.filter fun j : Fin n ↦ H.b₀ ≤ j.val ∧ j.val < H.b₀ + H.ay)).disjSum
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ H.a₀ + 1 ≤ i.val ∧ i.val < H.a₀ + H.ax + 1) ×ˢ
        (Finset.univ.filter fun b : Fin (n + 1) ↦ H.b₀ ≤ b.val ∧ b.val < H.b₀ + H.ay + 1)) := by
    ext ⟨⟨a, j⟩ | ⟨i, b⟩⟩ <;>
      simp only [IsQubit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] <;> omega
  have := H.ha
  have := H.hb
  rw [h, Finset.card_disjSum, Finset.card_product, Finset.card_product,
    card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl,
    card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl,
    card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl,
    card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl]
  congr 2 <;> omega

/-- A vertex of the hole meets only removed edges.
Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
theorem hgpHX_eq_zero {v : Fin (m + 1) × Fin n} (hv : H.IsVertex v)
    {q : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))} (hq : ¬ H.IsQubit q) :
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v q = 0 := by
  obtain ⟨i, j⟩ := v
  rcases q with ⟨a, j'⟩ | ⟨i', b⟩ <;>
    simp only [IsQubit, IsVertex, not_and, not_le] at hq hv <;>
    simp only [hgpHX_apply_inl, hgpHX_apply_inr, transpose_apply, openRepCheck, of_apply,
      Fin.ext_iff] <;> split_ifs <;> first | rfl | omega

/-- A sum of vertex checks on a vertical edge `(i, b)`: the vertices `(i, b - 1)` and `(i, b)`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
theorem _root_.PlanarHole.vecMul_hgpHX_inr (g : Fin (m + 1) × Fin n → F2) (i : Fin (m + 1))
    (b : Fin (n + 1)) :
    (g ᵥ* hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ) (Sum.inr (i, b)) =
      ((openRepCheck n)ᵀ *ᵥ fun j ↦ g (i, j)) b := by
  simp [vecMul, mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]

/-- A vector on `0, …, n - 1` vanishing on `[lo, hi)` whose image under `(openRepCheck n)ᵀ`
vanishes outside `[lo, hi]` is zero: a column of vertices with a block of removed vertices is
attached to both ends of the column. Used for Trivedi, NAT3045 (2026), Part 2, §5.3. -/
theorem _root_.PlanarHole.eq_zero_of_openRepCheck_transpose (lo hi : ℕ) (u : Fin n → F2)
    (hu : ∀ j : Fin n, lo ≤ j.val → j.val < hi → u j = 0)
    (hB : ∀ b : Fin (n + 1), b.val < lo ∨ hi < b.val → ((openRepCheck n)ᵀ *ᵥ u) b = 0) :
    u = 0 := by
  have hup : ∀ j (hj : j < n), j < lo → u ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj hlo
      have h := hB 0 (Or.inl (by simpa using hlo))
      rw [openRepCheck_transpose_mulVec_apply] at h
      simpa [hj] using h
    | succ j ih =>
      intro hj hlo
      have h := hB ⟨j + 1, by omega⟩ (Or.inl hlo)
      rw [openRepCheck_transpose_mulVec_apply] at h
      simp only [show 0 < j + 1 by omega, dite_true, show j + 1 < n from hj,
        Nat.add_sub_cancel] at h
      rwa [ih (by omega) (by omega), zero_add] at h
  have hdown : ∀ t j (hj : j < n), n = j + 1 + t → hi ≤ j → u ⟨j, hj⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro j hj hn hhi
      have h := hB ⟨j + 1, by omega⟩ (Or.inr (by simp; omega))
      rw [openRepCheck_transpose_mulVec_apply] at h
      simpa [show ¬ j + 1 < n by omega] using h
    | succ t ih =>
      intro j hj hn hhi
      have h := hB ⟨j + 1, by omega⟩ (Or.inr (by simp; omega))
      rw [openRepCheck_transpose_mulVec_apply] at h
      simp only [show 0 < j + 1 by omega, dite_true, show j + 1 < n by omega,
        Nat.add_sub_cancel] at h
      rwa [ih (j + 1) (by omega) (by omega) (by omega), add_zero] at h
  funext j
  by_cases h1 : j.val < lo
  · exact hup j.val j.isLt h1
  by_cases h2 : hi ≤ j.val
  · exact hdown (n - j.val - 1) j.val j.isLt (by omega) h2
  · exact hu j (by omega) (by omega)

/-- The vertex checks of the kept vertices, restricted to the kept qubits, are independent
(Trivedi, NAT3045 (2026), Part 2, §5.3: `m_x = L_x L_y - m a_x a_y`). -/
theorem rank_xChecks :
    ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
      (Subtype.val : {v // ¬ H.IsVertex v} → _)
      (Subtype.val : {q // ¬ H.IsQubit q} → _)).rank = Fintype.card {v // ¬ H.IsVertex v} := by
  refine LinearIndependent.rank_matrix (Fintype.linearIndependent_iff.2 fun g hg ↦ ?_)
  let g' : Fin (m + 1) × Fin n → F2 := fun v ↦ if h : H.IsVertex v then 0 else g ⟨v, h⟩
  have hg' : ∀ q, ¬ H.IsQubit q → (g' ᵥ* hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ) q = 0 := by
    intro q hq
    have h := congrFun hg ⟨q, hq⟩
    simp only [Finset.sum_apply, Pi.smul_apply, row_apply, submatrix_apply, smul_eq_mul,
      Pi.zero_apply] at h
    rw [← h, vecMul, dotProduct]
    have hs := Fintype.sum_subtype_add_sum_subtype H.IsVertex
      (fun v ↦ g' v * hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v q)
    rw [Finset.sum_eq_zero (fun v _ ↦ by simp [g', v.property]), zero_add] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [g', v.property]
  have hzero : g' = 0 := by
    funext ⟨i, j⟩
    have hcol := eq_zero_of_openRepCheck_transpose
      (if H.a₀ < i.val ∧ i.val ≤ H.a₀ + H.ax then H.b₀ else 0)
      (if H.a₀ < i.val ∧ i.val ≤ H.a₀ + H.ax then H.b₀ + H.ay else 0) (fun j ↦ g' (i, j))
      (fun j h1 h2 ↦ by
        split_ifs at h1 h2 with hi
        · have hv : H.IsVertex (i, j) := ⟨hi.1, hi.2, h1, show j.val + 1 ≤ _ by omega⟩
          simp [g', hv]
        · omega)
      (fun b hb ↦ by
        rw [← vecMul_hgpHX_inr]
        refine hg' _ fun hq ↦ ?_
        simp only [IsQubit] at hq
        split_ifs at hb <;> omega)
    exact congrFun hcol j
  intro v
  have := congrFun hzero v.val
  simpa [g', v.property] using this

/-- The face checks of the faces outside the hole, restricted to the kept qubits, are
independent (Trivedi, NAT3045 (2026), Part 2, §5.3:
`m_z = (L_y - 1)(L_x + 1) - m (a_x + 1)(a_y + 1)`). -/
theorem rank_zChecks :
    ((faceCheck m n).submatrix (Subtype.val : {f // ¬ H.IsFace f} → _)
      (Subtype.val : {q // ¬ H.IsQubit q} → _)).rank = Fintype.card {f // ¬ H.IsFace f} := by
  have hli : LinearIndependent F2 (faceCheck m n).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      Matrix.finrank_span_range_row, faceCheck, rank_hgpHZ_planarCode]
    simp
  refine LinearIndependent.rank_matrix (Fintype.linearIndependent_iff.2 fun g hg ↦ ?_)
  let g' : Fin m × Fin (n + 1) → F2 := fun f ↦ if h : H.IsFace f then 0 else g ⟨f, h⟩
  have hsum : ∑ f, g' f • (faceCheck m n).row f = 0 := by
    change ∑ f, g' f • faceCheck m n f = 0
    rw [← vecMul_eq_sum]
    funext q
    by_cases hq : H.IsQubit q
    · rw [vecMul, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      by_cases hf : H.IsFace f
      · simp [g', hf]
      · rw [H.faceCheck_eq_zero hf hq, mul_zero]
    · have h := congrFun hg ⟨q, hq⟩
      simp only [Finset.sum_apply, Pi.smul_apply, row_apply, submatrix_apply, smul_eq_mul,
        Pi.zero_apply] at h
      rw [Pi.zero_apply, ← h, vecMul, dotProduct]
      have hs := Fintype.sum_subtype_add_sum_subtype H.IsFace
        (fun f ↦ g' f * faceCheck m n f q)
      rw [Finset.sum_eq_zero (fun f _ ↦ by simp [g', f.property]), zero_add] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp [g', f.property]
  intro f
  have := Fintype.linearIndependent_iff.1 hli g' hsum f.val
  simpa [g', f.property] using this

/-- **The number of logical qubits of a rectangular hole.** The planar code of Example 2 with
one smooth rectangular hole of `a_x × a_y` vertices encodes `2` logical qubits: `n - m_x - m_z =
m + 1` with `m = 1` hole (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
theorem numLogical_planarRectHoleCode : (planarRectHoleCode H).toStabCode.numLogical = 2 := by
  have h : (planarRectHoleCode H).toStabCode.numLogical +
      ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
        (Subtype.val : {v // ¬ H.IsVertex v} → _) (Subtype.val : {q // ¬ H.IsQubit q} → _)).rank +
      ((faceCheck m n).submatrix (Subtype.val : {f // ¬ H.IsFace f} → _)
        (Subtype.val : {q // ¬ H.IsQubit q} → _)).rank = Fintype.card {q // ¬ H.IsQubit q} :=
    CSSCode.numLogical_ofCheck_add _ _ _
  rw [rank_xChecks, rank_zChecks] at h
  have hV := Fintype.card_subtype_compl H.IsVertex
  have hF := Fintype.card_subtype_compl H.IsFace
  have hQ := Fintype.card_subtype_compl H.IsQubit
  have hV' := Fintype.card_subtype_le H.IsVertex
  have hF' := Fintype.card_subtype_le H.IsFace
  have hQ' := Fintype.card_subtype_le H.IsQubit
  rw [card_isVertex] at hV hV'
  rw [card_isFace] at hF hF'
  rw [card_isQubit] at hQ hQ'
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hV hF hQ hV' hF' hQ'
  ring_nf at h hV hF hQ hV' hF' hQ' ⊢
  omega


/-! ### Distances of a rectangular hole -/

/-- In a CSS code with two logical qubits, given `Z`-type logical operators `z₁, z₂` and
`X`-type logical operators `x₁, x₂` with `xᵢ ⬝ zⱼ = δᵢⱼ`, an `X`-type candidate commuting with
`z₁` and `z₂` is a stabilizer. Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem _root_.CSSCode.mem_C_X_of_numLogical_eq_two {ι : Type*} [Fintype ι] (C : CSSCode ι)
    (hk : C.toStabCode.numLogical = 2) {z₁ z₂ x₁ x₂ : ι → F2} (hz₁ : z₁ ∈ C.C_X.dual)
    (hz₂ : z₂ ∈ C.C_X.dual) (hx₁ : x₁ ∈ C.C_Z.dual) (hx₂ : x₂ ∈ C.C_Z.dual)
    (h₁₁ : x₁ ⬝ᵥ z₁ = 1) (h₁₂ : x₁ ⬝ᵥ z₂ = 0) (h₂₁ : x₂ ⬝ᵥ z₁ = 0) (h₂₂ : x₂ ⬝ᵥ z₂ = 1)
    {x : ι → F2} (hx : x ∈ C.C_Z.dual) (hxz₁ : x ⬝ᵥ z₁ = 0) (hxz₂ : x ⬝ᵥ z₂ = 0) :
    x ∈ C.C_X := by
  have hcoef : ∀ c : Fin 2 → F2, ∑ i, c i • ![z₁, z₂] i ∈ C.C_Z → c = 0 := by
    intro c hc
    have e1 := LinearCode.mem_dual.1 hx₁ _ hc
    have e2 := LinearCode.mem_dual.1 hx₂ _ hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_dotProduct,
      smul_dotProduct, dotProduct_comm z₁, dotProduct_comm z₂, h₁₁, h₁₂, h₂₁, h₂₂, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] at e1 e2
    funext i
    fin_cases i
    · exact e1
    · exact e2
  have hli : LinearIndependent F2 ![z₁, z₂] := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    rw [hcoef c (by rw [hc]; exact C.C_Z.zero_mem)]
    rfl
  have hinf : C.C_Z ⊓ Submodule.span F2 (Set.range ![z₁, z₂]) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.1 hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hw2
    rw [hcoef c hw1]
    simp
  have hW : C.C_Z ⊔ Submodule.span F2 (Set.range ![z₁, z₂]) = C.C_X.dual := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le C.C_Z_le_C_X_dual
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_))) ?_
    · fin_cases i
      · exact hz₁
      · exact hz₂
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq C.C_Z
        (Submodule.span F2 (Set.range ![z₁, z₂]))
      rw [hinf, finrank_bot, add_zero, finrank_span_eq_card hli, Fintype.card_fin] at h1
      have h2 := LinearCode.finrank_dual_add_finrank C.C_X
      have h3 := C.numLogical_toStabCode_add
      omega
  rw [← LinearCode.dual_dual C.C_X, ← hW, LinearCode.mem_dual]
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 hb
  rw [add_dotProduct, LinearCode.mem_dual.1 hx a ha, zero_add]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_dotProduct,
    smul_dotProduct, dotProduct_comm z₁, dotProduct_comm z₂, hxz₁, hxz₂, smul_zero, add_zero]

/-- The `Z`-type counterpart of `CSSCode.mem_C_X_of_numLogical_eq_two`: a `Z`-type candidate
commuting with `x₁` and `x₂` is a stabilizer. Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem _root_.CSSCode.mem_C_Z_of_numLogical_eq_two {ι : Type*} [Fintype ι] (C : CSSCode ι)
    (hk : C.toStabCode.numLogical = 2) {z₁ z₂ x₁ x₂ : ι → F2} (hz₁ : z₁ ∈ C.C_X.dual)
    (hz₂ : z₂ ∈ C.C_X.dual) (hx₁ : x₁ ∈ C.C_Z.dual) (hx₂ : x₂ ∈ C.C_Z.dual)
    (h₁₁ : x₁ ⬝ᵥ z₁ = 1) (h₁₂ : x₁ ⬝ᵥ z₂ = 0) (h₂₁ : x₂ ⬝ᵥ z₁ = 0) (h₂₂ : x₂ ⬝ᵥ z₂ = 1)
    {z : ι → F2} (hz : z ∈ C.C_X.dual) (hzx₁ : z ⬝ᵥ x₁ = 0) (hzx₂ : z ⬝ᵥ x₂ = 0) :
    z ∈ C.C_Z :=
  C.dual.mem_C_X_of_numLogical_eq_two (by rw [CSSCode.numLogical_dual, hk]) hx₁ hx₂ hz₁ hz₂
    (by rw [dotProduct_comm, h₁₁]) (by rw [dotProduct_comm, h₂₁])
    (by rw [dotProduct_comm, h₁₂]) (by rw [dotProduct_comm, h₂₂]) hz hzx₁ hzx₂

/-- The extension by zero of a vector on the kept qubits.
Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
def ext (x : {q // ¬ H.IsQubit q} → F2) : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2 :=
  fun q ↦ if h : H.IsQubit q then 0 else x ⟨q, h⟩

theorem ext_val (x : {q // ¬ H.IsQubit q} → F2) (q : {q // ¬ H.IsQubit q}) :
    H.ext x q.val = x q := by
  simp [ext, q.property]

theorem ext_eq_zero (x : {q // ¬ H.IsQubit q} → F2) {q} (hq : H.IsQubit q) : H.ext x q = 0 := by
  simp [ext, hq]

/-- The extension by zero has the same weight. Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem hammingNorm_ext (x : {q // ¬ H.IsQubit q} → F2) :
    hammingNorm (H.ext x) = hammingNorm x := by
  have hle := hammingNorm_subtype_le (fun q ↦ ¬ H.IsQubit q) (H.ext x)
  rw [show (fun q : {q // ¬ H.IsQubit q} ↦ H.ext x q.val) = x from funext (H.ext_val x)] at hle
  refine le_antisymm ?_ hle
  refine (Finset.card_le_card (t := (Finset.univ.filter fun q ↦ x q ≠ 0).map
    (Function.Embedding.subtype _)) fun q hq ↦ ?_).trans (Finset.card_map _).le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  by_cases h : H.IsQubit q
  · exact absurd (H.ext_eq_zero x h) hq
  · exact Finset.mem_map.2 ⟨⟨q, h⟩, by simpa [ext, h] using hq, rfl⟩

/-- A dot product with a vector vanishing on the removed qubits is a dot product of the
extension by zero. Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem dotProduct_ext (x : {q // ¬ H.IsQubit q} → F2)
    (v : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2) :
    x ⬝ᵥ (fun q ↦ v q.val) = H.ext x ⬝ᵥ v := by
  rw [dotProduct, dotProduct, ← H.sum_kept (fun q ↦ H.ext x q * v q)
    (fun q hq ↦ by rw [H.ext_eq_zero x hq, zero_mul])]
  simp [ext_val]

/-- A vector on the lattice vanishing on the removed qubits and commuting with all vertex checks
restricts to an operator commuting with the `X`-checks of the code with the hole (Trivedi,
NAT3045 (2026), Part 2, §5.4). -/
theorem mem_C_X_dual_of {z : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
    (hz : ∀ q, H.IsQubit q → z q = 0)
    (hHX : hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ *ᵥ z = 0) :
    (fun q : {q // ¬ H.IsQubit q} ↦ z q.val) ∈ (planarRectHoleCode H).C_X.dual := by
  rw [planarRectHoleCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext v
  simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
  rw [H.sum_kept (fun q ↦ hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v.val q * z q)
    (fun q hq ↦ by rw [hz q hq, mul_zero])]
  exact congrFun hHX v.val

/-- The extension by zero of an operator commuting with the `X`-checks of the code with the
hole commutes with all vertex checks of the planar code: the vertex checks inside the hole meet
only removed qubits (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem hgpHX_mulVec_ext {z : {q // ¬ H.IsQubit q} → F2}
    (hz : z ∈ (planarRectHoleCode H).C_X.dual) :
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ *ᵥ H.ext z = 0 := by
  rw [planarRectHoleCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at hz
  funext v
  by_cases hv : H.IsVertex v
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : H.IsQubit q
    · rw [H.ext_eq_zero z hq, mul_zero]
    · simp only [H.hgpHX_eq_zero hv hq, zero_mul]
  · have h := congrFun hz ⟨v, hv⟩
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at h
    rw [Pi.zero_apply, ← h, mulVec, dotProduct, ← H.sum_kept _ (fun q hq ↦ by
      rw [H.ext_eq_zero z hq, mul_zero])]
    simp [ext_val]

/-- The extension by zero of an operator commuting with the `Z`-checks of the code with the hole
commutes with every face outside the hole (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem faceCheck_mulVec_ext {x : {q // ¬ H.IsQubit q} → F2}
    (hx : x ∈ (planarRectHoleCode H).C_Z.dual) {f : Fin m × Fin (n + 1)} (hf : ¬ H.IsFace f) :
    (faceCheck m n *ᵥ H.ext x) f = 0 := by
  rw [planarRectHoleCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at hx
  have h := congrFun hx ⟨f, hf⟩
  simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at h
  rw [← h, mulVec, dotProduct, ← H.sum_kept _ (fun q hq ↦ by rw [H.ext_eq_zero x hq, mul_zero])]
  simp [ext_val]

end RectHole

/-- The `Z`-string along the column `i` of vertical edges, a logical `Z` operator of the planar
code from one boundary to the other. Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
def outerCol (i : Fin (m + 1)) : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2 :=
  Sum.elim 0 fun q ↦ if q.1 = i then 1 else 0

/-- A column of vertical edges commutes with all vertex checks (Trivedi, NAT3045 (2026), Part 2,
§5.2). -/
theorem hgpHX_mulVec_outerCol (i : Fin (m + 1)) :
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ *ᵥ outerCol i = 0 := by
  funext ⟨i', j⟩
  have h := congrFun (openRepCheck_mulVec_one n) j
  simp only [mulVec, dotProduct, Pi.zero_apply] at h ⊢
  simp only [Fintype.sum_sum_type, outerCol, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, hgpHX_apply_inr, transpose_apply,
    mul_ite, mul_one]
  rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
  by_cases hi : i' = i
  · subst hi
    simpa using h
  · simp [hi]

/-- `leftString a b ⬝ outerCol i = 1` exactly when `i ≤ a`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem leftString_dotProduct_outerCol (a : Fin m) (b : Fin (n + 1)) (i : Fin (m + 1)) :
    leftString a b ⬝ᵥ outerCol i = if i.val ≤ a.val then 1 else 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, leftString, outerCol, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, mul_ite,
    mul_one]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)]
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb']) (by simp)]
  simp

/-- `rightString a b ⬝ outerCol i = 1` exactly when `a < i`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem rightString_dotProduct_outerCol (a : Fin m) (b : Fin (n + 1)) (i : Fin (m + 1)) :
    rightString a b ⬝ᵥ outerCol i = if a.val < i.val then 1 else 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, rightString, outerCol, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    Fintype.sum_prod_type, mul_ite, mul_one]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)]
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [hb']) (by simp)]
  simp

/-- The dot product of a vector with a column of vertical edges is its sum over the column.
Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem dotProduct_outerCol (x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2)
    (i : Fin (m + 1)) : x ⬝ᵥ outerCol i = ∑ b, x (Sum.inr (i, b)) := by
  simp only [dotProduct, Fintype.sum_sum_type, outerCol, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, mul_ite,
    mul_one]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)]
  simp

/-- Equal values along a path with no jumps: if `g t = g (t + 1)` for `i ≤ t < j`, then
`g i = g j`. Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem eq_of_forall_add_eq_zero {K : ℕ} (g : Fin K → F2) {i j : ℕ} (hij : i ≤ j) (hj : j < K)
    (h : ∀ t (ht : t + 1 < K), i ≤ t → t < j → g ⟨t, by omega⟩ + g ⟨t + 1, ht⟩ = 0) :
    g ⟨i, by omega⟩ = g ⟨j, hj⟩ := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [ih (by omega) fun t ht h1 h2 ↦ h t ht h1 (by omega)]
    exact f2_add_eq_zero_iff.1 (h j hj hij (by omega))

/-- A jump on a path: if `g i ≠ g j` with `i ≤ j`, some `t` with `i ≤ t < j` has
`g t + g (t + 1) ≠ 0`. Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem exists_add_ne_zero {K : ℕ} (g : Fin K → F2) {i j : ℕ} (hij : i ≤ j) (hj : j < K)
    (hne : g ⟨i, by omega⟩ ≠ g ⟨j, hj⟩) :
    ∃ t, ∃ ht : t + 1 < K, i ≤ t ∧ t < j ∧ g ⟨t, by omega⟩ + g ⟨t + 1, ht⟩ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hne (eq_of_forall_add_eq_zero g hij hj hcon)

/-- A vector on `Fin K` nonzero on `[lo, hi)` has weight at least `hi - lo`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
theorem le_hammingNorm_of_forall_Ico {K : ℕ} (y : Fin K → F2) (lo hi : ℕ) (hhi : hi ≤ K)
    (h : ∀ i : Fin K, lo ≤ i.val → i.val < hi → y i ≠ 0) : hi - lo ≤ hammingNorm y := by
  rw [← card_filter_fin_Ico (fun i : Fin K ↦ lo ≤ i.val ∧ i.val < hi) lo hi hhi fun _ ↦ Iff.rfl]
  exact Finset.card_le_card fun i hi' ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    exact h i hi'.1 hi'.2

namespace RectHole

variable (H : RectHole m n)

/-- The column `0` of vertical edges, restricted to the kept qubits.
Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
def zLeft : {q // ¬ H.IsQubit q} → F2 := fun q ↦ outerCol 0 q.val

/-- The column `m` of vertical edges, restricted to the kept qubits.
Used for Trivedi, NAT3045 (2026), Part 2, §5.4. -/
def zRight : {q // ¬ H.IsQubit q} → F2 := fun q ↦ outerCol (Fin.last m) q.val

theorem zLeft_eq : H.zLeft = fun q ↦ outerCol 0 q.val := rfl

theorem xLeft_eq : H.xLeft = fun q ↦ leftString H.corner.1 H.corner.2 q.val := rfl

theorem xRight_eq : H.xRight = fun q ↦ rightString H.corner'.1 H.corner'.2 q.val := rfl

theorem zRight_eq : H.zRight = fun q ↦ outerCol (Fin.last m) q.val := rfl

theorem outerCol_eq_zero {i : Fin (m + 1)} (hi : i.val ≤ H.a₀ ∨ H.a₀ + H.ax < i.val) {q}
    (hq : H.IsQubit q) : outerCol i q = 0 := by
  rcases q with ⟨a, j⟩ | ⟨i', b⟩
  · rfl
  · simp only [IsQubit] at hq
    simp only [outerCol, Sum.elim_inr, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro rfl
    omega

theorem zLeft_mem_C_X_dual : H.zLeft ∈ (planarRectHoleCode H).C_X.dual :=
  H.mem_C_X_dual_of (fun _ hq ↦ H.outerCol_eq_zero (Or.inl (Nat.zero_le _)) hq)
    (hgpHX_mulVec_outerCol _)

theorem zRight_mem_C_X_dual : H.zRight ∈ (planarRectHoleCode H).C_X.dual :=
  H.mem_C_X_dual_of (fun _ hq ↦ H.outerCol_eq_zero (Or.inr (by simp; have := H.ha; omega)) hq)
    (hgpHX_mulVec_outerCol _)

/-- The pairings of the logical operators: `xLeft, xRight` against `zLeft, zRight` form the
identity matrix (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem pairings :
    H.xLeft ⬝ᵥ H.zLeft = 1 ∧ H.xLeft ⬝ᵥ H.zRight = 0 ∧ H.xRight ⬝ᵥ H.zLeft = 0 ∧
      H.xRight ⬝ᵥ H.zRight = 1 := by
  have hl : ∀ i, H.xLeft ⬝ᵥ (fun q : {q // ¬ H.IsQubit q} ↦ outerCol i q.val) =
      if i.val ≤ H.a₀ then 1 else 0 := fun i ↦ by
    simp only [xLeft, dotProduct]
    rw [H.sum_kept (fun q ↦ leftString H.corner.1 H.corner.2 q * outerCol i q)
      (fun q hq ↦ by rw [H.leftString_eq_zero hq, zero_mul])]
    exact leftString_dotProduct_outerCol _ _ i
  have hr : ∀ i, H.xRight ⬝ᵥ (fun q : {q // ¬ H.IsQubit q} ↦ outerCol i q.val) =
      if H.a₀ + H.ax < i.val then 1 else 0 := fun i ↦ by
    simp only [xRight, dotProduct]
    rw [H.sum_kept (fun q ↦ rightString H.corner'.1 H.corner'.2 q * outerCol i q)
      (fun q hq ↦ by rw [H.rightString_eq_zero hq, zero_mul])]
    exact rightString_dotProduct_outerCol _ _ i
  have := H.ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zLeft_eq, hl]; simp
  · rw [zRight_eq, hl]; simp; omega
  · rw [zLeft_eq, hr]; simp
  · rw [zRight_eq, hr]; simp; omega

/-- **`X`-distance lower bound for a rectangular hole.** A logical `X` operator has weight at
least `min (a₀ + 1) (m - a₀ - a_x)`: summing over the columns of vertical edges gives a vector on
`0, …, m` constant on `[0, a₀]` and on `[a₀ + a_x + 1, m]`, and nonzero on one of them because the
operator anticommutes with the `Z`-string along column `0` or along column `m` (Trivedi, NAT3045
(2026), Part 2, §5.4). -/
theorem min_le_hammingNorm_of_mem_C_Z_dual {x : {q // ¬ H.IsQubit q} → F2}
    (hx : x ∈ (planarRectHoleCode H).C_Z.dual) (hX : x ∉ (planarRectHoleCode H).C_X) :
    min (H.a₀ + 1) (m - (H.a₀ + H.ax)) ≤ hammingNorm x := by
  obtain ⟨p11, p12, p21, p22⟩ := H.pairings
  have hor : ¬ (x ⬝ᵥ H.zLeft = 0 ∧ x ⬝ᵥ H.zRight = 0) := fun h ↦ hX <|
    (planarRectHoleCode H).mem_C_X_of_numLogical_eq_two H.numLogical_planarRectHoleCode
      H.zLeft_mem_C_X_dual H.zRight_mem_C_X_dual H.xLeft_mem_C_Z_dual H.xRight_mem_C_Z_dual
      p11 p12 p21 p22 hx h.1 h.2
  set y : Fin (m + 1) → F2 := fun i ↦ ∑ b, H.ext x (Sum.inr (i, b)) with hy
  have hyz : ∀ i, x ⬝ᵥ (fun q : {q // ¬ H.IsQubit q} ↦ outerCol i q.val) = y i := fun i ↦ by
    rw [H.dotProduct_ext, dotProduct_outerCol]
  have hjump : ∀ t (ht : t + 1 < m + 1), (t < H.a₀ ∨ H.a₀ + H.ax < t) →
      y ⟨t, by omega⟩ + y ⟨t + 1, ht⟩ = 0 := by
    intro t ht hout
    have hsum : ∑ b', (faceCheck m n *ᵥ H.ext x) (⟨t, by omega⟩, b') = 0 :=
      Finset.sum_eq_zero fun b' _ ↦ H.faceCheck_mulVec_ext hx fun hf ↦ by
        simp only [IsFace] at hf; omega
    simp only [faceCheck_mulVec_apply, Finset.sum_add_distrib,
      sum_openRepCheck_transpose_mulVec, zero_add, openRepCheck_mulVec_apply'] at hsum
    exact hsum
  have hnorm : hammingNorm y ≤ hammingNorm x :=
    (hammingNorm_rowSum_le (H.ext x)).trans (H.hammingNorm_ext x).le
  have := H.ha
  by_cases h0 : x ⬝ᵥ H.zLeft = 0
  · have hm : y (Fin.last m) = 1 := by
      have h1 : x ⬝ᵥ H.zRight ≠ 0 := fun h ↦ hor ⟨h0, h⟩
      rw [zRight_eq, hyz] at h1
      exact F2.eq_one_of_ne_zero h1
    refine (min_le_right _ _).trans (le_trans ?_ hnorm)
    have := le_hammingNorm_of_forall_Ico y (H.a₀ + H.ax + 1) (m + 1) le_rfl fun i h1 h2 ↦ by
      have e : y i = y (Fin.last m) := eq_of_forall_add_eq_zero y (show i.val ≤ m by omega)
        (show m < m + 1 by omega) fun t ht ht1 _ ↦ hjump t ht (Or.inr (by omega))
      rw [e, hm]
      exact one_ne_zero
    omega
  · have h1 : y 0 = 1 := by
      rw [zLeft_eq, hyz] at h0
      exact F2.eq_one_of_ne_zero h0
    refine (min_le_left _ _).trans (le_trans ?_ hnorm)
    have := le_hammingNorm_of_forall_Ico y 0 (H.a₀ + 1) (by omega) fun i _ h2 ↦ by
      have e : y 0 = y i := eq_of_forall_add_eq_zero y (Nat.zero_le i.val) i.isLt
        fun t ht _ ht2 ↦ hjump t ht (Or.inl (by omega))
      rw [← e, h1]
      exact one_ne_zero
    omega

/-- **The `X`-distance of a rectangular hole** is `min (a₀ + 1) (m - a₀ - a_x)`, the length of the
shorter `X`-string from the hole to a boundary (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem xDistance_planarRectHoleCode :
    (planarRectHoleCode H).xDistance = (min (H.a₀ + 1) (m - (H.a₀ + H.ax)) : ℕ) := by
  refine le_antisymm H.xDistance_le_and_zDistance_le.1 ?_
  rw [CSSCode.le_xDistance_iff]
  intro x hx hlt
  by_contra hX
  exact absurd (H.min_le_hammingNorm_of_mem_C_Z_dual hx hX) (by omega)


/-- The length of the shortest `Z`-loop around the hole: the `2 (a_y + 1)` vertical edges beside
the hole, and below and above the hole either the `a_x + 1` horizontal edges of its side or the
`2 b₀`, respectively `2 (n - b₀ - a_y)`, vertical edges that open the loop onto the boundary on
which the `Z`-strings of the planar code end (Trivedi, NAT3045 (2026), Part 2, §5.4 and §5.5,
items (ii)–(iii)). -/
def zLoopMin : ℕ :=
  2 * (H.ay + 1) + min (2 * H.b₀) (H.ax + 1) + min (2 * (n - (H.b₀ + H.ay))) (H.ax + 1)

private theorem sum_ite_two {K : ℕ} (p : Fin K → Prop) [DecidablePred p] :
    ∑ b, (if p b then 2 else 0) = 2 * (Finset.univ.filter p).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **The `Z`-loop lower bound.** A sum of faces of the planar code containing every face of the
hole has weight at least `zLoopMin`: every row of the hole meets it in at least two vertical
edges, and below the hole either every column of the hole meets it in a horizontal edge, or one
column of faces reaches the boundary row `0` and each of the `b₀` rows below the hole meets it in
two vertical edges; likewise above the hole (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem zLoopMin_le_hammingNorm_vecMul {c : Fin m × Fin (n + 1) → F2}
    (hc : ∀ f, H.IsFace f → c f = 1) : H.zLoopMin ≤ hammingNorm (c ᵥ* faceCheck m n) := by
  set z := c ᵥ* faceCheck m n with hz
  set r : Fin (n + 1) → ℕ := fun b ↦ hammingNorm (fun i ↦ z (Sum.inr (i, b))) with hr
  have hr2 : ∀ b a, c (a, b) ≠ 0 → 2 ≤ r b := fun b a h ↦ by
    have hrow : (fun i ↦ z (Sum.inr (i, b))) = (openRepCheck m)ᵀ *ᵥ fun a' ↦ c (a', b) :=
      funext fun i ↦ vecMul_faceCheck_inr c i b
    rw [hr]; dsimp only; rw [hrow]
    exact two_le_hammingNorm_openRepCheck_transpose_mulVec m fun h' ↦ h (congrFun h' a)
  have hcol : ∀ (a : Fin m) (t : ℕ) (ht : t + 1 < n + 1),
      z (Sum.inl (a, ⟨t, by omega⟩)) = c (a, ⟨t, by omega⟩) + c (a, ⟨t + 1, ht⟩) := by
    intro a t ht
    rw [hz, vecMul_faceCheck_inl, openRepCheck_mulVec_apply']
    rfl
  have hHa := H.ha
  have hHb := H.hb
  set A := Finset.univ.filter fun a : Fin m ↦ H.a₀ ≤ a.val ∧ a.val < H.a₀ + H.ax + 1 with hA
  have hAcard : A.card = H.ax + 1 := by
    rw [hA, card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl]
    omega
  have hface : ∀ a ∈ A, ∀ b : Fin (n + 1), H.b₀ ≤ b.val → b.val ≤ H.b₀ + H.ay → c (a, b) = 1 :=
    fun a ha b h1 h2 ↦ by
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact hc (a, b) ⟨ha.1, show a.val ≤ _ by omega, h1, h2⟩
  -- the horizontal edges below and above the hole
  set Tb := Finset.univ.filter fun q : Fin m × Fin n ↦ q.2.val < H.b₀ ∧ z (Sum.inl q) ≠ 0
  set Tt := Finset.univ.filter fun q : Fin m × Fin n ↦ H.b₀ + H.ay ≤ q.2.val ∧ z (Sum.inl q) ≠ 0
  have hhor : Tb.card + Tt.card ≤ hammingNorm (fun q ↦ z (Sum.inl q)) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun q _ h1 h2 ↦ by omega)]
    exact Finset.card_le_card fun q hq ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with h | h
      · exact h.2
      · exact h.2
  -- the rows
  have hsplit : ∑ b, r b = ∑ b, (if b.val < H.b₀ then r b else 0) +
      ∑ b, (if H.b₀ ≤ b.val ∧ b.val ≤ H.b₀ + H.ay then r b else 0) +
      ∑ b, (if H.b₀ + H.ay < b.val then r b else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> omega
  have hhole : 2 * (H.ay + 1) ≤
      ∑ b, (if H.b₀ ≤ b.val ∧ b.val ≤ H.b₀ + H.ay then r b else 0) := by
    have hcard := card_filter_fin_Ico (fun b : Fin (n + 1) ↦ H.b₀ ≤ b.val ∧ b.val ≤ H.b₀ + H.ay)
      H.b₀ (H.b₀ + H.ay + 1) (by omega) fun b ↦ by omega
    calc 2 * (H.ay + 1)
        = ∑ b : Fin (n + 1), (if H.b₀ ≤ b.val ∧ b.val ≤ H.b₀ + H.ay then 2 else 0) := by
          rw [sum_ite_two, hcard]; omega
      _ ≤ _ := Finset.sum_le_sum fun b _ ↦ by
          split_ifs with h
          · exact hr2 b ⟨H.a₀, by omega⟩ (by
              rw [hface _ (by simp [hA]) b h.1 h.2]; exact one_ne_zero)
          · exact le_rfl
  have hbot : min (2 * H.b₀) (H.ax + 1) ≤ ∑ b, (if b.val < H.b₀ then r b else 0) + Tb.card := by
    by_cases hreach : ∃ a ∈ A, ∀ b : Fin (n + 1), b.val < H.b₀ → c (a, b) = 1
    · obtain ⟨a, -, ha⟩ := hreach
      have hcard := card_filter_fin_Ico (fun b : Fin (n + 1) ↦ b.val < H.b₀) 0 H.b₀ (by omega)
        fun b ↦ by omega
      refine (min_le_left _ _).trans (le_trans ?_ (Nat.le_add_right _ _))
      calc 2 * H.b₀ = ∑ b : Fin (n + 1), (if b.val < H.b₀ then 2 else 0) := by
            rw [sum_ite_two, hcard]; omega
        _ ≤ _ := Finset.sum_le_sum fun b _ ↦ by
            split_ifs with h
            · exact hr2 b a (by rw [ha b h]; exact one_ne_zero)
            · exact le_rfl
    · push Not at hreach
      refine (min_le_right _ _).trans (le_trans ?_ (Nat.le_add_left _ _))
      rw [← hAcard]
      refine (Finset.card_le_card fun a ha ↦ ?_).trans (Finset.card_image_le (f := Prod.fst))
      obtain ⟨b, hb, hcb⟩ := hreach a ha
      have hne : c (a, ⟨b.val, b.isLt⟩) ≠ c (a, ⟨H.b₀, by omega⟩) := by
        rw [hface a ha ⟨H.b₀, by omega⟩ le_rfl (by simp)]
        exact hcb
      obtain ⟨t, ht, -, ht2, htne⟩ := exists_add_ne_zero (fun b' ↦ c (a, b')) hb.le
        (by omega) hne
      refine Finset.mem_image.2 ⟨(a, ⟨t, by omega⟩), ?_, rfl⟩
      simp only [Tb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht2, by rw [hcol a t ht]; exact htne⟩
  have htop : min (2 * (n - (H.b₀ + H.ay))) (H.ax + 1) ≤
      ∑ b, (if H.b₀ + H.ay < b.val then r b else 0) + Tt.card := by
    by_cases hreach : ∃ a ∈ A, ∀ b : Fin (n + 1), H.b₀ + H.ay < b.val → c (a, b) = 1
    · obtain ⟨a, -, ha⟩ := hreach
      have hcard := card_filter_fin_Ico (fun b : Fin (n + 1) ↦ H.b₀ + H.ay < b.val)
        (H.b₀ + H.ay + 1) (n + 1) le_rfl fun b ↦ by omega
      refine (min_le_left _ _).trans (le_trans ?_ (Nat.le_add_right _ _))
      calc 2 * (n - (H.b₀ + H.ay))
          = ∑ b : Fin (n + 1), (if H.b₀ + H.ay < b.val then 2 else 0) := by
            rw [sum_ite_two, hcard]; omega
        _ ≤ _ := Finset.sum_le_sum fun b _ ↦ by
            split_ifs with h
            · exact hr2 b a (by rw [ha b h]; exact one_ne_zero)
            · exact le_rfl
    · push Not at hreach
      refine (min_le_right _ _).trans (le_trans ?_ (Nat.le_add_left _ _))
      rw [← hAcard]
      refine (Finset.card_le_card fun a ha ↦ ?_).trans (Finset.card_image_le (f := Prod.fst))
      obtain ⟨b, hb, hcb⟩ := hreach a ha
      have hne : c (a, ⟨H.b₀ + H.ay, by omega⟩) ≠ c (a, ⟨b.val, b.isLt⟩) := by
        rw [hface a ha ⟨H.b₀ + H.ay, by omega⟩ (by simp) le_rfl]
        exact fun h ↦ hcb h.symm
      obtain ⟨t, ht, ht1, ht2, htne⟩ := exists_add_ne_zero (fun b' ↦ c (a, b')) hb.le b.isLt hne
      refine Finset.mem_image.2 ⟨(a, ⟨t, by omega⟩), ?_, rfl⟩
      simp only [Tt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht1, by rw [hcol a t ht]; exact htne⟩
  rw [hammingNorm_sum]
  change _ ≤ _ + ∑ b, r b
  unfold zLoopMin
  omega


/-- **`Z`-distance lower bound for a rectangular hole.** A logical `Z` operator has weight at least
`min (n + 1) zLoopMin`: its extension by zero commutes with all vertex checks of the planar code;
either it is a logical operator of the planar code, of weight at least `n + 1`, or it is a sum of
faces, which is constant on the hole (the edges inside the hole are removed) and, since the
operator anticommutes with `xLeft` or `xRight`, contains the whole hole (Trivedi, NAT3045
(2026), Part 2, §5.4). -/
theorem min_le_hammingNorm_of_mem_C_X_dual {z : {q // ¬ H.IsQubit q} → F2}
    (hz : z ∈ (planarRectHoleCode H).C_X.dual) (hZ : z ∉ (planarRectHoleCode H).C_Z) :
    min (n + 1) H.zLoopMin ≤ hammingNorm z := by
  obtain ⟨p11, p12, p21, p22⟩ := H.pairings
  have hor : ¬ (z ⬝ᵥ H.xLeft = 0 ∧ z ⬝ᵥ H.xRight = 0) := fun h ↦ hZ <|
    (planarRectHoleCode H).mem_C_Z_of_numLogical_eq_two H.numLogical_planarRectHoleCode
      H.zLeft_mem_C_X_dual H.zRight_mem_C_X_dual H.xLeft_mem_C_Z_dual H.xRight_mem_C_Z_dual
      p11 p12 p21 p22 hz h.1 h.2
  rw [← H.hammingNorm_ext z]
  have hw := H.hgpHX_mulVec_ext hz
  by_cases hfull : H.ext z ∈ (planarCode m n).C_Z
  swap
  · refine (min_le_left _ _).trans ?_
    by_contra hlt
    push Not at hlt
    refine hfull ((CSSCode.le_zDistance_iff.1 (zDistance_planarCode m n).ge) _ ?_ hlt)
    rw [planarCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    exact hw
  rw [planarCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator] at hfull
  obtain ⟨c, hc⟩ := hfull
  change c ᵥ* faceCheck m n = H.ext z at hc
  have hrem : ∀ q, H.IsQubit q → (c ᵥ* faceCheck m n) q = 0 := fun q hq ↦ by
    rw [hc, H.ext_eq_zero z hq]
  have hdot : ∀ {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
      {p : Fin m × Fin (n + 1)}, (∀ q, H.IsQubit q → x q = 0) →
      faceCheck m n *ᵥ x = Pi.single p 1 → z ⬝ᵥ (fun q ↦ x q.val) = c p := by
    intro x p _ hxp
    rw [H.dotProduct_ext, ← hc, ← dotProduct_mulVec, hxp, dotProduct_single, mul_one]
  have hcorner : c H.corner = 1 ∨ c H.corner' = 1 := by
    by_contra h
    push Not at h
    refine hor ⟨?_, ?_⟩
    · rw [xLeft_eq, hdot (fun _ hq ↦ H.leftString_eq_zero hq) (faceCheck_mulVec_leftString _ _)]
      exact (F2.eq_zero_or_eq_one _).resolve_right h.1
    · rw [xRight_eq, hdot (fun _ hq ↦ H.rightString_eq_zero hq) (faceCheck_mulVec_rightString _ _)]
      exact (F2.eq_zero_or_eq_one _).resolve_right h.2
  have hHa := H.ha
  have hHb := H.hb
  -- `c` is constant on the hole
  have hrow : ∀ a : Fin m, H.a₀ ≤ a.val → a.val ≤ H.a₀ + H.ax →
      c (a, ⟨H.b₀, by omega⟩) = c H.corner := fun a h1 h2 ↦ by
    refine (eq_of_forall_add_eq_zero (fun a' ↦ c (a', ⟨H.b₀, by omega⟩)) h1 a.isLt
      fun t ht ht1 ht2 ↦ ?_).symm
    have h := hrem (Sum.inr (⟨t + 1, by omega⟩, ⟨H.b₀, by omega⟩))
      (by simp only [IsQubit]; omega)
    rw [vecMul_faceCheck_inr, openRepCheck_transpose_mulVec_apply] at h
    simpa [show t + 1 < m by omega] using h
  have hcolc : ∀ a : Fin m, H.a₀ ≤ a.val → a.val ≤ H.a₀ + H.ax → ∀ b : Fin (n + 1),
      H.b₀ ≤ b.val → b.val ≤ H.b₀ + H.ay → c (a, b) = c (a, ⟨H.b₀, by omega⟩) :=
    fun a ha1 ha2 b h1 h2 ↦ by
      refine (eq_of_forall_add_eq_zero (fun b' ↦ c (a, b')) h1 b.isLt fun t ht ht1 ht2 ↦ ?_).symm
      have h := hrem (Sum.inl (a, ⟨t, by omega⟩)) (by simp only [IsQubit]; omega)
      rw [vecMul_faceCheck_inl, openRepCheck_mulVec_apply'] at h
      exact h
  have hc1 : c H.corner = 1 := by
    rcases hcorner with h | h
    · exact h
    · rw [← h]
      exact (hrow ⟨H.a₀ + H.ax, H.ha⟩ (by simp) le_rfl).symm
  have hone : ∀ f, H.IsFace f → c f = 1 := by
    rintro ⟨a, b⟩ ⟨h1, h2, h3, h4⟩
    rw [hcolc a h1 h2 b h3 h4, hrow a h1 h2, hc1]
  refine (min_le_right _ _).trans ?_
  rw [← hc]
  exact H.zLoopMin_le_hammingNorm_vecMul hone


/-- The block of faces `a₀ ≤ a ≤ a₀ + a_x`, `lo ≤ b ≤ hi`: the hole extended down to row `lo`
and up to row `hi`. Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def boxInd (lo hi : ℕ) : Fin m × Fin (n + 1) → F2 := fun f ↦
  if H.a₀ ≤ f.1.val ∧ f.1.val ≤ H.a₀ + H.ax ∧ lo ≤ f.2.val ∧ f.2.val ≤ hi then 1 else 0

/-- A logical `Z` operator from a sum of faces containing the hole: if it vanishes on the removed
qubits, the `Z`-distance is at most its weight (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem zDistance_le_of_vecMul {c : Fin m × Fin (n + 1) → F2} (hc : c H.corner = 1)
    (hrem : ∀ q, H.IsQubit q → (c ᵥ* faceCheck m n) q = 0) :
    (planarRectHoleCode H).zDistance ≤ hammingNorm (c ᵥ* faceCheck m n) := by
  have hmem : (fun q : {q // ¬ H.IsQubit q} ↦ (c ᵥ* faceCheck m n) q.val) ∈
      (planarRectHoleCode H).C_X.dual :=
    H.mem_C_X_dual_of hrem (by
      rw [← mulVec_transpose, mulVec_mulVec, hgpHX_mul_faceCheck_transpose, zero_mulVec])
  have hnot : (fun q : {q // ¬ H.IsQubit q} ↦ (c ᵥ* faceCheck m n) q.val) ∉
      (planarRectHoleCode H).C_Z := fun h ↦ by
    have h0 := LinearCode.mem_dual.1 H.xLeft_mem_C_Z_dual _ h
    rw [xLeft_eq, dotProduct_comm, H.dotProduct_ext] at h0
    have h1 : H.ext (fun q ↦ leftString H.corner.1 H.corner.2 q.val) =
        leftString H.corner.1 H.corner.2 := funext fun q ↦ by
      by_cases hq : H.IsQubit q
      · rw [H.ext_eq_zero _ hq, H.leftString_eq_zero hq]
      · exact H.ext_val _ ⟨q, hq⟩
    rw [h1, dotProduct_comm, ← dotProduct_mulVec, faceCheck_mulVec_leftString,
      dotProduct_single, mul_one] at h0
    exact one_ne_zero (hc.symm.trans h0)
  exact (iInf_le (fun z : {z // z ∈ (planarRectHoleCode H).C_X.dual ∧
    z ∉ (planarRectHoleCode H).C_Z} ↦ (hammingNorm z.val : ℕ∞)) ⟨_, hmem, hnot⟩).trans
    (Nat.cast_le.2 (hammingNorm_subtype_le _ _))

/-- The extended block vanishes on the removed qubits.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem boxInd_vecMul_eq_zero {lo hi : ℕ} (hlo : lo ≤ H.b₀) (hhi : H.b₀ + H.ay ≤ hi) {q}
    (hq : H.IsQubit q) : (H.boxInd lo hi ᵥ* faceCheck m n) q = 0 := by
  rcases q with ⟨a, j⟩ | ⟨i, b⟩
  · rw [vecMul_faceCheck_inl, openRepCheck_mulVec_apply']
    simp only [IsQubit] at hq
    simp only [boxInd, Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl
  · rw [vecMul_faceCheck_inr, openRepCheck_transpose_mulVec_apply]
    simp only [IsQubit] at hq
    have := H.ha
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    simp only [boxInd]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl

/-- The boundary of the extended block has at most `2 (hi - lo + 1)` vertical edges and
`a_x + 1` horizontal edges below it unless `lo = 0`, and above it unless `hi = n`.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
theorem hammingNorm_boxInd_vecMul_le {lo hi : ℕ} (hlo : lo ≤ H.b₀) (hhi : hi ≤ n) :
    hammingNorm (H.boxInd lo hi ᵥ* faceCheck m n) ≤
      (if 1 ≤ lo then H.ax + 1 else 0) + (if hi < n then H.ax + 1 else 0) + 2 * (hi + 1 - lo) := by
  have hHa := H.ha
  have hHb := H.hb
  let SA : Finset (Fin m) := Finset.univ.filter fun a ↦ H.a₀ ≤ a.val ∧ a.val < H.a₀ + H.ax + 1
  let SJ : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val + 1 = lo ∨ j.val = hi
  let SI : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun i ↦ i.val = H.a₀ ∨ i.val = H.a₀ + H.ax + 1
  let SB : Finset (Fin (n + 1)) := Finset.univ.filter fun b ↦ lo ≤ b.val ∧ b.val < hi + 1
  have hA : SA.card = H.ax + 1 := by
    rw [card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl]; omega
  have hJ : SJ.card ≤ (if 1 ≤ lo then 1 else 0) + (if hi < n then 1 else 0) := by
    have h1 := card_filter_fin_Ico (fun j : Fin n ↦ j.val + 1 = lo) (lo - 1) lo (by omega)
      fun j ↦ by omega
    have h2 := card_filter_fin_Ico (fun j : Fin n ↦ j.val = hi) hi (min (hi + 1) n) (by omega)
      fun j ↦ by omega
    refine (Finset.card_le_card (Finset.filter_or _ _ _).le).trans
      ((Finset.card_union_le _ _).trans ?_)
    rw [h1, h2]
    split_ifs <;> omega
  have hI : SI.card ≤ 2 := (card_filter_fin_le_of_val_mem _ {H.a₀, H.a₀ + H.ax + 1}
    fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton]; omega).trans
    Finset.card_le_two
  have hB : SB.card = hi + 1 - lo := card_filter_fin_Ico _ _ _ (by omega) fun _ ↦ Iff.rfl
  refine (hammingNorm_le_card_of_forall_notMem (S := (SA ×ˢ SJ).disjSum (SI ×ˢ SB))
    fun q hq ↦ ?_).trans ?_
  · rcases q with ⟨a, j⟩ | ⟨i, b⟩
    · simp only [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, SA, SJ] at hq
      rw [vecMul_faceCheck_inl, openRepCheck_mulVec_apply']
      simp only [boxInd, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, SI, SB] at hq
      rw [vecMul_faceCheck_inr, openRepCheck_transpose_mulVec_apply]
      simp only [boxInd]
      have := i.isLt
      split_ifs <;> first | rfl | omega
  · rw [Finset.card_disjSum, Finset.card_product, Finset.card_product, hA, hB]
    have h1 := Nat.mul_le_mul_left (H.ax + 1) hJ
    have h2 := Nat.mul_le_mul_right (hi + 1 - lo) hI
    split_ifs at h1 ⊢ <;> simp only [mul_one, mul_zero, add_zero, zero_add, mul_add] at h1 <;>
      omega

/-- **`Z`-distance upper bound for a rectangular hole**: `d_Z ≤ min (n + 1) zLoopMin`, from the
`Z`-string along column `0` and from the boundary of the hole, opened onto the boundary row `0`
or `n` where this is shorter (Trivedi, NAT3045 (2026), Part 2, §5.4 and §5.5). -/
theorem zDistance_le_min : (planarRectHoleCode H).zDistance ≤ (min (n + 1) H.zLoopMin : ℕ) := by
  have hHa := H.ha
  have hHb := H.hb
  rcases le_total (n + 1) H.zLoopMin with hle | hle
  · rw [min_eq_left hle]
    obtain ⟨p11, -, -, -⟩ := H.pairings
    have hnot : H.zLeft ∉ (planarRectHoleCode H).C_Z := fun h ↦ by
      have := LinearCode.mem_dual.1 H.xLeft_mem_C_Z_dual _ h
      rw [dotProduct_comm, p11] at this
      exact one_ne_zero this
    refine (iInf_le (fun z : {z // z ∈ (planarRectHoleCode H).C_X.dual ∧
      z ∉ (planarRectHoleCode H).C_Z} ↦ (hammingNorm z.val : ℕ∞))
      ⟨_, H.zLeft_mem_C_X_dual, hnot⟩).trans (Nat.cast_le.2 ?_)
    refine (hammingNorm_subtype_le _ (outerCol 0)).trans ?_
    refine (hammingNorm_le_card_of_forall_notMem
      (S := (Finset.univ : Finset (Fin (n + 1))).image fun b ↦ Sum.inr (0, b)) fun q hq ↦ ?_).trans
      (Finset.card_image_le.trans (by simp))
    rcases q with q | ⟨i, b⟩
    · rfl
    · simp only [outerCol, Sum.elim_inr, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro rfl
      exact hq (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
  · rw [min_eq_right hle]
    set lo := if 2 * H.b₀ ≤ H.ax + 1 then 0 else H.b₀ with hlo
    set hi := if 2 * (n - (H.b₀ + H.ay)) ≤ H.ax + 1 then n else H.b₀ + H.ay with hhi
    have hlo1 : lo ≤ H.b₀ := by rw [hlo]; split_ifs <;> omega
    have hhi1 : H.b₀ + H.ay ≤ hi := by rw [hhi]; split_ifs <;> omega
    have hhi2 : hi ≤ n := by rw [hhi]; split_ifs <;> omega
    have hc : H.boxInd lo hi H.corner = 1 := by
      simp only [boxInd, corner]
      exact ite_eq_left_of_eq_true _ _ (eq_true ⟨le_rfl, by omega, hlo1, by omega⟩)
    refine (H.zDistance_le_of_vecMul hc fun q hq ↦ H.boxInd_vecMul_eq_zero hlo1 hhi1 hq).trans
      (Nat.cast_le.2 ((H.hammingNorm_boxInd_vecMul_le hlo1 hhi2).trans ?_))
    unfold zLoopMin
    rw [hlo, hhi]
    split_ifs <;> omega

/-- **The `Z`-distance of a rectangular hole** is `min (n + 1) zLoopMin`: the shorter of the
`Z`-string of the planar code and the shortest `Z`-loop around the hole, which runs along the two
sides of the hole and is closed below and above it, or opened onto the boundary row where this is
shorter (Trivedi, NAT3045 (2026), Part 2, §5.4–§5.5). Away from the boundary rows
(`a_x + 1 ≤ 2 b₀` and `a_x + 1 ≤ 2 (n - b₀ - a_y)`) `zLoopMin` is the perimeter
`2 (a_x + 1) + 2 (a_y + 1)` of the hole. -/
theorem zDistance_planarRectHoleCode :
    (planarRectHoleCode H).zDistance = (min (n + 1) H.zLoopMin : ℕ) := by
  refine le_antisymm H.zDistance_le_min ?_
  rw [CSSCode.le_zDistance_iff]
  intro z hz hlt
  by_contra hZ
  exact absurd (H.min_le_hammingNorm_of_mem_C_X_dual hz hZ) (by omega)

/-- **Parameters of the planar code with a rectangular hole** (Trivedi, NAT3045 (2026), Part 2,
§5.3–§5.5, Fig. 5 with one hole): it encodes `2` logical qubits, its `X`-distance is
`min (a₀ + 1) (m - a₀ - a_x)` and its `Z`-distance is `min (n + 1) zLoopMin`; the distance is the
minimum of the two. -/
theorem distance_planarRectHoleCode :
    (planarRectHoleCode H).toStabCode.numLogical = 2 ∧
      (planarRectHoleCode H).toStabCode.distance =
        min ((min (H.a₀ + 1) (m - (H.a₀ + H.ax)) : ℕ) : ℕ∞) ((min (n + 1) H.zLoopMin : ℕ) : ℕ∞) :=
  ⟨H.numLogical_planarRectHoleCode, by
    rw [CSSCode.distance_toStabCode, H.xDistance_planarRectHoleCode,
      H.zDistance_planarRectHoleCode]⟩

end RectHole

end PlanarHole
