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
  and right rough boundaries, which commute with all checks and anticommute with each other. This
  gives the upper bounds `d_X ≤ min (a₀ + 1) (m - a₀ - a_x)` and
  `d_Z ≤ 2 (a_x + 1) + 2 (a_y + 1)`.

## Main definitions

* `PlanarHole.leftString`, `PlanarHole.rightString`: the `X`-strings from a face to the rough
  boundaries.
* `PlanarHole.faceNeighbors`: the horizontal edges of a face.
* `PlanarHole.RectHole`, `PlanarHole.planarRectHoleCode`: the rectangular hole of Fig. 5 and the
  code with that hole.
* `PlanarHole.RectHole.zLoop`, `PlanarHole.RectHole.xLeft`, `PlanarHole.RectHole.xRight`: its
  logical operators.

## Main statements

* `PlanarHole.xDistance_planarHoleCode_singleton`,
  `PlanarHole.zDistance_planarHoleCode_singleton`,
  `PlanarHole.distance_planarHoleCode_singleton`: the distances of the code with one removed face.
* `PlanarHole.hammingNorm_faceCheck_row`, `PlanarHole.card_faceNeighbors`: the length of the
  `Z`-loop around one face.
* `PlanarHole.RectHole.logical_pair`: the logical operators of a rectangular hole.
* `PlanarHole.RectHole.xDistance_le_and_zDistance_le`: the distance upper bounds for a rectangular
  hole.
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
    exact h f.1 f.2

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
  refine ⟨fun f ↦ c f.1, funext fun q ↦ ?_⟩
  have h := Fintype.sum_subtype_add_sum_subtype (fun f ↦ f ∈ S)
    (fun f ↦ c f * faceCheck m n f q)
  rw [Finset.sum_eq_zero (fun f _ ↦ by rw [hc f.1 f.2, zero_mul]), zero_add] at h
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
      x ∉ (planarHoleCode m n {(a, b)}).C_X} ↦ (hammingNorm x.1 : ℕ∞))
      ⟨leftString a b, hmem (faceCheck_mulVec_leftString a b)⟩
    have hr := iInf_le (fun x : {x // x ∈ (planarHoleCode m n {(a, b)}).C_Z.dual ∧
      x ∉ (planarHoleCode m n {(a, b)}).C_X} ↦ (hammingNorm x.1 : ℕ∞))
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
      intro j _; have := j.2; omega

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
        z ∉ (planarHoleCode m n {(a, b)}).C_Z} ↦ (hammingNorm z.1 : ℕ∞))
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
      refine le_iInf fun z ↦ iInf_le_of_le ⟨z.1, ?_, fun hmem ↦ z.2.2 ?_⟩ le_rfl
      · rw [planarHoleCode_C_X]; exact z.2.1
      · refine Submodule.span_mono ?_ hmem
        rintro _ ⟨f, rfl⟩
        exact ⟨f.1, rfl⟩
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
    (hg : ∀ q, H.IsQubit q → g q = 0) : ∑ q : {q // ¬ H.IsQubit q}, g q.1 = ∑ q, g q := by
  have h := Fintype.sum_subtype_add_sum_subtype H.IsQubit g
  rw [Finset.sum_eq_zero (fun q _ ↦ hg q.1 q.2), zero_add] at h
  exact h

/-- **The planar code with a rectangular hole.** The `a_x × a_y` vertices inside the block of
faces of `H` are removed together with their `(a_x + 1) a_y + a_x (a_y + 1)` edges and the
`(a_x + 1)(a_y + 1)` faces around them, which leaves a smooth hole (Trivedi, NAT3045 (2026),
Part 2, §5.3, Fig. 5). For `a_x = a_y = 0` no qubit and no vertex is removed and only the
face `(a₀, b₀)` is,
as in `planarHoleCode m n {(a₀, b₀)}`. -/
def planarRectHoleCode (H : RectHole m n) : CSSCode {q // ¬ H.IsQubit q} :=
  CSSCode.ofCheck
    ((hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
      (Subtype.val : {v // ¬ H.IsVertex v} → _) Subtype.val)
    ((faceCheck m n).submatrix (Subtype.val : {f // ¬ H.IsFace f} → _) Subtype.val)
    (by
      ext v f
      simp only [mul_apply, transpose_apply, submatrix_apply, Matrix.zero_apply]
      rw [H.sum_kept (fun q ↦ hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v.1 q * faceCheck m n f.1 q)
        (fun q hq ↦ by rw [H.faceCheck_eq_zero f.2 hq, mul_zero])]
      have := congrFun (congrFun (hgpHX_mul_faceCheck_transpose m n) v.1) f.1
      simpa [mul_apply] using this)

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
def zLoop : {q // ¬ H.IsQubit q} → F2 := fun q ↦ H.zLoopFull q.1

/-- The `X`-string from the hole to the left rough boundary.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def xLeft : {q // ¬ H.IsQubit q} → F2 := fun q ↦ leftString H.corner.1 H.corner.2 q.1

/-- The `X`-string from the hole to the right rough boundary.
Used for Trivedi, NAT3045 (2026), Part 2, §5.5. -/
def xRight : {q // ¬ H.IsQubit q} → F2 := fun q ↦ rightString H.corner'.1 H.corner'.2 q.1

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
  rw [H.sum_kept (fun q ↦ hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ v.1 q * H.zLoopFull q)
    (fun q hq ↦ by rw [H.zLoopFull_eq_zero hq, mul_zero])]
  have h : hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ *ᵥ H.zLoopFull = 0 := by
    rw [zLoopFull, ← mulVec_transpose, mulVec_mulVec, hgpHX_mul_faceCheck_transpose,
      zero_mulVec]
  exact congrFun h v.1

/-- An `X`-string avoiding the removed edges and anticommuting only with one removed face
commutes with the remaining `Z`-checks (Trivedi, NAT3045 (2026), Part 2, §5.4). -/
theorem mem_C_Z_dual_of {x : (Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1)) → F2}
    (hx : ∀ q, H.IsQubit q → x q = 0) {p : Fin m × Fin (n + 1)} (hp : H.IsFace p)
    (hxp : faceCheck m n *ᵥ x = Pi.single p 1) :
    (fun q : {q // ¬ H.IsQubit q} ↦ x q.1) ∈ (planarRectHoleCode H).C_Z.dual := by
  rw [planarRectHoleCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  funext f
  simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
  rw [H.sum_kept (fun q ↦ faceCheck m n f.1 q * x q) (fun q hq ↦ by rw [hx q hq, mul_zero])]
  have h := congrFun hxp f.1
  rw [Pi.single_eq_of_ne (fun h' ↦ f.2 (by rw [h']; exact hp))] at h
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
    H.zLoop ⬝ᵥ (fun q : {q // ¬ H.IsQubit q} ↦ x q.1) = 1 := by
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
    (x : ι → F2) : hammingNorm (fun q : {q // P q} ↦ x q.1) ≤ hammingNorm x :=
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
      x ∉ (planarRectHoleCode H).C_X} ↦ (hammingNorm x.1 : ℕ∞)) ⟨H.xLeft, hl1, hl2⟩).trans
      (Nat.cast_le.2 ((hammingNorm_subtype_le _ _).trans (hammingNorm_leftString_le _ _)))
    have hr := (iInf_le (fun x : {x // x ∈ (planarRectHoleCode H).C_Z.dual ∧
      x ∉ (planarRectHoleCode H).C_X} ↦ (hammingNorm x.1 : ℕ∞)) ⟨H.xRight, hr1, hr2⟩).trans
      (Nat.cast_le.2 ((hammingNorm_subtype_le _ _).trans (hammingNorm_rightString_le _ _)))
    rw [← CSSCode.xDistance] at hl hr
    rcases le_total (H.a₀ + 1) (m - (H.a₀ + H.ax)) with h | h
    · rw [min_eq_left h]; exact hl
    · rw [min_eq_right h]; exact hr
  · have h := (iInf_le (fun z : {z // z ∈ (planarRectHoleCode H).C_X.dual ∧
      z ∉ (planarRectHoleCode H).C_Z} ↦ (hammingNorm z.1 : ℕ∞)) ⟨H.zLoop, hz1, hz2⟩).trans
      (Nat.cast_le.2 ((hammingNorm_subtype_le _ _).trans H.hammingNorm_zLoopFull_le))
    rw [← CSSCode.zDistance] at h
    exact h

end RectHole

end PlanarHole
