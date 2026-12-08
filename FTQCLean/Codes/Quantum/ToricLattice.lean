/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCLean.Codes.Quantum.CSSReindex
import FTQCLean.Stabilizer.HGP

/-!
# The toric code on lattice coordinates

Trivedi, NAT3045 (2026), Part 2, §4.1. The vertices of the `L × L` torus are the pairs
`(i, j) : ZMod L × ZMod L`. The qubits sit on the edges: `Sum.inl (i, j)` is the horizontal edge
at `(i + 1/2, j)` and `Sum.inr (i, j)` is the vertical edge at `(i, j + 1/2)`. The star check at a
vertex and the plaquette check at a face are the sums of the one-hot vectors of Definition 4.1.

## Main definitions

* `ToricLattice.starCheck`, `ToricLattice.plaquetteCheck`: the parity checks `h^X_{i,j}` and
  `h^Z_{i,j}` of Definition 4.1.
* `ToricLattice.toricLatticeCode`: the toric code of Definition 4.2, with star `X`-checks and
  plaquette `Z`-checks.
* `ToricLattice.edgeEquiv`: the relabelling of the edges by the qubits of the hypergraph product.

## Main results

* `ToricLattice.sum_starCheck_row`, `ToricLattice.sum_plaquetteCheck_row`: the checks of each
  kind sum to zero (the first remark after Definition 4.1).
* `ToricLattice.finrank_ofCheck_starCheck`, `ToricLattice.finrank_ofCheck_plaquetteCheck`: the
  classical codes `C_X` and `C_Z` of Definition 4.1 have dimension `L² + 1`.
* `ToricLattice.minDist_ofCheck_starCheck_le`, `ToricLattice.minDist_ofCheck_plaquetteCheck_le`:
  their distance is at most `4` and at most `L`.
* `ToricLattice.toricLatticeCode_eq_reindex`: the lattice code is the hypergraph product
  `toricCode L hL` after relabelling the qubits.
* `ToricLattice.numLogical_toricLatticeCode`, `ToricLattice.distance_toricLatticeCode`: the toric
  code is a `[[2L², 2, L]]` code (Theorem 4.3).
-/

open Matrix

namespace ToricLattice

variable (L : ℕ)

/-- The qubits of the toric code: `Sum.inl (i, j)` is the horizontal edge at `(i + 1/2, j)` and
`Sum.inr (i, j)` is the vertical edge at `(i, j + 1/2)` (Trivedi, NAT3045 (2026), Part 2,
Definition 4.1). -/
abbrev Edge := (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)

/-- The star parity check `h^X_{i,j} = e_{i,j+1/2} + e_{i,j-1/2} + e_{i+1/2,j} + e_{i-1/2,j}` at
the vertex `(i, j)` (Trivedi, NAT3045 (2026), Part 2, Definition 4.1(1)). -/
def starCheck : Matrix (ZMod L × ZMod L) (Edge L) F2 :=
  Matrix.of fun v ↦ Pi.single (Sum.inr (v.1, v.2)) 1 + Pi.single (Sum.inr (v.1, v.2 - 1)) 1 +
    Pi.single (Sum.inl (v.1, v.2)) 1 + Pi.single (Sum.inl (v.1 - 1, v.2)) 1

/-- The plaquette parity check
`h^Z_{i,j} = e_{i+1/2,j} + e_{i,j+1/2} + e_{i+1,j+1/2} + e_{i+1/2,j+1}` at the face with bottom
left corner `(i, j)` (Trivedi, NAT3045 (2026), Part 2, Definition 4.1(2)). -/
def plaquetteCheck : Matrix (ZMod L × ZMod L) (Edge L) F2 :=
  Matrix.of fun p ↦ Pi.single (Sum.inl (p.1, p.2)) 1 + Pi.single (Sum.inr (p.1, p.2)) 1 +
    Pi.single (Sum.inr (p.1 + 1, p.2)) 1 + Pi.single (Sum.inl (p.1, p.2 + 1)) 1

private theorem cancel_four (a b : Edge L → F2) : a + a + b + b = 0 ∧ a + b + b + a = 0 := by
  have h : ∀ x : Edge L → F2, x + x = 0 := fun x ↦ funext fun _ ↦ F2.add_self _
  constructor
  · rw [h, zero_add, h]
  · rw [add_assoc a, h, add_zero, h]

/-- The star checks sum to zero (Trivedi, NAT3045 (2026), Part 2, first remark after
Definition 4.1). -/
theorem sum_starCheck_row [NeZero L] : ∑ v, (starCheck L).row v = 0 := by
  have h1 : ∑ v : ZMod L × ZMod L, (Pi.single (Sum.inr (v.1, v.2 - 1)) 1 : Edge L → F2) =
      ∑ v : ZMod L × ZMod L, Pi.single (Sum.inr (v.1, v.2)) 1 :=
    Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight 1)) _ _ fun v ↦ by simp
  have h2 : ∑ v : ZMod L × ZMod L, (Pi.single (Sum.inl (v.1 - 1, v.2)) 1 : Edge L → F2) =
      ∑ v : ZMod L × ZMod L, Pi.single (Sum.inl (v.1, v.2)) 1 :=
    Fintype.sum_equiv ((Equiv.subRight 1).prodCongr (Equiv.refl _)) _ _ fun v ↦ by simp
  change ∑ v : ZMod L × ZMod L, ((Pi.single (Sum.inr (v.1, v.2)) 1 : Edge L → F2) +
    Pi.single (Sum.inr (v.1, v.2 - 1)) 1 + Pi.single (Sum.inl (v.1, v.2)) 1 +
    Pi.single (Sum.inl (v.1 - 1, v.2)) 1) = 0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  exact (cancel_four L _ _).1

/-- The plaquette checks sum to zero (Trivedi, NAT3045 (2026), Part 2, first remark after
Definition 4.1). -/
theorem sum_plaquetteCheck_row [NeZero L] : ∑ p, (plaquetteCheck L).row p = 0 := by
  have h1 : ∑ v : ZMod L × ZMod L, (Pi.single (Sum.inr (v.1 + 1, v.2)) 1 : Edge L → F2) =
      ∑ v : ZMod L × ZMod L, Pi.single (Sum.inr (v.1, v.2)) 1 :=
    Fintype.sum_equiv ((Equiv.addRight 1).prodCongr (Equiv.refl _)) _ _ fun v ↦ by simp
  have h2 : ∑ v : ZMod L × ZMod L, (Pi.single (Sum.inl (v.1, v.2 + 1)) 1 : Edge L → F2) =
      ∑ v : ZMod L × ZMod L, Pi.single (Sum.inl (v.1, v.2)) 1 :=
    Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.addRight 1)) _ _ fun v ↦ by simp
  change ∑ v : ZMod L × ZMod L, ((Pi.single (Sum.inl (v.1, v.2)) 1 : Edge L → F2) +
    Pi.single (Sum.inr (v.1, v.2)) 1 + Pi.single (Sum.inr (v.1 + 1, v.2)) 1 +
    Pi.single (Sum.inl (v.1, v.2 + 1)) 1) = 0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  exact (cancel_four L _ _).2

/-! ### Entries of the checks -/

private theorem single_apply_inl {a e : ZMod L × ZMod L} :
    (Pi.single (Sum.inl a) (1 : F2) : Edge L → F2) (Sum.inl e) = if e = a then 1 else 0 := by
  simp [Pi.single_apply]

private theorem single_apply_inr {a e : ZMod L × ZMod L} :
    (Pi.single (Sum.inr a) (1 : F2) : Edge L → F2) (Sum.inr e) = if e = a then 1 else 0 := by
  simp [Pi.single_apply]

private theorem single_inl_apply_inr {a e : ZMod L × ZMod L} :
    (Pi.single (Sum.inl a) (1 : F2) : Edge L → F2) (Sum.inr e) = 0 := by
  simp

private theorem single_inr_apply_inl {a e : ZMod L × ZMod L} :
    (Pi.single (Sum.inr a) (1 : F2) : Edge L → F2) (Sum.inl e) = 0 := by
  simp

private theorem ite_add_ite {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    ((if P then 1 else 0) + if Q then 1 else 0 : F2) = if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

variable {L}

private theorem one_ne_zero_of_two_le (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

private theorem ne_sub_one (hL : 2 ≤ L) (a : ZMod L) : a ≠ a - 1 := fun h ↦
  one_ne_zero_of_two_le hL (sub_eq_self.1 h.symm)

private theorem ne_add_one (hL : 2 ≤ L) (a : ZMod L) : a ≠ a + 1 := fun h ↦
  one_ne_zero_of_two_le hL (add_eq_left.1 h.symm)

/-- Entry of a star check at a horizontal edge. Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
theorem starCheck_apply_inl (hL : 2 ≤ L) (v e : ZMod L × ZMod L) :
    starCheck L v (Sum.inl e) = if e = v ∨ e = (v.1 - 1, v.2) then 1 else 0 := by
  simp only [starCheck, Matrix.of_apply, Pi.add_apply, single_apply_inl, single_inr_apply_inl,
    zero_add, Prod.mk.eta]
  exact ite_add_ite fun h ↦ ne_sub_one hL v.1 (congrArg Prod.fst (h.1.symm.trans h.2))

/-- Entry of a star check at a vertical edge. Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
theorem starCheck_apply_inr (hL : 2 ≤ L) (v e : ZMod L × ZMod L) :
    starCheck L v (Sum.inr e) = if e = v ∨ e = (v.1, v.2 - 1) then 1 else 0 := by
  simp only [starCheck, Matrix.of_apply, Pi.add_apply, single_apply_inr, single_inl_apply_inr,
    add_zero, Prod.mk.eta]
  exact ite_add_ite fun h ↦ ne_sub_one hL v.2 (congrArg Prod.snd (h.1.symm.trans h.2))

/-- Entry of a plaquette check at a horizontal edge.
Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
theorem plaquetteCheck_apply_inl (hL : 2 ≤ L) (p e : ZMod L × ZMod L) :
    plaquetteCheck L p (Sum.inl e) = if e = p ∨ e = (p.1, p.2 + 1) then 1 else 0 := by
  simp only [plaquetteCheck, Matrix.of_apply, Pi.add_apply, single_apply_inl,
    single_inr_apply_inl, add_zero, Prod.mk.eta]
  exact ite_add_ite fun h ↦ ne_add_one hL p.2 (congrArg Prod.snd (h.1.symm.trans h.2))

/-- Entry of a plaquette check at a vertical edge.
Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
theorem plaquetteCheck_apply_inr (hL : 2 ≤ L) (p e : ZMod L × ZMod L) :
    plaquetteCheck L p (Sum.inr e) = if e = p ∨ e = (p.1 + 1, p.2) then 1 else 0 := by
  simp only [plaquetteCheck, Matrix.of_apply, Pi.add_apply, single_apply_inr,
    single_inl_apply_inr, add_zero, zero_add, Prod.mk.eta]
  exact ite_add_ite fun h ↦ ne_add_one hL p.1 (congrArg Prod.fst (h.1.symm.trans h.2))

/-! ### Identification with the hypergraph product -/

/-- The cyclic repetition check, read on `ZMod L`: the row `a` checks the bits `a` and `a + 1`.
Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
theorem ringRepCheck_finEquiv [NeZero L] (hL : 2 ≤ L) (a b : ZMod L) :
    ringRepCheck L hL ((ZMod.finEquiv L).symm a) ((ZMod.finEquiv L).symm b) =
      if b = a ∨ b = a + 1 then 1 else 0 := by
  have key : ∀ i j : Fin L, ringRepCheck L hL i j =
      if j = i ∨ j = ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0 := fun _ _ ↦ rfl
  rw [key]
  refine if_congr ?_ rfl rfl
  refine or_congr (ZMod.finEquiv L).symm.injective.eq_iff ?_
  rw [← (ZMod.finEquiv L).symm.injective.eq_iff, map_add, map_one]
  refine Eq.congr_right (Fin.ext ?_)
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega)]

variable (L) in
/-- The vertices (and the faces) of the torus, relabelled by `Fin L × Fin L`.
Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
def vertexEquiv [NeZero L] : ZMod L × ZMod L ≃ Fin L × Fin L :=
  (ZMod.finEquiv L).symm.toEquiv.prodCongr (ZMod.finEquiv L).symm.toEquiv

variable (L) in
/-- The faces of the torus, relabelled by the rows of the `Z`-checks of the hypergraph product:
the face `(i, j)` goes to `(i + 1, j)`. Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
def plaquetteEquiv [NeZero L] : ZMod L × ZMod L ≃ Fin L × Fin L :=
  ((Equiv.addRight 1).prodCongr (Equiv.refl _)).trans (vertexEquiv L)

variable (L) in
/-- The edges of the torus, relabelled by the qubits of the hypergraph product
`toricCode L hL`: the horizontal edge `(i + 1/2, j)` goes to `Sum.inl (i + 1, j)` and the vertical
edge `(i, j + 1/2)` to `Sum.inr (i, j)`. Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
def edgeEquiv [NeZero L] : Edge L ≃ (Fin L × Fin L) ⊕ (Fin L × Fin L) :=
  Equiv.sumCongr (plaquetteEquiv L) (vertexEquiv L)

/-- The star checks are the `X`-checks of the hypergraph product of two cyclic repetition codes,
relabelled. Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
theorem starCheck_eq_submatrix [NeZero L] (hL : 2 ≤ L) :
    starCheck L = (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).submatrix (vertexEquiv L)
      (edgeEquiv L) := by
  ext ⟨v₁, v₂⟩ (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
  · rw [starCheck_apply_inl hL, Matrix.submatrix_apply]
    simp only [edgeEquiv, plaquetteEquiv, vertexEquiv, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.coe_refl,
      id, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hgpHX_apply_inl,
      ringRepCheck_finEquiv hL, (ZMod.finEquiv L).symm.injective.eq_iff]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, eq_sub_iff_add_eq, add_left_inj]
    tauto
  · rw [starCheck_apply_inr hL, Matrix.submatrix_apply]
    simp only [edgeEquiv, plaquetteEquiv, vertexEquiv, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.prodCongr_apply, Prod.map, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
      hgpHX_apply_inr, ringRepCheck_finEquiv hL, (ZMod.finEquiv L).symm.injective.eq_iff]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, eq_sub_iff_add_eq]
    tauto

/-- The plaquette checks are the `Z`-checks of the hypergraph product of two cyclic repetition
codes, relabelled. Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
theorem plaquetteCheck_eq_submatrix [NeZero L] (hL : 2 ≤ L) :
    plaquetteCheck L = (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).submatrix
      (plaquetteEquiv L) (edgeEquiv L) := by
  ext ⟨v₁, v₂⟩ (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
  · rw [plaquetteCheck_apply_inl hL, Matrix.submatrix_apply]
    simp only [edgeEquiv, plaquetteEquiv, vertexEquiv, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.coe_refl,
      id, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hgpHZ_apply_inl,
      ringRepCheck_finEquiv hL, (ZMod.finEquiv L).symm.injective.eq_iff]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, add_left_inj]
    tauto
  · rw [plaquetteCheck_apply_inr hL, Matrix.submatrix_apply]
    simp only [edgeEquiv, plaquetteEquiv, vertexEquiv, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.coe_refl,
      id, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, hgpHZ_apply_inr,
      ringRepCheck_finEquiv hL, (ZMod.finEquiv L).symm.injective.eq_iff]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, add_left_inj]
    tauto

/-- The star and plaquette checks overlap evenly, so they define a CSS code (Trivedi, NAT3045
(2026), Part 2, second remark after Definition 4.1). -/
theorem starCheck_mul_plaquetteCheck_transpose [NeZero L] (hL : 2 ≤ L) :
    starCheck L * (plaquetteCheck L)ᵀ = 0 := by
  rw [starCheck_eq_submatrix hL, plaquetteCheck_eq_submatrix hL, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, hgpHX_mul_hgpHZ_transpose, Matrix.submatrix_zero]
  rfl

variable (L) in
/-- The toric code on the `L × L` torus: the CSS code with the star checks as `X`-checks and the
plaquette checks as `Z`-checks (Trivedi, NAT3045 (2026), Part 2, Definition 4.2). -/
def toricLatticeCode [NeZero L] (hL : 2 ≤ L) : CSSCode (Edge L) :=
  CSSCode.ofCheck (starCheck L) (plaquetteCheck L) (starCheck_mul_plaquetteCheck_transpose hL)

/-- The lattice toric code is the hypergraph product `toricCode L hL` of two cyclic repetition
codes, with the qubits relabelled along `edgeEquiv L` (Trivedi, NAT3045 (2026), Part 2, §4.1;
the product form is the one of §6.2). -/
theorem toricLatticeCode_eq_reindex [NeZero L] (hL : 2 ≤ L) :
    toricLatticeCode L hL = (toricCode L hL).reindex (edgeEquiv L).symm := by
  ext y
  · rw [toricLatticeCode, CSSCode.ofCheck_C_X, starCheck_eq_submatrix hL]
    exact LinearCode.mem_ofGenerator_submatrix _ _ _
  · rw [toricLatticeCode, CSSCode.ofCheck_C_Z, plaquetteCheck_eq_submatrix hL]
    exact LinearCode.mem_ofGenerator_submatrix _ _ _

/-- The toric code has `2 L²` qubits (Trivedi, NAT3045 (2026), Part 2, §4.1). -/
theorem card_edge [NeZero L] : Fintype.card (Edge L) = 2 * L ^ 2 := by
  simp [ZMod.card, sq, two_mul]

/-- The toric code encodes `2` logical qubits (Trivedi, NAT3045 (2026), Part 2, Definition 4.2
and Theorem 4.3). -/
theorem numLogical_toricLatticeCode [NeZero L] (hL : 2 ≤ L) :
    (toricLatticeCode L hL).toStabCode.numLogical = 2 := by
  rw [toricLatticeCode_eq_reindex, CSSCode.numLogical_reindex, numLogical_toricCode]

/-- The `X`-distance of the toric code is `L` (Trivedi, NAT3045 (2026), Part 2, §4.1). -/
theorem xDistance_toricLatticeCode [NeZero L] (hL : 2 ≤ L) :
    (toricLatticeCode L hL).xDistance = L := by
  rw [toricLatticeCode_eq_reindex, CSSCode.xDistance_reindex, xDistance_toricCode]

/-- The `Z`-distance of the toric code is `L` (Trivedi, NAT3045 (2026), Part 2, §4.1). -/
theorem zDistance_toricLatticeCode [NeZero L] (hL : 2 ≤ L) :
    (toricLatticeCode L hL).zDistance = L := by
  rw [toricLatticeCode_eq_reindex, CSSCode.zDistance_reindex, zDistance_toricCode]

/-- **Theorem 4.3.** The toric code on the `L × L` torus has distance `L`; with
`card_edge` and `numLogical_toricLatticeCode` it is a `[[2L², 2, L]]` code (Trivedi, NAT3045
(2026), Part 2, Theorem 4.3). -/
theorem distance_toricLatticeCode [NeZero L] (hL : 2 ≤ L) :
    (toricLatticeCode L hL).toStabCode.distance = L := by
  rw [toricLatticeCode_eq_reindex, CSSCode.distance_reindex, distance_toricCode]

/-! ### The classical codes `C_X` and `C_Z` -/

/-- The classical code `C_X` of Definition 4.1, the kernel of the star checks, has dimension
`L² + 1` (Trivedi, NAT3045 (2026), Part 2, first remark after Definition 4.1). -/
theorem finrank_ofCheck_starCheck [NeZero L] (hL : 2 ≤ L) :
    Module.finrank F2 (LinearCode.ofCheck (starCheck L)) = L ^ 2 + 1 := by
  have h1 := LinearCode.finrank_ofCheck_add_rank (starCheck L)
  have h2 := finrank_mul_add_rank_hgpHX (ringRepCheck L hL) (ringRepCheck L hL)
  rw [finrank_ofCheck_ringRepCheck, finrank_ofCheck_ringRepCheck_transpose, Fintype.card_fin,
    ← Matrix.rank_submatrix _ (vertexEquiv L) (edgeEquiv L), ← starCheck_eq_submatrix hL] at h2
  rw [card_edge] at h1
  nlinarith

/-- The classical code `C_Z` of Definition 4.1, the kernel of the plaquette checks, has dimension
`L² + 1` (Trivedi, NAT3045 (2026), Part 2, first remark after Definition 4.1). -/
theorem finrank_ofCheck_plaquetteCheck [NeZero L] (hL : 2 ≤ L) :
    Module.finrank F2 (LinearCode.ofCheck (plaquetteCheck L)) = L ^ 2 + 1 := by
  have h1 := LinearCode.finrank_ofCheck_add_rank (plaquetteCheck L)
  have h2 := finrank_mul_add_rank_hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)
  rw [finrank_ofCheck_ringRepCheck, finrank_ofCheck_ringRepCheck_transpose, Fintype.card_fin,
    ← Matrix.rank_submatrix _ (plaquetteEquiv L) (edgeEquiv L),
    ← plaquetteCheck_eq_submatrix hL] at h2
  rw [card_edge] at h1
  nlinarith

private theorem hammingNorm_four_single_le [NeZero L] (a b c d : Edge L) :
    hammingNorm ((Pi.single a 1 + Pi.single b 1 + Pi.single c 1 + Pi.single d 1 :
      Edge L → F2)) ≤ 4 := by
  have h : ∀ x : Edge L, hammingNorm (Pi.single x (1 : F2) : Edge L → F2) = 1 :=
    fun x ↦ hammingNorm_single x one_ne_zero
  have e1 := hammingNorm_add_le
    (Pi.single a 1 + Pi.single b 1 + Pi.single c 1 : Edge L → F2) (Pi.single d 1)
  have e2 := hammingNorm_add_le (Pi.single a 1 + Pi.single b 1 : Edge L → F2) (Pi.single c 1)
  have e3 := hammingNorm_add_le (Pi.single a 1 : Edge L → F2) (Pi.single b 1)
  rw [h] at e1 e2 e3
  rw [h] at e3
  omega

private theorem hammingNorm_sum_elim_zero [NeZero L] (f : ZMod L × ZMod L → F2) :
    hammingNorm (Sum.elim f 0 : Edge L → F2) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, ne_eq, not_true_eq_false, ite_false, Finset.sum_const_zero, add_zero]
  rfl

/-- A word supported on the horizontal edges, constant along the two horizontal edges met by
every check, lies in the kernel of the checks. Used for Trivedi, NAT3045 (2026), Part 2, §4.1. -/
private theorem mulVec_sum_elim_eq_zero [NeZero L] {ρ : Type*}
    (M : Matrix ρ (Edge L) F2) (a b : ρ → ZMod L × ZMod L) (hab : ∀ v, a v ≠ b v)
    (hM : ∀ v e, M v (Sum.inl e) = if e = a v ∨ e = b v then 1 else 0)
    (f : ZMod L × ZMod L → F2) (hf : ∀ v, f (a v) = f (b v)) :
    M *ᵥ (Sum.elim f 0 : Edge L → F2) = 0 := by
  funext v
  have h : ∀ e, M v (Sum.inl e) * f e =
      (if a v = e then f (a v) else 0) + (if b v = e then f (b v) else 0) := by
    intro e
    rw [hM]
    by_cases h1 : e = a v <;> by_cases h2 : e = b v
    · exact absurd (h1.symm.trans h2) (hab v)
    · subst h1; simp [Ne.symm h2]
    · subst h2; simp [Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, h, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hf, F2.add_self]

private theorem hammingNorm_line_fst [NeZero L] :
    hammingNorm (fun e : ZMod L × ZMod L ↦ if e.1 = 0 then (1 : F2) else 0) = L := by
  have h : (Finset.univ.filter fun e : ZMod L × ZMod L ↦ e.1 = 0) = {0} ×ˢ Finset.univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  simp [hammingNorm, h, ZMod.card]

private theorem hammingNorm_line_snd [NeZero L] :
    hammingNorm (fun e : ZMod L × ZMod L ↦ if e.2 = 0 then (1 : F2) else 0) = L := by
  have h : (Finset.univ.filter fun e : ZMod L × ZMod L ↦ e.2 = 0) = Finset.univ ×ˢ {0} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  simp [hammingNorm, h, ZMod.card]

private theorem line_ne_zero [NeZero L] (g : ZMod L × ZMod L → ZMod L) (hg : g 0 = 0) :
    (Sum.elim (fun e ↦ if g e = 0 then (1 : F2) else 0) 0 : Edge L → F2) ≠ 0 := fun h ↦ by
  have h0 := congrFun h (Sum.inl 0)
  simp [hg] at h0

/-- **Local fix (distance of the classical codes, Part 2, §4.1):** the notes state that `C_X` is
a `[2L², L² + 1, 4]` code. The boundary of one face is a codeword of weight `4`, but a
horizontal line winding once around the torus is a codeword of weight `L`, so the distance is at
most `min 4 L`; for `L ≤ 3` it is smaller than `4` (it equals `min 4 L`). The dimension is
`finrank_ofCheck_starCheck`. (Trivedi, NAT3045 (2026), Part 2, first remark after
Definition 4.1.) -/
theorem minDist_ofCheck_starCheck_le [NeZero L] (hL : 2 ≤ L) :
    ClassicalCode.minDist (LinearCode.ofCheck (starCheck L) : Set (Edge L → F2)) ≤
      min 4 (L : ℕ∞) := by
  refine le_min ?_ ?_
  · have hmem : (plaquetteCheck L).row 0 ∈ LinearCode.ofCheck (starCheck L) := by
      rw [LinearCode.mem_ofCheck]
      funext v
      have h := congrFun (congrFun (starCheck_mul_plaquetteCheck_transpose hL) v) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row] using h
    have hne : (plaquetteCheck L).row 0 ≠ 0 := fun h ↦ by
      have h0 := congrFun h (Sum.inl 0)
      simp [Matrix.row, plaquetteCheck_apply_inl hL] at h0
    refine (LinearCode.minDist_le_hammingNorm _ hmem hne).trans ?_
    exact_mod_cast hammingNorm_four_single_le _ _ _ _
  · have hmem : (Sum.elim (fun e : ZMod L × ZMod L ↦ if e.2 = 0 then (1 : F2) else 0) 0 :
        Edge L → F2) ∈ LinearCode.ofCheck (starCheck L) := by
      rw [LinearCode.mem_ofCheck]
      exact mulVec_sum_elim_eq_zero (starCheck L) id (fun v ↦ (v.1 - 1, v.2))
        (fun v h ↦ ne_sub_one hL v.1 (congrArg Prod.fst h)) (starCheck_apply_inl hL) _
        fun _ ↦ rfl
    refine (LinearCode.minDist_le_hammingNorm _ hmem (line_ne_zero Prod.snd rfl)).trans ?_
    rw [hammingNorm_sum_elim_zero, hammingNorm_line_snd]

/-- **Local fix (distance of the classical codes, Part 2, §4.1):** the notes state that `C_Z` is
a `[2L², L² + 1, 4]` code. The coboundary of one vertex is a codeword of weight `4`, but a
line of horizontal edges crossing the torus once vertically is a codeword of weight `L`, so the
distance is at most `min 4 L`. The dimension is `finrank_ofCheck_plaquetteCheck`. (Trivedi,
NAT3045 (2026), Part 2, first remark after Definition 4.1.) -/
theorem minDist_ofCheck_plaquetteCheck_le [NeZero L] (hL : 2 ≤ L) :
    ClassicalCode.minDist (LinearCode.ofCheck (plaquetteCheck L) : Set (Edge L → F2)) ≤
      min 4 (L : ℕ∞) := by
  refine le_min ?_ ?_
  · have hmem : (starCheck L).row 0 ∈ LinearCode.ofCheck (plaquetteCheck L) := by
      rw [LinearCode.mem_ofCheck]
      funext p
      have h := congrFun (congrFun (starCheck_mul_plaquetteCheck_transpose hL) 0) p
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row, mul_comm] using h
    have hne : (starCheck L).row 0 ≠ 0 := fun h ↦ by
      have h0 := congrFun h (Sum.inl 0)
      simp [Matrix.row, starCheck_apply_inl hL] at h0
    refine (LinearCode.minDist_le_hammingNorm _ hmem hne).trans ?_
    exact_mod_cast hammingNorm_four_single_le _ _ _ _
  · have hmem : (Sum.elim (fun e : ZMod L × ZMod L ↦ if e.1 = 0 then (1 : F2) else 0) 0 :
        Edge L → F2) ∈ LinearCode.ofCheck (plaquetteCheck L) := by
      rw [LinearCode.mem_ofCheck]
      exact mulVec_sum_elim_eq_zero (plaquetteCheck L) id (fun v ↦ (v.1, v.2 + 1))
        (fun v h ↦ ne_add_one hL v.2 (congrArg Prod.snd h)) (plaquetteCheck_apply_inl hL) _
        fun _ ↦ rfl
    refine (LinearCode.minDist_le_hammingNorm _ hmem (line_ne_zero Prod.fst rfl)).trans ?_
    rw [hammingNorm_sum_elim_zero, hammingNorm_line_fst]

end ToricLattice
