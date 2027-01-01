/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.Homological
import FTQCLean.Codes.Quantum.CSSReindex

/-!
# Group actions on based complexes, quotient complexes and balanced products

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.4, main.tex L573–576, and App. A.6,
L1076–1078) describe the quotient of a classical code by a group `H` acting on its bits and
checks by permutations preserving the incidence relation, and the balanced product `C ⊗_H D`:
the tensor product `C ⊗ D` modulo the induced action of `H`, "identifying physical qubits and
checks in the same orbit". The construction is that of Breuckmann–Eberhardt, *Balanced product
quantum codes*, arXiv:2012.09271, §III, where the balanced product of complexes with a right and
a left action is `C ⊗_H D = (C ⊗ D)/H` for the action `g · (c, d) = (c g⁻¹, g d)`.

Here the complexes are based (`BasedComplex`) and the group `G` acts on each space of cells by
permutations commuting with the boundary matrices (`BasedComplex.IsAction`). The quotient complex
`IsAction.quotient` has the orbits as cells, with boundary
`∂̄([a], [b]) = Σ_{a' ∈ [a]} ∂(a', b)`, which does not depend on the representative `b`; this
is the boundary of the coinvariants `C_G = C / ⟨c − g c⟩` in the basis of orbits. The projection
onto the orbits is a chain map (`proj_mul_d`), and for a free action every space of cells shrinks
by the factor `|G|` (`card_cell_eq_card_orbit_mul`).

A right action `c ↦ c g` of the review is recorded as the left action `g ↦ (· g⁻¹)`; with both
actions written on the left, the diagonal action `g · (c, d) = (c g⁻¹, g d)` of App. A.6, L1076,
is `IsAction.tensor`. The balanced product `IsAction.balancedProduct` is the quotient of
the tensor product by it, and `IsAction.balancedProduct_comm` identifies `C ⊗_G D` with
`D ⊗_G C`: the construction is symmetric in its factors (§4.4, L611–612).

## Main definitions

* `BasedComplex.IsCellIso`: cellular isomorphisms of based complexes.
* `BasedComplex.CellAction`, `BasedComplex.IsAction`: a family of permutation actions of `G` on
  the cells of `C`, and the condition that it commutes with the boundary.
* `BasedComplex.IsAction.quotient`: the quotient complex `C/G`.
* `BasedComplex.IsAction.ofMatrix`: an action on the two-term complex of a classical code, from
  actions on its checks and bits; its quotient is the quotient code (§4.4, L573–574).
* `BasedComplex.IsAction.tensor`, `BasedComplex.IsAction.balancedProduct`: the diagonal action and
  `C ⊗_G D`.

## Main statements

* `BasedComplex.IsAction.quotient_d_mk`: `∂̄([a], [b]) = Σ_{a' ∈ [a]} ∂(a', b)`.
* `BasedComplex.IsAction.proj_mul_d`: the projection onto the orbits is a chain map.
* `BasedComplex.IsAction.card_cell_eq_card_orbit_mul`: `|C_i| = |(C/G)_i| · |G|` for a free
  action.
* `BasedComplex.IsAction.balancedProduct_comm`, `BasedComplex.IsAction.css_balancedProduct_comm`:
  `C ⊗_G D ≅ D ⊗_G C`, and their CSS codes agree up to relabelling the qubits.
-/

open Finset Matrix

/-! ### Cellular isomorphisms -/

namespace BasedComplex

/-- **Cellular isomorphisms** of based complexes: the bijections `e` of the cells in every degree
carry the boundary matrices of `C` to those of `C'`. -/
def IsCellIso (C C' : BasedComplex) (e : (k : ℕ) → C.Cell k ≃ C'.Cell k) : Prop :=
  ∀ k a b, C'.d k (e k a) (e (k + 1) b) = C.d k a b

namespace IsCellIso

variable {C C' : BasedComplex} {e : (k : ℕ) → C.Cell k ≃ C'.Cell k}

/-- The permutation matrix of a bijection of cells. -/
def permMat {k : ℕ} (f : C.Cell k ≃ C'.Cell k) : Matrix (C'.Cell k) (C.Cell k) F2 :=
  Matrix.of fun c' c => if f c = c' then 1 else 0

theorem permMat_mul_apply {k : ℕ} {ι : Type*} (f : C.Cell k ≃ C'.Cell k)
    (M : Matrix (C.Cell k) ι F2) (c' : C'.Cell k) (b : ι) :
    (permMat f * M) c' b = M (f.symm c') b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm c')]
  · simp [permMat]
  · intro a _ ha
    have : f a ≠ c' := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
    simp [permMat, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_permMat_apply {k : ℕ} {ι : Type*} (f : C.Cell k ≃ C'.Cell k)
    (M : Matrix ι (C'.Cell k) F2) (a : ι) (c : C.Cell k) :
    (M * permMat f) a c = M a (f c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f c)]
  · simp [permMat]
  · intro a' _ ha'
    have : f c ≠ a' := fun h => ha' h.symm
    simp [permMat, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_mul_d (φ : C.IsCellIso C' e) (k : ℕ) :
    permMat (e k) * C.d k = C'.d k * permMat (e (k + 1)) := by
  ext c' b
  rw [permMat_mul_apply, mul_permMat_apply, ← φ, Equiv.apply_symm_apply]

theorem permMat_mul_permMat_symm {k : ℕ} (f : C.Cell k ≃ C'.Cell k) :
    permMat f * permMat (C := C') (C' := C) f.symm = 1 := by
  ext x y
  rw [permMat_mul_apply]
  simp only [permMat, Matrix.of_apply, Matrix.one_apply]
  exact if_congr (by rw [f.symm.injective.eq_iff, eq_comm]) rfl rfl

/-- The inverse of a cellular isomorphism. -/
theorem symm (φ : C.IsCellIso C' e) : C'.IsCellIso C fun k => (e k).symm := fun k a b => by
  rw [← φ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A cellular isomorphism is a chain equivalence (its permutation matrices). -/
def toChainEquiv (φ : C.IsCellIso C' e) : ChainEquiv C C' where
  toMat k := permMat (e k)
  invMat k := permMat (e k).symm
  left_inv k := permMat_mul_permMat_symm (e k).symm
  right_inv k := permMat_mul_permMat_symm (e k)
  comm k := permMat_mul_d φ k

/-- Isomorphic complexes have the same Betti numbers. -/
theorem betti_eq (φ : C.IsCellIso C' e) (k : ℕ) : C.betti k = C'.betti k :=
  φ.toChainEquiv.betti_eq k

/-- The CSS code of `C'` at degree `i + 1` is that of `C` with the qubits relabelled along the
isomorphism. -/
theorem css_eq_reindex (φ : C.IsCellIso C' e) (i : ℕ) :
    C'.css i = (C.css i).reindex (e (i + 1)) := by
  have hX : C'.d i = (C.d i).submatrix (e i).symm (e (i + 1)).symm := by
    ext a b
    rw [Matrix.submatrix_apply, ← φ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hZ : (C'.d (i + 1))ᵀ =
      ((C.d (i + 1))ᵀ).submatrix (e (i + 2)).symm (e (i + 1)).symm := by
    ext a b
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.transpose_apply, ← φ,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h := CSSCode.ofCheck_submatrix (C.d i) (C.d (i + 1))ᵀ
    (by rw [Matrix.transpose_transpose]; exact C.sq i) (e i).symm (e (i + 2)).symm
    (e (i + 1)).symm (by rw [← hX, ← hZ, Matrix.transpose_transpose]; exact C'.sq i)
  rw [Equiv.symm_symm] at h
  refine Eq.trans ?_ h
  ext y
  · change y ∈ LinearCode.ofGenerator (C'.d i) ↔
      y ∈ LinearCode.ofGenerator ((C.d i).submatrix (e i).symm (e (i + 1)).symm)
    rw [hX]
  · change y ∈ LinearCode.ofGenerator (C'.d (i + 1))ᵀ ↔ y ∈ LinearCode.ofGenerator
      (((C.d (i + 1))ᵀ).submatrix (e (i + 2)).symm (e (i + 1)).symm)
    rw [hZ]

end IsCellIso

end BasedComplex

/-! ### Group actions on based complexes -/

namespace BasedComplex

/-- Actions of a group `G` by permutations on the cells of every degree of a based complex. -/
abbrev CellAction (C : BasedComplex) (G : Type*) [Group G] : Type _ :=
  (i : ℕ) → G →* Equiv.Perm (C.Cell i)

/-- An **action of a group `G` on a based complex** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.4, L573–574, App. A.6, L1076–1078): `G` permutes the cells of every degree, and the
permutations preserve the incidence, `∂(g a, g b) = ∂(a, b)`; every `g` is a cellular
automorphism. -/
def IsAction {G : Type*} [Group G] (C : BasedComplex) (act : C.CellAction G) : Prop :=
  ∀ g, C.IsCellIso C fun i => act i g

end BasedComplex

namespace BasedComplex.IsAction

variable {G : Type*} [Group G] {C : BasedComplex} {act : C.CellAction G} (A : C.IsAction act)

include A in
/-- The action preserves the boundary matrices. -/
theorem d_act (i : ℕ) (g : G) (a : C.Cell i) (b : C.Cell (i + 1)) :
    C.d i (act i g a) (act (i + 1) g b) = C.d i a b :=
  A g i a b

theorem act_inv_act (i : ℕ) (g : G) (a : C.Cell i) : act i g⁻¹ (act i g a) = a := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]

theorem act_mul_apply (i : ℕ) (g h : G) (a : C.Cell i) :
    act i (g * h) a = act i g (act i h a) := by
  rw [map_mul, Equiv.Perm.mul_apply]

/-- The orbit relation of the action on the cells of degree `i`. -/
def orbitSetoid (_ : C.IsAction act) (i : ℕ) : Setoid (C.Cell i) where
  r a b := ∃ g : G, act i g a = b
  iseqv :=
    { refl := fun a => ⟨1, by rw [map_one, Equiv.Perm.one_apply]⟩
      symm := fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, act_inv_act]⟩
      trans := fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [act_mul_apply, h, h']⟩ }

/-- The orbits of the cells of degree `i`. -/
abbrev Orbit (i : ℕ) : Type := Quotient (A.orbitSetoid i)

noncomputable instance (i : ℕ) : Fintype (A.Orbit i) := by
  classical
  exact Quotient.fintype _

noncomputable instance (i : ℕ) : DecidableEq (A.Orbit i) := Classical.decEq _

/-- The orbit of a cell. -/
abbrev orbit (i : ℕ) (a : C.Cell i) : A.Orbit i := Quotient.mk (A.orbitSetoid i) a

theorem orbit_eq_iff {i : ℕ} {a b : C.Cell i} :
    A.orbit i a = A.orbit i b ↔ ∃ g : G, act i g a = b :=
  Quotient.eq

@[simp] theorem orbit_out (i : ℕ) (q : A.Orbit i) : A.orbit i q.out = q :=
  Quotient.out_eq q

@[simp] theorem orbit_act (i : ℕ) (g : G) (a : C.Cell i) :
    A.orbit i (act i g a) = A.orbit i a :=
  (A.orbit_eq_iff.2 ⟨g⁻¹, act_inv_act i g a⟩)

/-- The orbit sums `Σ_{a' ∈ q} ∂(a', b)` are invariant under moving `b` by the group. -/
theorem sum_orbit_d_act (i : ℕ) (q : A.Orbit i) (g : G) (b : C.Cell (i + 1)) :
    ∑ a ∈ univ.filter (fun a => A.orbit i a = q), C.d i a (act (i + 1) g b) =
      ∑ a ∈ univ.filter (fun a => A.orbit i a = q), C.d i a b := by
  symm
  refine Finset.sum_equiv (act i g) (fun a => ?_) (fun a _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbit_act]
  · rw [A.d_act]

theorem sum_orbit_d_of_orbit_eq (i : ℕ) (q : A.Orbit i) {b b' : C.Cell (i + 1)}
    (h : A.orbit (i + 1) b = A.orbit (i + 1) b') :
    ∑ a ∈ univ.filter (fun a => A.orbit i a = q), C.d i a b =
      ∑ a ∈ univ.filter (fun a => A.orbit i a = q), C.d i a b' := by
  obtain ⟨g, rfl⟩ := A.orbit_eq_iff.1 h
  rw [sum_orbit_d_act]

/-- The boundary matrix of the quotient complex:
`∂̄(q, q') = Σ_{a ∈ q} ∂(a, b)` for a representative `b` of `q'`. -/
noncomputable def quotientD (i : ℕ) : Matrix (A.Orbit i) (A.Orbit (i + 1)) F2 :=
  Matrix.of fun q q' => ∑ a ∈ univ.filter (fun a => A.orbit i a = q), C.d i a q'.out

/-- **The quotient boundary** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L573–576):
`∂̄([a], [b]) = Σ_{a' ∈ [a]} ∂(a', b)`, for every representative `b`. -/
theorem quotientD_mk (i : ℕ) (q : A.Orbit i) (b : C.Cell (i + 1)) :
    A.quotientD i q (A.orbit (i + 1) b) =
      ∑ a ∈ univ.filter (fun a => A.orbit i a = q), C.d i a b := by
  refine A.sum_orbit_d_of_orbit_eq i q ?_
  exact Quotient.out_eq _

/-- The projection of the cells onto their orbits. -/
noncomputable def proj (i : ℕ) : Matrix (A.Orbit i) (C.Cell i) F2 :=
  Matrix.of fun q a => if A.orbit i a = q then 1 else 0

/-- A section of the projection: each orbit goes to its chosen representative. -/
noncomputable def sect (i : ℕ) : Matrix (C.Cell i) (A.Orbit i) F2 :=
  Matrix.of fun a q => if a = q.out then 1 else 0

theorem proj_mul_sect (i : ℕ) : A.proj i * A.sect i = 1 := by
  ext q q'
  rw [Matrix.mul_apply, Finset.sum_eq_single q'.out]
  · by_cases hq : q = q'
    · subst hq
      simp [proj, sect]
    · simp [proj, sect, Ne.symm hq, hq]
  · intro a _ ha
    simp [sect, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The projection onto the orbits is a chain map**: `∂̄ π = π ∂`. -/
theorem proj_mul_d (i : ℕ) : A.quotientD i * A.proj (i + 1) = A.proj i * C.d i := by
  ext q b
  have h1 : (A.quotientD i * A.proj (i + 1)) q b = A.quotientD i q (A.orbit (i + 1) b) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (A.orbit (i + 1) b)]
    · simp [proj]
    · intro q' _ hq'
      simp [proj, Ne.symm hq']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, quotientD_mk]
  simp only [proj, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_filter]

theorem quotientD_sq (i : ℕ) : A.quotientD i * A.quotientD (i + 1) = 0 := by
  calc A.quotientD i * A.quotientD (i + 1)
      = A.quotientD i * A.quotientD (i + 1) * (A.proj (i + 2) * A.sect (i + 2)) := by
        rw [proj_mul_sect, Matrix.mul_one]
    _ = A.quotientD i * (A.quotientD (i + 1) * A.proj (i + 2)) * A.sect (i + 2) := by
        simp only [Matrix.mul_assoc]
    _ = (A.quotientD i * A.proj (i + 1)) * C.d (i + 1) * A.sect (i + 2) := by
        rw [proj_mul_d]; simp only [Matrix.mul_assoc]
    _ = A.proj i * (C.d i * C.d (i + 1)) * A.sect (i + 2) := by
        rw [proj_mul_d]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [C.sq, Matrix.mul_zero, Matrix.zero_mul]

/-- **The quotient complex** `C/G` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L573–576; arXiv:2012.09271, §III): its cells are the orbits of `G`, and its boundary is
`∂̄([a], [b]) = Σ_{a' ∈ [a]} ∂(a', b)`. -/
noncomputable def quotient : BasedComplex where
  Cell := A.Orbit
  d := A.quotientD
  sq := A.quotientD_sq

@[simp] theorem quotient_d : A.quotient.d = A.quotientD := rfl

theorem quotient_d_mk (i : ℕ) (a : C.Cell i) (b : C.Cell (i + 1)) :
    A.quotient.d i (A.orbit i a) (A.orbit (i + 1) b) =
      ∑ a' ∈ univ.filter (fun a' => A.orbit i a' = A.orbit i a), C.d i a' b :=
  A.quotientD_mk i _ b

/-! #### Free actions -/

/-- The action is **free**: no group element other than `1` fixes a cell. -/
def IsFree (_ : C.IsAction act) : Prop := ∀ i (g : G) (a : C.Cell i), act i g a = a → g = 1

/-- For a free action of a finite group, `|C_i| = |(C/G)_i| · |G|`
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L573–574: the quotient reduces the length). -/
theorem card_cell_eq_card_orbit_mul [Fintype G] (hA : A.IsFree) (i : ℕ) :
    Fintype.card (C.Cell i) = Fintype.card (A.quotient.Cell i) * Fintype.card G := by
  classical
  change Fintype.card (C.Cell i) = Fintype.card (A.Orbit i) * Fintype.card G
  have hfib : ∀ q : A.Orbit i,
      Fintype.card {a : C.Cell i // A.orbit i a = q} = Fintype.card G := by
    intro q
    refine (Fintype.card_congr (Equiv.ofBijective
      (fun g : G => (⟨act i g q.out, by rw [orbit_act, orbit_out]⟩ :
        {a : C.Cell i // A.orbit i a = q})) ⟨fun g h hgh => ?_, fun a => ?_⟩)).symm
    · have hgh' : act i g q.out = act i h q.out := congrArg Subtype.val hgh
      have : act i (h⁻¹ * g) q.out = q.out := by
        rw [act_mul_apply, hgh', act_inv_act]
      have h1 := hA i _ _ this
      rw [inv_mul_eq_one] at h1
      exact h1.symm
    · have : A.orbit i q.out = A.orbit i a.val := by rw [orbit_out]; exact a.property.symm
      obtain ⟨g, hg⟩ := A.orbit_eq_iff.1 this
      exact ⟨g, Subtype.ext hg⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (A.orbit i)), Fintype.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! #### Equivariant isomorphisms -/

/-- An equivariant family of bijections of cells induces bijections of the orbits. -/
noncomputable def quotientEquiv {C' : BasedComplex} {act' : C'.CellAction G}
    (A' : C'.IsAction act') (e : (k : ℕ) → C.Cell k ≃ C'.Cell k)
    (he : ∀ i (g : G) a, e i (act i g a) = act' i g (e i a)) (i : ℕ) :
    A.quotient.Cell i ≃ A'.quotient.Cell i :=
  Quotient.congr (e i) fun a b => by
    change (∃ g, act i g a = b) ↔ ∃ g, act' i g (e i a) = e i b
    refine exists_congr fun g => ?_
    rw [← he, (e i).apply_eq_iff_eq]

/-- An equivariant cellular isomorphism induces a cellular isomorphism of the quotients. -/
theorem isCellIso_quotientEquiv {C' : BasedComplex} {act' : C'.CellAction G}
    (A' : C'.IsAction act') {e : (k : ℕ) → C.Cell k ≃ C'.Cell k} (φ : C.IsCellIso C' e)
    (he : ∀ i (g : G) a, e i (act i g a) = act' i g (e i a)) :
    A.quotient.IsCellIso A'.quotient (A.quotientEquiv A' e he) := by
  intro i q q'
  induction q using Quotient.inductionOn with | h a => ?_
  induction q' using Quotient.inductionOn with | h b => ?_
  change A'.quotient.d i (A'.orbit i (e i a)) (A'.orbit (i + 1) (e (i + 1) b)) =
    A.quotient.d i (A.orbit i a) (A.orbit (i + 1) b)
  rw [quotient_d_mk, quotient_d_mk]
  symm
  refine Finset.sum_equiv (e i) (fun a' => ?_) (fun a' _ => (φ i a' b).symm)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbit_eq_iff]
  refine exists_congr fun g => ?_
  rw [← he, (e i).apply_eq_iff_eq]

/-! ### Quotients of classical codes -/

section OfMatrix

variable {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]

/-- Permutation actions `ρr` on the checks and `ρn` on the bits of a classical code, as actions on
the cells of the two-term complex `BasedComplex.ofMatrix H`. -/
def ofMatrixAct (H : Matrix r n F2) (ρr : G →* Equiv.Perm r) (ρn : G →* Equiv.Perm n) :
    (BasedComplex.ofMatrix H).CellAction G
  | 0 => ρr
  | 1 => ρn
  | _ + 2 => 1

/-- **An action on a classical code** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L573–574): permutation actions `ρr` on the checks and `ρn` on the bits that preserve the check
matrix, `H (g c) (g b) = H c b`, act on the two-term complex `BasedComplex.ofMatrix H`. Its
quotient complex is the quotient code. -/
theorem ofMatrix (H : Matrix r n F2) (ρr : G →* Equiv.Perm r) (ρn : G →* Equiv.Perm n)
    (hH : ∀ g c b, H (ρr g c) (ρn g b) = H c b) :
    (BasedComplex.ofMatrix H).IsAction (ofMatrixAct H ρr ρn) := fun g i a b =>
  match i with
  | 0 => hH g a b
  | _ + 1 => rfl

end OfMatrix

/-! ### The balanced product -/

section Tensor

variable {D : BasedComplex} {actD : D.CellAction G} (B : D.IsAction actD)

/-- **The diagonal action on the cells of `C ⊗ D`** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1076): `g · (c, d) = (g c, g d)`. -/
def tensorAct (act : C.CellAction G) (actD : D.CellAction G) : (C.tensor D).CellAction G := fun k =>
  { toFun := fun g =>
      Equiv.sigmaCongrRight fun p => Equiv.prodCongr (act p.val.1 g) (actD p.val.2 g)
    map_one' := Equiv.ext fun c => by
      simp only [map_one]
      rfl
    map_mul' := fun g h => Equiv.ext fun c => by
      simp only [map_mul]
      rfl }

theorem tensorAct_apply (act : C.CellAction G) (actD : D.CellAction G) (k : ℕ) (g : G)
    (c : (C.tensor D).Cell k) :
    tensorAct act actD k g c = ⟨c.1, (act c.1.val.1 g c.2.1, actD c.1.val.2 g c.2.2)⟩ :=
  rfl

include A B in
theorem tensorBlock_act (g : G) (a b a' b' : ℕ) (x : C.Cell a) (y : D.Cell b)
    (x' : C.Cell a') (y' : D.Cell b') :
    BasedComplex.tensorBlock C D a b a' b' (act a g x, actD b g y)
        (act a' g x', actD b' g y') =
      BasedComplex.tensorBlock C D a b a' b' (x, y) (x', y') := by
  by_cases h1 : a' = a + 1 ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [BasedComplex.tensorBlock_succ_left]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
      A.d_act]
  · by_cases h2 : a' = a ∧ b' = b + 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [BasedComplex.tensorBlock_succ_right]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
        B.d_act]
    · rw [BasedComplex.tensorBlock_eq_zero C D h1 h2]
      rfl

/-- **The diagonal action on `C ⊗ D`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6,
L1076): `g · (c, d) = (g c, g d)`. With the right action `c ↦ c g` of the review written as the
left action `g ↦ (· g⁻¹)`, this is `g · (c, d) = (c g⁻¹, g d)`. -/
theorem tensor (A : C.IsAction act) (B : D.IsAction actD) :
    (C.tensor D).IsAction (tensorAct act actD) := by
  rintro g k ⟨⟨⟨a, b⟩, hab⟩, x, y⟩ ⟨⟨⟨a', b'⟩, hab'⟩, x', y'⟩
  exact A.tensorBlock_act B g a b a' b' x y x' y'

/-- **The balanced product** `C ⊗_G D` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L575–576, App. A.6, L1076–1078; arXiv:2012.09271, §III): the quotient of `C ⊗ D` by the diagonal
action of `G`. -/
noncomputable def balancedProduct : BasedComplex := (A.tensor B).quotient

/-- **The balanced product code** at degree `i + 1` (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.4, L575–576): the CSS code of `C ⊗_G D`, its qubits the orbits of the `(i + 1)`-cells.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/balanced_product> -/
noncomputable def balancedProductCSS (i : ℕ) : CSSCode ((A.balancedProduct B).Cell (i + 1)) :=
  (A.balancedProduct B).css i

end Tensor

/-! ### Symmetry of the balanced product -/

section Comm

/-- The exchange of the two factors of a tensor product, on the cells of degree `k`. -/
def tensorSwap (C D : BasedComplex) (k : ℕ) : (C.tensor D).Cell k ≃ (D.tensor C).Cell k where
  toFun c := ⟨⟨(c.1.val.2, c.1.val.1), Finset.mem_antidiagonal.2 (by
    have := Finset.mem_antidiagonal.1 c.1.property; omega)⟩, (c.2.2, c.2.1)⟩
  invFun c := ⟨⟨(c.1.val.2, c.1.val.1), Finset.mem_antidiagonal.2 (by
    have := Finset.mem_antidiagonal.1 c.1.property; omega)⟩, (c.2.2, c.2.1)⟩
  left_inv c := rfl
  right_inv c := rfl

theorem tensorBlock_swap (C D : BasedComplex) (a b a' b' : ℕ) (x : C.Cell a) (y : D.Cell b)
    (x' : C.Cell a') (y' : D.Cell b') :
    BasedComplex.tensorBlock D C b a b' a' (y, x) (y', x') =
      BasedComplex.tensorBlock C D a b a' b' (x, y) (x', y') := by
  by_cases h1 : a' = a + 1 ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [BasedComplex.tensorBlock_succ_left, BasedComplex.tensorBlock_succ_right]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
  · by_cases h2 : a' = a ∧ b' = b + 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [BasedComplex.tensorBlock_succ_left, BasedComplex.tensorBlock_succ_right]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
    · rw [BasedComplex.tensorBlock_eq_zero C D h1 h2,
        BasedComplex.tensorBlock_eq_zero D C (fun h => h2 ⟨h.2, h.1⟩)
          (fun h => h1 ⟨h.2, h.1⟩)]
      rfl

/-- The exchange of factors is a cellular isomorphism `C ⊗ D ≅ D ⊗ C`. -/
theorem isCellIso_tensorSwap (C D : BasedComplex) :
    (C.tensor D).IsCellIso (D.tensor C) (tensorSwap C D) := by
  rintro k ⟨⟨⟨a, b⟩, hab⟩, x, y⟩ ⟨⟨⟨a', b'⟩, hab'⟩, x', y'⟩
  exact tensorBlock_swap C D a b a' b' x y x' y'

variable {D : BasedComplex} {actD : D.CellAction G} (B : D.IsAction actD)

/-- The bijections between the cells of `C ⊗_G D` and of `D ⊗_G C`. -/
noncomputable def balancedProductSwap (k : ℕ) :
    (A.balancedProduct B).Cell k ≃ (B.balancedProduct A).Cell k :=
  (A.tensor B).quotientEquiv (B.tensor A) (tensorSwap C D) (fun _ _ _ => rfl) k

/-- **The balanced product is symmetric** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L611–612): `C ⊗_G D ≅ D ⊗_G C`. -/
theorem balancedProduct_comm :
    (A.balancedProduct B).IsCellIso (B.balancedProduct A) (A.balancedProductSwap B) :=
  (A.tensor B).isCellIso_quotientEquiv (B.tensor A) (isCellIso_tensorSwap C D) fun _ _ _ => rfl

/-- The CSS codes of `C ⊗_G D` and `D ⊗_G C` agree up to relabelling the qubits
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L611–612). -/
theorem css_balancedProduct_comm (i : ℕ) :
    B.balancedProductCSS A i =
      (A.balancedProductCSS B i).reindex (A.balancedProductSwap B (i + 1)) :=
  (A.balancedProduct_comm B).css_eq_reindex i

theorem betti_balancedProduct_comm (k : ℕ) :
    (A.balancedProduct B).betti k = (B.balancedProduct A).betti k :=
  (A.balancedProduct_comm B).betti_eq k

end Comm

end BasedComplex.IsAction
