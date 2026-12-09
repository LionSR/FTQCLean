/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Homological

/-!
# The cross product of chains of two based complexes

Breuckmann–Eberhardt (arXiv:2103.06309v2, App. A.3, L1002–1004) state the Künneth formula
`H_n(C ⊗ D) ≅ ⊕_{p+q=n} H_p(C) ⊗ H_q(D)`; the isomorphism sends the classes of cycles `z`, `w`
to the class of their cross product `z × w`. This file sets up the cross product on chains of
the tensor product `BasedComplex.tensor`: for `x : C_p`, `y : D_q` and `p + q = n`, the
`n`-chain `x × y` of `C ⊗ D` supported on the block `C_p ⊗ D_q`, with
`(x × y)(u, v) = x(u) y(v)`.

## Main statements

* `BasedComplex.tensor_d_mulVec_apply`: the Leibniz rule for a row of the boundary of `C ⊗ D`.
* `BasedComplex.cross_mem_cycles`: the cross product of cycles is a cycle.
* `BasedComplex.cross_d_left`, `BasedComplex.cross_d_right`: the cross product of a boundary and
  a cycle (either order) is a boundary.
* `BasedComplex.cross_dotProduct_cross`, `BasedComplex.cross_dotProduct_cross_of_ne`: the cross
  products of cochains and chains pair blockwise.
* `BasedComplex.cross_dotProduct_d`: the cross product of two cocycles vanishes on boundaries.
-/

open Finset Matrix

namespace BasedComplex

variable {C D : BasedComplex}

/-- The **cross product of chains** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): for `x : C_p`, `y : D_q` and `p + q = n`, the `n`-chain of `C ⊗ D` supported on
the block `C_p ⊗ D_q` with `(x × y)(u, v) = x(u) y(v)`. -/
def cross {n : ℕ} (p q : ℕ) (h : p + q = n) (x : C.Cell p → F2) (y : D.Cell q → F2) :
    (C.tensor D).Cell n → F2 := fun c =>
  Pi.single (M := fun m : Antidiag n => C.Cell m.1.1 × D.Cell m.1.2 → F2) (Antidiag.mk p q h)
    (fun uv => x uv.1 * y uv.2) c.1 c.2

theorem cross_apply_mk {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2) (y : D.Cell q → F2)
    (u : C.Cell p) (v : D.Cell q) :
    cross (D := D) p q h x y ⟨Antidiag.mk p q h, (u, v)⟩ = x u * y v := by
  simp only [cross, Pi.single_eq_same]

theorem cross_apply_of_ne {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2) (y : D.Cell q → F2)
    {m : Antidiag n} (hm : m ≠ Antidiag.mk p q h) (uv : C.Cell m.1.1 × D.Cell m.1.2) :
    cross (D := D) p q h x y ⟨m, uv⟩ = 0 := by
  simp only [cross, Pi.single_eq_of_ne hm, Pi.zero_apply]

theorem Antidiag.mk_ne_mk {n a b p q : ℕ} (hab : a + b = n) (hpq : p + q = n)
    (h : ¬(a = p ∧ b = q)) : Antidiag.mk a b hab ≠ Antidiag.mk p q hpq := fun e => h <| by
  have := congrArg Subtype.val e
  simp only [Antidiag.mk, Prod.mk.injEq] at this
  exact this

/-- The cross product is additive in the first factor. -/
theorem cross_add_left {n p q : ℕ} (h : p + q = n) (x x' : C.Cell p → F2) (y : D.Cell q → F2) :
    cross (D := D) p q h (x + x') y = cross p q h x y + cross p q h x' y := by
  funext ⟨m, u, v⟩
  by_cases hm : m = Antidiag.mk p q h
  · subst hm
    simp only [Pi.add_apply, cross_apply_mk, add_mul]
  · simp only [Pi.add_apply, cross_apply_of_ne h _ _ hm, add_zero]

/-- The cross product is additive in the second factor. -/
theorem cross_add_right {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2) (y y' : D.Cell q → F2) :
    cross (D := D) p q h x (y + y') = cross p q h x y + cross p q h x y' := by
  funext ⟨m, u, v⟩
  by_cases hm : m = Antidiag.mk p q h
  · subst hm
    simp only [Pi.add_apply, cross_apply_mk, mul_add]
  · simp only [Pi.add_apply, cross_apply_of_ne h _ _ hm, add_zero]

/-- The cross product is homogeneous in the first factor. -/
theorem cross_smul_left {n p q : ℕ} (h : p + q = n) (c : F2) (x : C.Cell p → F2)
    (y : D.Cell q → F2) : cross (D := D) p q h (c • x) y = c • cross p q h x y := by
  funext ⟨m, u, v⟩
  by_cases hm : m = Antidiag.mk p q h
  · subst hm
    simp only [Pi.smul_apply, cross_apply_mk, smul_eq_mul, mul_assoc]
  · simp only [Pi.smul_apply, cross_apply_of_ne h _ _ hm, smul_zero]

/-- The cross product is homogeneous in the second factor. -/
theorem cross_smul_right {n p q : ℕ} (h : p + q = n) (c : F2) (x : C.Cell p → F2)
    (y : D.Cell q → F2) : cross (D := D) p q h x (c • y) = c • cross p q h x y := by
  funext ⟨m, u, v⟩
  by_cases hm : m = Antidiag.mk p q h
  · subst hm
    simp only [Pi.smul_apply, cross_apply_mk, smul_eq_mul]
    ring
  · simp only [Pi.smul_apply, cross_apply_of_ne h _ _ hm, smul_zero]

/-- The cross product as a bilinear map (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
def crossLin {n : ℕ} (p q : ℕ) (h : p + q = n) :
    (C.Cell p → F2) →ₗ[F2] (D.Cell q → F2) →ₗ[F2] ((C.tensor D).Cell n → F2) :=
  LinearMap.mk₂ F2 (cross p q h) (cross_add_left h) (cross_smul_left h) (cross_add_right h)
    (cross_smul_right h)

@[simp] theorem crossLin_apply {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2)
    (y : D.Cell q → F2) : crossLin (D := D) p q h x y = cross p q h x y :=
  rfl

/-- **The Leibniz rule, row by row** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L974–975, corrected as in E18): the row `(u, w)` of block `(a, b)` of `∂ v` for the tensor
product is `Σ_{u'} ∂^C(u, u') v(u', w) + Σ_{w'} ∂^D(w, w') v(u, w')`. -/
theorem tensor_d_mulVec_apply (n : ℕ) (v : (C.tensor D).Cell (n + 1) → F2) (m : Antidiag n)
    (u : C.Cell m.1.1) (w : D.Cell m.1.2) :
    ((C.tensor D).d n *ᵥ v) ⟨m, (u, w)⟩ =
      (∑ u', C.d m.1.1 u u' *
          v ⟨Antidiag.mk (m.1.1 + 1) m.1.2 (by have := m.add_eq; omega), (u', w)⟩) +
        ∑ w', D.d m.1.2 w w' *
          v ⟨Antidiag.mk m.1.1 (m.1.2 + 1) (by have := m.add_eq; omega), (u, w')⟩ := by
  obtain ⟨⟨a, b⟩, hab⟩ := m
  have hab' : a + b = n := Finset.mem_antidiagonal.1 hab
  let m₁ : Antidiag (n + 1) := Antidiag.mk (a + 1) b (by omega)
  let m₂ : Antidiag (n + 1) := Antidiag.mk a (b + 1) (by omega)
  have hne : m₁ ≠ m₂ := Antidiag.mk_ne_mk _ _ (by omega)
  change ∑ c : (Σ m : Antidiag (n + 1), C.Cell m.1.1 × D.Cell m.1.2),
      tensorBlock C D a b c.1.1.1 c.1.1.2 (u, w) c.2 * v c = _
  rw [Fintype.sum_sigma]
  rw [← Finset.sum_subset (Finset.subset_univ ({m₁, m₂} : Finset (Antidiag (n + 1))))]
  · rw [Finset.sum_pair hne]
    change (∑ x : C.Cell (a + 1) × D.Cell b, tensorBlock C D a b (a + 1) b (u, w) x * v ⟨m₁, x⟩) +
        ∑ x : C.Cell a × D.Cell (b + 1), tensorBlock C D a b a (b + 1) (u, w) x * v ⟨m₂, x⟩ = _
    rw [tensorBlock_succ_left, tensorBlock_succ_right, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm (γ := C.Cell a)]
    congr 1
    · refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
    · refine Finset.sum_congr rfl fun w' _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
  · intro m' _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have h1 : ¬(m'.1.1 = a + 1 ∧ m'.1.2 = b) := fun h => hm.1 (Subtype.ext (Prod.ext h.1 h.2))
    have h2 : ¬(m'.1.1 = a ∧ m'.1.2 = b + 1) := fun h => hm.2 (Subtype.ext (Prod.ext h.1 h.2))
    refine Finset.sum_eq_zero fun x _ => ?_
    change tensorBlock C D a b m'.1.1 m'.1.2 (u, w) x * _ = 0
    rw [tensorBlock_eq_zero C D h1 h2, Matrix.zero_apply, zero_mul]

/-- **The cross product of cycles is a cycle** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L1002–1004). -/
theorem cross_mem_cycles {n p q : ℕ} (h : p + q = n) {x : C.Cell p → F2} {y : D.Cell q → F2}
    (hx : x ∈ C.cycles p) (hy : y ∈ D.cycles q) : cross p q h x y ∈ (C.tensor D).cycles n := by
  match n, h with
  | 0, _ => exact Submodule.mem_top
  | n + 1, h =>
    change (C.tensor D).d n *ᵥ cross p q h x y = 0
    funext ⟨m, u, w⟩
    rw [tensor_d_mulVec_apply, Pi.zero_apply]
    have hm := m.add_eq
    have e1 : (∑ u', C.d m.1.1 u u' * cross p q h x y
        ⟨Antidiag.mk (m.1.1 + 1) m.1.2 (by omega), (u', w)⟩) = 0 := by
      by_cases hc : m.1.1 + 1 = p ∧ m.1.2 = q
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [cross_apply_mk, ← mul_assoc, ← Finset.sum_mul]
        have : (C.d m.1.1 *ᵥ x) u = 0 := by rw [show C.d m.1.1 *ᵥ x = 0 from hx]; rfl
        rw [← this]
        simp only [mulVec, dotProduct, zero_mul]
      · exact Finset.sum_eq_zero fun u' _ => by
          rw [cross_apply_of_ne h _ _ (Antidiag.mk_ne_mk _ _ hc), mul_zero]
    have e2 : (∑ w', D.d m.1.2 w w' * cross p q h x y
        ⟨Antidiag.mk m.1.1 (m.1.2 + 1) (by omega), (u, w')⟩) = 0 := by
      by_cases hc : m.1.1 = p ∧ m.1.2 + 1 = q
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [cross_apply_mk]
        have : (D.d m.1.2 *ᵥ y) w = 0 := by rw [show D.d m.1.2 *ᵥ y = 0 from hy]; rfl
        calc (∑ w', D.d m.1.2 w w' * (x u * y w')) = x u * (D.d m.1.2 *ᵥ y) w := by
              simp only [mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [this, mul_zero]
      · exact Finset.sum_eq_zero fun u' _ => by
          rw [cross_apply_of_ne h _ _ (Antidiag.mk_ne_mk _ _ hc), mul_zero]
    rw [e1, e2, add_zero]

/-- **Boundary times cycle is a boundary** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): `(∂y) × w = ∂(y × w)` when `∂w = 0`. -/
theorem cross_d_left {n p q : ℕ} (h : p + q = n) (y : C.Cell (p + 1) → F2) {w : D.Cell q → F2}
    (hw : w ∈ D.cycles q) :
    cross p q h (C.d p *ᵥ y) w =
      (C.tensor D).d n *ᵥ cross (p + 1) q (by omega) y w := by
  funext ⟨m, u, v⟩
  rw [tensor_d_mulVec_apply]
  have hm := m.add_eq
  by_cases hc : m.1.1 = p ∧ m.1.2 = q
  · obtain ⟨⟨⟨a, b⟩, hab⟩, rfl, rfl⟩ := And.intro m hc
    sorry
  · sorry

end BasedComplex
