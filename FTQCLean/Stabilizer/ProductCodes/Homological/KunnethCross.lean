/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.Homological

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

/-- The block `(a, b)` of degree `n = a + b` of a tensor product (a reducible form of
`Antidiag.mk`). -/
abbrev blk {n : ℕ} (a b : ℕ) (h : a + b = n) : Antidiag n :=
  ⟨(a, b), Finset.mem_antidiagonal.2 h⟩

/-- A cell of the tensor product `C ⊗ D` from a block `m` and cells `u`, `v` of the factors
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3, L974–975). -/
def tcell {n : ℕ} (m : Antidiag n) (u : C.Cell m.val.1) (v : D.Cell m.val.2) :
    (C.tensor D).Cell n :=
  ⟨m, (u, v)⟩

/-- Chains of `C ⊗ D` agree if they agree on every cell `tcell m u v`. -/
theorem tensor_funext {n : ℕ} {f g : (C.tensor D).Cell n → F2}
    (h : ∀ m u v, f (tcell m u v) = g (tcell m u v)) : f = g := by
  funext c
  obtain ⟨m, u, v⟩ := c
  exact h m u v

/-- The **cross product of chains** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): for `x : C_p`, `y : D_q` and `p + q = n`, the `n`-chain of `C ⊗ D` supported on
the block `C_p ⊗ D_q` with `(x × y)(u, v) = x(u) y(v)`. -/
def cross {n : ℕ} (p q : ℕ) (h : p + q = n) (x : C.Cell p → F2) (y : D.Cell q → F2) :
    (C.tensor D).Cell n → F2 := fun c =>
  Pi.single (M := fun m : Antidiag n => C.Cell m.val.1 × D.Cell m.val.2 → F2) (blk p q h)
    (fun uv => x uv.1 * y uv.2) c.1 c.2

/-- The cross product on its own block: `(x × y)(u, v) = x(u) y(v)` (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.3, L1002–1004). -/
theorem cross_apply_mk {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2) (y : D.Cell q → F2)
    (u : C.Cell (blk p q h).val.1) (v : D.Cell (blk p q h).val.2) :
    cross (D := D) p q h x y (tcell (blk p q h) u v) = x u * y v := by
  simp only [cross, tcell, Pi.single_eq_same]

/-- The cross product vanishes off its block (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
theorem cross_apply_of_ne {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2) (y : D.Cell q → F2)
    {m : Antidiag n} (hm : m ≠ blk p q h) (u : C.Cell m.val.1) (v : D.Cell m.val.2) :
    cross (D := D) p q h x y (tcell m u v) = 0 := by
  simp only [cross, tcell, Pi.single_eq_of_ne hm, Pi.zero_apply]

/-- Distinct degree pairs give distinct blocks. -/
theorem blk_ne_blk {n a b p q : ℕ} (hab : a + b = n) (hpq : p + q = n)
    (h : ¬(a = p ∧ b = q)) : blk a b hab ≠ blk p q hpq := fun e => h <| by
  have := congrArg Subtype.val e
  simp only [Prod.mk.injEq] at this
  exact this

/-- The cross product is additive in the first factor. -/
theorem cross_add_left {n p q : ℕ} (h : p + q = n) (x x' : C.Cell p → F2) (y : D.Cell q → F2) :
    cross (D := D) p q h (x + x') y = cross p q h x y + cross p q h x' y := by
  refine tensor_funext fun m u v => ?_
  by_cases hm : m = blk p q h
  · subst hm
    simp only [Pi.add_apply, cross_apply_mk]
    exact add_mul (x u) (x' u) (y v)
  · simp only [Pi.add_apply, cross_apply_of_ne h _ _ hm, add_zero]

/-- The cross product is additive in the second factor. -/
theorem cross_add_right {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2) (y y' : D.Cell q → F2) :
    cross (D := D) p q h x (y + y') = cross p q h x y + cross p q h x y' := by
  refine tensor_funext fun m u v => ?_
  by_cases hm : m = blk p q h
  · subst hm
    simp only [Pi.add_apply, cross_apply_mk]
    exact mul_add (x u) (y v) (y' v)
  · simp only [Pi.add_apply, cross_apply_of_ne h _ _ hm, add_zero]

/-- The cross product is homogeneous in the first factor. -/
theorem cross_smul_left {n p q : ℕ} (h : p + q = n) (c : F2) (x : C.Cell p → F2)
    (y : D.Cell q → F2) : cross (D := D) p q h (c • x) y = c • cross p q h x y := by
  refine tensor_funext fun m u v => ?_
  by_cases hm : m = blk p q h
  · subst hm
    simp only [Pi.smul_apply, cross_apply_mk, smul_eq_mul]
    exact mul_assoc c (x u) (y v)
  · simp only [Pi.smul_apply, cross_apply_of_ne h _ _ hm, smul_zero]

/-- The cross product is homogeneous in the second factor. -/
theorem cross_smul_right {n p q : ℕ} (h : p + q = n) (c : F2) (x : C.Cell p → F2)
    (y : D.Cell q → F2) : cross (D := D) p q h x (c • y) = c • cross p q h x y := by
  refine tensor_funext fun m u v => ?_
  by_cases hm : m = blk p q h
  · subst hm
    simp only [Pi.smul_apply, cross_apply_mk, smul_eq_mul]
    exact mul_left_comm (x u) c (y v)
  · simp only [Pi.smul_apply, cross_apply_of_ne h _ _ hm, smul_zero]

/-- The cross product as a bilinear map (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
def crossLin {n : ℕ} (p q : ℕ) (h : p + q = n) :
    (C.Cell p → F2) →ₗ[F2] (D.Cell q → F2) →ₗ[F2] ((C.tensor D).Cell n → F2) :=
  LinearMap.mk₂ F2 (cross p q h) (cross_add_left h) (cross_smul_left h) (cross_add_right h)
    (cross_smul_right h)

/-- The bilinear cross product evaluates to `cross` (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L1002–1004). -/
@[simp] theorem crossLin_apply {n p q : ℕ} (h : p + q = n) (x : C.Cell p → F2)
    (y : D.Cell q → F2) : crossLin (D := D) p q h x y = cross p q h x y :=
  rfl

/-- **The Leibniz rule, row by row** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L974–975, corrected as in E18): the row `(u, w)` of block `(a, b)` of `∂ v` for the tensor
product is `Σ_{u'} ∂^C(u, u') v(u', w) + Σ_{w'} ∂^D(w, w') v(u, w')`. -/
theorem tensor_d_mulVec_apply (n : ℕ) (v : (C.tensor D).Cell (n + 1) → F2) (m : Antidiag n)
    (u : C.Cell m.val.1) (w : D.Cell m.val.2) :
    ((C.tensor D).d n *ᵥ v) (tcell m u w) =
      (∑ u', C.d m.val.1 u u' *
          v (tcell (blk (m.val.1 + 1) m.val.2 (by have := m.add_eq; omega)) u' w)) +
        ∑ w', D.d m.val.2 w w' *
          v (tcell (blk m.val.1 (m.val.2 + 1) (by have := m.add_eq; omega)) u w') := by
  obtain ⟨⟨a, b⟩, hab⟩ := m
  have hab' : a + b = n := Finset.mem_antidiagonal.1 hab
  let m₁ : Antidiag (n + 1) := blk (a + 1) b (by omega)
  let m₂ : Antidiag (n + 1) := blk a (b + 1) (by omega)
  have hne : m₁ ≠ m₂ := blk_ne_blk _ _ (by omega)
  change ∑ c : (Σ m : Antidiag (n + 1), C.Cell m.val.1 × D.Cell m.val.2),
      tensorBlock C D a b c.1.val.1 c.1.val.2 (u, w) c.2 * v c = _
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
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    · refine Finset.sum_congr rfl fun w' _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
  · intro m' _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have h1 : ¬(m'.val.1 = a + 1 ∧ m'.val.2 = b) := fun h => hm.1 (Subtype.ext (Prod.ext h.1 h.2))
    have h2 : ¬(m'.val.1 = a ∧ m'.val.2 = b + 1) := fun h => hm.2 (Subtype.ext (Prod.ext h.1 h.2))
    refine Finset.sum_eq_zero fun x _ => ?_
    change tensorBlock C D a b m'.val.1 m'.val.2 (u, w) x * _ = 0
    rw [tensorBlock_eq_zero C D h1 h2, Matrix.zero_apply, zero_mul]

/-- **The cross product of cycles is a cycle** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L1002–1004). -/
theorem cross_mem_cycles {n p q : ℕ} (h : p + q = n) {x : C.Cell p → F2} {y : D.Cell q → F2}
    (hx : x ∈ C.cycles p) (hy : y ∈ D.cycles q) : cross p q h x y ∈ (C.tensor D).cycles n := by
  match n, h with
  | 0, _ => exact Submodule.mem_top
  | n + 1, h =>
    change (C.tensor D).d n *ᵥ cross p q h x y = 0
    refine tensor_funext fun m u w => ?_
    obtain ⟨⟨a, b⟩, hab⟩ := m
    have hab' : a + b = n := Finset.mem_antidiagonal.1 hab
    rw [tensor_d_mulVec_apply, Pi.zero_apply]
    have e1 : (∑ u', C.d a u u' * cross p q h x y
        (tcell (blk (a + 1) b (by omega)) u' w)) = 0 := by
      by_cases hc : a + 1 = p ∧ b = q
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [cross_apply_mk, ← mul_assoc, ← Finset.sum_mul]
        have : (C.d a *ᵥ x) u = 0 := by rw [show C.d a *ᵥ x = 0 from hx]; rfl
        simp only [mulVec, dotProduct] at this
        rw [this, zero_mul]
      · exact Finset.sum_eq_zero fun u' _ => by
          rw [cross_apply_of_ne h _ _ (blk_ne_blk _ _ hc), mul_zero]
    have e2 : (∑ w', D.d b w w' * cross p q h x y
        (tcell (blk a (b + 1) (by omega)) u w')) = 0 := by
      by_cases hc : a = p ∧ b + 1 = q
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [cross_apply_mk]
        have : (D.d b *ᵥ y) w = 0 := by rw [show D.d b *ᵥ y = 0 from hy]; rfl
        simp only [mulVec, dotProduct] at this
        calc (∑ w', D.d b w w' * (x u * y w')) = x u * ∑ w', D.d b w w' * y w' := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [this, mul_zero]
      · exact Finset.sum_eq_zero fun u' _ => by
          rw [cross_apply_of_ne h _ _ (blk_ne_blk _ _ hc), mul_zero]
    exact (congrArg₂ (· + ·) e1 e2).trans (add_zero 0)

/-- **Boundary times cycle is a boundary** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): `(∂y) × w = ∂(y × w)` when `∂w = 0`. -/
theorem cross_d_left {n p q : ℕ} (h : p + q = n) (y : C.Cell (p + 1) → F2) {w : D.Cell q → F2}
    (hw : w ∈ D.cycles q) :
    cross p q h (C.d p *ᵥ y) w = (C.tensor D).d n *ᵥ cross (p + 1) q (by omega) y w := by
  refine tensor_funext fun m u v => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := m
  have hab' : a + b = n := Finset.mem_antidiagonal.1 hab
  rw [tensor_d_mulVec_apply]
  have e2 : (∑ w', D.d b v w' * cross (n := n + 1) (p + 1) q (by omega) y w
      (tcell (blk a (b + 1) (by omega)) u w')) = 0 := by
    by_cases hc : a = p + 1 ∧ b + 1 = q
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [cross_apply_mk]
      have : (D.d b *ᵥ w) v = 0 := by rw [show D.d b *ᵥ w = 0 from hw]; rfl
      simp only [mulVec, dotProduct] at this
      calc (∑ w', D.d b v w' * (y u * w w')) = y u * ∑ w', D.d b v w' * w w' := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    · exact Finset.sum_eq_zero fun u' _ => by
        rw [cross_apply_of_ne _ _ _ (blk_ne_blk _ _ hc), mul_zero]
  rw [e2, add_zero]
  by_cases hc : a = p ∧ b = q
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [cross_apply_mk, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · rw [cross_apply_of_ne h _ _ (blk_ne_blk hab' h hc)]
    refine (Finset.sum_eq_zero fun u' _ => ?_).symm
    rw [cross_apply_of_ne _ _ _ (blk_ne_blk _ _ (by dsimp only; omega)), mul_zero]

/-- **Cycle times boundary is a boundary** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): `z × (∂y) = ∂(z × y)` when `∂z = 0`. -/
theorem cross_d_right {n p q : ℕ} (h : p + q = n) {z : C.Cell p → F2} (hz : z ∈ C.cycles p)
    (y : D.Cell (q + 1) → F2) :
    cross p q h z (D.d q *ᵥ y) = (C.tensor D).d n *ᵥ cross p (q + 1) (by omega) z y := by
  refine tensor_funext fun m u v => ?_
  obtain ⟨⟨a, b⟩, hab⟩ := m
  have hab' : a + b = n := Finset.mem_antidiagonal.1 hab
  rw [tensor_d_mulVec_apply]
  have e1 : (∑ u', C.d a u u' * cross (n := n + 1) p (q + 1) (by omega) z y
      (tcell (blk (a + 1) b (by omega)) u' v)) = 0 := by
    by_cases hc : a + 1 = p ∧ b = q + 1
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [cross_apply_mk, ← mul_assoc, ← Finset.sum_mul]
      have : (C.d a *ᵥ z) u = 0 := by rw [show C.d a *ᵥ z = 0 from hz]; rfl
      simp only [mulVec, dotProduct] at this
      rw [this, zero_mul]
    · exact Finset.sum_eq_zero fun u' _ => by
        rw [cross_apply_of_ne _ _ _ (blk_ne_blk _ _ hc), mul_zero]
  rw [e1, zero_add]
  by_cases hc : a = p ∧ b = q
  · obtain ⟨rfl, rfl⟩ := hc
    simp only [cross_apply_mk, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [cross_apply_of_ne h _ _ (blk_ne_blk hab' h hc)]
    refine (Finset.sum_eq_zero fun u' _ => ?_).symm
    rw [cross_apply_of_ne _ _ _ (blk_ne_blk _ _ (by dsimp only; omega)), mul_zero]

/-- A sum over the cells of `C ⊗ D`, block by block. -/
theorem sum_tensor {n : ℕ} (f : (C.tensor D).Cell n → F2) :
    ∑ c, f c = ∑ m : Antidiag n, ∑ u, ∑ v, f (tcell m u v) := by
  exact (Fintype.sum_sigma
    (fun c : (Σ m : Antidiag n, C.Cell m.val.1 × D.Cell m.val.2) => f c)).trans
    (Finset.sum_congr rfl fun m _ => Fintype.sum_prod_type _)

/-- **Cross products pair blockwise** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): `⟨f × g, x × y⟩ = ⟨f, x⟩ ⟨g, y⟩`. -/
theorem cross_dotProduct_cross {n p q : ℕ} (h : p + q = n) (f x : C.Cell p → F2)
    (g y : D.Cell q → F2) :
    cross (D := D) p q h f g ⬝ᵥ cross p q h x y = (f ⬝ᵥ x) * (g ⬝ᵥ y) := by
  rw [dotProduct, sum_tensor, Finset.sum_eq_single (blk p q h)]
  · simp only [cross_apply_mk, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro m _ hm
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
      rw [cross_apply_of_ne h _ _ hm, zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- **Cross products in different blocks are orthogonal** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.3, L1002–1004). -/
theorem cross_dotProduct_cross_of_ne {n p q p' q' : ℕ} (h : p + q = n) (h' : p' + q' = n)
    (hne : blk p q h ≠ blk p' q' h') (f : C.Cell p → F2) (g : D.Cell q → F2)
    (x : C.Cell p' → F2) (y : D.Cell q' → F2) :
    cross (D := D) p q h f g ⬝ᵥ cross p' q' h' x y = 0 := by
  rw [dotProduct, sum_tensor]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun u _ =>
    Finset.sum_eq_zero fun v _ => ?_
  by_cases hm : m = blk p q h
  · subst hm
    rw [cross_apply_of_ne h' _ _ hne, mul_zero]
  · rw [cross_apply_of_ne h _ _ hm, zero_mul]

/-- **The cross product of cocycles vanishes on boundaries** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.3, L1002–1004, the cohomology side of the Künneth formula): if `f`
and `g` vanish on the boundaries of `C` and `D`, then `f × g` vanishes on the boundaries of
`C ⊗ D`. -/
theorem cross_dotProduct_d {n p q : ℕ} (h : p + q = n) {f : C.Cell p → F2} {g : D.Cell q → F2}
    (hf : ∀ y, f ⬝ᵥ (C.d p *ᵥ y) = 0) (hg : ∀ y, g ⬝ᵥ (D.d q *ᵥ y) = 0)
    (Y : (C.tensor D).Cell (n + 1) → F2) :
    cross p q h f g ⬝ᵥ ((C.tensor D).d n *ᵥ Y) = 0 := by
  rw [dotProduct, sum_tensor, Finset.sum_eq_single (blk p q h)]
  · simp only [cross_apply_mk, tensor_d_mulVec_apply, mul_add, Finset.sum_add_distrib]
    set Yv : D.Cell q → C.Cell (p + 1) → F2 := fun v u' =>
      Y (tcell (blk (p + 1) q (by omega)) u' v) with hYv
    set Yu : C.Cell p → D.Cell (q + 1) → F2 := fun u v' =>
      Y (tcell (blk p (q + 1) (by omega)) u v') with hYu
    have e1 : (∑ u : C.Cell p, ∑ v : D.Cell q,
        f u * g v * ∑ u', C.d p u u' * Y (tcell (blk (p + 1) q (by omega)) u' v)) =
        ∑ v, g v * (f ⬝ᵥ (C.d p *ᵥ Yv v)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [dotProduct, mulVec, Finset.mul_sum, hYv]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : (∑ u : C.Cell p, ∑ v : D.Cell q,
        f u * g v * ∑ v', D.d q v v' * Y (tcell (blk p (q + 1) (by omega)) u v')) =
        ∑ u, f u * (g ⬝ᵥ (D.d q *ᵥ Yu u)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [dotProduct, mulVec, Finset.mul_sum, hYu]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, e2]
    simp only [hf, hg, mul_zero, Finset.sum_const_zero, add_zero]
  · intro m _ hm
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
      rw [cross_apply_of_ne h _ _ hm, zero_mul]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

end BasedComplex
