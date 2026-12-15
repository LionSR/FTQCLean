/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Homological

/-!
# Double complexes over `𝔽₂` and their total complexes

Breuckmann and Eberhardt (arXiv:2103.06309v2, App. A.2–A.3, main.tex L925–976) define a double
complex `E` as an array of spaces `E_{p,q}` with vertical maps `∂^v : E_{p,q} → E_{p,q−1}` and
horizontal maps `∂^h : E_{p,q} → E_{p−1,q}` such that `(∂^v)² = (∂^h)² = 0` and
`∂^v ∂^h = ∂^h ∂^v`; its total complex has `Tot(E)_n = ⊕_{p+q=n} E_{p,q}`, with boundary the
sum of all the maps from one diagonal to the next. The tensor product of two complexes is the
total complex of the tensor product double complex `C ⊠ D`, `(C ⊠ D)_{p,q} = C_p ⊗ D_q`.

Here a double complex is based: each `E_{p,q}` has a finite basis `Cell p q`, and the maps are
matrices. Over `𝔽₂` commuting and anticommuting squares are the same, so no signs occur. The
total complex is a `BasedComplex`, and `Tot(C ⊠ D)` has the same cells and the same boundary
matrices as `BasedComplex.tensor C D`.

**Local fix (E18):** the review writes `(C ⊠ D)_{p,q} = C_p ⊗ C_q`, `∂^v = ∂^C ⊗ id` and
`∂^h = id ⊗ ∂^D`. With its own convention `∂^v : E_{p,q} → E_{p,q−1}` (L929) the correct
formulas are `C_p ⊗ D_q`, `∂^v = id ⊗ ∂^D`, `∂^h = ∂^C ⊗ id`; this is `DoubleComplex.boxTensor`.
Recorded in `docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

## Main definitions

* `DoubleComplex`: a based double complex over `𝔽₂`.
* `DoubleComplex.tot`: its total complex.
* `DoubleComplex.boxTensor C D`: the tensor product double complex `C ⊠ D`.

## Main statements

* `DoubleComplex.tot_boxTensor_d`: the boundary matrices of `Tot(C ⊠ D)` are those of
  `C ⊗ D`.
* `DoubleComplex.totBoxTensorEquiv`: `Tot(C ⊠ D) ≅ C ⊗ D` as based complexes.
* `DoubleComplex.betti_tot_boxTensor`: the Künneth formula for `Tot(C ⊠ D)`.
-/

open Finset Matrix
open scoped Kronecker

/-- A **based double complex** over `𝔽₂` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.2,
L926–934): finite bases `Cell p q` of the spaces `E_{p,q}`, horizontal boundary matrices
`dh p q : E_{p+1,q} → E_{p,q}` and vertical boundary matrices `dv p q : E_{p,q+1} → E_{p,q}`,
each squaring to zero, commuting with each other. -/
structure DoubleComplex where
  /-- The finite basis of `E_{p,q}`. -/
  Cell : ℕ → ℕ → Type
  /-- Finiteness of the bases. -/
  [fin : ∀ p q, Fintype (Cell p q)]
  /-- Decidable equality on the bases. -/
  [dec : ∀ p q, DecidableEq (Cell p q)]
  /-- The horizontal boundary `∂^h : E_{p+1,q} → E_{p,q}`. -/
  dh : (p q : ℕ) → Matrix (Cell p q) (Cell (p + 1) q) F2
  /-- The vertical boundary `∂^v : E_{p,q+1} → E_{p,q}`. -/
  dv : (p q : ℕ) → Matrix (Cell p q) (Cell p (q + 1)) F2
  /-- `(∂^h)² = 0`. -/
  sq_h : ∀ p q, dh p q * dh (p + 1) q = 0
  /-- `(∂^v)² = 0`. -/
  sq_v : ∀ p q, dv p q * dv p (q + 1) = 0
  /-- `∂^h ∂^v = ∂^v ∂^h`. -/
  comm : ∀ p q, dh p q * dv (p + 1) q = dv p q * dh p (q + 1)

attribute [instance] DoubleComplex.fin DoubleComplex.dec

namespace DoubleComplex

variable (E : DoubleComplex)

/-- The `(a, b) ← (a', b')` block of the boundary of the total complex: `∂^h` from
`(a + 1, b)`, `∂^v` from `(a, b + 1)`, and zero otherwise. -/
def totBlock (a b a' b' : ℕ) : Matrix (E.Cell a b) (E.Cell a' b') F2 :=
  if h1 : a' = a + 1 ∧ b' = b then
    Matrix.of fun x y => E.dh a b x (cast (by rw [h1.1, h1.2]) y)
  else if h2 : a' = a ∧ b' = b + 1 then
    Matrix.of fun x y => E.dv a b x (cast (by rw [h2.1, h2.2]) y)
  else
    0

@[simp]
theorem totBlock_succ_left (a b : ℕ) : E.totBlock a b (a + 1) b = E.dh a b := by
  ext x y
  simp [totBlock]

@[simp]
theorem totBlock_succ_right (a b : ℕ) : E.totBlock a b a (b + 1) = E.dv a b := by
  ext x y
  simp [totBlock]

theorem totBlock_eq_zero {a b a' b' : ℕ} (h1 : ¬(a' = a + 1 ∧ b' = b))
    (h2 : ¬(a' = a ∧ b' = b + 1)) : E.totBlock a b a' b' = 0 := by
  simp [totBlock, h1, h2]

/-- **The total complex** `Tot(E)` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.2,
L948–953): its `n`-cells are the cells of `E_{p,q}` with `p + q = n`, and its boundary is the
sum of the horizontal and vertical boundaries. -/
def tot : BasedComplex where
  Cell k := Σ p : Antidiag k, E.Cell p.val.1 p.val.2
  d k := Matrix.of fun row col =>
    E.totBlock row.1.val.1 row.1.val.2 col.1.val.1 col.1.val.2 row.2 col.2
  sq k := by
    ext ⟨⟨⟨a, b⟩, hab⟩, p⟩ ⟨⟨⟨a₂, b₂⟩, hab₂⟩, q⟩
    have hab' : a + b = k := Finset.mem_antidiagonal.1 hab
    have hab₂' : a₂ + b₂ = k + 2 := Finset.mem_antidiagonal.1 hab₂
    have hmul :
        ((Matrix.of fun (r : Σ u : Antidiag k, E.Cell u.val.1 u.val.2)
            (c : Σ v : Antidiag (k + 1), E.Cell v.val.1 v.val.2) =>
            E.totBlock r.1.val.1 r.1.val.2 c.1.val.1 c.1.val.2 r.2 c.2) *
         (Matrix.of fun (r : Σ v : Antidiag (k + 1), E.Cell v.val.1 v.val.2)
            (c : Σ w : Antidiag (k + 2), E.Cell w.val.1 w.val.2) =>
            E.totBlock r.1.val.1 r.1.val.2 c.1.val.1 c.1.val.2 r.2 c.2))
          ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a₂, b₂), hab₂⟩, q⟩ =
        ∑ m : Antidiag (k + 1),
          (E.totBlock a b m.val.1 m.val.2 * E.totBlock m.val.1 m.val.2 a₂ b₂) p q := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
    rw [hmul, Matrix.zero_apply]
    by_cases hLL : a₂ = a + 2 ∧ b₂ = b
    · obtain ⟨h₁, h₂⟩ := hLL
      subst a₂ b₂
      let m₀ : Antidiag (k + 1) := Antidiag.mk (a + 1) b (by omega)
      rw [Finset.sum_eq_single m₀]
      · change (E.totBlock a b (a + 1) b * E.totBlock (a + 1) b (a + 1 + 1) b) p q = 0
        rw [totBlock_succ_left, totBlock_succ_left, E.sq_h, Matrix.zero_apply]
      · intro m _ hm
        have hneq : m.val ≠ (a + 1, b) := fun heq => hm (Subtype.ext heq)
        have hzero : E.totBlock a b m.val.1 m.val.2 = 0 ∨
            E.totBlock m.val.1 m.val.2 (a + 2) b = 0 := by
          by_cases h1 : m.val.1 = a + 1 ∧ m.val.2 = b
          · exact absurd (Prod.ext h1.1 h1.2) hneq
          · by_cases h2 : m.val.1 = a ∧ m.val.2 = b + 1
            · right
              exact E.totBlock_eq_zero (by omega) (by omega)
            · left
              exact E.totBlock_eq_zero h1 h2
        rcases hzero with h | h <;> simp [h]
      · intro h; exact absurd (Finset.mem_univ m₀) h
    · by_cases hRR : a₂ = a ∧ b₂ = b + 2
      · obtain ⟨h₁, h₂⟩ := hRR
        subst a₂ b₂
        let m₀ : Antidiag (k + 1) := Antidiag.mk a (b + 1) (by omega)
        rw [Finset.sum_eq_single m₀]
        · change (E.totBlock a b a (b + 1) * E.totBlock a (b + 1) a (b + 1 + 1)) p q = 0
          rw [totBlock_succ_right, totBlock_succ_right, E.sq_v, Matrix.zero_apply]
        · intro m _ hm
          have hneq : m.val ≠ (a, b + 1) := fun heq => hm (Subtype.ext heq)
          have hzero : E.totBlock a b m.val.1 m.val.2 = 0 ∨
              E.totBlock m.val.1 m.val.2 a (b + 2) = 0 := by
            by_cases h2 : m.val.1 = a ∧ m.val.2 = b + 1
            · exact absurd (Prod.ext h2.1 h2.2) hneq
            · by_cases h1 : m.val.1 = a + 1 ∧ m.val.2 = b
              · right
                exact E.totBlock_eq_zero (by omega) (by omega)
              · left
                exact E.totBlock_eq_zero h1 h2
          rcases hzero with h | h <;> simp [h]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      · by_cases hLR : a₂ = a + 1 ∧ b₂ = b + 1
        · obtain ⟨rfl, rfl⟩ := hLR
          let m₁ : Antidiag (k + 1) := Antidiag.mk (a + 1) b (by omega)
          let m₂ : Antidiag (k + 1) := Antidiag.mk a (b + 1) (by omega)
          have hne : m₁ ≠ m₂ := fun h => by
            have := congrArg (fun x : Antidiag (k + 1) => x.val.1) h
            dsimp [m₁, m₂, Antidiag.mk] at this
            omega
          rw [← Finset.sum_subset (Finset.subset_univ ({m₁, m₂} : Finset (Antidiag (k + 1))))]
          · rw [Finset.sum_pair hne]
            change (E.totBlock a b (a + 1) b * E.totBlock (a + 1) b (a + 1) (b + 1)) p q +
              (E.totBlock a b a (b + 1) * E.totBlock a (b + 1) (a + 1) (b + 1)) p q = 0
            rw [totBlock_succ_left, totBlock_succ_right, totBlock_succ_right,
              totBlock_succ_left, E.comm, F2.add_self]
          · intro m _ hm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            have h1 : ¬(m.val.1 = a + 1 ∧ m.val.2 = b) := fun h =>
              hm.1 (Subtype.ext (Prod.ext h.1 h.2))
            have h2 : ¬(m.val.1 = a ∧ m.val.2 = b + 1) := fun h =>
              hm.2 (Subtype.ext (Prod.ext h.1 h.2))
            rw [E.totBlock_eq_zero h1 h2, Matrix.zero_mul, Matrix.zero_apply]
        · refine Finset.sum_eq_zero fun m _ => ?_
          have hzero : E.totBlock a b m.val.1 m.val.2 = 0 ∨
              E.totBlock m.val.1 m.val.2 a₂ b₂ = 0 := by
            by_cases h1 : m.val.1 = a + 1 ∧ m.val.2 = b
            · right
              exact E.totBlock_eq_zero (fun h => hLL ⟨by omega, by omega⟩)
                (fun h => hLR ⟨by omega, by omega⟩)
            · by_cases h2 : m.val.1 = a ∧ m.val.2 = b + 1
              · right
                exact E.totBlock_eq_zero (fun h => hLR ⟨by omega, by omega⟩)
                  (fun h => hRR ⟨by omega, by omega⟩)
              · left
                exact E.totBlock_eq_zero h1 h2
          rcases hzero with h | h <;> simp [h]

/-- The cells of `Tot(E)` in degree `k`: `|Tot(E)_k| = Σ_{p+q=k} |E_{p,q}|`. -/
theorem card_cell_tot (k : ℕ) :
    Fintype.card (E.tot.Cell k) =
      ∑ p ∈ Finset.antidiagonal k, Fintype.card (E.Cell p.1 p.2) := by
  change Fintype.card (Σ p : Antidiag k, E.Cell p.val.1 p.val.2) = _
  rw [Fintype.card_sigma]
  exact Finset.sum_coe_sort (Finset.antidiagonal k) (fun p => Fintype.card (E.Cell p.1 p.2))

/-! ### The tensor product double complex -/

/-- **The tensor product double complex** `C ⊠ D` (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L971–976): `(C ⊠ D)_{p,q} = C_p ⊗ D_q`, with horizontal boundary `∂^C ⊗ id` and
vertical boundary `id ⊗ ∂^D` (Kronecker products of the boundary matrices).

**Local fix (E18):** the review prints `C_p ⊗ C_q`, `∂^v = ∂^C ⊗ id` and `∂^h = id ⊗ ∂^D`,
inconsistent with `∂^v : E_{p,q} → E_{p,q−1}`
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
def boxTensor (C D : BasedComplex) : DoubleComplex where
  Cell p q := C.Cell p × D.Cell q
  dh p q := C.d p ⊗ₖ (1 : Matrix (D.Cell q) (D.Cell q) F2)
  dv p q := (1 : Matrix (C.Cell p) (C.Cell p) F2) ⊗ₖ D.d q
  sq_h p q := by rw [← Matrix.mul_kronecker_mul, C.sq, Matrix.one_mul, Matrix.zero_kronecker]
  sq_v p q := by rw [← Matrix.mul_kronecker_mul, D.sq, Matrix.one_mul, Matrix.kronecker_zero]
  comm p q := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]

/-- **`C ⊗ D = Tot(C ⊠ D)`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3, L976): the
total complex of the tensor product double complex has the cells and the boundary matrices of
the tensor product `BasedComplex.tensor C D`. -/
theorem tot_boxTensor_d (C D : BasedComplex) (k : ℕ) :
    (boxTensor C D).tot.d k = (C.tensor D).d k := by
  ext ⟨⟨⟨a, b⟩, hab⟩, p⟩ ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  change (boxTensor C D).totBlock a b a' b' p q = BasedComplex.tensorBlock C D a b a' b' p q
  by_cases h1 : a' = a + 1 ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [totBlock_succ_left, BasedComplex.tensorBlock_succ_left]
    rfl
  · by_cases h2 : a' = a ∧ b' = b + 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [totBlock_succ_right, BasedComplex.tensorBlock_succ_right]
      rfl
    · rw [totBlock_eq_zero _ h1 h2, BasedComplex.tensorBlock_eq_zero C D h1 h2]
      rfl

/-- **`Tot(C ⊠ D) ≅ C ⊗ D`** as based complexes (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L976): the identity matrices form a chain equivalence. -/
def totBoxTensorEquiv (C D : BasedComplex) :
    BasedComplex.ChainEquiv (boxTensor C D).tot (C.tensor D) where
  toMat n := (1 : Matrix ((C.tensor D).Cell n) ((C.tensor D).Cell n) F2)
  invMat n := (1 : Matrix ((C.tensor D).Cell n) ((C.tensor D).Cell n) F2)
  left_inv n := Matrix.one_mul (1 : Matrix ((C.tensor D).Cell n) ((C.tensor D).Cell n) F2)
  right_inv n := Matrix.one_mul (1 : Matrix ((C.tensor D).Cell n) ((C.tensor D).Cell n) F2)
  comm n := by
    refine (Matrix.one_mul _).trans ((tot_boxTensor_d C D n).trans ?_)
    exact (Matrix.mul_one _).symm

/-- **Künneth formula for `Tot(C ⊠ D)`** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L1002–1004): `dim H_k(Tot(C ⊠ D)) = Σ_{p+q=k} dim H_p(C) · dim H_q(D)`. -/
theorem betti_tot_boxTensor (C D : BasedComplex) (k : ℕ) :
    (boxTensor C D).tot.betti k =
      ∑ p ∈ Finset.antidiagonal k, C.betti p.1 * D.betti p.2 := by
  rw [(totBoxTensorEquiv C D).betti_eq k, BasedComplex.betti_tensor_eq]

end DoubleComplex
