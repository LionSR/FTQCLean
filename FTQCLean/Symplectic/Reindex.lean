/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Symplectic.Weight
import Mathlib.LinearAlgebra.Pi

/-!
# Symplectic spaces over sums and products of sets of sites

The symplectic space on the sites `κ` is pulled back along any map of sites `f : κ → ι`
(`Symp.comap`). This gives the relabelling of sites along an equivalence (`Symp.reindex`), the two
components of a vector on a disjoint union `ι ⊕ κ` of registers (`Symp.fst`, `Symp.snd`) with
their inverse `Symp.sumElim`, and the blocks of a vector on `κ × ι` (`Symp.block`), the register
made of the blocks `ι` labelled by `κ`. The symplectic form and the weight are additive over
registers and over blocks.

Source: Gottesman, Section 3.1 (tensor products of Pauli operators), Section 9.1 (concatenated
codes: blocks of blocks), Section 8.1.

## Main definitions

* `Symp.comap`, `Symp.reindex`.
* `Symp.sumElim`, `Symp.fst`, `Symp.snd`, `Symp.sumEquiv`.
* `Symp.block`.
* `Symp.supportedEquiv`: vectors supported on `S` are the vectors on the sites of `S`.

## Main statements

* `Symp.form_reindex`, `Symp.weight_reindex`.
* `Symp.form_sumElim`, `Symp.weight_sumElim`.
* `Symp.form_eq_sum_block`, `Symp.weight_eq_sum_block`.
* `Symp.finrank_supported`.
-/

open Matrix

namespace Symp

variable {ι κ K : Type*}

section Comap

variable [Semiring K]

/-- Pull a symplectic vector back along a map of sites. -/
def comap (f : κ → ι) : Symp ι K →ₗ[K] Symp κ K := LinearMap.funLeft K K (Sum.map f f)

@[simp] theorem comap_apply_inl (f : κ → ι) (v : Symp ι K) (j : κ) :
    comap f v (Sum.inl j) = v (Sum.inl (f j)) := rfl

@[simp] theorem comap_apply_inr (f : κ → ι) (v : Symp ι K) (j : κ) :
    comap f v (Sum.inr j) = v (Sum.inr (f j)) := rfl

@[simp] theorem comap_mk (f : κ → ι) (a b : ι → K) : comap f (mk a b) = mk (a ∘ f) (b ∘ f) := by
  apply ext_xz <;> rfl

/-- Relabel the sites of the symplectic space along an equivalence. -/
def reindex (e : ι ≃ κ) : Symp ι K ≃ₗ[K] Symp κ K where
  toLinearMap := comap e.symm
  invFun := comap e
  left_inv v := by funext j; cases j <;> simp
  right_inv v := by funext j; cases j <;> simp

@[simp] theorem reindex_apply_inl (e : ι ≃ κ) (v : Symp ι K) (j : κ) :
    reindex e v (Sum.inl j) = v (Sum.inl (e.symm j)) := rfl

@[simp] theorem reindex_apply_inr (e : ι ≃ κ) (v : Symp ι K) (j : κ) :
    reindex e v (Sum.inr j) = v (Sum.inr (e.symm j)) := rfl

@[simp] theorem reindex_symm (e : ι ≃ κ) :
    (reindex e : Symp ι K ≃ₗ[K] Symp κ K).symm = reindex e.symm := rfl

@[simp] theorem reindex_mk (e : ι ≃ κ) (a b : ι → K) :
    reindex e (mk a b) = mk (a ∘ e.symm) (b ∘ e.symm) :=
  comap_mk _ _ _

/-! ### Two registers side by side -/

/-- The symplectic vector on the register `ι ⊕ κ` with components `v` and `w`. -/
def sumElim (v : Symp ι K) (w : Symp κ K) : Symp (ι ⊕ κ) K :=
  mk (Sum.elim (x v) (x w)) (Sum.elim (z v) (z w))

/-- The component of a symplectic vector on the first of two registers. -/
def fst : Symp (ι ⊕ κ) K →ₗ[K] Symp ι K := comap Sum.inl

/-- The component of a symplectic vector on the second of two registers. -/
def snd : Symp (ι ⊕ κ) K →ₗ[K] Symp κ K := comap Sum.inr

@[simp] theorem fst_sumElim (v : Symp ι K) (w : Symp κ K) : fst (sumElim v w) = v := by
  apply ext_xz <;> rfl

@[simp] theorem snd_sumElim (v : Symp ι K) (w : Symp κ K) : snd (sumElim v w) = w := by
  apply ext_xz <;> rfl

@[simp] theorem sumElim_fst_snd (u : Symp (ι ⊕ κ) K) : sumElim (fst u) (snd u) = u := by
  funext j
  rcases j with (j | j) | (j | j) <;> rfl

theorem sumElim_add (v v' : Symp ι K) (w w' : Symp κ K) :
    sumElim (v + v') (w + w') = sumElim v w + sumElim v' w' := by
  funext j
  rcases j with (j | j) | (j | j) <;> rfl

theorem sumElim_smul (c : K) (v : Symp ι K) (w : Symp κ K) :
    sumElim (c • v) (c • w) = c • sumElim v w := by
  funext j
  rcases j with (j | j) | (j | j) <;> rfl

/-- The symplectic space of two registers side by side is the product of their symplectic
spaces. -/
def sumEquiv : (Symp ι K × Symp κ K) ≃ₗ[K] Symp (ι ⊕ κ) K where
  toFun p := sumElim p.1 p.2
  invFun u := (fst u, snd u)
  map_add' p q := sumElim_add _ _ _ _
  map_smul' c p := sumElim_smul c _ _
  left_inv p := by simp
  right_inv u := by simp

@[simp] theorem sumEquiv_apply (p : Symp ι K × Symp κ K) : sumEquiv p = sumElim p.1 p.2 := rfl

/-! ### Blocks -/

/-- The block labelled `k` of a symplectic vector on the register `κ × ι`. -/
def block (k : κ) : Symp (κ × ι) K →ₗ[K] Symp ι K := comap (Prod.mk k)

@[simp] theorem block_apply_inl (k : κ) (v : Symp (κ × ι) K) (j : ι) :
    block k v (Sum.inl j) = v (Sum.inl (k, j)) := rfl

@[simp] theorem block_apply_inr (k : κ) (v : Symp (κ × ι) K) (j : ι) :
    block k v (Sum.inr j) = v (Sum.inr (k, j)) := rfl

end Comap

section Form

variable [CommRing K] [Fintype ι] [Fintype κ]

/-- Relabelling the sites preserves the symplectic form. -/
theorem form_reindex (e : ι ≃ κ) (v w : Symp ι K) :
    form (reindex e v) (reindex e w) = form v w := by
  simp only [form_apply, dotProduct]
  congr 1 <;> exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- The symplectic form is additive over two registers side by side. -/
theorem form_sumElim (v v' : Symp ι K) (w w' : Symp κ K) :
    form (sumElim v w) (sumElim v' w') = form v v' + form w w' := by
  simp only [form_apply, dotProduct, Fintype.sum_sum_type, sumElim, x_mk, z_mk, Sum.elim_inl,
    Sum.elim_inr]
  ring

/-- The symplectic form on a register of blocks is the sum of the forms of the blocks. -/
theorem form_eq_sum_block (v w : Symp (κ × ι) K) :
    form v w = ∑ k, form (block k v) (block k w) := by
  simp only [form_apply, dotProduct, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  rfl

end Form

section Weight

variable [Semiring K] [DecidableEq K] [Fintype ι] [Fintype κ]

/-- Relabelling the sites preserves the weight. -/
theorem weight_reindex (e : ι ≃ κ) (v : Symp ι K) :
    weight (reindex e v) = weight v := by
  rw [weight_eq_sum, weight_eq_sum]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- The weight is additive over two registers side by side. -/
theorem weight_sumElim (v : Symp ι K) (w : Symp κ K) :
    weight (sumElim v w) = weight v + weight w := by
  rw [weight_eq_sum, weight_eq_sum, weight_eq_sum, Fintype.sum_sum_type]
  rfl

/-- The weight of a vector on a register of blocks is the sum of the weights of its blocks. -/
theorem weight_eq_sum_block (v : Symp (κ × ι) K) :
    weight v = ∑ k, weight (block k v) := by
  simp only [weight_eq_sum, Fintype.sum_prod_type]
  rfl

end Weight

/-- Linear isomorphism between vectors supported on a finite subset `S` and `Symp S F2`. -/
def supportedEquiv [DecidableEq ι] (S : Finset ι) :
    (Symp.supported (S : Set ι) : Submodule F2 (Symp ι F2)) ≃ₗ[F2] Symp {i // i ∈ S} F2 where
  toFun v := Symp.comap Subtype.val v.val
  invFun w :=
    ⟨Symp.mk (fun i => if h : i ∈ S then Symp.x w ⟨i, h⟩ else 0)
      (fun i => if h : i ∈ S then Symp.z w ⟨i, h⟩ else 0),
      fun i hi => by
        have hi' : i ∉ S := hi
        simp [hi']⟩
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv v := by
    apply Subtype.ext
    funext j
    rcases j with i | i <;> by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, (v.property i hi).1]
    · simp [hi]
    · simp [hi, (v.property i hi).2]
  right_inv w := by
    funext j
    rcases j with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]

/-- The subspace of symplectic vectors supported on `S` has dimension `2 * S.card`. -/
theorem finrank_supported (S : Finset ι) :
    Module.finrank F2 (supported (S : Set ι) : Submodule F2 (Symp ι F2)) = 2 * S.card := by
  classical
  rw [(supportedEquiv S).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_coe, two_mul]

end Symp
