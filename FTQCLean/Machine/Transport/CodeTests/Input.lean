/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Observables

/-!
# Independence of the initial data and ancillary bits across a cut

The data input is the unnormalized identity, the ancillary bits are fixed, and the
physical assignment is an arbitrary injection. Independence follows by exchanging
coordinates across two copies of the data input.
-/

open Finset Matrix

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {X Y : Matrix (A → F2) (A → F2) ℂ} {S T : Finset A}

/-- Expectation in the initialized array, multiplied by the data dimension. -/
noncomputable def basisTrace (g : δ ↪ A) (a : A → F2) (X : Matrix (A → F2) (A → F2) ℂ) : ℂ :=
  ∑ x, X (fill g a x) (fill g a x)

private theorem diagonal_mul (hx : X.IsSupportedOn S) (hy : Y.IsSupportedOn T)
    (hd : Disjoint S T) (x : A → F2) : (X * Y) x x = X x x * Y x x := by
  rw [Matrix.mul_apply]
  refine sum_eq_single_of_mem x (mem_univ _) fun y _ hn => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  by_cases h : i ∈ S
  · rw [hy.apply_eq_zero (disjoint_left.mp hd h) hi, mul_zero]
  · rw [hx.apply_eq_zero h hi.symm, zero_mul]

/-- Exchange the two copies on carriers outside `S`. -/
private def exchange (g : δ ↪ A) (S : Finset A) :
    Equiv.Perm ((δ → F2) × (δ → F2)) where
  toFun z := (fun i => if g i ∈ S then z.1 i else z.2 i,
    fun i => if g i ∈ S then z.2 i else z.1 i)
  invFun z := (fun i => if g i ∈ S then z.1 i else z.2 i,
    fun i => if g i ∈ S then z.2 i else z.1 i)
  left_inv z := by ext i <;> by_cases hi : g i ∈ S <;> simp [hi]
  right_inv z := by ext i <;> by_cases hi : g i ∈ S <;> simp [hi]

omit [DecidableEq A] [DecidableEq δ] [Fintype A] [Fintype δ] in
private theorem fill_agree (g : δ ↪ A) (a : A → F2) (x y : δ → F2)
    (h : ∀ i, g i ∈ S → x i = y i) : ∀ i ∈ S, fill g a x i = fill g a y i := by
  intro i hi
  by_cases h' : ∃ j, g j = i
  · obtain ⟨j, rfl⟩ := h'
    rw [fill_apply, fill_apply, h j hi]
  · simp only [fill, Function.extend_apply' _ _ _ h']

omit [DecidableEq δ] [Fintype A] [Fintype δ] in
private theorem exchange_entry (g : δ ↪ A) (a : A → F2) (hx : X.IsSupportedOn S)
    (hy : Y.IsSupportedOn T) (hd : Disjoint S T) (z : (δ → F2) × (δ → F2)) :
    X (fill g a (exchange g S z).1) (fill g a (exchange g S z).1) *
      Y (fill g a (exchange g S z).2) (fill g a (exchange g S z).2) =
        X (fill g a z.1) (fill g a z.1) * Y (fill g a z.1) (fill g a z.1) := by
  have hs := fill_agree (S := S) g a (exchange g S z).1 z.1 (fun i hi => by simp [exchange, hi])
  have ht := fill_agree (S := T) g a (exchange g S z).2 z.1 (fun i hi => by
    simp [exchange, disjoint_left.mp hd.symm hi])
  rw [hx.2 _ _ _ _ hs hs (fun _ _ => rfl) (fun _ _ => rfl),
    hy.2 _ _ _ _ ht ht (fun _ _ => rfl) (fun _ _ => rfl)]

theorem basisTrace_product (g : δ ↪ A) (a : A → F2) (hx : X.IsSupportedOn S)
    (hy : Y.IsSupportedOn T) (hd : Disjoint S T) :
    (Fintype.card (δ → F2) : ℂ) * basisTrace g a (X * Y) =
      basisTrace g a X * basisTrace g a Y := by
  have h := Equiv.sum_comp (exchange g S) fun z =>
    X (fill g a z.1) (fill g a z.1) * Y (fill g a z.2) (fill g a z.2)
  simp only [exchange_entry g a hx hy hd, Fintype.sum_prod_type, sum_const, card_univ,
    nsmul_eq_mul] at h
  simp only [basisTrace, diagonal_mul hx hy hd, Finset.mul_sum, Finset.sum_mul]
  exact h.trans Finset.sum_comm

end AtomArray.Transport
