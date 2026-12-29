/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Benes
import FTQCLean.Machine.Transport.Switch
import Mathlib.Algebra.BigOperators.Fin

/-!
# Routing on a square with selective translations

On a grid of `2^t × 2^t` cells, any two placements of a set of atoms are connected by at most
`24 t` selective translations. The duration is bounded by `24 ∑_{j<t} ticks j`, where
`ticks j` needs to cover a displacement of just `3 · 2^j`. This distinction matters for time
costs that grow with displacement. All intermediate configurations use the same square of
three-by-three cells.

The logarithmic step count with selective transfers is known, see Constantinides et al.,
arXiv:2411.05061. The construction here uses single-axis translations of an arbitrary
subset and the machine's original noncrossing predicate. It does not require deforming a
selected grid. It presumes that the desired subset can be selected.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} {t u : ℕ} {F ticks : ℕ → ℕ} {W : Finset Point} {params : Params}

/-- Cell indices on a square grid. -/
abbrev Slot (t : ℕ) := Fin (2 ^ t) × Fin (2 ^ t)

/-- Coordinate of a cell centre, in lattice units. -/
def centre (p : A ↪ Slot t) (a : A) : Point :=
  (3 * ((p a).1.val : ℤ) + 1, 3 * ((p a).2.val : ℤ) + 1)

theorem centre_injective (p : A ↪ Slot t) : Function.Injective (centre p) := by
  intro i j h
  simp only [centre, Prod.mk.injEq] at h
  exact p.injective (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem centre_mem (p : A ↪ Slot t) (a : A) : centre p a ∈ square 0 (3 * 2 ^ t) := by
  have hx := (p a).1.isLt
  have hy := (p a).2.isLt
  simp only [square, mem_product, mem_Ico, Prod.fst_zero, Prod.snd_zero, centre]
  omega

private abbrev Word (t : ℕ) := Fin t ⊕ Fin t → Fin 2

private def decode (t : ℕ) : Word t ≃ Slot t :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)

private def xCoord (p : A ↪ Word t) (a : A) : ℤ :=
  ((decode t (p a)).1.val : ℤ)

private def yCoord (p : A ↪ Word t) (a : A) : ℤ :=
  ((decode t (p a)).2.val : ℤ)

private theorem cells (p : A ↪ Word t) : Cells (2 ^ t) (xCoord p) (yCoord p) where
  xBound a := by
    have := (decode t (p a)).1.isLt
    unfold xCoord
    omega
  yBound a := by
    have := (decode t (p a)).2.isLt
    unfold yCoord
    omega
  inj := by
    intro i j h
    simp only [Prod.mk.injEq, xCoord, yCoord, Nat.cast_inj] at h
    exact p.injective ((decode t).injective (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))

private theorem cells_swap {L : ℕ} {x y : A → ℤ} (h : Cells L x y) : Cells L y x :=
  ⟨h.yBound, h.xBound, fun _ _ he ↦ h.inj (congrArg Prod.swap he)⟩

private theorem digit_gap {x y : Fin t → Fin 2} (i : Fin t) (h : ∀ j, j ≠ i → x j = y j) :
    let a := ((finFunctionFinEquiv x).val : ℤ)
    let b := ((finFunctionFinEquiv y).val : ℤ)
    b = a ∨ b = a + ((2 ^ i.val : ℕ) : ℤ) ∨ a = b + ((2 ^ i.val : ℕ) : ℤ) := by
  let w := fun (z : Fin t → Fin 2) (j : Fin t) ↦ (z j).val * 2 ^ j.val
  have he : ∑ j ∈ univ.erase i, w x j = ∑ j ∈ univ.erase i, w y j :=
    sum_congr rfl fun j hj ↦ by simp only [w, h j (mem_erase.mp hj).1]
  have hval (z : Fin t → Fin 2) :
      (finFunctionFinEquiv z).val = (∑ j ∈ univ.erase i, w z j) + w z i :=
    (finFunctionFinEquiv_apply z).trans (sum_erase_add _ (w z) (mem_univ i)).symm
  dsimp only
  rw [hval, hval, he]
  have hb (z : Fin t → Fin 2) : w z i = 0 ∨ w z i = 2 ^ i.val := by
    have hi : (z i).val = 0 ∨ (z i).val = 1 := by omega
    rcases hi with hi | hi <;> simp [w, hi]
  rcases hb x with hx | hx <;> rcases hb y with hy | hy <;> omega

variable [Fintype A] [DecidableEq A]

private theorem digit_switch (hW : square 0 (3 * 2 ^ t) ⊆ W)
    (hsep : params.minSep = 1)
    (hc : ∀ j < t, params.tMove ≤ ticks j ∧ 2 * u * (3 * 2 ^ j) ≤ F (ticks j))
    (p q : A ↪ Word t) (i : Fin t ⊕ Fin t)
    (h : ∀ a j, j ≠ i → p a j = q a j) :
    Implements params u F W (centre (p.trans (decode t).toEmbedding))
      (centre (q.trans (decode t).toEmbedding)) [] 6 (6 * ticks (Sum.elim Fin.val Fin.val i)) := by
  have hcentre (s : A ↪ Word t) : centre (s.trans (decode t).toEmbedding) =
      fun a ↦ (3 * xCoord s a + 1, 3 * yCoord s a + 1) := rfl
  rw [hcentre, hcentre]
  cases i with
  | inl i =>
    have he : yCoord p = yCoord q := by
      funext a
      have h' : (fun j ↦ p a (.inr j)) = (fun j ↦ q a (.inr j)) :=
        funext fun j ↦ h a _ (by simp)
      exact congrArg (fun f : Fin t → Fin 2 ↦ ((finFunctionFinEquiv f).val : ℤ)) h'
    have hd (a) := digit_gap (x := fun j ↦ p a (.inl j)) (y := fun j ↦ q a (.inl j))
      i (fun j hj ↦ h a _ (by simpa))
    have hq := cells q
    rw [← he] at hq
    have hs := switch true hW (cells p) hq (show 0 < 2 ^ i.val by positivity) hd
      hsep (hc _ i.isLt).1 (hc _ i.isLt).2
    unfold lane orient at hs
    simp only [Pi.zero_apply, add_zero, ite_true] at hs
    rw [← he]
    exact hs
  | inr i =>
    have he : xCoord p = xCoord q := by
      funext a
      have h' : (fun j ↦ p a (.inl j)) = (fun j ↦ q a (.inl j)) :=
        funext fun j ↦ h a _ (by simp)
      exact congrArg (fun f : Fin t → Fin 2 ↦ ((finFunctionFinEquiv f).val : ℤ)) h'
    have hd (a) := digit_gap (x := fun j ↦ p a (.inr j)) (y := fun j ↦ q a (.inr j))
      i (fun j hj ↦ h a _ (by simpa))
    have hq := cells_swap (cells q)
    rw [← he] at hq
    have hs := switch false hW (cells_swap (cells p)) hq (show 0 < 2 ^ i.val by positivity) hd
      hsep (hc _ i.isLt).1 (hc _ i.isLt).2
    unfold lane orient at hs
    simp only [Pi.zero_apply, add_zero, Bool.false_eq_true, ite_false] at hs
    rw [← he]
    exact hs

/-- **Weighted permutation routing.** There may be fewer atoms than cells. The construction
uses only the original atoms, and every move translates a selected subset on one axis. -/
theorem route (hW : square 0 (3 * 2 ^ t) ⊆ W) (hsep : params.minSep = 1)
    (hc : ∀ j < t, params.tMove ≤ ticks j ∧ 2 * u * (3 * 2 ^ j) ≤ F (ticks j))
    (p q : A ↪ Slot t) :
    Implements params u F W (centre p) (centre q) [] (24 * t) (24 * ∑ j ∈ range t, ticks j) := by
  let E := (decode t).toEmbedding
  let P := fun (p q : A ↪ Word t) D T ↦
    Implements params u F W (centre (p.trans E)) (centre (q.trans E)) [] D T
  have hr := Benes.two_pass P (fun _ ↦ Implements.nil (fun _ ↦ hW (centre_mem _ _)))
    (fun h h' ↦ Implements.append h h') 6
    (fun i ↦ 6 * ticks (Sum.elim Fin.val Fin.val i))
    (digit_switch hW hsep hc) (p.trans (decode t).symm.toEmbedding)
    (q.trans (decode t).symm.toEmbedding)
  have he (s : A ↪ Slot t) : (s.trans (decode t).symm.toEmbedding).trans E = s :=
    Function.Embedding.ext fun _ ↦ (decode t).apply_symm_apply _
  dsimp only [P] at hr
  rw [he, he, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type] at hr
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, Fin.sum_univ_eq_sum_range] at hr
  exact hr.mono (by omega) (by omega)

end AtomArray.Transport
