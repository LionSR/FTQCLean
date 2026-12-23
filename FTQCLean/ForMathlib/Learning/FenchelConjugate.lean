/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MonotoneOperator

/-!
# The Fenchel conjugate

For `f : E → ℝ` on a real inner product space, the convex conjugate is
`f* y = sup_x (⟨y, x⟩ - f x)`. We work with real-valued suprema, so most statements assume the
supremum is finite (`BddAbove`).

* `Fenchel.young` (**Fenchel–Young inequality**): `⟨y, x⟩ ≤ f x + f* y`.
* `Fenchel.conj_eq_of_subdiff` and `Fenchel.subdiff_of_conj_eq`: equality holds exactly when
  `y ∈ ∂f(x)`.
* `Fenchel.conj_half_sq`: `½‖·‖²` is its own conjugate.
* `Fenchel.conj_anti`: conjugation is order-reversing.
* `Fenchel.biconj_le`: `f** ≤ f`.
* `Fenchel.conj_add_const`, `Fenchel.conj_translate`, `Fenchel.conj_smul`: conjugates of
  `f + c`, of `f (· - a)`, and of `t f (· / t)` (`t > 0`, the perspective, giving `t f*`).

## References

* W. Fenchel, *On conjugate convex functions*, Canad. J. Math. 1 (1949).
* R. T. Rockafellar, *Convex Analysis*, Princeton (1970), §12.
-/

open MonoOp

namespace Fenchel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fenchel conjugate. -/
noncomputable def conj (f : E → ℝ) (y : E) : ℝ := ⨆ x, (inner ℝ y x - f x)

/-- The supremum defining `f* y` is finite. -/
def Bdd (f : E → ℝ) (y : E) : Prop := BddAbove (Set.range fun x => inner ℝ y x - f x)

variable {f g : E → ℝ} {x y : E}

theorem le_conj (hb : Bdd f y) (x : E) : inner ℝ y x - f x ≤ conj f y :=
  le_ciSup hb x

/-- **Fenchel–Young inequality.** -/
theorem young (hb : Bdd f y) (x : E) : inner ℝ y x ≤ f x + conj f y := by
  have := le_conj hb x; linarith

theorem conj_le {c : ℝ} (h : ∀ x, inner ℝ y x - f x ≤ c) : conj f y ≤ c :=
  ciSup_le h

theorem bdd_of_le {c : ℝ} (h : ∀ x, inner ℝ y x - f x ≤ c) : Bdd f y :=
  ⟨c, by rintro _ ⟨x, rfl⟩; exact h x⟩

/-- **Equality in Fenchel–Young for subgradients.** -/
theorem conj_eq_of_subdiff (h : y ∈ subdiff f x) : conj f y = inner ℝ y x - f x := by
  have hle : ∀ w, inner ℝ y w - f w ≤ inner ℝ y x - f x := fun w => by
    have := h w
    rw [inner_sub_right] at this
    linarith
  exact le_antisymm (conj_le hle) (le_conj (bdd_of_le hle) x)

/-- **Equality in Fenchel–Young forces a subgradient.** -/
theorem subdiff_of_conj_eq (hb : Bdd f y) (h : conj f y = inner ℝ y x - f x) :
    y ∈ subdiff f x := by
  intro w
  have := le_conj hb w
  rw [inner_sub_right]
  linarith

/-- **`½‖·‖²` is self-conjugate.** -/
theorem conj_half_sq (y : E) : conj (fun x : E => ‖x‖ ^ 2 / 2) y = ‖y‖ ^ 2 / 2 := by
  have h : y ∈ subdiff (fun x : E => ‖x‖ ^ 2 / 2) y := by
    intro w
    have e := norm_sub_sq_real w y
    have := sq_nonneg ‖w - y‖
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith
  rw [conj_eq_of_subdiff h, real_inner_self_eq_norm_sq]
  ring

/-- **Conjugation reverses order.** -/
theorem conj_anti (hfg : ∀ x, f x ≤ g x) (hb : Bdd f y) : conj g y ≤ conj f y :=
  conj_le fun x => (by linarith [hfg x] : inner ℝ y x - g x ≤ inner ℝ y x - f x).trans
    (le_conj hb x)

/-- **The biconjugate lies below `f`.** -/
theorem biconj_le (hb : ∀ y, Bdd f y) (x : E) : conj (conj f) x ≤ f x :=
  conj_le fun y => by
    have := young (hb y) x
    rw [real_inner_comm] at this
    linarith

theorem conj_add_const (c : ℝ) (hb : Bdd f y) : conj (fun x => f x + c) y = conj f y - c := by
  apply le_antisymm
  · exact conj_le fun x => by have := le_conj hb x; linarith
  · have hb' : Bdd (fun x => f x + c) y :=
      bdd_of_le (c := conj f y - c) fun x => by have := le_conj hb x; linarith
    have : conj f y ≤ conj (fun x => f x + c) y + c :=
      conj_le fun x => by have := le_conj hb' x; linarith
    linarith

theorem conj_translate (a : E) (hb : Bdd f y) :
    conj (fun x => f (x - a)) y = conj f y + inner ℝ y a := by
  apply le_antisymm
  · refine conj_le fun x => ?_
    have := le_conj hb (x - a)
    rw [inner_sub_right] at this
    linarith
  · have hb' : Bdd (fun x => f (x - a)) y :=
      bdd_of_le (c := conj f y + inner ℝ y a) fun x => by
        have := le_conj hb (x - a); rw [inner_sub_right] at this; linarith
    have : conj f y ≤ conj (fun x => f (x - a)) y - inner ℝ y a :=
      conj_le fun x => by
        have := le_conj hb' (x + a)
        simp only [add_sub_cancel_right, inner_add_right] at this
        linarith
    linarith

/-- **Perspective scaling**: the conjugate of `x ↦ t f(x/t)` is `t f*`. -/
theorem conj_smul {t : ℝ} (ht : 0 < t) (hb : Bdd f y) :
    conj (fun x => t * f (t⁻¹ • x)) y = t * conj f y := by
  apply le_antisymm
  · refine conj_le fun x => ?_
    have := le_conj hb (t⁻¹ • x)
    rw [real_inner_smul_right] at this
    have h2 := mul_le_mul_of_nonneg_left this ht.le
    have e : t * (t⁻¹ * inner ℝ y x - f (t⁻¹ • x)) = inner ℝ y x - t * f (t⁻¹ • x) := by
      field_simp
    linarith
  · have hb' : Bdd (fun x => t * f (t⁻¹ • x)) y :=
      bdd_of_le (c := t * conj f y) fun x => by
        have := le_conj hb (t⁻¹ • x)
        rw [real_inner_smul_right] at this
        have h2 := mul_le_mul_of_nonneg_left this ht.le
        have e : t * (t⁻¹ * inner ℝ y x - f (t⁻¹ • x)) = inner ℝ y x - t * f (t⁻¹ • x) := by
          field_simp
        linarith
    have : conj f y ≤ t⁻¹ * conj (fun x => t * f (t⁻¹ • x)) y :=
      conj_le fun x => by
        have := le_conj hb' (t • x)
        simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, real_inner_smul_right] at this
        rw [le_inv_mul_iff₀ ht]
        linarith
    rw [le_inv_mul_iff₀ ht] at this
    linarith

end Fenchel
