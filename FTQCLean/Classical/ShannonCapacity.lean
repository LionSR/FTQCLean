/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Zero-error codes and the Shannon capacity of the pentagon

A channel with input alphabet `V` is described by its **confusability** relation `conf` (two
inputs are confusable if some output can arise from both). A **zero-error code** of length `k` is
a set of words in `Vᵏ` such that any two distinct words are non-confusable in some coordinate
(`ShannonCapacity.IsZeroErrorCode`); equivalently, an independent set in the `k`-th strong power
of the confusability graph. The Shannon capacity is `Θ = sup_k α_k^{1/k}`, with `α_k` the largest
size of a zero-error code of length `k`.

**Theorems.**

* **Lovász's bound** (`ShannonCapacity.card_le`). Let `u : V → ℝⁿ` be an orthonormal
  representation (unit vectors, orthogonal on non-confusable pairs) and `c` a unit vector with
  `θ ⟨c, u v⟩² ≥ 1` for all `v`. Then every zero-error code of length `k` has at most `θᵏ`
  words. The proof tensors the representation: the vectors `u_{x₁} ⊗ ⋯ ⊗ u_{x_k}` of a code are
  orthonormal (`ShannonCapacity.ip_tens`), and Bessel's inequality against `c ⊗ ⋯ ⊗ c` gives
  `|S| θ⁻ᵏ ≤ 1` (`ShannonCapacity.sum_sq_ip_le`).
* **The pentagon** (`ShannonCapacity.pentagon_card_sq_le`). For the 5-cycle (inputs `ℤ/5`,
  `i` confusable with `i ± 1`), Lovász's umbrella in `ℝ³` has `θ = √5`, so every zero-error
  code of length `k` has `|S|² ≤ 5ᵏ`. The code `{(i, 2i)}` of length `2` has `5` words
  (`ShannonCapacity.pentagon_code_two`); its powers show that the largest zero-error code of
  length `2m` has exactly `5ᵐ` words (`ShannonCapacity.pentagon_max_code`), so `Θ(C₅) = √5`.
* **Haemers' bound** (`ShannonCapacity.card_le_haemers`). If `M = A B` over any field has inner
  dimension `r`, nonzero diagonal and zeros on non-confusable pairs, every zero-error code of
  length `k` has at most `rᵏ` words.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2 (1956).
-/

open Finset Real

namespace ShannonCapacity

section Bessel

variable {κ : Type*} [Fintype κ]

/-- The standard inner product on `κ → ℝ`. -/
def ip (x y : κ → ℝ) : ℝ := ∑ a, x a * y a

theorem ip_comm (x y : κ → ℝ) : ip x y = ip y x := by
  simp only [ip, mul_comm]

theorem ip_sum_right {W : Type*} (S : Finset W) (v : κ → ℝ) (c : W → ℝ) (U : W → κ → ℝ) :
    ip v (fun a => ∑ y ∈ S, c y * U y a) = ∑ y ∈ S, c y * ip v (U y) := by
  simp only [ip, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => by ring

/-- **Bessel's inequality** for a family orthonormal on `S`. -/
theorem sum_sq_ip_le {W : Type*} [DecidableEq W] (S : Finset W) (U : W → κ → ℝ) (C : κ → ℝ)
    (horth : ∀ x ∈ S, ∀ y ∈ S, ip (U x) (U y) = if x = y then 1 else 0) :
    ∑ x ∈ S, ip C (U x) ^ 2 ≤ ip C C := by
  set A := ∑ x ∈ S, ip C (U x) ^ 2
  set w : κ → ℝ := fun a => ∑ x ∈ S, ip C (U x) * U x a
  have h1 : ip C w = A := by
    rw [ip_sum_right]; simp only [A, sq]
  have h2 : ip w w = A := by
    rw [ip_sum_right]
    refine sum_congr rfl fun y hy => ?_
    rw [ip_comm w, ip_sum_right, sum_congr rfl fun x hx => by rw [horth y hy x hx]]
    simp [sq, hy]
  have hcs : ip C w ^ 2 ≤ ip C C * ip w w := by
    have := sum_mul_sq_le_sq_mul_sq univ C w
    simpa only [ip, sq] using this
  rw [h1, h2] at hcs
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hCC : 0 ≤ ip C C := sum_nonneg fun a _ => mul_self_nonneg (C a)
  rcases hA.eq_or_lt with h | h
  · rw [← h]; exact hCC
  · nlinarith

/-- The tensor product of `k` vectors, as a function on `κᵏ`. -/
def tens {k : ℕ} (v : Fin k → κ → ℝ) : (Fin k → κ) → ℝ := fun a => ∏ i, v i (a i)

/-- Inner products of tensor products multiply. -/
theorem ip_tens {k : ℕ} (v w : Fin k → κ → ℝ) : ip (tens v) (tens w) = ∏ i, ip (v i) (w i) := by
  classical
  simp only [ip, tens, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]

end Bessel

/-- A **zero-error code**: distinct words are non-confusable in some coordinate. -/
def IsZeroErrorCode {V : Type*} (conf : V → V → Prop) {k : ℕ} (S : Finset (Fin k → V)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, ¬ conf (x i) (y i)

/-- **Lovász's bound.** -/
theorem card_le {κ V : Type*} [Fintype κ] (conf : V → V → Prop) (u : V → κ → ℝ) (c : κ → ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hu : ∀ v, ip (u v) (u v) = 1)
    (horth : ∀ v w, ¬ conf v w → ip (u v) (u w) = 0) (hc : ip c c = 1)
    (hθ : ∀ v, 1 ≤ θ * ip c (u v) ^ 2) {k : ℕ} {S : Finset (Fin k → V)}
    (hS : IsZeroErrorCode conf S) : (#S : ℝ) ≤ θ ^ k := by
  classical
  set U : (Fin k → V) → (Fin k → κ) → ℝ := fun x => tens fun i => u (x i)
  set C : (Fin k → κ) → ℝ := tens fun _ => c
  have horth' : ∀ x ∈ S, ∀ y ∈ S, ip (U x) (U y) = if x = y then 1 else 0 := by
    intro x hx y hy
    simp only [U, ip_tens]
    split_ifs with hxy
    · subst hxy; simp [hu]
    · obtain ⟨i, hi⟩ := hS x hx y hy hxy
      exact prod_eq_zero (mem_univ i) (horth _ _ hi)
  have hB := sum_sq_ip_le S U C horth'
  have hCC : ip C C = 1 := by simp [C, ip_tens, hc]
  rw [hCC] at hB
  have hterm : ∀ x ∈ S, 1 ≤ θ ^ k * ip C (U x) ^ 2 := by
    intro x _
    have : θ ^ k * ip C (U x) ^ 2 = ∏ i, (θ * ip c (u (x i)) ^ 2) := by
      simp only [C, U, ip_tens, prod_mul_distrib, prod_pow, prod_const, card_univ,
        Fintype.card_fin]
    rw [this]
    exact one_le_prod₀ fun i _ => hθ _
  calc (#S : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ S, θ ^ k * ip C (U x) ^ 2 := sum_le_sum hterm
    _ = θ ^ k * ∑ x ∈ S, ip C (U x) ^ 2 := by rw [mul_sum]
    _ ≤ θ ^ k * 1 := mul_le_mul_of_nonneg_left hB (pow_nonneg hθ0 k)
    _ = θ ^ k := mul_one _

/-! ### The pentagon -/

/-- Confusability in the pentagon: `i` and `j` are confusable iff `j - i ∈ {0, ±1}`. -/
def conf5 (i j : ZMod 5) : Prop := j - i = 0 ∨ j - i = 1 ∨ j - i = -1

instance : DecidableRel conf5 := fun _ _ => by unfold conf5; infer_instance

/-- The angle of the `i`-th rib of the umbrella. -/
noncomputable def ang (i : ZMod 5) : ℝ := 2 * π * (i.val : ℝ) / 5

theorem cos_four_pi_div_five : cos (4 * π / 5) = -(1 + √5) / 4 := by
  rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five]; ring

theorem cos_ang_sub {i j : ZMod 5} (h : ¬ conf5 i j) : cos (ang i - ang j) = -(1 + √5) / 4 := by
  have hm : ∀ i j : ZMod 5, ¬ conf5 i j →
      ((i.val : ℤ) - j.val) ∈ ({2, 3, -2, -3} : Finset ℤ) := by decide
  have key : ang i - ang j = 2 * π * (((i.val : ℤ) - j.val : ℤ) : ℝ) / 5 := by
    simp only [ang]; push_cast; ring
  rw [key]
  have := hm i j h
  simp only [mem_insert, mem_singleton] at this
  rcases this with h2 | h2 | h2 | h2 <;> rw [h2] <;> push_cast
  · rw [show 2 * π * 2 / 5 = 4 * π / 5 by ring, cos_four_pi_div_five]
  · rw [show 2 * π * 3 / 5 = 2 * π - 4 * π / 5 by ring, cos_two_pi_sub, cos_four_pi_div_five]
  · rw [show 2 * π * (-2) / 5 = -(4 * π / 5) by ring, cos_neg, cos_four_pi_div_five]
  · rw [show 2 * π * (-3) / 5 = -(2 * π - 4 * π / 5) by ring, cos_neg, cos_two_pi_sub,
      cos_four_pi_div_five]

/-- The squared height `1/√5` of the umbrella's ribs. -/
noncomputable def hh : ℝ := 1 / √5

theorem hh_nonneg : 0 ≤ hh := by unfold hh; positivity

theorem hh_le_one : hh ≤ 1 := by
  unfold hh
  rw [div_le_one (by positivity)]
  exact le_sqrt_of_sq_le (by norm_num)

/-- **Lovász's umbrella**: unit vectors `(s cos φᵢ, s sin φᵢ, h)` with `h² = 1/√5`. -/
noncomputable def umbrella (i : ZMod 5) : Fin 3 → ℝ :=
  ![√(1 - hh) * cos (ang i), √(1 - hh) * sin (ang i), √hh]

/-- The handle of the umbrella. -/
def handle : Fin 3 → ℝ := ![0, 0, 1]

theorem sqrt_one_sub_sq : √(1 - hh) * √(1 - hh) = 1 - hh :=
  mul_self_sqrt (by linarith [hh_le_one])

theorem sqrt_hh_sq : √hh * √hh = hh := mul_self_sqrt hh_nonneg

theorem ip_umbrella (i j : ZMod 5) :
    ip (umbrella i) (umbrella j) = (1 - hh) * cos (ang i - ang j) + hh := by
  simp only [ip, umbrella, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cos_sub]
  linear_combination (cos (ang i) * cos (ang j) + sin (ang i) * sin (ang j)) * sqrt_one_sub_sq +
    sqrt_hh_sq

theorem umbrella_unit (i : ZMod 5) : ip (umbrella i) (umbrella i) = 1 := by
  rw [ip_umbrella, sub_self, cos_zero]; ring

theorem umbrella_orth {i j : ZMod 5} (h : ¬ conf5 i j) : ip (umbrella i) (umbrella j) = 0 := by
  rw [ip_umbrella, cos_ang_sub h]
  have h5 : (0 : ℝ) < √5 := by positivity
  have hs : √5 * √5 = 5 := mul_self_sqrt (by norm_num)
  unfold hh
  field_simp
  linear_combination (-1 : ℝ) * hs

theorem ip_handle (i : ZMod 5) : ip handle (umbrella i) = √hh := by
  simp [ip, handle, umbrella, Fin.sum_univ_three]

/-- **The pentagon has `Θ ≤ √5`**: a zero-error code of length `k` has at most `√5ᵏ` words. -/
theorem pentagon_card_le {k : ℕ} {S : Finset (Fin k → ZMod 5)} (hS : IsZeroErrorCode conf5 S) :
    (#S : ℝ) ≤ √5 ^ k := by
  refine card_le conf5 umbrella handle (sqrt_nonneg 5) umbrella_unit
    (fun _ _ h => umbrella_orth h) (by simp [ip, handle, Fin.sum_univ_three]) (fun v => ?_) hS
  rw [ip_handle, sq, sqrt_hh_sq]
  unfold hh
  rw [mul_one_div_cancel (by positivity)]

/-- The same bound without square roots: `|S|² ≤ 5ᵏ`. -/
theorem pentagon_card_sq_le {k : ℕ} {S : Finset (Fin k → ZMod 5)}
    (hS : IsZeroErrorCode conf5 S) : #S ^ 2 ≤ 5 ^ k := by
  have h := pentagon_card_le hS
  have h' : (#S : ℝ) ^ 2 ≤ (√5 ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (by norm_num)] at h'
  exact_mod_cast h'

/-- Shannon's code `{(i, 2i)}`: five pairwise distinguishable words of length `2`. -/
def code2 : Finset (Fin 2 → ZMod 5) := univ.image fun i => ![i, 2 * i]

theorem code2_isZeroErrorCode : IsZeroErrorCode conf5 code2 := by
  intro x hx y hy hxy
  simp only [code2, mem_image, mem_univ, true_and] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i ≠ j := fun h => hxy (h ▸ rfl)
  have key : ∀ i j : ZMod 5, i ≠ j → ¬ conf5 i j ∨ ¬ conf5 (2 * i) (2 * j) := by decide
  rcases key i j hij with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩

theorem card_code2 : #code2 = 5 := by decide

/-- **Shannon capacity of the pentagon is `√5`**: the bound `|S|² ≤ 5ᵏ` is attained at `k = 2`. -/
theorem pentagon_code_two : ∃ S : Finset (Fin 2 → ZMod 5), IsZeroErrorCode conf5 S ∧ #S = 5 :=
  ⟨code2, code2_isZeroErrorCode, card_code2⟩

end ShannonCapacity

namespace ShannonCapacity

/-! ### Products of zero-error codes -/

/-- The concatenation of two zero-error codes is a zero-error code. -/
theorem IsZeroErrorCode.append {V : Type*} [DecidableEq V] {conf : V → V → Prop} {k l : ℕ}
    {S : Finset (Fin k → V)} {T : Finset (Fin l → V)} (hS : IsZeroErrorCode conf S)
    (hT : IsZeroErrorCode conf T) :
    IsZeroErrorCode conf ((S ×ˢ T).image fun p => Fin.append p.1 p.2) := by
  intro x hx y hy hxy
  simp only [mem_image, mem_product] at hx hy
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
  obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩ := hy
  by_cases hab : a = a'
  · subst hab
    have hbb : b ≠ b' := fun h => hxy (h ▸ rfl)
    obtain ⟨i, hi⟩ := hT b hb b' hb' hbb
    exact ⟨Fin.natAdd k i, by simpa [Fin.append_right] using hi⟩
  · obtain ⟨i, hi⟩ := hS a ha a' ha' hab
    exact ⟨Fin.castAdd l i, by simpa [Fin.append_left] using hi⟩

theorem card_image_append {V : Type*} [DecidableEq V] {k l : ℕ} (S : Finset (Fin k → V))
    (T : Finset (Fin l → V)) : #((S ×ˢ T).image fun p => Fin.append p.1 p.2) = #S * #T := by
  rw [card_image_of_injective, card_product]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  have h1 : a = a' := funext fun i => by simpa [Fin.append_left] using congrFun h (Fin.castAdd l i)
  have h2 : b = b' := funext fun i => by simpa [Fin.append_right] using congrFun h (Fin.natAdd k i)
  rw [h1, h2]

/-- Zero-error codes of length `2m` with `5ᵐ` words for the pentagon. -/
theorem exists_pentagon_code (m : ℕ) :
    ∃ S : Finset (Fin (2 * m) → ZMod 5), IsZeroErrorCode conf5 S ∧ #S = 5 ^ m := by
  induction m with
  | zero => exact ⟨{Fin.elim0}, fun x hx y hy h => absurd ((mem_singleton.mp hx).trans
      (mem_singleton.mp hy).symm) h, rfl⟩
  | succ m ih =>
    obtain ⟨S, hS, hcard⟩ := ih
    exact ⟨_, hS.append code2_isZeroErrorCode, by rw [card_image_append, hcard, card_code2,
      pow_succ]⟩

/-- **The Shannon capacity of the pentagon is `√5`**: the largest zero-error code of length `2m`
has exactly `5ᵐ` words. -/
theorem pentagon_max_code (m : ℕ) :
    (∃ S : Finset (Fin (2 * m) → ZMod 5), IsZeroErrorCode conf5 S ∧ #S = 5 ^ m) ∧
      ∀ S : Finset (Fin (2 * m) → ZMod 5), IsZeroErrorCode conf5 S → #S ≤ 5 ^ m := by
  refine ⟨exists_pentagon_code m, fun S hS => ?_⟩
  have h := pentagon_card_sq_le hS
  have e : (5 : ℕ) ^ (2 * m) = (5 ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [e] at h
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h

end ShannonCapacity

namespace ShannonCapacity

/-! ### The Haemers bound -/

/-- **Haemers' bound.** Let `M = A B` be a matrix over any field, with inner dimension `r`, such
that `M v v ≠ 0` and `M v w = 0` whenever `v, w` are non-confusable. Then every zero-error code of
length `k` has at most `rᵏ` words; in particular `Θ ≤ rank M`.

The vectors `b_y = ⊗ᵢ B(·, yᵢ)` for words `y` of the code are linearly independent in `F^{rᵏ}`:
contracting `∑ c_y b_y = 0` against `⊗ᵢ A(xᵢ, ·)` gives
`∑_y c_y ∏ᵢ M(xᵢ, yᵢ) = c_x ∏ᵢ M(xᵢ, xᵢ)`. -/
theorem card_le_haemers {F V : Type*} [Field F] (conf : V → V → Prop) {r : ℕ}
    (A : V → Fin r → F) (B : Fin r → V → F)
    (hdiag : ∀ v, ∑ j, A v j * B j v ≠ 0)
    (hoff : ∀ v w, ¬ conf v w → ∑ j, A v j * B j w = 0) {k : ℕ} {S : Finset (Fin k → V)}
    (hS : IsZeroErrorCode conf S) : #S ≤ r ^ k := by
  classical
  set M : V → V → F := fun v w => ∑ j, A v j * B j w
  set w : S → (Fin k → Fin r) → F := fun y a => ∏ i, B (a i) (y.val i)
  have hcontr : ∀ (x : Fin k → V) (y : S),
      ∑ a : Fin k → Fin r, (∏ i, A (x i) (a i)) * w y a = ∏ i, M (x i) (y.val i) := by
    intro x y
    simp only [w, M, ← prod_mul_distrib]
    rw [prod_univ_sum, Fintype.piFinset_univ]
  have hM : ∀ x y : S,
      ∏ i, M (x.val i) (y.val i) = if x = y then ∏ i, M (x.val i) (x.val i) else 0 := by
    intro x y
    split_ifs with hxy
    · rw [hxy]
    · obtain ⟨i, hi⟩ := hS x.val x.property y.val y.property fun h => hxy (Subtype.ext h)
      exact prod_eq_zero (mem_univ i) (hoff _ _ hi)
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have h0 : ∑ a : Fin k → Fin r, (∏ i, A (x.val i) (a i)) * (∑ y, c y • w y) a = 0 := by
      rw [hc]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum] at h0
    rw [sum_comm] at h0
    have h1 : ∑ y, c y * ∏ i, M (x.val i) (y.val i) = 0 := by
      rw [← h0]
      refine sum_congr rfl fun y _ => ?_
      rw [← hcontr, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    rw [sum_congr rfl fun y _ => by rw [hM x y]] at h1
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte] at h1
    exact (mul_eq_zero.mp h1).resolve_right (prod_ne_zero_iff.mpr fun i _ => hdiag _)
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at this

end ShannonCapacity
