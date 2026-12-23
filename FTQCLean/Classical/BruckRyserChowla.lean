/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.SymmetricDesigns
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The Bruck–Ryser–Chowla theorem: the odd case

**Theorems.**

* `BRC.elim` (*Lagrange's elimination*). For affine functions `f₁, …, f_r` of `y ∈ ℚ^r` there is
  a `y` with `f_j(y)² = y_j²` for every `j`: solve for `y₁` from `f₁ = ±y₁`, choosing the sign so
  that the coefficient of `y₁` does not cancel, substitute and recurse.
* `BRC.exists_of_one_mod_four`, `BRC.exists_of_three_mod_four`. Let `N` be a rational `v × v`
  matrix with `N Nᵀ = n I + λ J`, `n ≥ 1`. If `v ≡ 1 (mod 4)` then `X² = n Y² + λ Z²` has an
  integer solution with `Y ≠ 0`; if `v ≡ 3 (mod 4)` then `X² = n Y² - λ Z²` has one with `X ≠ 0`.
* `BRC.IsDesign.exists_of_symmetric_odd` (**Bruck–Ryser–Chowla**). If a symmetric
  `2`-`(v, k, λ)` design exists with `v` odd, then
  `X² = (k - λ) Y² + (-1)^{(v-1)/2} λ Z²` has a nontrivial integer solution.
* `BRC.isSumTwoSquares_of_projectivePlane` (**Bruck–Ryser**). If a projective plane of order
  `n ≡ 1, 2 (mod 4)` exists (a symmetric `2`-`(n² + n + 1, n + 1, 1)` design), then `n` is a sum
  of two squares. So there is no projective plane of order `6` (`BRC.no_projectivePlane_six`) or
  `14`.

**Proof.** For `x ∈ ℚ^v` put `L = x N`, so `∑ L_j² = n ∑ x_i² + λ (∑ x_i)²`. Write
`n = a² + b² + c² + d²` (Lagrange) and group the variables in fours: with `y = B x` blockwise,
`B` the matrix of quaternion multiplication by `a + bi + cj + dk`, Euler's identity gives
`n ∑ x_i² = ∑ y_i²`, and the `x_i` are rational linear forms in the `y_i`. For `v = 4m + 1`, keep
`x_v = 1` outside the blocks; for `v = 4m + 3`, adjoin a variable `x_{v+1}` and add
`n x_{v+1}²` to both sides. Then eliminate: choose the `y`'s with `L_j² = y_j²` for all but one
`j`, cancel, and clear denominators in the identity that remains.

## References

* R. H. Bruck and H. J. Ryser, *The nonexistence of certain finite projective planes*, Canad.
  J. Math. 1 (1949).
* S. Chowla and H. J. Ryser, *Combinatorial problems*, Canad. J. Math. 2 (1950).
* M. Hall, *Combinatorial Theory*, 2nd ed., Wiley (1986), §10.3.
* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Theorem 19.11.
-/

open Finset Matrix

namespace BRC

/-! ### Affine functions and Lagrange's elimination -/

/-- `f` is an affine function of `y ∈ ℚ^r`. -/
def IsAff {r : ℕ} (f : (Fin r → ℚ) → ℚ) : Prop :=
  ∃ (a : Fin r → ℚ) (b : ℚ), ∀ y, f y = ∑ i, a i * y i + b

variable {r : ℕ}

theorem isAff_const (c : ℚ) : IsAff fun _ : Fin r → ℚ => c :=
  ⟨0, c, fun y => by simp⟩

theorem isAff_coord (i : Fin r) : IsAff fun y : Fin r → ℚ => y i :=
  ⟨Pi.single i 1, 0, fun y => by simp [Pi.single_apply]⟩

theorem IsAff.add {f g : (Fin r → ℚ) → ℚ} (hf : IsAff f) (hg : IsAff g) :
    IsAff fun y => f y + g y := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨a', b', hab'⟩ := hg
  exact ⟨a + a', b + b', fun y => by
    simp only [hab, hab', Pi.add_apply, add_mul, sum_add_distrib]; ring⟩

theorem IsAff.mul_const {f : (Fin r → ℚ) → ℚ} (hf : IsAff f) (c : ℚ) :
    IsAff fun y => f y * c := by
  obtain ⟨a, b, hab⟩ := hf
  exact ⟨fun i => a i * c, b * c, fun y => by
    simp only [hab, add_mul, sum_mul]; congr 1; exact sum_congr rfl fun i _ => by ring⟩

theorem isAff_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin r → ℚ) → ℚ}
    (hf : ∀ i ∈ s, IsAff (f i)) : IsAff fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAff_const (r := r) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- Substituting an affine function for the first coordinate. -/
theorem IsAff.comp_cons {f : (Fin (r + 1) → ℚ) → ℚ} (hf : IsAff f) {φ : (Fin r → ℚ) → ℚ}
    (hφ : IsAff φ) : IsAff fun y => f (Fin.cons (φ y) y) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨α, β, hαβ⟩ := hφ
  refine ⟨fun i => a 0 * α i + a i.succ, a 0 * β + b, fun y => ?_⟩
  change f _ = _
  rw [hab, Fin.sum_univ_succ, Fin.cons_zero, hαβ]
  simp only [Fin.cons_succ, add_mul, sum_add_distrib, mul_add, mul_sum]
  rw [show ∑ i, a 0 * α i * y i = ∑ i, a 0 * (α i * y i) from
    sum_congr rfl fun i _ => by ring]
  ring

/-- **Lagrange's elimination.** Affine functions `f₁, …, f_r` of `y ∈ ℚ^r` admit a `y` with
`f_j(y)² = y_j²` for all `j`. -/
theorem elim : ∀ (r : ℕ) (f : Fin r → (Fin r → ℚ) → ℚ), (∀ j, IsAff (f j)) →
    ∃ y : Fin r → ℚ, ∀ j, f j y ^ 2 = y j ^ 2
  | 0, _, _ => ⟨Fin.elim0, fun j => j.elim0⟩
  | r + 1, f, hf => by
    obtain ⟨a, b, hab⟩ := hf 0
    set c := a 0
    set ε : ℚ := if c = 1 then -1 else 1
    have hε : ε ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
    have hεc : ε - c ≠ 0 := by
      simp only [ε]; split_ifs with h
      · rw [h]; norm_num
      · exact sub_ne_zero.2 (Ne.symm h)
    set φ : (Fin r → ℚ) → ℚ := fun y' => (∑ i, a i.succ * y' i + b) / (ε - c)
    have hφ : IsAff φ := by
      have h1 : IsAff fun y' : Fin r → ℚ => ∑ i, a i.succ * y' i + b :=
        ⟨fun i => a i.succ, b, fun _ => rfl⟩
      have := h1.mul_const (ε - c)⁻¹
      simpa only [φ, div_eq_mul_inv] using this
    obtain ⟨y', hy'⟩ := elim r (fun j y' => f j.succ (Fin.cons (φ y') y'))
      fun j => (hf j.succ).comp_cons hφ
    refine ⟨Fin.cons (φ y') y', fun j => Fin.cases ?_ (fun j => ?_) j⟩
    · rw [hab, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hrest : ∑ i, a i.succ * y' i + b = (ε - c) * φ y' := by
        simp only [φ]; field_simp
      calc (a 0 * φ y' + ∑ i, a i.succ * y' i + b) ^ 2 = (a 0 * φ y' + (ε - c) * φ y') ^ 2 := by
            rw [add_assoc, hrest]
        _ = ε ^ 2 * φ y' ^ 2 := by ring
        _ = φ y' ^ 2 := by rw [hε, one_mul]
    · simpa only [Fin.cons_succ] using hy' j

/-! ### Quaternion blocks -/

/-- Left multiplication by the quaternion `a + b i + c j + d k`. -/
def quat (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

/-- **Euler's four-square identity.** -/
theorem sum_quat_sq (a b c d : ℚ) (y : Fin 4 → ℚ) :
    ∑ i, (∑ k, quat a b c d i k * y k) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ k, y k ^ 2 := by
  simp [quat, Fin.sum_univ_four]
  ring

variable {m : ℕ}

/-- The blockwise linear change of variables `x = B y / s`. -/
def blk (a b c d : ℚ) (Y : Fin m × Fin 4 → ℚ) (p : Fin m × Fin 4) : ℚ :=
  (∑ k, quat a b c d p.2 k * Y (p.1, k)) / (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)

theorem mul_sum_blk_sq {a b c d : ℚ} (hs : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0)
    (Y : Fin m × Fin 4 → ℚ) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ p, blk a b c d Y p ^ 2 = ∑ p, Y p ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := sum_quat_sq a b c d fun k => Y (i, k)
  simp only [blk, div_pow, ← Finset.sum_div]
  rw [h]
  field_simp

theorem isAff_blk (a b c d : ℚ) {Y : (Fin r → ℚ) → Fin m × Fin 4 → ℚ}
    (hY : ∀ p, IsAff fun y => Y y p) (p : Fin m × Fin 4) :
    IsAff fun y => blk a b c d (Y y) p := by
  have : IsAff fun y => ∑ k, Y y (p.1, k) * quat a b c d p.2 k :=
    isAff_sum _ fun k _ => (hY (p.1, k)).mul_const _
  have h2 := this.mul_const (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)⁻¹
  have heq : (fun y => blk a b c d (Y y) p) = fun y =>
      (∑ k, Y y (p.1, k) * quat a b c d p.2 k) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)⁻¹ := by
    funext y
    simp only [blk, div_eq_mul_inv]
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  rw [heq]; exact h2

/-! ### The quadratic form of `N` -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `‖x N‖² = n ‖x‖² + λ (∑ x)²` when `N Nᵀ = n I + λ J`. -/
theorem sum_sq_vecMul {N : Matrix κ κ ℚ} {n l : ℚ}
    (hN : N * Nᵀ = n • (1 : Matrix κ κ ℚ) + l • SymmetricDesign.J κ ℚ) (x : κ → ℚ) :
    ∑ j, (∑ i, x i * N i j) ^ 2 = n * ∑ i, x i ^ 2 + l * (∑ i, x i) ^ 2 := by
  have hent : ∀ i k, ∑ j, N i j * N k j = n * (if i = k then 1 else 0) + l := by
    intro i k
    have := congrFun (congrFun hN i) k
    simpa [Matrix.mul_apply, Matrix.one_apply, SymmetricDesign.J] using this
  calc ∑ j, (∑ i, x i * N i j) ^ 2 = ∑ j, ∑ i, ∑ k, x i * x k * (N i j * N k j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, x i * x k * ∑ j, N i j * N k j := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ = ∑ i, ∑ k, (n * (if i = k then x i * x k else 0) + l * (x i * x k)) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
        rw [hent]; split_ifs <;> ring
    _ = n * ∑ i, x i ^ 2 + l * (∑ i, x i) ^ 2 := by
        simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte, sq,
          sum_mul_sum]

/-! ### Clearing denominators -/

theorem int_of_rat_one {n l : ℤ} {A W : ℚ} (h : A ^ 2 = n + l * W ^ 2) :
    ∃ X Y Z : ℤ, Y ≠ 0 ∧ X ^ 2 = n * Y ^ 2 + l * Z ^ 2 := by
  refine ⟨A.num * W.den, A.den * W.den, W.num * A.den, by positivity, ?_⟩
  have hA : (A.num : ℚ) = A * A.den := (Rat.mul_den_eq_num A).symm
  have hW : (W.num : ℚ) = W * W.den := (Rat.mul_den_eq_num W).symm
  have : ((A.num * W.den : ℤ) : ℚ) ^ 2 =
      n * ((A.den * W.den : ℤ) : ℚ) ^ 2 + l * ((W.num * A.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [hA, hW]
    linear_combination ((A.den : ℚ) * W.den) ^ 2 * h
  exact_mod_cast this

theorem int_of_rat_three {n l : ℤ} {s W : ℚ} (h : n * s ^ 2 = 1 + l * W ^ 2) :
    ∃ X Y Z : ℤ, X ≠ 0 ∧ X ^ 2 = n * Y ^ 2 - l * Z ^ 2 := by
  refine ⟨s.den * W.den, s.num * W.den, W.num * s.den, by positivity, ?_⟩
  have hs : (s.num : ℚ) = s * s.den := (Rat.mul_den_eq_num s).symm
  have hW : (W.num : ℚ) = W * W.den := (Rat.mul_den_eq_num W).symm
  have : ((s.den * W.den : ℤ) : ℚ) ^ 2 =
      n * ((s.num * W.den : ℤ) : ℚ) ^ 2 - l * ((W.num * s.den : ℤ) : ℚ) ^ 2 := by
    push_cast
    rw [hs, hW]
    linear_combination -((s.den : ℚ) * W.den) ^ 2 * h
  exact_mod_cast this

/-! ### The two cases -/

/-- **Bruck–Ryser–Chowla, `v ≡ 1 (mod 4)`.** -/
theorem exists_of_one_mod_four {N : Matrix κ κ ℚ} {n l : ℕ} (hn : 0 < n)
    (hN : N * Nᵀ = (n : ℚ) • (1 : Matrix κ κ ℚ) + (l : ℚ) • SymmetricDesign.J κ ℚ)
    (hv : Fintype.card κ % 4 = 1) :
    ∃ X Y Z : ℤ, Y ≠ 0 ∧ X ^ 2 = n * Y ^ 2 + l * Z ^ 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  set mm := Fintype.card κ / 4
  have hcard : Fintype.card κ = Fintype.card (Option (Fin mm × Fin 4)) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  let e : κ ≃ Option (Fin mm × Fin 4) := Fintype.equivOfCardEq hcard
  set A : ℚ := (a : ℚ); set B : ℚ := (b : ℚ); set C : ℚ := (c : ℚ); set D : ℚ := (d : ℚ)
  have hs : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = n := by
    simp only [A, B, C, D]; exact_mod_cast habcd
  have hs0 : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 ≠ 0 := by rw [hs]; exact_mod_cast hn.ne'
  let F := finProdFinEquiv (m := mm) (n := 4)
  let Yof : (Fin (mm * 4) → ℚ) → Fin mm × Fin 4 → ℚ := fun y p => y (F p)
  let xof : (Fin (mm * 4) → ℚ) → κ → ℚ := fun y t => (e t).elim 1 (blk A B C D (Yof y))
  let L : (Fin (mm * 4) → ℚ) → κ → ℚ := fun y t => ∑ i, xof y i * N i t
  have hxaff : ∀ i, IsAff fun y => xof y i := by
    intro i
    simp only [xof]
    cases e i with
    | none => exact isAff_const 1
    | some p => exact isAff_blk A B C D (fun q => isAff_coord (F q)) p
  have hLaff : ∀ t, IsAff fun y => L y t := fun t =>
    isAff_sum _ fun i _ => (hxaff i).mul_const _
  obtain ⟨y, hy⟩ := elim (mm * 4) (fun j y => L y (e.symm (some (F.symm j))))
    fun j => hLaff _
  -- the identity
  have hq := sum_sq_vecMul hN (xof y)
  have hreindex : ∀ g : κ → ℚ, ∑ t, g t = g (e.symm none) + ∑ j, g (e.symm (some (F.symm j))) := by
    intro g
    rw [← e.symm.sum_comp, Fintype.sum_option, ← F.symm.sum_comp]
  rw [hreindex fun t => L y t ^ 2, hreindex fun t => xof y t ^ 2] at hq
  simp only [hy] at hq
  have hx0 : xof y (e.symm none) = 1 := by simp [xof]
  have hxs : ∀ j, xof y (e.symm (some (F.symm j))) = blk A B C D (Yof y) (F.symm j) := by
    intro j; simp [xof]
  rw [hx0] at hq
  simp only [hxs] at hq
  have hblk := mul_sum_blk_sq hs0 (Yof y)
  rw [← F.symm.sum_comp, ← F.symm.sum_comp] at hblk
  simp only [Yof, Equiv.apply_symm_apply] at hblk
  rw [hs] at hblk
  have key : L y (e.symm none) ^ 2 = n + l * (∑ i, xof y i) ^ 2 := by
    have : (n : ℚ) * (1 + ∑ j, blk A B C D (Yof y) (F.symm j) ^ 2) =
        n + ∑ j, y j ^ 2 := by rw [mul_add, mul_one, hblk]
    linear_combination hq + this
  obtain ⟨X, Y, Z, hY, h⟩ := int_of_rat_one (n := n) (l := l) (by exact_mod_cast key)
  exact ⟨X, Y, Z, hY, by exact_mod_cast h⟩

/-- **Bruck–Ryser–Chowla, `v ≡ 3 (mod 4)`.** -/
theorem exists_of_three_mod_four {N : Matrix κ κ ℚ} {n l : ℕ} (hn : 0 < n)
    (hN : N * Nᵀ = (n : ℚ) • (1 : Matrix κ κ ℚ) + (l : ℚ) • SymmetricDesign.J κ ℚ)
    (hv : Fintype.card κ % 4 = 3) :
    ∃ X Y Z : ℤ, X ≠ 0 ∧ X ^ 2 = n * Y ^ 2 - l * Z ^ 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  set mm := Fintype.card κ / 4 + 1
  have hcard : Fintype.card (Option κ) = Fintype.card (Fin mm × Fin 4) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  let e : Option κ ≃ Fin mm × Fin 4 := Fintype.equivOfCardEq hcard
  let σ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  set A : ℚ := (a : ℚ); set B : ℚ := (b : ℚ); set C : ℚ := (c : ℚ); set D : ℚ := (d : ℚ)
  have hs : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = n := by
    simp only [A, B, C, D]; exact_mod_cast habcd
  have hs0 : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 ≠ 0 := by rw [hs]; exact_mod_cast hn.ne'
  let Yfull : (Fin (Fintype.card κ) → ℚ) → Option κ → ℚ := fun y o => o.elim 1 fun t => y (σ t)
  let Yb : (Fin (Fintype.card κ) → ℚ) → Fin mm × Fin 4 → ℚ := fun y p => Yfull y (e.symm p)
  let xfull : (Fin (Fintype.card κ) → ℚ) → Option κ → ℚ := fun y o => blk A B C D (Yb y) (e o)
  let L : (Fin (Fintype.card κ) → ℚ) → κ → ℚ := fun y t => ∑ i, xfull y (some i) * N i t
  have hYaff : ∀ p, IsAff fun y => Yb y p := by
    intro p
    simp only [Yb, Yfull]
    cases e.symm p with
    | none => exact isAff_const 1
    | some t => exact isAff_coord (σ t)
  have hLaff : ∀ t, IsAff fun y => L y t := fun t =>
    isAff_sum _ fun i _ => (isAff_blk A B C D hYaff _).mul_const _
  obtain ⟨y, hy⟩ := elim (Fintype.card κ) (fun j y => L y (σ.symm j)) fun j => hLaff _
  have hq := sum_sq_vecMul hN (fun t => xfull y (some t))
  have hL : ∑ t, L y t ^ 2 = ∑ j, y j ^ 2 := by
    rw [← σ.symm.sum_comp]; exact sum_congr rfl fun j _ => hy j
  -- `n ∑_o x_o² = ∑_o Y_o² = 1 + ∑ y²`
  have hblk := mul_sum_blk_sq hs0 (Yb y)
  rw [hs] at hblk
  have h1 : ∑ p, blk A B C D (Yb y) p ^ 2 = ∑ o, xfull y o ^ 2 := by
    rw [← e.sum_comp]
  have h2 : ∑ p, Yb y p ^ 2 = 1 + ∑ j, y j ^ 2 := by
    rw [← e.sum_comp]
    simp only [Yb, Equiv.symm_apply_apply, Yfull, Fintype.sum_option, Option.elim_none,
      Option.elim_some, one_pow]
    rw [← σ.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
  rw [h1, h2, Fintype.sum_option] at hblk
  rw [hL] at hq
  have key : (n : ℚ) * xfull y none ^ 2 = 1 + l * (∑ i, xfull y (some i)) ^ 2 := by
    linear_combination hblk + hq
  obtain ⟨X, Y, Z, hX, h⟩ := int_of_rat_three (n := n) (l := l) (by exact_mod_cast key)
  exact ⟨X, Y, Z, hX, by exact_mod_cast h⟩

/-! ### Designs and projective planes -/

section Designs

open Designs SymmetricDesign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Bruck–Ryser–Chowla theorem.** If a symmetric `2`-`(v, k, λ)` design with `λ < k`
exists and `v` is odd, then `X² = (k - λ) Y² + (-1)^{(v-1)/2} λ Z²` has a nontrivial integer
solution. -/
theorem IsDesign.exists_of_symmetric_odd {k lam : ℕ} {B : Finset (Finset ι)}
    (hB : IsDesign 2 k lam B) (hb : #B = Fintype.card ι) (hk : 2 ≤ k) (hlk : lam < k)
    (hv : Odd (Fintype.card ι)) :
    ∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0) ∧
      X ^ 2 = ((k : ℤ) - lam) * Y ^ 2 + (-1) ^ ((Fintype.card ι - 1) / 2) * lam * Z ^ 2 := by
  have hpos : 0 < Fintype.card ι := hv.pos
  let e : ι ≃ {b // b ∈ B} := Fintype.equivOfCardEq (card_eq_card_coe hb)
  have hN := hB.incidence_mul_transpose ℚ hb hk hpos e
  have hcast : ((k - lam : ℕ) : ℚ) = (k : ℚ) - lam := by rw [Nat.cast_sub hlk.le]
  rw [← hcast] at hN
  have hcastZ : ((k - lam : ℕ) : ℤ) = (k : ℤ) - lam := by rw [Nat.cast_sub hlk.le]
  obtain ⟨t, ht⟩ := hv
  rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
  · -- `v ≡ 1 (mod 4)`
    obtain ⟨X, Y, Z, hY, h⟩ := exists_of_one_mod_four (by omega) hN (by omega)
    refine ⟨X, Y, Z, Or.inr hY, ?_⟩
    rw [show (Fintype.card ι - 1) / 2 = 2 * u by omega, pow_mul, neg_one_sq, one_pow, one_mul,
      ← hcastZ]
    exact h
  · -- `v ≡ 3 (mod 4)`
    obtain ⟨X, Y, Z, hX, h⟩ := exists_of_three_mod_four (by omega) hN (by omega)
    refine ⟨X, Y, Z, Or.inl hX, ?_⟩
    rw [show (Fintype.card ι - 1) / 2 = 2 * u + 1 by omega, ← hcastZ, h]
    have : ((-1 : ℤ)) ^ (2 * u + 1) = -1 := by rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    rw [this]; ring

/-- If `n y²` is a sum of two squares with `y ≠ 0`, so is `n`. -/
theorem sumTwoSquares_of_mul_sq {n y : ℕ} (hy : y ≠ 0) (h : ∃ a b, n * y ^ 2 = a ^ 2 + b ^ 2) :
    ∃ a b, n = a ^ 2 + b ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro q hq hq3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  have hmem : q ∈ (n * y ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hqp, dvd_mul_of_dvd_left hq.2.1 _, by positivity⟩
  have := h q hmem hq3
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hn.ne' (by positivity),
    Nat.multiplicity_pow (p := q) y 2] at this
  rw [Nat.padicValNat_def]
  exact (Nat.even_add.1 this).2 (even_two_mul _)

/-- **The Bruck–Ryser theorem.** If a projective plane of order `n ≡ 1, 2 (mod 4)` exists, given
as a symmetric `2`-`(n² + n + 1, n + 1, 1)` design, then `n` is a sum of two squares. -/
theorem isSumTwoSquares_of_projectivePlane {n : ℕ} (hn : 1 ≤ n)
    (hv : Fintype.card ι = n ^ 2 + n + 1) {B : Finset (Finset ι)} (hb : #B = Fintype.card ι)
    (hB : IsDesign 2 (n + 1) 1 B) (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ a b, n = a ^ 2 + b ^ 2 := by
  have hpos : 0 < Fintype.card ι := by omega
  let e : ι ≃ {b // b ∈ B} := Fintype.equivOfCardEq (card_eq_card_coe hb)
  have hN := hB.incidence_mul_transpose ℚ hb (by omega) hpos e
  have hcast : ((n + 1 : ℕ) : ℚ) - (1 : ℕ) = (n : ℚ) := by push_cast; ring
  rw [hcast] at hN
  have h3 : Fintype.card ι % 4 = 3 := by
    rw [hv]; rcases hmod with h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]
  obtain ⟨X, Y, Z, hX, h⟩ := exists_of_three_mod_four (by omega) hN h3
  have hsum : n * Y.natAbs ^ 2 = X.natAbs ^ 2 + Z.natAbs ^ 2 := by
    have : (n : ℤ) * Y ^ 2 = X ^ 2 + Z ^ 2 := by push_cast at h; linarith
    zify
    simpa [sq_abs] using this
  have hY : Y.natAbs ≠ 0 := by
    intro h0
    rw [h0] at hsum
    have : X.natAbs = 0 := by nlinarith [sq_nonneg Z.natAbs]
    exact hX (Int.natAbs_eq_zero.1 this)
  exact sumTwoSquares_of_mul_sq hY ⟨_, _, hsum⟩

/-- **There is no projective plane of order `6`** (Tarry, 1900; here via Bruck–Ryser): no
symmetric `2`-`(43, 7, 1)` design. -/
theorem no_projectivePlane_six (hv : Fintype.card ι = 43) {B : Finset (Finset ι)}
    (hb : #B = 43) : ¬ IsDesign 2 7 1 B := by
  intro hB
  obtain ⟨a, b, h⟩ := isSumTwoSquares_of_projectivePlane (n := 6) (by norm_num)
    (by rw [hv]; norm_num) (by rw [hb, hv]) hB (by norm_num)
  have ha : a ≤ 2 := by nlinarith
  have hb' : b ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

/-- **There is no projective plane of order `14`**: no symmetric `2`-`(211, 15, 1)` design. -/
theorem no_projectivePlane_fourteen (hv : Fintype.card ι = 211) {B : Finset (Finset ι)}
    (hb : #B = 211) : ¬ IsDesign 2 15 1 B := by
  intro hB
  obtain ⟨a, b, h⟩ := isSumTwoSquares_of_projectivePlane (n := 14) (by norm_num)
    (by rw [hv]; norm_num) (by rw [hb, hv]) hB (by norm_num)
  have ha : a ≤ 3 := by nlinarith
  have hb' : b ≤ 3 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

end Designs

end BRC
