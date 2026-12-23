/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ReedMuller.Basic
import FTQCLean.Classical.CoveringRadius
import FTQCLean.Classical.PlessMoments

/-!
# The covering radius of the first-order Reed-Muller codes

For `m = 2k` with `k ≥ 1`, the covering radius of `R(1, m)` is `2^{m-1} - 2^{k-1}`
(`ReedMuller.Bent.coveringRadius_reedMuller_one`).

The words of `R(1, m)` are the affine functions `x ↦ a · x + b`
(`ReedMuller.Bent.mem_reedMuller_one_iff`). For a Boolean function `f` write
`W_f(a) = ∑_x (-1)^{f(x) + a · x}` for its Walsh transform. Then

* `2 d(f, a · x + b) = 2^m - (-1)^b W_f(a)` (`ReedMuller.Bent.two_mul_hammingDist`);
* **Parseval**: `∑_a W_f(a)² = 2^{2m}` (`ReedMuller.Bent.sum_walsh_sq`), so some `a` has
  `|W_f(a)| ≥ 2^k`, and `f` is within distance `2^{m-1} - 2^{k-1}` of an affine function;
* the **bent function** `f(u, v) = u · v` on `𝔽₂^k × 𝔽₂^k` has `|W_f(a)| = 2^k` for every `a`
  (`ReedMuller.Bent.walsh_bent`), so it is at distance at least `2^{m-1} - 2^{k-1}` from every
  affine function.

## References

* O. S. Rothaus, *On "bent" functions*, J. Combin. Theory Ser. A 20 (1976).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 14, §5.
-/

open Finset Module

namespace ReedMuller.Bent

/-- The sign `(-1)^t` of `t ∈ 𝔽₂`, as an integer. -/
def χ (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

@[simp] theorem χ_zero : χ 0 = 1 := rfl

@[simp] theorem χ_one : χ 1 = -1 := rfl

theorem χ_add (s t : ZMod 2) : χ (s + t) = χ s * χ t := by
  rcases LinearCode.zmod2_cases s with rfl | rfl <;>
    rcases LinearCode.zmod2_cases t with rfl | rfl <;> rfl

theorem abs_χ (t : ZMod 2) : |χ t| = 1 := by
  rcases LinearCode.zmod2_cases t with rfl | rfl <;> rfl

variable {X : Type*} [Fintype X]

/-- Signs count disagreements: `∑_x (-1)^{f(x) + g(x)} = |X| - 2 d(f, g)`. -/
theorem sum_χ_add (f g : X → ZMod 2) :
    ∑ x, χ (f x + g x) = Fintype.card X - 2 * hammingDist f g := by
  classical
  have h : ∀ x, χ (f x + g x) = 1 - 2 * (if f x ≠ g x then 1 else 0) := by
    intro x
    rcases LinearCode.zmod2_cases (f x) with h1 | h1 <;>
      rcases LinearCode.zmod2_cases (g x) with h2 | h2 <;>
      simp [h1, h2, show (1 : ZMod 2) + 1 = 0 from rfl]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_const, card_univ]
  rw [hammingDist, card_filter]
  push_cast
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Character sums over `𝔽₂^n`.** `∑_a (-1)^{a · z}` is `2^n` if `z = 0` and `0` otherwise. -/
theorem sum_χ_dotProduct (z : ι → ZMod 2) :
    ∑ a : ι → ZMod 2, χ (a ⬝ᵥ z) = if z = 0 then (2 : ℤ) ^ Fintype.card ι else 0 := by
  split_ifs with hz
  · subst hz
    simp
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    have hi1 := LinearCode.eq_one_of_ne_zero hi
    set S := ∑ a : ι → ZMod 2, χ (a ⬝ᵥ z)
    have hS : S = ∑ a : ι → ZMod 2, χ ((a + Pi.single i 1) ⬝ᵥ z) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun a => rfl).symm
    have hneg : S = -S := by
      conv_lhs => rw [hS]
      simp only [add_dotProduct, χ_add, single_dotProduct, hi1, χ_one, mul_neg,
        mul_one, sum_neg_distrib]
      rfl
    omega

/-- The affine functions form the first-order Reed-Muller code. -/
noncomputable def affine {m : ℕ} : Submodule (ZMod 2) ((Fin m → ZMod 2) → ZMod 2) where
  carrier := {c | ∃ a b, c = fun x => a ⬝ᵥ x + b}
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a + a', b + b', funext fun x => by simp only [Pi.add_apply, add_dotProduct]; ring⟩
  zero_mem' := ⟨0, 0, funext fun x => by simp⟩
  smul_mem' := by
    rintro t _ ⟨a, b, rfl⟩
    exact ⟨t • a, t • b, funext fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct]; ring⟩

/-- **The words of `R(1, m)` are the affine functions** `x ↦ a · x + b`. -/
theorem mem_reedMuller_one_iff {m : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ reedMuller 1 m ↔ ∃ a b, c = fun x => a ⬝ᵥ x + b := by
  constructor
  · intro hc
    rw [reedMuller_one] at hc
    refine (Submodule.span_le (p := affine).2 ?_ hc : _)
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, 1, funext fun x => by simp⟩
    · exact ⟨Pi.single i 1, 0, funext fun x => by simp⟩
  · rintro ⟨a, b, rfl⟩
    rw [reedMuller_one]
    have : (fun x : Fin m → ZMod 2 => a ⬝ᵥ x + b) =
        b • (1 : (Fin m → ZMod 2) → ZMod 2) + ∑ i, a i • fun x : Fin m → ZMod 2 => x i := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        Finset.sum_apply, dotProduct]
      ring
    rw [this]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inr ⟨i, rfl⟩)))

variable {m : ℕ}

/-- The Walsh transform `W_f(a) = ∑_x (-1)^{f(x) + a · x}`. -/
def walsh (f : (Fin m → ZMod 2) → ZMod 2) (a : Fin m → ZMod 2) : ℤ :=
  ∑ x, χ (f x + a ⬝ᵥ x)

/-- **Distance to an affine function**: `2 d(f, a · x + b) = 2^m - (-1)^b W_f(a)`. -/
theorem two_mul_hammingDist (f : (Fin m → ZMod 2) → ZMod 2) (a : Fin m → ZMod 2)
    (b : ZMod 2) :
    2 * (hammingDist f (fun x => a ⬝ᵥ x + b) : ℤ) = 2 ^ m - χ b * walsh f a := by
  have h := sum_χ_add f fun x => a ⬝ᵥ x + b
  have h2 : ∑ x, χ (f x + (a ⬝ᵥ x + b)) = χ b * walsh f a := by
    rw [walsh, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← add_assoc, χ_add, mul_comm]
  rw [h2, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  push_cast at h
  linear_combination h

/-- **Parseval's identity**: `∑_a W_f(a)² = 2^{2m}`. -/
theorem sum_walsh_sq (f : (Fin m → ZMod 2) → ZMod 2) :
    ∑ a, walsh f a ^ 2 = 2 ^ m * 2 ^ m := by
  have hsq : ∀ a, walsh f a ^ 2 = ∑ x, ∑ y, χ (f x + f y) * χ (a ⬝ᵥ (x + y)) := by
    intro a
    rw [walsh, sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [dotProduct_add, χ_add, χ_add, χ_add, χ_add]
    ring
  simp only [hsq]
  rw [sum_comm]
  rw [sum_congr rfl fun x _ => sum_comm]
  simp only [← mul_sum, sum_χ_dotProduct, Fintype.card_fin]
  have : ∀ x : Fin m → ZMod 2, ∑ y, χ (f x + f y) * (if x + y = 0 then (2 : ℤ) ^ m else 0) =
      2 ^ m := by
    intro x
    rw [sum_eq_single x]
    · rw [ite_eq_left (LinearCode.add_add_cancel 0 x ▸ by rw [zero_add]), ← two_mul,
        show (2 : ZMod 2) = 0 from rfl, zero_mul, χ_zero, one_mul]
    · intro y _ hyx
      rw [ite_eq_right, mul_zero]
      intro h
      exact hyx (by rw [← LinearCode.add_add_cancel y x, add_comm y x, h, zero_add])
    · simp
  rw [sum_congr rfl fun x _ => this x, sum_const, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Every Boolean function is close to an affine one**: for `m = 2k`, within distance
`2^{m-1} - 2^{k-1}` of some word of `R(1, m)`. -/
theorem exists_affine_le (k : ℕ) (hk : 1 ≤ k) (f : (Fin (k + k) → ZMod 2) → ZMod 2) :
    ∃ c ∈ reedMuller 1 (k + k), hammingDist f c ≤ 2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  obtain ⟨a, -, ha⟩ := exists_le_of_sum_le (s := univ) (f := fun _ => (2 : ℤ) ^ (k + k))
    (g := fun a => walsh f a ^ 2) univ_nonempty (by
      rw [sum_walsh_sq, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      exact le_rfl)
  have habs : (2 : ℤ) ^ k ≤ |walsh f a| := by
    have : ((2 : ℤ) ^ k) ^ 2 ≤ walsh f a ^ 2 := by rw [← pow_mul, mul_two]; exact ha
    have h := sq_le_sq.1 this
    rwa [abs_of_nonneg (by positivity)] at h
  obtain ⟨b, hb⟩ : ∃ b : ZMod 2, χ b * walsh f a = |walsh f a| := by
    rcases le_or_gt 0 (walsh f a) with h | h
    · exact ⟨0, by rw [χ_zero, one_mul, abs_of_nonneg h]⟩
    · exact ⟨1, by rw [χ_one, abs_of_neg h]; ring⟩
  refine ⟨fun x => a ⬝ᵥ x + b, mem_reedMuller_one_iff.2 ⟨a, b, rfl⟩, ?_⟩
  have h := two_mul_hammingDist f a b
  rw [hb] at h
  have h2k : (2 : ℤ) ^ (2 * k - 1) * 2 = 2 ^ (k + k) := by
    rw [← pow_succ]
    congr 1
    omega
  have h2k' : (2 : ℤ) ^ (k - 1) * 2 = 2 ^ k := by
    rw [← pow_succ]
    congr 1
    omega
  have hle : (2 : ℕ) ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [hle]
  linarith

/-! ### The bent function `u · v` -/

/-- Splitting `𝔽₂^{k + k}` into two halves. -/
def split (k : ℕ) : (Fin (k + k) → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin k → ZMod 2) where
  toFun x := (fun i => x (Fin.castAdd k i), fun i => x (Fin.natAdd k i))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i
  right_inv p := by
    ext i
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i

/-- The bent function `f(u, v) = u · v`. -/
def bent (k : ℕ) (x : Fin (k + k) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, x (Fin.castAdd k i) * x (Fin.natAdd k i)

theorem dotProduct_append {k : ℕ} (a : Fin (k + k) → ZMod 2) (u v : Fin k → ZMod 2) :
    a ⬝ᵥ Fin.append u v =
      (fun i => a (Fin.castAdd k i)) ⬝ᵥ u + (fun i => a (Fin.natAdd k i)) ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **The Walsh transform of the bent function** has absolute value `2^k` everywhere. -/
theorem walsh_bent (k : ℕ) (a : Fin (k + k) → ZMod 2) :
    walsh (bent k) a =
      χ ((fun i => a (Fin.castAdd k i)) ⬝ᵥ (fun i => a (Fin.natAdd k i))) * 2 ^ k := by
  set a₁ : Fin k → ZMod 2 := fun i => a (Fin.castAdd k i)
  set a₂ : Fin k → ZMod 2 := fun i => a (Fin.natAdd k i)
  rw [walsh, ← Equiv.sum_comp (split k).symm, Fintype.sum_prod_type]
  have hterm : ∀ u v : Fin k → ZMod 2,
      χ (bent k ((split k).symm (u, v)) + a ⬝ᵥ (split k).symm (u, v)) =
        χ (a₁ ⬝ᵥ u) * χ (v ⬝ᵥ (u + a₂)) := by
    intro u v
    change χ (bent k (Fin.append u v) + a ⬝ᵥ Fin.append u v) = _
    have hb : bent k (Fin.append u v) = u ⬝ᵥ v := by
      simp only [bent, dotProduct, Fin.append_left, Fin.append_right]
    rw [hb, dotProduct_append]
    change χ (u ⬝ᵥ v + (a₁ ⬝ᵥ u + a₂ ⬝ᵥ v)) = _
    rw [← χ_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm v u, dotProduct_comm v a₂]
    ring
  simp only [hterm, ← mul_sum, sum_χ_dotProduct, Fintype.card_fin]
  rw [sum_eq_single a₂]
  · rw [ite_eq_left (by rw [← LinearCode.add_add_cancel 0 a₂, zero_add])]
  · intro u _ hu
    rw [ite_eq_right, mul_zero]
    intro h
    exact hu (by rw [← LinearCode.add_add_cancel u a₂, h, zero_add])
  · simp

theorem abs_walsh_bent (k : ℕ) (a : Fin (k + k) → ZMod 2) : |walsh (bent k) a| = 2 ^ k := by
  rw [walsh_bent, abs_mul, abs_χ, one_mul, abs_of_nonneg (by positivity)]

/-- **The bent function is far from every affine function.** -/
theorem le_hammingDist_bent (k : ℕ) (hk : 1 ≤ k) {c : (Fin (k + k) → ZMod 2) → ZMod 2}
    (hc : c ∈ reedMuller 1 (k + k)) : 2 ^ (2 * k - 1) - 2 ^ (k - 1) ≤ hammingDist (bent k) c := by
  obtain ⟨a, b, rfl⟩ := mem_reedMuller_one_iff.1 hc
  have h := two_mul_hammingDist (bent k) a b
  have hW : χ b * walsh (bent k) a ≤ 2 ^ k := by
    calc χ b * walsh (bent k) a ≤ |χ b * walsh (bent k) a| := le_abs_self _
      _ = 2 ^ k := by rw [abs_mul, abs_χ, one_mul, abs_walsh_bent]
  have h2k : (2 : ℤ) ^ (2 * k - 1) * 2 = 2 ^ (k + k) := by
    rw [← pow_succ]
    congr 1
    omega
  have h2k' : (2 : ℤ) ^ (k - 1) * 2 = 2 ^ k := by
    rw [← pow_succ]
    congr 1
    omega
  have hle : (2 : ℕ) ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [hle]
  linarith

/-- **The covering radius of `R(1, 2k)` is `2^{2k-1} - 2^{k-1}`.** -/
theorem coveringRadius_reedMuller_one (k : ℕ) (hk : 1 ≤ k) :
    ClassicalCode.coveringRadius (reedMuller 1 (k + k) : Set ((Fin (k + k) → ZMod 2) → ZMod 2)) =
      2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  have hcov : ClassicalCode.Covers (reedMuller 1 (k + k) : Set ((Fin (k + k) → ZMod 2) → ZMod 2))
      (2 ^ (2 * k - 1) - 2 ^ (k - 1)) := fun y => exists_affine_le k hk y
  refine le_antisymm (Nat.sInf_le hcov) (le_csInf ⟨_, hcov⟩ fun ρ hρ => ?_)
  obtain ⟨c, hc, hd⟩ := hρ (bent k)
  exact (le_hammingDist_bent k hk hc).trans hd

end ReedMuller.Bent
