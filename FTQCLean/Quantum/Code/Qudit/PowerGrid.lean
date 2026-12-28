/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.PowerChecks
import FTQCLean.ForMathlib.Algebra.DifferenceDegree
import Mathlib.Data.Nat.Digits.Defs

/-!
# Weighted grids for shared quantum power checks

An arbitrary number of disjoint parallel grids can be used. Commutation
is local to each grid, while the distance proof runs over their union.
Thus adding grids increases the check budget only when a larger extension
field is needed. We use the base-`q` digit sum of the exponents to keep
the minimum grid size small.
-/

open Module Finset fwdDiff

namespace QCode.PowerChecks

variable {K L B : Type*} [Field K] [Field L] [Algebra K L]
  {q b s D d : ℕ} {S : Finset ℕ}

/-- Frobenius powers are additive, so only the digit sum contributes
to the degree in mixed differences. -/
theorem degree_pow (hq : 1 < q) (τ : L →+ L) (hτ : ∀ x, τ x = x ^ q) (j : ℕ) :
    DegreeLT ((q.digits j).sum + 1) (fun x : L => x ^ j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j = 0
    · simpa [hj] using (DegreeLT.const (V := L) 0 (1 : L))
    have h := (DegreeLT.pow (R := L) (j % q)).mul
      ((ih (j / q) (Nat.div_lt_self (Nat.pos_of_ne_zero hj) hq)).map τ)
    rw [Nat.digits_eq_cons_digits_div hq hj,List.sum_cons]
    simpa only [hτ,← pow_mul,← pow_add,Nat.mod_add_div',Nat.mod_add_div] using h

variable [Fintype K]

theorem degree_check (hS : ∀ j ∈ S, ((Fintype.card K).digits j).sum ≤ D)
    (c : K) (f : Module.Dual K (S → L)) :
    DegreeLT (D + 1) (fun y => c + f (powers S y)) := by
  have hp : DegreeLT (D + 1) (powers S (L := L)) := by
    refine DegreeLT.pi fun j => ?_
    exact (degree_pow Fintype.one_lt_card
      (FiniteField.frobeniusAlgHom K L).toLinearMap.toAddMonoidHom
        (fun _ => rfl) j.val).mono (Nat.succ_le_succ (hS _ j.property))
  exact (DegreeLT.const D c).add (hp.map f.toAddMonoidHom)

variable [Fintype B]

/-- A union of affine grids satisfies the weighted moment equations
if the number of free coordinates exceeds twice the largest digit sum. -/
theorem grid_balanced (hS : ∀ j ∈ S, ((Fintype.card K).digits j).sum ≤ D)
    (hd : D + D + 1 ≤ d) (a : B → K) (ha : ∑ z, a z = 0)
    (y : Fin b → L) (u : Fin d → B → L) :
    Balanced (fun i : Fin b × (Fin d → B) => y i.1 + ∑ j, u j (i.2 j))
      (fun i => ∏ j, a (i.2 j)) S := by
  intro c e f g
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  have h := ((degree_check hS c f).mul (degree_check hS e g)).mono hd
  simpa only [mul_assoc] using h.sum_grid a ha (y i) u

omit [Fintype K] [Fintype B] in
/-- A distinct label for every site in every grid. The prefixes can
be an arbitrary subset of the possible addresses. -/
theorem grid_injective (E : ((Fin s → K) × (Fin d → K)) ≃ₗ[K] L)
    (e : Fin b ↪ (Fin s → K)) (v : B ↪ K) :
    Function.Injective (fun i : Fin b × (Fin d → B) =>
      E (e i.1,0) + ∑ j, E (0,Pi.single j (v (i.2 j)))) := by
  have he (i : Fin b × (Fin d → B)) :
      E (e i.1,0) + ∑ j, E (0,Pi.single j (v (i.2 j))) =
        E (e i.1,fun j => v (i.2 j)) := by
    rw [← map_sum,← map_add]
    congr 1
    ext j <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  intro i i' h
  simp only [he] at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (E.injective h)
  exact Prod.ext (e.injective h₁) (funext fun j => v.injective (congrFun h₂ j))

variable [FiniteDimensional K L]

/-- New finite construction. A grid has `|B|^d` sites. Any number of
grids up to the prefix capacity is allowed, with optional padding. -/
theorem grid_feasible {n k t : ℕ} {α : L}
    (hα : α ∉ Set.range (algebraMap K L)) (hc : Covers K α S (2 * t))
    (hS : ∀ j ∈ S, ((Fintype.card K).digits j).sum ≤ D)
    (hd : D + D + 1 ≤ d) (v : B ↪ K) (a : B → K)
    (ha : ∑ z, a z = 0) (ha' : ∀ z, a z ≠ 0)
    (hm : finrank K L = s + d) (hb : b ≤ Fintype.card K ^ s)
    (hn : b * Fintype.card B ^ d ≤ n)
    (hk : k ≤ b * Fintype.card B ^ d - (2 + #S * (s + d))) :
    Feasible (Fintype.card K) n k t := by
  classical
  let E : ((Fin s → K) × (Fin d → K)) ≃ₗ[K] L :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hm])
  let e : Fin b ↪ (Fin s → K) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hb))
  have h := grid_balanced hS hd a ha (fun i => E (e i,0))
    (fun j z => E (0,Pi.single j (v z)))
  exact feasible (grid_injective E e v) (fun i => prod_ne_zero_iff.mpr fun j _ => ha' (i.2 j))
    hα hc h (by simpa) (by simpa [hm])

end QCode.PowerChecks
