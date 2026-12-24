/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Philip Hall's theorem on the Möbius function

Let `η = ζ - 1` be the strict zeta function of a locally finite poset, so `η a b = 1` iff `a < b`.

* `η ^ k a b` is the number of strict chains `a = x₀ < x₁ < ⋯ < x_k = b`.
* `η ^ k a b = 0` once `k > #(Ioc a b)`, so on a finite poset `η` is nilpotent.
* **Philip Hall (1936).** On a finite poset, `μ = ζ⁻¹ = (1 + η)⁻¹ = ∑_k (-η) ^ k`. Thus
  `μ a b = ∑_k (-1) ^ k c_k (a, b)`, where `c_k (a, b)` counts strict chains of length `k`
  from `a` to `b`.

This gives an explicit formula for the Möbius function of
`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`, one of the examples asked for there.

## Main results

* `PhilipHall.eta_pow_eq_zero`: `η ^ k a b = 0` for `k > #(Ioc a b)`.
* `PhilipHall.mu_eq_sum`: `μ = ∑_{k < |α|} (-η) ^ k`.
* `PhilipHall.eta_pow_apply`: `η ^ k a b` counts strict chains of length `k`.
* `PhilipHall.mu_apply_eq_sum_chains`: `μ a b = ∑_k (-1) ^ k c_k (a, b)`.

## References

* P. Hall, *The Eulerian functions of a group*, Quart. J. Math. 7 (1936), 134–151.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie 2 (1964), 340–368.
-/

open Finset IncidenceAlgebra

namespace PhilipHall

variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [DecidableLE α]

variable (𝕜) in
/-- The strict zeta function `η = ζ - 1`. -/
def eta : IncidenceAlgebra 𝕜 α := zeta 𝕜 - 1

omit [LocallyFiniteOrder α] in
lemma eta_apply (a b : α) : eta 𝕜 a b = if a ≤ b ∧ a ≠ b then 1 else 0 := by
  rw [eta, IncidenceAlgebra.sub_apply, zeta_apply, IncidenceAlgebra.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · by_cases h : a ≤ b <;> simp [h, hab]

/-- `η ^ k a b = 0` once `k` exceeds the number of elements of `(a, b]`. -/
theorem eta_pow_eq_zero {k : ℕ} {a b : α} (h : #(Ioc a b) < k) : (eta 𝕜 ^ k) a b = 0 := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, IncidenceAlgebra.mul_apply]
    refine sum_eq_zero fun x hx => ?_
    rw [eta_apply]
    split_ifs with hxb'
    · have hxb := lt_of_le_of_ne hxb'.1 hxb'.2
      have hax := (mem_Icc.1 hx).1
      have hsub : Ioc a x ⊂ Ioc a b :=
        (ssubset_iff_of_subset (Ioc_subset_Ioc_right hxb.le)).2
          ⟨b, mem_Ioc.2 ⟨lt_of_le_of_lt hax hxb, le_rfl⟩,
            fun hb => lt_irrefl _ (lt_of_lt_of_le hxb (mem_Ioc.1 hb).2)⟩
      have := card_lt_card hsub
      rw [ih (by omega), zero_mul]
    · rw [mul_zero]

lemma neg_eta_pow (k : ℕ) : (-eta 𝕜 : IncidenceAlgebra 𝕜 α) ^ k = ((-1 : ℤ) ^ k) • eta 𝕜 ^ k := by
  rw [neg_pow, zsmul_eq_mul]
  push_cast
  rfl

/-- **Philip Hall.** On a finite poset, `μ = (1 + η)⁻¹ = ∑_{k < |α|} (-η) ^ k`. -/
theorem mu_eq_sum [Fintype α] :
    (mu 𝕜 : IncidenceAlgebra 𝕜 α) = ∑ k ∈ range (Fintype.card α), (-eta 𝕜) ^ k := by
  have hnil : (eta 𝕜 : IncidenceAlgebra 𝕜 α) ^ Fintype.card α = 0 := by
    ext a b _
    rw [IncidenceAlgebra.zero_apply]
    exact eta_pow_eq_zero (card_lt_univ_of_notMem (x := a) fun h => (mem_Ioc.1 h).1.false)
  set S := ∑ k ∈ range (Fintype.card α), (-eta 𝕜 : IncidenceAlgebra 𝕜 α) ^ k
  have hS : S * zeta 𝕜 = 1 := by
    have := geom_sum_mul_neg (-eta 𝕜 : IncidenceAlgebra 𝕜 α) (Fintype.card α)
    rw [sub_neg_eq_add, neg_pow, hnil, mul_zero, sub_zero] at this
    rwa [show (1 : IncidenceAlgebra 𝕜 α) + eta 𝕜 = zeta 𝕜 by rw [eta, add_sub_cancel]] at this
  calc mu 𝕜 = (S * zeta 𝕜) * mu 𝕜 := by rw [hS, one_mul]
    _ = S := by rw [mul_assoc, zeta_mul_mu, mul_one]

/-- Evaluation of incidence functions at `(a, b)` as an additive map. -/
def evalAt (a b : α) : IncidenceAlgebra 𝕜 α →+ 𝕜 where
  toFun f := f a b
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **Philip Hall**, pointwise. -/
theorem mu_apply_eq_sum [Fintype α] (a b : α) :
    mu 𝕜 a b = ∑ k ∈ range (Fintype.card α), ((-1 : ℤ) ^ k) • (eta 𝕜 ^ k) a b := by
  have := congrArg (evalAt (𝕜 := 𝕜) a b) (mu_eq_sum (𝕜 := 𝕜) (α := α))
  rw [map_sum] at this
  refine this.trans (sum_congr rfl fun k _ => ?_)
  rw [neg_eta_pow]
  rfl

/-! ### Strict chains -/

/-- Strict chains `a = x₀ < x₁ < ⋯ < x_k = b`. -/
abbrev Chain (k : ℕ) (a b : α) :=
  {f : Fin (k + 1) → α // StrictMono f ∧ f 0 = a ∧ f (Fin.last k) = b}

omit [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α] in
lemma le_of_chain {k : ℕ} {a b : α} (f : Chain k a b) : a ≤ b := by
  obtain ⟨f, hf, rfl, rfl⟩ := f
  exact hf.monotone (Fin.zero_le _)

omit [LocallyFiniteOrder α] [DecidableEq α] [DecidableLE α] in
lemma strictMono_snoc {k : ℕ} {g : Fin (k + 1) → α} (hg : StrictMono g) {b : α}
    (hb : g (Fin.last k) < b) : StrictMono (Fin.snoc (α := fun _ => α) g b) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  induction i using Fin.lastCases with
  | last => rwa [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    exact hg Fin.castSucc_lt_succ

/-- Chains of length `k + 1` ending at `b` through `x` are chains of length `k` ending at `x`. -/
def fiberEquiv {k : ℕ} {a b x : α} (hxb : x < b) :
    {f : Chain (k + 1) a b // f.val (Fin.last k).castSucc = x} ≃ Chain k a x where
  toFun f := ⟨Fin.init f.val.val, f.val.property.1.comp (Fin.strictMono_castSucc), by
    rw [Fin.init, Fin.castSucc_zero]; exact f.val.property.2.1, f.property⟩
  invFun g := ⟨⟨Fin.snoc (α := fun _ => α) g.val b,
    strictMono_snoc g.property.1 (by rw [g.property.2.2]; exact hxb),
    by
      have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := Fin.ext (by simp)
      rw [h0]
      exact (Fin.snoc_castSucc (α := fun _ => α) (p := g.val) (x := b) (i := 0)).trans
        g.property.2.1,
    Fin.snoc_last _ _⟩,
    (Fin.snoc_castSucc (α := fun _ => α) (p := g.val) (x := b) (i := Fin.last k)).trans
      g.property.2.2⟩
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext
    exact (congrArg (Fin.snoc (α := fun _ => α) (Fin.init f.val.val)) f.val.property.2.2.symm).trans
      (Fin.snoc_init_self _)
  right_inv g := Subtype.ext (Fin.init_snoc (α := fun _ => α) b g.val)

variable [Finite α]

instance (k : ℕ) (a b : α) : Finite (Chain k a b) := Subtype.finite

/-- **Chains.** `η ^ k a b` is the number of strict chains `a = x₀ < ⋯ < x_k = b`. -/
theorem eta_pow_apply (k : ℕ) (a b : α) : (eta 𝕜 ^ k) a b = (Nat.card (Chain k a b) : 𝕜) := by
  classical
  have := Fintype.ofFinite α
  induction k generalizing b with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply]
    split_ifs with hab
    · subst hab
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have : Unique (Chain 0 a a) :=
        ⟨⟨⟨fun _ => a, Subsingleton.strictMono _, rfl, rfl⟩⟩, fun f => Subtype.ext (funext
          fun i => by rw [Subsingleton.elim i 0]; exact f.property.2.1)⟩
      rw [Nat.card_unique, Nat.cast_one]
    · have : IsEmpty (Chain 0 a b) := ⟨fun f => hab (f.property.2.1.symm.trans f.property.2.2)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  | succ k ih =>
    rw [pow_succ, IncidenceAlgebra.mul_apply]
    let φ : Chain (k + 1) a b → α := fun f => f.val (Fin.last k).castSucc
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma, Nat.cast_sum]
    have hfib : ∀ x : α, Nat.card {f // φ f = x} = if x < b then Nat.card (Chain k a x) else 0 := by
      intro x
      split_ifs with hxb
      · exact Nat.card_congr (fiberEquiv hxb)
      · have : IsEmpty {f // φ f = x} := ⟨fun f => hxb (by
          have h1 := f.val.property.1 (Fin.castSucc_lt_last (Fin.last k))
          rw [f.val.property.2.2] at h1
          have h2 : φ f.val = x := f.property
          rw [← h2]
          exact h1)⟩
        exact Nat.card_of_isEmpty
    simp only [hfib]
    rw [← sum_subset (subset_univ (Icc a b))]
    · refine sum_congr rfl fun x _ => ?_
      rw [ih, eta_apply]
      split_ifs with h1 h2 h2 <;> simp_all [lt_iff_le_and_ne]
    · intro x _ hx
      split_ifs with hxb
      · have : IsEmpty (Chain k a x) := ⟨fun f => hx (mem_Icc.2 ⟨le_of_chain f, hxb.le⟩)⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero]
      · rw [Nat.cast_zero]

omit [DecidableLE α] [Finite α] in
/-- **Philip Hall.** `μ a b = ∑_k (-1) ^ k c_k (a, b)`, where `c_k (a, b)` is the number of
strict chains `a = x₀ < x₁ < ⋯ < x_k = b`. -/
theorem mu_apply_eq_sum_chains [Fintype α] (a b : α) :
    mu 𝕜 a b = ∑ k ∈ range (Fintype.card α), (-1 : 𝕜) ^ k * Nat.card (Chain k a b) := by
  classical
  rw [mu_apply_eq_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [eta_pow_apply, zsmul_eq_mul]
  push_cast
  rfl

end PhilipHall
