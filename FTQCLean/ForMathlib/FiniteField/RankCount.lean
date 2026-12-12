/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SubspaceCount
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counting linear maps and matrices of given rank over a finite field

Over a field with `q` elements, with `dim V = n` and `dim W = m`, the number of linear maps
`V → W` of rank `r ≤ n` is (Landsberg 1893)

  `[n, r]_q · ∏_{i < r} (q ^ m - q ^ i)`.

A map of rank `r` is determined by its kernel `N`, an `(n - r)`-dimensional subspace of `V`, and
the injective map `V ⧸ N → W` it induces. Injective maps from an `r`-dimensional space to `W`
correspond, through a basis, to linearly independent `r`-tuples in `W`.

## Main results

* `RankCount.card_injective`: there are `∏_{i < r} (q ^ m - q ^ i)` injective linear maps from an
  `r`-dimensional space to `W`.
* `RankCount.card_rank`: the number of linear maps `V → W` of rank `r`.
* `RankCount.card_matrix_rank`: the number of `m × n` matrices of rank `r`.

## References

* G. Landsberg, *Ueber eine Anzahlbestimmung und eine damit zusammenhängende Reihe*,
  J. Reine Angew. Math. 111 (1893), 87–88.
-/

open Module Submodule SubspaceCount

namespace RankCount

variable {K : Type*} [Field K] [Fintype K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup W] [Module K W] [Finite W]

/-- Injective maps out of a space with a basis are linearly independent tuples. -/
noncomputable def injEquiv {Q : Type*} [AddCommGroup Q] [Module K Q] {r : ℕ}
    (b : Basis (Fin r) K Q) :
    {g : Q →ₗ[K] W // Function.Injective g} ≃ {s : Fin r → W // LinearIndependent K s} where
  toFun g := ⟨g.1 ∘ b, b.linearIndependent.map' g.1 (LinearMap.ker_eq_bot.2 g.2)⟩
  invFun s := ⟨b.constr K s.1, by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Basis.constr_apply_fintype] at hx
    have h0 := Fintype.linearIndependent_iff.1 s.2 _ hx
    rw [mem_bot, ← b.equivFun.map_eq_zero_iff]
    exact funext h0⟩
  left_inv g := Subtype.ext (b.ext fun i => b.constr_basis K _ i)
  right_inv s := Subtype.ext (funext fun i => b.constr_basis K _ i)

/-- There are `∏_{i < r} (q ^ m - q ^ i)` injective linear maps from an `r`-dimensional space to
an `m`-dimensional one. -/
theorem card_injective {Q : Type*} [AddCommGroup Q] [Module K Q] [Module.Finite K Q] {r : ℕ}
    (hQ : finrank K Q = r) (hr : r ≤ finrank K W) :
    Nat.card {g : Q →ₗ[K] W // Function.Injective g} =
      ∏ i : Fin r, (Fintype.card K ^ finrank K W - Fintype.card K ^ i.val) := by
  rw [Nat.card_congr (injEquiv (finBasisOfFinrankEq K Q hQ)), card_linearIndependent hr]

variable (K V W) in
/-- Linear maps of rank `r`. -/
def RankMaps (r : ℕ) : Type _ := {f : V →ₗ[K] W // finrank K (LinearMap.range f) = r}

/-- The kernel of a map of rank `r`. -/
noncomputable def kerGr {r : ℕ} (f : RankMaps K V W r) : Gr K V (finrank K V - r) :=
  ⟨LinearMap.ker f.1, by
    have := LinearMap.finrank_range_add_finrank_ker f.1
    rw [f.2] at this
    omega⟩

/-- The maps with kernel `N` are the injective maps out of `V ⧸ N`. -/
noncomputable def fiberEquiv {r : ℕ} (hr : r ≤ finrank K V) (N : Gr K V (finrank K V - r)) :
    {f : RankMaps K V W r // kerGr f = N} ≃ {g : (V ⧸ N.1) →ₗ[K] W // Function.Injective g} where
  toFun f := ⟨N.1.liftQ f.1.1 (congrArg Subtype.val f.2).ge,
    LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ (congrArg Subtype.val f.2).le)⟩
  invFun g := ⟨⟨g.1 ∘ₗ N.1.mkQ, by
      rw [LinearMap.range_comp_of_range_eq_top _ (range_mkQ _),
        LinearMap.finrank_range_of_inj g.2]
      have := N.1.finrank_quotient_add_finrank
      rw [N.2] at this
      omega⟩, by
    apply Subtype.ext
    change LinearMap.ker (g.1 ∘ₗ N.1.mkQ) = N.1
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.2 g.2]
    exact ker_mkQ _⟩
  left_inv f := Subtype.ext (Subtype.ext (liftQ_mkQ _ _ _))
  right_inv g := Subtype.ext (linearMap_qext _ (liftQ_mkQ _ _ _))

/-- **Landsberg.** The number of linear maps `V → W` of rank `r` is
`#Gr(n - r, V) · ∏_{i < r} (q ^ m - q ^ i)`. -/
theorem card_rank_eq_mul {r : ℕ} (hr : r ≤ finrank K V) (hrW : r ≤ finrank K W) :
    Nat.card (RankMaps K V W r) = Nat.card (Gr K V (finrank K V - r)) *
      ∏ i : Fin r, (Fintype.card K ^ finrank K W - Fintype.card K ^ i.val) := by
  classical
  have : Finite (Gr K V (finrank K V - r)) := by
    unfold Gr; infer_instance
  let _ := Fintype.ofFinite (Gr K V (finrank K V - r))
  have : Finite (RankMaps K V W r) :=
    Finite.of_injective (fun f : RankMaps K V W r => (f.1 : V → W))
      fun f g h => Subtype.ext (LinearMap.ext (congrFun h))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (kerGr (K := K) (V := V) (W := W) (r := r))),
    Nat.card_sigma]
  have hfib : ∀ N : Gr K V (finrank K V - r), Nat.card {f : RankMaps K V W r // kerGr f = N} =
      ∏ i : Fin r, (Fintype.card K ^ finrank K W - Fintype.card K ^ i.val) := by
    intro N
    rw [Nat.card_congr (fiberEquiv (W := W) hr N)]
    refine card_injective (Q := V ⧸ N.1) ?_ hrW
    have := N.1.finrank_quotient_add_finrank
    rw [N.2] at this
    omega
  rw [Finset.sum_congr rfl fun N _ => hfib N, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]

/-- **Landsberg.** The number of linear maps `V → W` of rank `r` is
`[n, r]_q · ∏_{i < r} (q ^ m - q ^ i)`. -/
theorem card_rank {r : ℕ} (hr : r ≤ finrank K V) (hrW : r ≤ finrank K W) :
    Nat.card (RankMaps K V W r) = QBinomial.qbinom (Fintype.card K) (finrank K V) r *
      ∏ i : Fin r, (Fintype.card K ^ finrank K W - Fintype.card K ^ i.val) := by
  rw [card_rank_eq_mul hr hrW, card_grassmannian _ (Nat.sub_le _ _)]
  congr 1
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hr
  rw [hs, Nat.add_sub_cancel_left, QBinomial.qbinom_symm]

/-- **Landsberg.** The number of `m × n` matrices of rank `r` over a field with `q` elements is
`[n, r]_q · ∏_{i < r} (q ^ m - q ^ i)`. -/
theorem card_matrix_rank (m n r : ℕ) (hrn : r ≤ n) (hrm : r ≤ m) :
    Nat.card {A : Matrix (Fin m) (Fin n) K // A.rank = r} =
      QBinomial.qbinom (Fintype.card K) n r *
        ∏ i : Fin r, (Fintype.card K ^ m - Fintype.card K ^ i.val) := by
  have e : {A : Matrix (Fin m) (Fin n) K // A.rank = r} ≃ RankMaps K (Fin n → K) (Fin m → K) r :=
    Matrix.toLin'.toEquiv.subtypeEquiv fun A => by
      rw [Matrix.rank]
      rfl
  rw [Nat.card_congr e, card_rank (by simpa using hrn) (by simpa using hrm)]
  simp

end RankCount
