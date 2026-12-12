/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SubspaceCount
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counting complements and idempotents over a finite field

Let `V` be an `n`-dimensional space over a field with `q` elements and `p` a `k`-dimensional
subspace.

* `p` has exactly `q ^ ((n - k) k)` complements. Complements correspond to projections onto `p`
  (`Submodule.isComplEquivProj`). Projections form a torsor under the maps `V ⧸ p → p`, of which
  there are `q ^ ((n - k) k)`.
* Idempotent endomorphisms with range `p` correspond to projections onto `p`
  (`Submodule.isIdempotentElemEquiv`), so there are `q ^ ((n - k) k)` of them.
* Hence there are `[n, r]_q · q ^ ((n - r) r)` idempotent endomorphisms of rank `r`, and as many
  idempotent `n × n` matrices of rank `r`.

## Main results

* `ComplementCount.card_linearMap`: there are `q ^ (dim M · dim N)` linear maps `M → N`.
* `ComplementCount.card_isCompl`: the number of complements of `p`.
* `ComplementCount.card_idempotent_range`: idempotents with range `p`.
* `ComplementCount.card_idempotent`: idempotents of rank `r`.
* `ComplementCount.card_matrix_idempotent`: idempotent matrices of rank `r`.
-/

open Module Submodule SubspaceCount

namespace ComplementCount

variable {K : Type*} [Field K] [Fintype K]

/-- There are `q ^ (dim M · dim N)` linear maps `M → N`. -/
theorem card_linearMap (M N : Type*) [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N] :
    Nat.card (M →ₗ[K] N) = Fintype.card K ^ (finrank K M * finrank K N) := by
  rw [Nat.card_congr (LinearMap.toMatrix (finBasisOfFinrankEq K M rfl)
    (finBasisOfFinrankEq K N rfl)).toEquiv, Matrix.card_matrix]
  simp [Nat.card_eq_fintype_card]

variable {V : Type*} [AddCommGroup V] [Module K V] [Finite V]

/-- Projections onto `p`. -/
abbrev Proj (p : Submodule K V) := {f : V →ₗ[K] p // ∀ x : p, f x = x}

/-- Projections onto `p` differ from a fixed one by a map `V ⧸ p → p`. -/
noncomputable def projEquiv (p : Submodule K V) (f₀ : Proj p) : Proj p ≃ (V ⧸ p →ₗ[K] p) where
  toFun g := p.liftQ (g.1 - f₀.1) fun x hx => by
    have h1 : g.1 x = ⟨x, hx⟩ := g.2 ⟨x, hx⟩
    have h2 : f₀.1 x = ⟨x, hx⟩ := f₀.2 ⟨x, hx⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, h1, h2, sub_self]
  invFun h := ⟨f₀.1 + h ∘ₗ p.mkQ, fun x => by
    rw [LinearMap.add_apply, f₀.2 x, LinearMap.comp_apply, mkQ_apply,
      (Quotient.mk_eq_zero p).2 x.2, map_zero, add_zero]⟩
  left_inv g := Subtype.ext (LinearMap.ext fun x => by simp)
  right_inv h := linearMap_qext _ (LinearMap.ext fun x => by simp)

omit [Fintype K] [Finite V] in
/-- Some projection onto `p` exists. -/
lemma nonempty_proj (p : Submodule K V) : Nonempty (Proj p) := by
  obtain ⟨q, hq⟩ := p.exists_isCompl
  exact ⟨p.isComplEquivProj ⟨q, hq⟩⟩

omit [Fintype K] in
lemma finrank_quotient (p : Submodule K V) : finrank K (V ⧸ p) = finrank K V - finrank K p := by
  have := p.finrank_quotient_add_finrank
  omega

/-- There are `q ^ ((n - k) k)` projections onto a `k`-dimensional subspace. -/
theorem card_proj (p : Submodule K V) :
    Nat.card (Proj p) = Fintype.card K ^ ((finrank K V - finrank K p) * finrank K p) := by
  obtain ⟨f₀⟩ := nonempty_proj p
  rw [Nat.card_congr (projEquiv p f₀), card_linearMap, finrank_quotient]

/-- **Complements.** A `k`-dimensional subspace of an `n`-dimensional space over a field with `q`
elements has `q ^ ((n - k) k)` complements. -/
theorem card_isCompl (p : Submodule K V) :
    Nat.card {q // IsCompl p q} = Fintype.card K ^ ((finrank K V - finrank K p) * finrank K p) := by
  rw [Nat.card_congr p.isComplEquivProj, card_proj]

/-- There are `q ^ ((n - k) k)` idempotent endomorphisms with range a given `k`-dimensional
subspace. -/
theorem card_idempotent_range (p : Submodule K V) :
    Nat.card {f : Module.End K V // IsIdempotentElem f ∧ LinearMap.range f = p} =
      Fintype.card K ^ ((finrank K V - finrank K p) * finrank K p) := by
  rw [Nat.card_congr p.isIdempotentElemEquiv, card_proj]

variable (K V) in
/-- Idempotent endomorphisms of rank `r`. -/
abbrev IdemRank (r : ℕ) :=
  {f : Module.End K V // IsIdempotentElem f ∧ finrank K (LinearMap.range f) = r}

/-- The range of an idempotent of rank `r`. -/
def rangeGr {r : ℕ} (f : IdemRank K V r) : Gr K V r := ⟨LinearMap.range f.1, f.2.2⟩

/-- The idempotents of rank `r` with a given range. -/
def fiberEquiv {r : ℕ} (W : Gr K V r) :
    {f : IdemRank K V r // rangeGr f = W} ≃
      {f : Module.End K V // IsIdempotentElem f ∧ LinearMap.range f = W.1} where
  toFun f := ⟨f.1.1, f.1.2.1, congrArg Subtype.val f.2⟩
  invFun g := ⟨⟨g.1, g.2.1, by rw [g.2.2]; exact W.2⟩, Subtype.ext g.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Idempotents of rank `r`.** There are `[n, r]_q · q ^ ((n - r) r)` idempotent endomorphisms
of rank `r` of an `n`-dimensional space over a field with `q` elements. -/
theorem card_idempotent {r : ℕ} (hr : r ≤ finrank K V) :
    Nat.card (IdemRank K V r) = QBinomial.qbinom (Fintype.card K) (finrank K V) r *
      Fintype.card K ^ ((finrank K V - r) * r) := by
  classical
  have : Finite (Gr K V r) := by
    unfold Gr; infer_instance
  let _ := Fintype.ofFinite (Gr K V r)
  have : Finite (IdemRank K V r) :=
    Finite.of_injective (fun f : IdemRank K V r => (f.1 : V → V))
      fun f g h => Subtype.ext (LinearMap.ext (congrFun h))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (rangeGr (K := K) (V := V) (r := r))),
    Nat.card_sigma]
  have hfib : ∀ W : Gr K V r, Nat.card {f : IdemRank K V r // rangeGr f = W} =
      Fintype.card K ^ ((finrank K V - r) * r) := by
    intro W
    rw [Nat.card_congr (fiberEquiv W), card_idempotent_range, W.2]
  rw [Finset.sum_congr rfl fun W _ => hfib W, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, card_grassmannian _ hr]

/-- **Idempotent matrices of rank `r`.** There are `[n, r]_q · q ^ ((n - r) r)` idempotent
`n × n` matrices of rank `r` over a field with `q` elements. -/
theorem card_matrix_idempotent (n r : ℕ) (hr : r ≤ n) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // IsIdempotentElem A ∧ A.rank = r} =
      QBinomial.qbinom (Fintype.card K) n r * Fintype.card K ^ ((n - r) * r) := by
  have e : {A : Matrix (Fin n) (Fin n) K // IsIdempotentElem A ∧ A.rank = r} ≃
      IdemRank K (Fin n → K) r :=
    (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toEquiv.subtypeEquiv fun A => by
      refine and_congr ?_ (by rw [Matrix.rank]; rfl)
      change A * A = A ↔ Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' A =
        Matrix.toLinAlgEquiv' A
      rw [← map_mul, (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective.eq_iff]
  rw [Nat.card_congr e, card_idempotent (by simpa using hr)]
  simp

end ComplementCount
