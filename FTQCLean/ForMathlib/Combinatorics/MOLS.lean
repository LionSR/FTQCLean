/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Basic

/-!
# Mutually orthogonal Latin squares

A **Latin square** of order `n` on a finite set `α` (`#α = n`) is `L : α → α → α` with every row
and every column injective. Two Latin squares `L, L'` are **orthogonal** if the superposition
`(i, j) ↦ (L i j, L' i j)` is injective, i.e. every ordered pair of symbols occurs exactly once.

**Theorem** (`card_le`). A family of `k` mutually orthogonal Latin squares of order `n ≥ 2` has
`k ≤ n - 1`. (The bound is attained exactly when a projective plane of order `n` exists, e.g.
for prime powers.)

**Proof.** Fix rows `r₀ ≠ r₁` and a column `c₀`. In square `t` let `s(t)` be the column in row
`r₀` holding the symbol `L_t(r₁, c₀)`. Column-injectivity gives `s(t) ≠ c₀`. If `s(t) = s(u) = c`
for `t ≠ u`, the pair `(L_t, L_u)` takes the same value at `(r₀, c)` and at `(r₁, c₀)`,
contradicting orthogonality. So `s` injects the family into `α ∖ {c₀}`.

## References

* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Theorem 22.2.
-/

namespace MOLS

variable {α : Type*} [Fintype α]

/-- Rows and columns are injective. -/
def IsLatin (L : α → α → α) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ ∀ j, Function.Injective (L · j)

/-- Every ordered pair of symbols appears once. -/
def Orthogonal (L L' : α → α → α) : Prop :=
  Function.Injective fun p : α × α => (L p.1 p.2, L' p.1 p.2)

/-- **At most `n - 1` mutually orthogonal Latin squares of order `n ≥ 2`**. -/
theorem card_le {k : ℕ} (L : Fin k → α → α → α) (hL : ∀ t, IsLatin (L t))
    (horth : ∀ t u, t ≠ u → Orthogonal (L t) (L u)) (hn : 2 ≤ Fintype.card α) :
    k ≤ Fintype.card α - 1 := by
  classical
  obtain ⟨r₀, r₁, hr⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  have c₀ := r₀
  have hsurj : ∀ t, ∃ c, L t r₀ c = L t r₁ c₀ := fun t =>
    Finite.surjective_of_injective ((hL t).1 r₀) (L t r₁ c₀)
  choose s hs using hsurj
  have hne : ∀ t, s t ≠ c₀ := by
    intro t h
    have := hs t
    rw [h] at this
    exact hr ((hL t).2 c₀ this)
  have hinj : Function.Injective s := by
    intro t u htu
    by_contra hneq
    have := horth t u hneq (a₁ := (r₀, s t)) (a₂ := (r₁, c₀)) (by
      simp only [Prod.mk.injEq]
      exact ⟨hs t, htu ▸ hs u⟩)
    exact hr (Prod.mk.inj this).1
  have : Fintype.card (Fin k) ≤ Fintype.card {c : α // c ≠ c₀} :=
    Fintype.card_le_of_injective (fun t => ⟨s t, hne t⟩) fun t u h => hinj (congrArg Subtype.val h)
  simpa [Fintype.card_subtype_compl, Fintype.card_unique] using this

end MOLS
