/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Basic

/-!
# The dimension of a partial order and the standard examples

A *realizer* of a partial order `P` is a family of linear extensions `L₁, …, L_k` of `P` whose
intersection is `P`: `x ≤ y` iff `x ≤ y` in every `Lᵢ`. The *(Dushnik–Miller) dimension* of `P`
is the least size of a realizer. Linear extensions are encoded by injective, strictly monotone
rank functions `α → ℕ`.

## Main results

* `PosetDimension.isRealizer_rank`: a finite linear order is realized by one linear extension
  (its rank function).
* `PosetDimension.le_one_of_isRealizer`: a poset realized by a single linear extension is a chain.
* The *standard example* `Sₙ` (`PosetDimension.SE n`) has minimal elements `a₀, …, aₙ₋₁` and
  maximal elements `b₀, …, bₙ₋₁` with `aᵢ < bⱼ` iff `i ≠ j`.
* `PosetDimension.card_le_of_isRealizer` (**Dushnik–Miller 1941**): every realizer of `Sₙ` has at
  least `n` members. Each incomparable pair `aᵢ ∥ bᵢ` must be reversed by some `L`, and no `L`
  reverses two of them: `bᵢ < aᵢ < bⱼ < aⱼ < bᵢ` is impossible.
* `PosetDimension.isRealizer_std` : for `n ≥ 2`, `Sₙ` has a realizer of size `n`. Hence
  `dim Sₙ = n`.

## References

* B. Dushnik, E. W. Miller, *Partially ordered sets*, Amer. J. Math. 63 (1941), 600–610.
* W. T. Trotter, *Combinatorics and Partially Ordered Sets: Dimension Theory*, Johns Hopkins
  University Press (1992).
-/

namespace PosetDimension

variable {α : Type*} [PartialOrder α]

/-- A linear extension, encoded as an injective, strictly monotone rank function. -/
def IsLinExt (f : α → ℕ) : Prop := Function.Injective f ∧ StrictMono f

/-- A realizer: a family of linear extensions whose intersection is the order. -/
def IsRealizer {ι : Type*} (L : ι → α → ℕ) : Prop :=
  (∀ i, IsLinExt (L i)) ∧ ∀ x y : α, x ≤ y ↔ ∀ i, L i x ≤ L i y

/-- A poset with a one-element realizer is a chain. -/
theorem le_one_of_isRealizer {ι : Type*} [Unique ι] {L : ι → α → ℕ} (hL : IsRealizer L)
    (x y : α) : x ≤ y ∨ y ≤ x := by
  rcases le_total (L default x) (L default y) with h | h
  · exact Or.inl ((hL.2 x y).2 fun i => by rw [Unique.eq_default i]; exact h)
  · exact Or.inr ((hL.2 y x).2 fun i => by rw [Unique.eq_default i]; exact h)

section Linear

variable {β : Type*} [LinearOrder β] [Fintype β]

/-- The rank `x ↦ #{y | y < x}` of a finite linear order. -/
def rank (x : β) : ℕ := (Finset.univ.filter fun y => y < x).card

theorem rank_strictMono : StrictMono (rank (β := β)) := by
  intro x y hxy
  refine Finset.card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hxy
  · have := h (by simpa using hxy)
    simp at this

/-- **A finite chain has dimension one.** -/
theorem isRealizer_rank : IsRealizer (fun _ : Unit => rank (β := β)) := by
  refine ⟨fun _ => ⟨rank_strictMono.injective, rank_strictMono⟩, fun x y => ?_⟩
  refine ⟨fun h _ => rank_strictMono.monotone h, fun h => ?_⟩
  by_contra hxy
  have h1 := rank_strictMono (lt_of_not_ge hxy)
  have h2 : rank x ≤ rank y := h ()
  omega

end Linear

/-! ### The standard example -/

/-- The standard example `Sₙ`: `inl i` is `aᵢ`, `inr j` is `bⱼ`. -/
def SE (n : ℕ) : Type := Fin n ⊕ Fin n

variable {n : ℕ}

/-- The order of the standard example. -/
def SE.le : SE n → SE n → Prop
  | Sum.inl i, Sum.inl j => i = j
  | Sum.inr i, Sum.inr j => i = j
  | Sum.inl i, Sum.inr j => i ≠ j
  | Sum.inr _, Sum.inl _ => False

instance : PartialOrder (SE n) where
  le := SE.le
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [SE.le] at hxy hyz ⊢ <;> subst_vars <;>
      first | rfl | assumption
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [SE.le] at hxy hyx ⊢ <;>
      rw [hxy]

lemma le_inl_inr {i j : Fin n} : @LE.le (SE n) _ (Sum.inl i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

/-- **Dushnik–Miller.** Every realizer of `Sₙ` has at least `n` members. -/
theorem card_le_of_isRealizer {ι : Type*} [Fintype ι] {L : ι → SE n → ℕ} (hL : IsRealizer L) :
    n ≤ Fintype.card ι := by
  have hrev : ∀ k : Fin n, ∃ i, L i (Sum.inr k) < L i (Sum.inl k) := by
    intro k
    by_contra h
    push Not at h
    exact (le_inl_inr (i := k) (j := k)).1 ((hL.2 _ _).2 h) rfl
  choose g hg using hrev
  have hinj : Function.Injective g := by
    intro k l hkl
    by_contra hne
    have h1 := (hL.2 (Sum.inl k) (Sum.inr l)).1 (le_inl_inr.2 hne) (g k)
    have h2 := (hL.2 (Sum.inl l) (Sum.inr k)).1 (le_inl_inr.2 (Ne.symm hne)) (g k)
    have h3 := hg k
    have h4 := hg l
    rw [← hkl] at h4
    omega
  simpa using Fintype.card_le_of_injective g hinj

/-- The `i`-th linear extension of the standard realizer: the `a`'s other than `aᵢ`, then `bᵢ`,
then `aᵢ`, then the `b`'s other than `bᵢ`. -/
def stdExt (i : Fin n) : SE n → ℕ
  | Sum.inl j => if j = i then n + 1 else j
  | Sum.inr j => if j = i then n else n + 2 + j

theorem isLinExt_stdExt (i : Fin n) : IsLinExt (stdExt i) := by
  have hmono : StrictMono (stdExt i) := by
    intro x y hxy
    have hle := hxy.le
    have hne := hxy.ne
    cases x <;> cases y
    · exact absurd (congrArg Sum.inl (hle : _ = _)) hne
    · rename_i j k
      have hjk : j ≠ k := hle
      simp only [stdExt]
      have := j.isLt
      split_ifs with h1 h2 h2 <;> subst_vars <;> omega
    · exact hle.elim
    · exact absurd (congrArg Sum.inr (hle : _ = _)) hne
  refine ⟨fun x y hxy => ?_, hmono⟩
  cases x <;> cases y <;> rename_i j k <;> simp only [stdExt] at hxy <;>
    have := j.isLt <;> have := k.isLt <;> split_ifs at hxy with h1 h2 <;> subst_vars <;>
    first | rfl | omega | exact congrArg _ (Fin.ext hxy) | exact congrArg _ (Fin.ext (by omega))

/-- **`dim Sₙ ≤ n`** for `n ≥ 2`: the extensions `stdExt i` realize `Sₙ`. -/
theorem isRealizer_std (hn : 2 ≤ n) : IsRealizer (stdExt (n := n)) := by
  refine ⟨isLinExt_stdExt, fun x y => ⟨fun h i => (isLinExt_stdExt i).2.monotone h, ?_⟩⟩
  intro h
  by_contra hxy
  cases x <;> cases y <;> rename_i j k
  · -- `aⱼ`, `aₖ` with `j ≠ k`
    have hjk : j ≠ k := hxy
    have h1 := h j
    have := k.isLt
    simp only [stdExt] at h1
    split_ifs at h1 <;> subst_vars <;> omega
  · -- `aⱼ`, `bⱼ`
    have hjk : j = k := not_not.1 hxy
    subst hjk
    have h1 := h j
    simp only [stdExt] at h1
    split_ifs at h1 <;> omega
  · -- `bⱼ`, `aₖ`: pick `i ≠ k`
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ k := by
      by_cases hk : (k : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at hk; simp at hk⟩
      · exact ⟨⟨0, by omega⟩, fun h => hk (by rw [← h])⟩
    have h1 := h i
    have := k.isLt
    simp only [stdExt] at h1
    split_ifs at h1 <;> subst_vars <;> omega
  · -- `bⱼ`, `bₖ` with `j ≠ k`
    have hjk : j ≠ k := hxy
    have h1 := h k
    simp only [stdExt] at h1
    split_ifs at h1 <;> subst_vars <;> omega

end PosetDimension
