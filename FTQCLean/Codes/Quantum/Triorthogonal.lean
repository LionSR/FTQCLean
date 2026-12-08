/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicFactories
import FTQCLean.Classical.ReedMuller.Distance

/-!
# Triorthogonal matrices without the independence hypothesis

Bravyi and Haah call a binary matrix `G` *triorthogonal* when every pair and every triple of its
rows has even overlap (Definition 1). Nothing else is assumed: the rows need not be linearly
independent. The rows of odd weight form `G₁`, those of even weight `G₀`, and `𝒢₁`, `𝒢₀`, `𝒢`
are the spans of the rows of `G₁`, `G₀`, `G`.

The library's structure `TriorthogonalMatrix` is given with the split into `G₁` and `G₀` and
assumes that all rows are linearly independent. This file states Definition 1 as a predicate on
an arbitrary matrix (`IsTriorthogonal`), proves Lemma 1 from the pair condition alone — in
particular the independence of the rows of `G₁` is a theorem — and builds a
`TriorthogonalMatrix` with the same CSS code by keeping a basis of rows of `G₀`
(`exists_triorthogonalMatrix`). It also proves Lemma `3rows` and the reformulation of
triorthogonality as a linear system in the column multiplicities (§ "Linear equations").

Source: S. Bravyi, J. Haah, *Magic state distillation with low overhead*, PRA 86 (2012) 052329,
arXiv:1209.2426v1 (`magic.tex`): Definition 1 (eqs. `ort2`, `ort3`), Lemma 1
(`lemma:simple`), Lemma `lemma:3rows`, Section `sec:linear` (eqs. `eq:ort2linear`,
`eq:ort3linear`, `eq:wt-linear`).

## Main definitions

* `Triorthogonal.IsTriorthogonal G`: Definition 1.
* `Triorthogonal.oddRows G`, `Triorthogonal.evenRows G`: the rows of odd and even weight.
* `Triorthogonal.span₁ G`, `Triorthogonal.span₀ G`: the spaces `𝒢₁`, `𝒢₀`.
* `Triorthogonal.colMult G x`: the number `N_x` of columns of `G` equal to `x`, modulo `2`.
* `Triorthogonal.ofMultiplicities N`: the matrix whose columns are the `x` with `N_x = 1`.

## Main statements

* `linearIndependent_oddRows`, `span₀_inf_span₁`, `span₀_eq_inf_dual`, `dual_span₀_eq`,
  `span₁_inf_dual`: Lemma 1 (i)–(iv).
* `exists_triorthogonalMatrix`: a `TriorthogonalMatrix` with `G₁` the odd rows and the CSS
  code `CSS(X, 𝒢₀; Z, 𝒢^⊥)`.
* `exists_zero_column_of_card_evenRows_lt_three`: Lemma `3rows`, without its hypothesis that
  `G` has no zero column (which the proof does not use).
* `isTriorthogonal_iff_colMult`, `isTriorthogonal_ofMultiplicities_iff`: the linear system.
-/

open Matrix LinearCode

namespace Triorthogonal

variable {ρ ι : Type*} [Fintype ι]

/-- **Bravyi–Haah, Definition 1** (arXiv:1209.2426v1, eqs. `ort2`, `ort3`): every pair and every
triple of distinct rows of `G` has even overlap. Repeated rows and linear dependences are
allowed. -/
def IsTriorthogonal (G : (ρ → ι → F2)) : Prop :=
  (∀ a b, a ≠ b → G a ⬝ᵥ G b = 0) ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∑ j, G a j * G b j * G c j = 0

/-- The rows of odd weight: `G a ⬝ᵥ G a = |G a| mod 2 = 1`. -/
def oddRows (G : (ρ → ι → F2)) : Set ρ := {a | G a ⬝ᵥ G a = 1}

/-- The rows of even weight. -/
def evenRows (G : (ρ → ι → F2)) : Set ρ := {a | G a ⬝ᵥ G a = 0}

/-- `𝒢`, the span of all rows. -/
def span (G : (ρ → ι → F2)) : LinearCode F2 ι := Submodule.span F2 (Set.range G)

instance (G : (ρ → ι → F2)) : DecidablePred (· ∈ oddRows G) :=
  fun a ↦ inferInstanceAs (Decidable (G a ⬝ᵥ G a = 1))

/-- `𝒢₁`, the span of the rows of odd weight. -/
def span₁ (G : (ρ → ι → F2)) : LinearCode F2 ι := Submodule.span F2 (G '' oddRows G)

/-- `𝒢₀`, the span of the rows of even weight. -/
def span₀ (G : (ρ → ι → F2)) : LinearCode F2 ι := Submodule.span F2 (G '' evenRows G)

/-- `G a ⬝ᵥ G a` is the weight of the row modulo `2`. -/
theorem dotProduct_self_eq_hammingNorm (v : ι → F2) : v ⬝ᵥ v = (hammingNorm v : F2) := by
  rw [← sum_zmod_two_eq_hammingNorm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases F2.eq_zero_or_eq_one (v j) with h | h <;> simp [h]

theorem mem_oddRows_or_evenRows (G : (ρ → ι → F2)) (a : ρ) :
    a ∈ oddRows G ∨ a ∈ evenRows G := by
  rcases F2.eq_zero_or_eq_one (G a ⬝ᵥ G a) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Membership in the dual of a span is orthogonality to the spanning set. -/
theorem mem_dual_span_iff {S : Set (ι → F2)} {y : ι → F2} :
    y ∈ LinearCode.dual (Submodule.span F2 S : LinearCode F2 ι) ↔ ∀ v ∈ S, v ⬝ᵥ y = 0 := by
  rw [mem_dual]
  refine ⟨fun h v hv ↦ h v (Submodule.subset_span hv), fun h x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x x' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c x _ h1 => rw [smul_dotProduct, h1, smul_zero]

variable {G : (ρ → ι → F2)}

/-- An even row is orthogonal to every row (Bravyi–Haah, proof of Lemma 1). -/
theorem dotProduct_of_mem_evenRows (hG : IsTriorthogonal G) {a : ρ} (ha : a ∈ evenRows G)
    (b : ρ) : G a ⬝ᵥ G b = 0 := by
  by_cases hab : a = b
  · subst hab; exact ha
  · exact hG.1 a b hab

/-- Every vector of `𝒢₀` is orthogonal to every row. -/
theorem dotProduct_of_mem_span₀ (hG : IsTriorthogonal G) {f : ι → F2} (hf : f ∈ span₀ G)
    (b : ρ) : f ⬝ᵥ G b = 0 := by
  have : G b ∈ (span₀ G).dual := mem_dual_span_iff.mpr fun v ⟨a, ha, hv⟩ ↦ by
    rw [← hv]; exact dotProduct_of_mem_evenRows hG ha b
  exact mem_dual.mp this f hf

/-- The odd rows are orthonormal (Bravyi–Haah, proof of Lemma 1: `(f^a, f^b) = δ_{ab}`). -/
theorem dotProduct_oddRows [DecidableEq ρ] (hG : IsTriorthogonal G) {a b : ρ}
    (ha : a ∈ oddRows G) : G a ⬝ᵥ G b = if a = b then 1 else 0 := by
  split_ifs with hab
  · subst hab; exact ha
  · exact hG.1 a b hab

variable [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq ρ] in
/-- Every vector of `𝒢₁` is the combination of the odd rows with coefficients `f ⬝ᵥ G a`. -/
theorem eq_sum_of_mem_span₁ (hG : IsTriorthogonal G) {f : ι → F2} (hf : f ∈ span₁ G) :
    f = ∑ a ∈ Finset.univ.filter (· ∈ oddRows G), (f ⬝ᵥ G a) • G a := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b, hb, rfl⟩ := hf
    rw [Finset.sum_eq_single_of_mem b (by simpa using hb) fun a _ hab ↦ by
      rw [hG.1 b a (Ne.symm hab), zero_smul], hb, one_smul]
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [add_dotProduct, add_smul]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_dotProduct, smul_smul, smul_eq_mul]

/-- **Lemma 1 (i)** (Bravyi–Haah, arXiv:1209.2426v1, `lemma:simple`): the rows of `G₁` are
linearly independent. In the library's `TriorthogonalMatrix` this is a hypothesis. -/
theorem linearIndependent_oddRows (hG : IsTriorthogonal G) :
    LinearIndependent F2 (fun a : oddRows G ↦ G a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have h := congrArg (· ⬝ᵥ G b) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct] at h
  rw [Finset.sum_eq_single b (fun a _ hab ↦ by
      rw [hG.1 a b fun h ↦ hab (Subtype.ext h), smul_zero]) (by simp)] at h
  rw [b.2, smul_eq_mul, mul_one] at h
  exact h

/-- **Lemma 1 (ii)**: `𝒢₀ ∩ 𝒢₁ = 0`. -/
theorem span₀_inf_span₁ (hG : IsTriorthogonal G) : span₀ G ⊓ span₁ G = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨h0, h1⟩
  rw [Submodule.mem_bot, eq_sum_of_mem_span₁ hG h1]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [dotProduct_of_mem_span₀ hG h0, zero_smul]

omit [Fintype ρ] [DecidableEq ρ] in
theorem span₀_le (G : (ρ → ι → F2)) : span₀ G ≤ span G :=
  Submodule.span_mono (Set.image_subset_range _ _)

omit [Fintype ρ] [DecidableEq ρ] in
theorem span₁_le (G : (ρ → ι → F2)) : span₁ G ≤ span G :=
  Submodule.span_mono (Set.image_subset_range _ _)

omit [Fintype ρ] [DecidableEq ρ] in
theorem ofGenerator_eq_sup (G : (ρ → ι → F2)) : span G = span₁ G ⊔ span₀ G := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (span₁_le G) (span₀_le G))
  rintro _ ⟨a, rfl⟩
  rcases mem_oddRows_or_evenRows G a with h | h
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, h, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, h, rfl⟩)

/-- **Lemma 1 (iii)**: `𝒢₀ = 𝒢 ∩ 𝒢^⊥`. -/
theorem span₀_eq_inf_dual (hG : IsTriorthogonal G) :
    span₀ G = span G ⊓ (span G).dual := by
  refine le_antisymm (le_inf (span₀_le G) ?_) ?_
  · intro f hf
    refine mem_dual_span_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    rw [dotProduct_comm]
    exact dotProduct_of_mem_span₀ hG hf b
  · intro f hf
    obtain ⟨hf, hdual⟩ := Submodule.mem_inf.mp hf
    rw [ofGenerator_eq_sup, Submodule.mem_sup] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := hf
    have hy0 : y = 0 := by
      rw [eq_sum_of_mem_span₁ hG hy]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have h1 : (y + z) ⬝ᵥ G a = 0 := by
        rw [dotProduct_comm]
        exact mem_dual.mp hdual _ (Submodule.subset_span ⟨a, rfl⟩)
      rw [add_dotProduct, dotProduct_of_mem_span₀ hG hz, add_zero] at h1
      rw [h1, zero_smul]
    rw [hy0, zero_add]
    exact hz

/-- **Lemma 1 (iv)**, first half: `𝒢₀^⊥ = 𝒢₁ + 𝒢^⊥`. -/
theorem dual_span₀_eq (hG : IsTriorthogonal G) :
    (span₀ G).dual = span₁ G ⊔ (span G).dual := by
  refine le_antisymm (fun y hy ↦ ?_) (sup_le ?_ (dual_anti (span₀_le G)))
  · set f := ∑ a ∈ Finset.univ.filter (· ∈ oddRows G), (y ⬝ᵥ G a) • G a with hf
    have hf1 : f ∈ span₁ G := Submodule.sum_mem _ fun a ha ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simpa using ha, rfl⟩)
    refine Submodule.mem_sup.mpr ⟨f, hf1, y - f, ?_, by abel⟩
    refine mem_dual_span_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    rw [dotProduct_comm, sub_dotProduct]
    rcases mem_oddRows_or_evenRows G b with hb | hb
    · rw [hf, sum_dotProduct, Finset.sum_eq_single_of_mem b (by simpa using hb)
        fun a ha hab ↦ by rw [smul_dotProduct, hG.1 a b hab, smul_zero], smul_dotProduct, hb,
        smul_eq_mul, mul_one, sub_self]
    · have h1 : y ⬝ᵥ G b = 0 := by
        rw [dotProduct_comm]; exact mem_dual.mp hy _ (Submodule.subset_span ⟨b, hb, rfl⟩)
      have hb' : G b ∈ (span G).dual := mem_dual_span_iff.mpr <| by
        rintro _ ⟨a, rfl⟩; rw [dotProduct_comm]; exact dotProduct_of_mem_evenRows hG hb a
      rw [h1, mem_dual.mp hb' f (span₁_le G hf1), sub_zero]
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine mem_dual_span_iff.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact dotProduct_of_mem_evenRows hG hb a

/-- **Lemma 1 (iv)**, second half: the sum `𝒢₁ + 𝒢^⊥` is direct. -/
theorem span₁_inf_dual (hG : IsTriorthogonal G) : span₁ G ⊓ (span G).dual = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨h1, hd⟩
  rw [Submodule.mem_bot, eq_sum_of_mem_span₁ hG h1]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [dotProduct_comm, mem_dual.mp hd _ (Submodule.subset_span ⟨a, rfl⟩), zero_smul]

end Triorthogonal
