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

universe u v

variable {ρ : Type u} {ι : Type v} [Fintype ι]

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

instance (G : (ρ → ι → F2)) : DecidablePred (· ∈ evenRows G) :=
  fun a ↦ inferInstanceAs (Decidable (G a ⬝ᵥ G a = 0))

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

variable [Fintype ρ]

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

omit [Fintype ρ] in
/-- **Lemma 1 (i)** (Bravyi–Haah, arXiv:1209.2426v1, `lemma:simple`): the rows of `G₁` are
linearly independent. In the library's `TriorthogonalMatrix` this is a hypothesis. -/
theorem linearIndependent_oddRows [Finite ρ] (hG : IsTriorthogonal G) :
    LinearIndependent F2 (fun a : oddRows G ↦ G a) := by
  classical
  have := Fintype.ofFinite ρ
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have h := congrArg (· ⬝ᵥ G b) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct] at h
  rw [Finset.sum_eq_single b (fun a _ hab ↦ by
      rw [hG.1 a b fun h ↦ hab (Subtype.ext h), smul_zero]) (by simp)] at h
  rw [b.property, smul_eq_mul, mul_one] at h
  exact h

omit [Fintype ρ] in
/-- **Lemma 1 (ii)**: `𝒢₀ ∩ 𝒢₁ = 0`. -/
theorem span₀_inf_span₁ [Finite ρ] (hG : IsTriorthogonal G) : span₀ G ⊓ span₁ G = ⊥ := by
  have := Fintype.ofFinite ρ
  rw [eq_bot_iff]
  rintro f ⟨h0, h1⟩
  rw [Submodule.mem_bot, eq_sum_of_mem_span₁ hG h1]
  exact Finset.sum_eq_zero fun a _ ↦ by rw [dotProduct_of_mem_span₀ hG h0, zero_smul]

omit [Fintype ρ] in
theorem span₀_le (G : (ρ → ι → F2)) : span₀ G ≤ span G :=
  Submodule.span_mono (Set.image_subset_range _ _)

omit [Fintype ρ] in
theorem span₁_le (G : (ρ → ι → F2)) : span₁ G ≤ span G :=
  Submodule.span_mono (Set.image_subset_range _ _)

omit [Fintype ρ] in
theorem ofGenerator_eq_sup (G : (ρ → ι → F2)) : span G = span₁ G ⊔ span₀ G := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (span₁_le G) (span₀_le G))
  rintro _ ⟨a, rfl⟩
  rcases mem_oddRows_or_evenRows G a with h | h
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, h, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, h, rfl⟩)

omit [Fintype ρ] in
/-- **Lemma 1 (iii)**: `𝒢₀ = 𝒢 ∩ 𝒢^⊥`. -/
theorem span₀_eq_inf_dual [Finite ρ] (hG : IsTriorthogonal G) :
    span₀ G = span G ⊓ (span G).dual := by
  have := Fintype.ofFinite ρ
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

omit [Fintype ρ] in
/-- **Lemma 1 (iv)**, first half: `𝒢₀^⊥ = 𝒢₁ + 𝒢^⊥`. -/
theorem dual_span₀_eq [Finite ρ] (hG : IsTriorthogonal G) :
    (span₀ G).dual = span₁ G ⊔ (span G).dual := by
  have := Fintype.ofFinite ρ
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

omit [Fintype ρ] in
/-- **Lemma 1 (iv)**, second half: the sum `𝒢₁ + 𝒢^⊥` is direct. -/
theorem span₁_inf_dual [Finite ρ] (hG : IsTriorthogonal G) : span₁ G ⊓ (span G).dual = ⊥ := by
  have := Fintype.ofFinite ρ
  rw [eq_bot_iff]
  rintro f ⟨h1, hd⟩
  rw [Submodule.mem_bot, eq_sum_of_mem_span₁ hG h1]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [dotProduct_comm, mem_dual.mp hd _ (Submodule.subset_span ⟨a, rfl⟩), zero_smul]

/-! ### Lemma `3rows` -/

/-- **Bravyi–Haah, Lemma `3rows`** (arXiv:1209.2426v1, `lemma:3rows`). If `G` is triorthogonal,
`G₁` is nonempty and `G₀` has fewer than three rows, then `G₀` has a zero column; so the code
`CSS(X, 𝒢₀; Z, 𝒢^⊥)` has a `Z`-logical operator of weight one. The column found is a column
where a given odd row is `1`.

The source also assumes that `G` has no zero column; the proof does not use it, and it is
omitted. The argument: for an odd row `f` and the set `E` of even rows,
`∑_j f_j ∏_{a ∈ E} (1 + G_{a j}) = ∑_{T ⊆ E} ∑_j f_j ∏_{a ∈ T} G_{a j} = |f| = 1 (mod 2)`, since
`|E| ≤ 2` and the terms with `T ≠ ∅` are pair or triple overlaps. -/
theorem exists_zero_column_of_card_evenRows_lt_three (hG : IsTriorthogonal G) {f : ρ}
    (hf : f ∈ oddRows G) (h0 : (Finset.univ.filter (· ∈ evenRows G)).card < 3) :
    ∃ j, G f j = 1 ∧ ∀ a ∈ evenRows G, G a j = 0 := by
  classical
  set E := Finset.univ.filter (· ∈ evenRows G) with hE
  have hsq : ∀ x : F2, x * x = x := fun x ↦ by rcases F2.eq_zero_or_eq_one x with h | h <;> simp [h]
  have hkey : ∑ j, G f j * ∏ a ∈ E, (1 + G a j) = 1 := by
    simp_rw [Finset.prod_one_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hT : ∀ T ∈ E.powerset, ∑ j, G f j * ∏ a ∈ T, G a j = if T = ∅ then 1 else 0 := by
      intro T hT
      have hTE := Finset.mem_powerset.mp hT
      have hE2 : E.card ≤ 2 := by omega
      have hcard : T.card ≤ 2 := (Finset.card_le_card hTE).trans hE2
      have hne : ∀ a ∈ T, f ≠ a := fun a ha h ↦ by
        subst h
        have := (Finset.mem_filter.mp (hTE ha)).2
        change G f ⬝ᵥ G f = 0 at this
        rw [hf] at this
        exact one_ne_zero this
      rcases Nat.lt_or_ge T.card 1 with h | h
      · have hT0 : T.card = 0 := by omega
        obtain rfl := Finset.card_eq_zero.mp hT0
        simp only [Finset.prod_empty, mul_one, ite_true]
        rw [← hf]
        exact Finset.sum_congr rfl fun j _ ↦ (hsq _).symm
      rcases Nat.lt_or_ge T.card 2 with h' | h'
      · have hT1 : T.card = 1 := by omega
        obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hT1
        simp only [Finset.prod_singleton, (Finset.singleton_nonempty g).ne_empty, ite_false]
        exact hG.1 f g (hne g (Finset.mem_singleton_self g))
      · have hT2 : T.card = 2 := by omega
        obtain ⟨g₁, g₂, hg, rfl⟩ := Finset.card_eq_two.mp hT2
        rw [ite_eq_right (Finset.ne_empty_iff_nonempty.2 ⟨g₁, by simp⟩)]
        rw [← hG.2 f g₁ g₂ (hne g₁ (by simp)) (hne g₂ (by simp)) hg]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.prod_pair hg, mul_assoc]
    rw [Finset.sum_congr rfl hT, Finset.sum_ite_eq' E.powerset ∅ (fun _ ↦ (1 : F2)),
      ite_eq_left (Finset.empty_mem_powerset E)]
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hkey.symm ▸ one_ne_zero)
  have hfj : G f j ≠ 0 := left_ne_zero_of_mul hj
  have hprod := right_ne_zero_of_mul hj
  refine ⟨j, (F2.eq_zero_or_eq_one _).resolve_left hfj, fun a ha ↦ ?_⟩
  have h1 := (Finset.prod_ne_zero_iff.mp hprod) a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  rcases F2.eq_zero_or_eq_one (G a j) with h | h
  · exact h
  · exact absurd (by rw [h]; decide) h1

/-! ### The linear system in the column multiplicities -/

/-- The number `N_x` of columns of `G` equal to `x`, modulo `2` (Bravyi–Haah, §`sec:linear`). -/
def colMult [DecidableEq ρ] (G : (ρ → ι → F2)) (x : ρ → F2) : F2 :=
  ((Finset.univ.filter fun j ↦ (fun a ↦ G a j) = x).card : F2)

/-- A sum over the columns is a sum over the column types weighted by `N_x`. -/
theorem sum_columns_eq [DecidableEq ρ] (G : (ρ → ι → F2)) (F : (ρ → F2) → F2) :
    ∑ j, F (fun a ↦ G a j) = ∑ x, colMult G x * F x := by
  rw [← Finset.sum_fiberwise Finset.univ (fun j ↦ fun a ↦ G a j) (fun j ↦ F fun a ↦ G a j)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
    nsmul_eq_mul, colMult]

/-- **Bravyi–Haah, §`sec:linear`, eqs. `eq:ort2linear`, `eq:ort3linear`**: triorthogonality is
the linear system `∑_{x_a = x_b = 1} N_x = 0`, `∑_{x_a = x_b = x_c = 1} N_x = 0` (mod `2`) in the
column multiplicities. -/
theorem isTriorthogonal_iff_colMult [DecidableEq ρ] (G : (ρ → ι → F2)) :
    IsTriorthogonal G ↔
      (∀ a b, a ≠ b → ∑ x, colMult G x * (x a * x b) = 0) ∧
        ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∑ x, colMult G x * (x a * x b * x c) = 0 := by
  have h2 : ∀ a b, G a ⬝ᵥ G b = ∑ x, colMult G x * (x a * x b) := fun a b ↦
    sum_columns_eq G fun x ↦ x a * x b
  have h3 : ∀ a b c, ∑ j, G a j * G b j * G c j = ∑ x, colMult G x * (x a * x b * x c) :=
    fun a b c ↦ sum_columns_eq G fun x ↦ x a * x b * x c
  simp only [IsTriorthogonal, h2, h3]

/-- **Bravyi–Haah, eq. `eq:wt-linear`**: the weight of row `a` modulo `2` is
`∑_{x_a = 1} N_x`. -/
theorem dotProduct_self_eq_colMult [DecidableEq ρ] (G : (ρ → ι → F2)) (a : ρ) :
    G a ⬝ᵥ G a = ∑ x, colMult G x * x a := by
  have hsq : ∀ x : F2, x * x = x := fun x ↦ by rcases F2.eq_zero_or_eq_one x with h | h <;> simp [h]
  rw [← sum_columns_eq G fun x ↦ x a]
  exact Finset.sum_congr rfl fun j _ ↦ hsq _

/-- The matrix whose columns are the `x` with `N_x = 1` (Bravyi–Haah, §`sec:linear`: "we just
write a column `x^T` whenever `N_x = 1`"). -/
def ofMultiplicities (N : (ρ → F2) → F2) : ρ → {x : ρ → F2 // N x = 1} → F2 :=
  fun a x ↦ x.val a

theorem colMult_ofMultiplicities [DecidableEq ρ] (N : (ρ → F2) → F2) (x : ρ → F2) :
    colMult (ofMultiplicities N) x = N x := by
  classical
  unfold colMult ofMultiplicities
  rcases F2.eq_zero_or_eq_one (N x) with h | h
  · rw [h]
    convert Nat.cast_zero (R := F2)
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ hy ↦ ?_)
    have : y.val = x := hy
    have := y.property
    rw [‹y.val = x›, h] at this
    exact zero_ne_one this
  · rw [h]
    convert Nat.cast_one (R := F2)
    refine Finset.card_eq_one.mpr ⟨⟨x, h⟩, Finset.ext fun y ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy ↦ Subtype.ext hy, fun hy ↦ by rw [hy]⟩

/-- **Bravyi–Haah, §`sec:linear`, converse**: any solution `N` of the linear system gives the
triorthogonal matrix `ofMultiplicities N`, and conversely. -/
theorem isTriorthogonal_ofMultiplicities_iff [DecidableEq ρ] (N : (ρ → F2) → F2) :
    IsTriorthogonal (ofMultiplicities N) ↔
      (∀ a b, a ≠ b → ∑ x, N x * (x a * x b) = 0) ∧
        ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∑ x, N x * (x a * x b * x c) = 0 := by
  simp only [isTriorthogonal_iff_colMult, colMult_ofMultiplicities]

/-- The weights of the rows of `ofMultiplicities N` (eq. `eq:wt-linear`). -/
theorem dotProduct_self_ofMultiplicities [DecidableEq ρ] (N : (ρ → F2) → F2) (a : ρ) :
    ofMultiplicities N a ⬝ᵥ ofMultiplicities N a = ∑ x, N x * x a := by
  simp only [dotProduct_self_eq_colMult, colMult_ofMultiplicities]

/-! ### A `TriorthogonalMatrix` with the same code -/

private theorem two_dvd_hammingNorm_iff (v : ι → F2) : 2 ∣ hammingNorm v ↔ ∑ j, v j = 0 := by
  rw [sum_zmod_two_eq_hammingNorm, ZMod.natCast_eq_zero_iff]

private theorem hammingNorm_mod_two_iff (v : ι → F2) :
    hammingNorm v % 2 = 1 ↔ ∑ j, v j = 1 := by
  rw [sum_zmod_two_eq_hammingNorm, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (hammingNorm v) with h | h <;> rw [h] <;> decide

private theorem sum_eq_dotProduct_self (v : ι → F2) : ∑ j, v j = v ⬝ᵥ v :=
  Finset.sum_congr rfl fun j _ ↦ by rcases F2.eq_zero_or_eq_one (v j) with h | h <;> simp [h]

/-- **A `TriorthogonalMatrix` from Definition 1.** For a triorthogonal `G` (rows possibly
dependent) there is a `TriorthogonalMatrix` whose logical rows are the odd rows of `G` and whose
stabilizer rows are a basis of `𝒢₀` made of rows of `G`; its CSS code is
`CSS(X, 𝒢₀; Z, 𝒢^⊥)`, the code of Bravyi–Haah §`sec:codes`. So the independence hypothesis of
`TriorthogonalMatrix` costs no generality. -/
theorem exists_triorthogonalMatrix (hG : IsTriorthogonal G) :
    ∃ (σ : Type u) (_ : Fintype σ) (T : TriorthogonalMatrix (oddRows G) σ ι),
      (∀ j, T.G₁.row j = G j) ∧ T.toCSSCode.C_X = span₀ G ∧
        T.toCSSCode.C_Z = (span G).dual := by
  classical
  obtain ⟨σ, e, he, hspan, hli⟩ := exists_linearIndependent' F2 (fun a : evenRows G ↦ G a)
  let _ : Fintype σ := Fintype.ofInjective e he
  -- the rows of the new matrix are rows of `G`, indexed injectively
  let idx : oddRows G ⊕ σ → ρ := Sum.elim Subtype.val fun i ↦ (e i).val
  have hidx : Function.Injective idx := by
    rintro (j | i) (j' | i') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      have h1 : G (idx (Sum.inl j)) ⬝ᵥ G (idx (Sum.inl j)) = 1 := j.property
      have h2 : G (idx (Sum.inr i')) ⬝ᵥ G (idx (Sum.inr i')) = 0 := (e i').property
      rw [h] at h1
      exact one_ne_zero (h1.symm.trans h2)
    · exfalso
      have h1 : G (idx (Sum.inl j')) ⬝ᵥ G (idx (Sum.inl j')) = 1 := j'.property
      have h2 : G (idx (Sum.inr i)) ⬝ᵥ G (idx (Sum.inr i)) = 0 := (e i).property
      rw [← h] at h1
      exact one_ne_zero (h1.symm.trans h2)
    · exact congrArg Sum.inr (he (Subtype.ext h))
  have hspan₁ : Submodule.span F2 (Set.range fun j : oddRows G ↦ G j) = span₁ G := by
    rw [span₁, Set.image_eq_range]
  have hspan₀ : Submodule.span F2 (Set.range fun i : σ ↦ G (e i)) = span₀ G := by
    rw [span₀, Set.image_eq_range]
    exact hspan
  let T : TriorthogonalMatrix (oddRows G) σ ι :=
    { G₁ := Matrix.of fun j ↦ G j
      G₀ := Matrix.of fun i ↦ G (e i)
      linearIndependent := by
        refine LinearIndependent.sum_type (linearIndependent_oddRows hG) hli ?_
        change Disjoint (Submodule.span F2 (Set.range fun j : oddRows G ↦ G j))
          (Submodule.span F2 (Set.range fun i : σ ↦ G (e i)))
        rw [hspan₁, hspan₀, disjoint_iff, inf_comm]
        exact span₀_inf_span₁ hG
      even_stabilizer_weight := fun i ↦ by
        rw [two_dvd_hammingNorm_iff, sum_eq_dotProduct_self]
        exact (e i).property
      odd_logical_weight := fun j ↦ by
        rw [hammingNorm_mod_two_iff, sum_eq_dotProduct_self]
        exact j.property
      even_pairwise_overlap := fun a b hab ↦ by
        rw [two_dvd_hammingNorm_iff]
        have h := hG.1 (idx a) (idx b) (hidx.ne hab)
        rcases a with a | a <;> rcases b with b | b <;> exact h
      even_triple_overlap := fun a b c hab hac hbc ↦ by
        rw [two_dvd_hammingNorm_iff]
        have h := hG.2 (idx a) (idx b) (idx c) (hidx.ne hab) (hidx.ne hac) (hidx.ne hbc)
        rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> exact h }
  refine ⟨σ, inferInstance, T, fun j ↦ rfl, ?_, ?_⟩
  · exact hspan₀
  · rw [TriorthogonalMatrix.toCSSCode_C_Z]
    congr 1
    change Submodule.span F2 (Set.range (Sum.elim (fun j : oddRows G ↦ G j)
      fun i : σ ↦ G (e i))) = span G
    rw [Set.Sum.elim_range, Submodule.span_union, hspan₁, hspan₀, ← ofGenerator_eq_sup]

end Triorthogonal
