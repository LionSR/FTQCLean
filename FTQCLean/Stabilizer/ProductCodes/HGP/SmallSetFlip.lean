/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import FTQCLean.Classical.LDPC.SmallSetFlip
import FTQCLean.Classical.LDPC.FlipDecoder

/-!
# Small-set-flip decoding of the hypergraph product

For a parity-check matrix `H : Matrix κ ι F2` (checks `κ`, bits `ι`), the hypergraph product
`hgp H H` has the qubits `(ι × ι) ⊕ (κ × κ)`, the `X`-checks `κ × ι` (`hgpHX H H`) and the
`Z`-generators `ι × κ` (`hgpHZ H H`). Write `M_A (j₁, j₂)` and `M_B (i₁, i₂)` for the two parts
of a vector `x` on the qubits. Its syndrome is (`hgpHX_mulVec_apply`)

  `(HX x)(i, j) = ∑_{j₁ ∼ i} M_A (j₁, j) + ∑_{i₂ ∼ j} M_B (i, i₂)`.

The `Z`-generator `(a, b)` is supported on row `a` of `M_A` over the bits `Γ(b)` and column `b`
of `M_B` over the checks `Γ(a)`. A flip `flipVec a b P Q` of a set `P ⊆ Γ(b)` of the first part
and `Q ⊆ Γ(a)` of the second changes the syndrome by `[i ∼ a][j ∈ P] + [i ∈ Q][j ∼ b]`
(`hgpHX_mulVec_flipVec`), inside the grid `Γ(a) × Γ(b)`.

`drop_flipVec_ge` bounds the drop of the syndrome weight under such a flip from below by its
value on a subgrid `U_A × U_B`, minus the checks outside the subgrid that the flip touches.

## Main results

* `exists_flip_local`: on a grid `U_A × U_B` filling more than three quarters of `Γ(a) × Γ(b)`,
  where the syndrome is `[j ∈ P₀] + [i ∈ Q₀]`, a flip inside the generator `(a, b)` lowers the
  syndrome weight by at least its own weight, unless `(P₀, Q₀)` is the whole grid.
* `exists_good_flip`: **the key lemma** (Leverrier–Tillich–Zémor, Lemmas 7–8) with ratio `β = 1`.
  Under unique-neighbour expansion of the bits (`UniqA`) and the checks (`UniqB`) below `W`, every
  vector of weight below `W` with nonzero syndrome has such a flip. The proof first reduces the
  vector modulo the generators; for a reduced vector the full-grid case cannot occur.
* `zDistGE_of_uniq`: unique neighbours of small sets of bits and of checks bound the
  `Z`-distance (LTZ, Corollary 5).
* `decodes_of_uniq`: the small-set-flip decoder corrects every `X`-error `e` with
  `(1 + D) |e| < W` up to a `Z`-stabilizer, when `D` bounds the degrees (LTZ, Theorem 2, under a
  stronger expansion hypothesis: more than three quarters of unique neighbours instead of
  `δ < 1/6`; `X`-errors only; no running time). `decodes` takes the distance as a hypothesis.

The proof here is self-contained. It does not follow the case analysis of the published
Lemmas 7–8, but the local argument on the grid of unique neighbours (`exists_flip_local`) together
with the reduction modulo generators (`exists_good_flip`). `HGPSmallSetFlipLTZ` follows the
published case analysis instead and proves Theorem 2 with the paper's constant `δ < 1/6`.
-/

open Finset Matrix

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- The qubits of the hypergraph product of `H` with itself. -/
abbrev Qb (κ ι : Type*) := (ι × ι) ⊕ (κ × κ)

/-- The bits of the check `b`. -/
def rn (H : Matrix κ ι F2) (b : κ) : Finset ι := univ.filter (H b · ≠ 0)

variable (H : Matrix κ ι F2)

theorem hgpHX_mulVec_apply (x : Qb κ ι → F2) (i : κ) (j : ι) :
    (hgpHX H H *ᵥ x) (i, j) =
      ∑ j₁, H i j₁ * x (Sum.inl (j₁, j)) + ∑ i₂, H i₂ j * x (Sum.inr (i, i₂)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHX_apply_inl, hgpHX_apply_inr, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The flip of the qubits `(a, j)`, `j ∈ P`, and `(i, b)`, `i ∈ Q`. -/
def flipVec (a : ι) (b : κ) (P : Finset ι) (Q : Finset κ) : Qb κ ι → F2 :=
  Sum.elim (fun p => if p.1 = a ∧ p.2 ∈ P then 1 else 0)
    (fun p => if p.2 = b ∧ p.1 ∈ Q then 1 else 0)

theorem mul_ite_eq (h : F2) (p : Prop) [Decidable p] :
    h * (if p then 1 else 0) = if h ≠ 0 ∧ p then 1 else 0 := by
  rcases F2.eq_zero_or_eq_one h with rfl | rfl <;> by_cases hp : p <;> simp [hp]

theorem hgpHX_mulVec_flipVec (a : ι) (b : κ) (P : Finset ι) (Q : Finset κ) (i : κ) (j : ι) :
    (hgpHX H H *ᵥ flipVec a b P Q) (i, j) =
      (if H i a ≠ 0 ∧ j ∈ P then 1 else 0) + (if i ∈ Q ∧ H b j ≠ 0 then 1 else 0) := by
  rw [hgpHX_mulVec_apply]
  simp only [flipVec, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [Finset.sum_eq_single a]
    · rcases F2.eq_zero_or_eq_one (H i a) with h | h <;> by_cases hP : j ∈ P <;> simp [h, hP]
    · intro j₁ _ hj₁; simp [hj₁]
    · simp
  · rw [Finset.sum_eq_single b]
    · rw [mul_ite_eq]
      by_cases hQ : i ∈ Q <;> simp [hQ, and_comm]
    · intro i₂ _ hi₂; simp [hi₂]
    · simp

theorem hammingNorm_flipVec (a : ι) (b : κ) (P : Finset ι) (Q : Finset κ) :
    hammingNorm (flipVec (κ := κ) a b P Q) = #P + #Q := by
  have hA : (univ.filter fun p : ι × ι => (if p.1 = a ∧ p.2 ∈ P then (1 : F2) else 0) ≠ 0) =
      P.map ⟨fun j => (a, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨j₁, j₂⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      split_ifs at h with hh
      · obtain ⟨rfl, hj⟩ := hh
        exact ⟨j₂, hj, rfl⟩
      · exact absurd rfl h
    · rintro ⟨j, hj, hjeq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (a, j) = (j₁, j₂) from hjeq)
      simp [hj]
  have hB : (univ.filter fun p : κ × κ => (if p.2 = b ∧ p.1 ∈ Q then (1 : F2) else 0) ≠ 0) =
      Q.map ⟨fun i => (i, b), fun _ _ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨i₁, i₂⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      split_ifs at h with hh
      · obtain ⟨rfl, hi⟩ := hh
        exact ⟨i₁, hi, rfl⟩
      · exact absurd rfl h
    · rintro ⟨i, hi, hieq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (i, b) = (i₁, i₂) from hieq)
      simp [hi]
  have hsum : ∀ (f : ι × ι → F2) (g : κ × κ → F2),
      hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
    intro f g
    simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    rfl
  rw [flipVec, hsum]
  unfold hammingNorm
  rw [hA, hB, card_map, card_map]

/-- The support of the `Z`-generator `g`. -/
def gen (g : ι × κ) : Finset (Qb κ ι) := univ.filter (hgpHZ H H g · ≠ 0)

theorem flipVec_mem_gen {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ} (hP : P ⊆ rn H b)
    (hQ : Q ⊆ FlipDecoder.nbr H a) (q : Qb κ ι) (hq : flipVec a b P Q q ≠ 0) :
        q ∈ gen H (a, b) := by
  simp only [gen, mem_filter, mem_univ, true_and]
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · simp only [flipVec, Sum.elim_inl] at hq
    split_ifs at hq with h
    · obtain ⟨rfl, hj⟩ := h
      have := hP hj
      simp only [rn, mem_filter, mem_univ, true_and] at this
      simpa using this
    · exact absurd rfl hq
  · simp only [flipVec, Sum.elim_inr] at hq
    split_ifs at hq with h
    · obtain ⟨rfl, hi⟩ := h
      have := hQ hi
      simp only [FlipDecoder.nbr, mem_filter, mem_univ, true_and] at this
      simpa using this
    · exact absurd rfl hq

/-- Flips are small when they lie in one generator. -/
theorem small_flipVec {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ} (hP : P ⊆ rn H b)
    (hQ : Q ⊆ FlipDecoder.nbr H a) (hne : 0 < #P + #Q) :
    SmallSetFlip.Small (gen H) (flipVec a b P Q) := by
  refine ⟨fun h => ?_, (a, b), flipVec_mem_gen H hP hQ⟩
  have := hammingNorm_flipVec (κ := κ) a b P Q
  rw [h, hammingNorm_zero] at this
  omega

/-- Adding a `Z`-generator does not change the syndrome. -/
theorem hgpHX_mulVec_hgpHZ (g : ι × κ) : hgpHX H H *ᵥ (hgpHZ H H g) = 0 := by
  funext k
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) k) g
  simpa [Matrix.mul_apply, mulVec, dotProduct] using h

/-! ### The drop of the syndrome weight -/

section Drop

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The contribution of a coordinate to the drop of the weight of `σ` under `σ ↦ σ + d`. -/
def sgn (σ d : α → F2) (k : α) : ℤ := if d k = 0 then 0 else if σ k = 0 then -1 else 1

omit [DecidableEq α] in
theorem drop_eq_sum (σ d : α → F2) :
    (hammingNorm σ : ℤ) - hammingNorm (σ + d) = ∑ k, sgn σ d k := by
  have key : ∀ k, ((if σ k ≠ 0 then 1 else 0 : ℕ) : ℤ) -
      ((if (σ + d) k ≠ 0 then 1 else 0 : ℕ) : ℤ) = sgn σ d k := by
    intro k
    rcases F2.eq_zero_or_eq_one (σ k) with h | h <;>
      rcases F2.eq_zero_or_eq_one (d k) with h' | h' <;>
      simp [sgn, h, h', F2.add_self]
  unfold hammingNorm
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by simpa using key k

omit [Fintype α] [DecidableEq α] in
theorem sgn_ge (σ d : α → F2) (k : α) : -(if d k ≠ 0 then 1 else 0 : ℤ) ≤ sgn σ d k := by
  unfold sgn; split_ifs <;> simp_all

/-- The drop is at least its part over a region `R`, minus the number of coordinates outside
`R` that `d` changes. -/
theorem drop_ge (σ d : α → F2) (R : Finset α) :
    ∑ k ∈ R, sgn σ d k - #(Rᶜ.filter (d · ≠ 0)) ≤
      (hammingNorm σ : ℤ) - hammingNorm (σ + d) := by
  rw [drop_eq_sum, ← Finset.sum_add_sum_compl R]
  have : -(#(Rᶜ.filter (d · ≠ 0)) : ℤ) ≤ ∑ k ∈ Rᶜ, sgn σ d k := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun k _ => sgn_ge σ d k
  linarith

end Drop

/-! ### The local view of a flip -/

theorem sum_ite_mem_eq {β : Type*} [DecidableEq β] (U X : Finset β) (hX : X ⊆ U) (c e : ℤ) :
    ∑ i ∈ U, (if i ∈ X then c else e) = c * #X + e * (#U - #X) := by
  have h1 : U.filter (· ∈ X) = X := by
    ext i; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => hX h
  have h2 := Finset.card_filter_add_card_filter_not (s := U) (fun i => i ∈ X)
  rw [h1] at h2
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h1, nsmul_eq_mul, nsmul_eq_mul]
  have h3 : ((#(U.filter fun i => i ∉ X) : ℕ) : ℤ) = #U - #X := by omega
  rw [h3]; ring

variable {H}

/-- On the grid `U_A × U_B` inside `Γ(a) × Γ(b)` the flip changes the syndrome by
`[j ∈ P] + [i ∈ Q]`. -/
theorem hgpHX_mulVec_flipVec_of_mem {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) (P : Finset ι) (Q : Finset κ) {i : κ} {j
        : ι}
    (hi : i ∈ UA) (hj : j ∈ UB) :
    (hgpHX H H *ᵥ flipVec a b P Q) (i, j) =
      (if j ∈ P then 1 else 0) + (if i ∈ Q then 1 else 0) := by
  have hia : H i a ≠ 0 := by have := hUA hi; simpa [FlipDecoder.nbr] using this
  have hbj : H b j ≠ 0 := by have := hUB hj; simpa [rn] using this
  rw [hgpHX_mulVec_flipVec]
  simp [hia, hbj]

/-- **The local drop bound.** For `P ⊆ U_B ⊆ Γ(b)` and `Q ⊆ U_A ⊆ Γ(a)`, the drop of the
syndrome weight under the flip is at least its part on `U_A × U_B` minus
`|P| (|Γ(a)| - |U_A|) + |Q| (|Γ(b)| - |U_B|)`. -/
theorem drop_flipVec_ge (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) {P : Finset ι} {Q : Finset κ} (hP : P ⊆ UB)
    (hQ : Q ⊆ UA) :
    ∑ k ∈ UA ×ˢ UB, sgn σ (hgpHX H H *ᵥ flipVec a b P Q) k -
        ((#P : ℤ) * (#(FlipDecoder.nbr H a) - #UA) + (#Q : ℤ) * (#(rn H b) - #UB)) ≤
      (hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b P Q) := by
  set d := hgpHX H H *ᵥ flipVec a b P Q
  refine le_trans ?_ (drop_ge σ d (UA ×ˢ UB))
  have hsub : (UA ×ˢ UB)ᶜ.filter (d · ≠ 0) ⊆ ((FlipDecoder.nbr H a \ UA) ×ˢ P) ∪
      (Q ×ˢ (rn H b \ UB)) := by
    rintro ⟨i, j⟩ hk
    simp only [mem_filter, mem_compl, mem_product, not_and] at hk
    obtain ⟨hR, hd⟩ := hk
    simp only [d, hgpHX_mulVec_flipVec] at hd
    simp only [mem_union, mem_product, mem_sdiff]
    by_cases h1 : H i a ≠ 0 ∧ j ∈ P
    · left
      have hiUA : i ∉ UA := fun hi => hR hi (hP h1.2)
      exact ⟨⟨by simpa [FlipDecoder.nbr] using h1.1, hiUA⟩, h1.2⟩
    · have h2 : i ∈ Q ∧ H b j ≠ 0 := by
        by_contra h2
        simp [h1, h2] at hd
      right
      exact ⟨h2.1, by simpa [rn] using h2.2, fun hj => hR (hQ h2.1) hj⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product, card_product, card_sdiff_of_subset hUA, card_sdiff_of_subset hUB] at hcard
  have hA : #UA ≤ #(FlipDecoder.nbr H a) := card_le_card hUA
  have hB : #UB ≤ #(rn H b) := card_le_card hUB
  have : ((#((UA ×ˢ UB)ᶜ.filter (d · ≠ 0)) : ℕ) : ℤ) ≤
      (#P : ℤ) * (#(FlipDecoder.nbr H a) - #UA) + (#Q : ℤ) * (#(rn H b) - #UB) := by
    have := hcard
    zify [hA, hB] at this
    linarith
  linarith

/-- The part on the grid of a single flip of `(a, j₀)`. -/
theorem sum_sgn_single_A (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) {j₀ : ι} (hj₀ : j₀ ∈ UB) :
    ∑ k ∈ UA ×ˢ UB, sgn σ (hgpHX H H *ᵥ flipVec a b {j₀} ∅) k =
      ∑ i ∈ UA, (if σ (i, j₀) = 0 then -1 else 1) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single j₀]
  · simp [sgn, hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi hj₀]
  · intro j hj hne
    simp [sgn, hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi hj, hne]
  · intro h; exact absurd hj₀ h

/-- The part on the grid of a single flip of `(i₀, b)`. -/
theorem sum_sgn_single_B (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) {i₀ : κ} (hi₀ : i₀ ∈ UA) :
    ∑ k ∈ UA ×ˢ UB, sgn σ (hgpHX H H *ᵥ flipVec a b ∅ {i₀}) k =
      ∑ j ∈ UB, (if σ (i₀, j) = 0 then -1 else 1) := by
  rw [Finset.sum_product, Finset.sum_eq_single i₀]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [sgn, hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi₀ hj]
  · intro i hi hne
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [sgn, hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi hj, hne]
  · intro h; exact absurd hi₀ h


/-- **Good flips on a clean grid.** Suppose the grid `U_A × U_B ⊆ Γ(a) × Γ(b)` fills more than
three quarters of each side (`3 |Γ(a)| + 2 ≤ 4 |U_A|`, `3 |Γ(b)| + 2 ≤ 4 |U_B|`), and the
syndrome on the grid is `[j ∈ P₀] + [i ∈ Q₀]` with `(P₀, Q₀)` neither empty nor the whole grid.
Then a flip inside the generator `(a, b)` lowers the syndrome weight by at least its own weight:
a single qubit when `|Q₀| > |Γ(a)|/2` or `|P₀| > |Γ(b)|/2`, and otherwise `P₀ ∪ Q₀`. -/
theorem exists_flip_local (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b)
    (huA : 3 * #(FlipDecoder.nbr H a) + 2 ≤ 4 * #UA) (huB : 3 * #(rn H b) + 2 ≤ 4 * #UB)
    {P₀ : Finset ι} {Q₀ : Finset κ} (hP₀ : P₀ ⊆ UB) (hQ₀ : Q₀ ⊆ UA)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0))
    (hne : 0 < #P₀ + #Q₀) (hfull : ¬ (P₀ = UB ∧ Q₀ = UA)) :
    ∃ P Q, P ⊆ UB ∧ Q ⊆ UA ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤
        (hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b P Q) := by
  have hp := card_le_card hP₀
  have hq := card_le_card hQ₀
  have hcA := card_le_card hUA
  have hcB := card_le_card hUB
  by_cases h1 : #P₀ < #UB ∧ #(FlipDecoder.nbr H a) < 2 * #Q₀
  · -- flip one qubit `(a, j₀)` with `j₀ ∉ P₀`
    obtain ⟨j₀, hj₀⟩ : (UB \ P₀).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hP₀]; omega
    rw [mem_sdiff] at hj₀
    refine ⟨{j₀}, ∅, by simpa using hj₀.1, empty_subset _, by simp, ?_⟩
    have hd := drop_flipVec_ge σ hUA hUB (P := {j₀}) (Q := ∅) (by simpa using hj₀.1)
      (empty_subset _)
    rw [sum_sgn_single_A σ hUA hUB hj₀.1] at hd
    have hin : ∑ i ∈ UA, (if σ (i, j₀) = 0 then (-1 : ℤ) else 1) =
        ∑ i ∈ UA, (if i ∈ Q₀ then (1 : ℤ) else -1) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hσ i hi j₀ hj₀.1]
      by_cases hiQ : i ∈ Q₀ <;> simp [hiQ, hj₀.2]
    rw [hin, sum_ite_mem_eq UA Q₀ hQ₀] at hd
    simp only [card_singleton, card_empty, Nat.cast_one, Nat.cast_zero] at hd ⊢
    have : (#(FlipDecoder.nbr H a) : ℤ) + 1 ≤ 2 * #Q₀ := by have := h1.2; omega
    push_cast at hd ⊢
    linarith
  by_cases h2 : #Q₀ < #UA ∧ #(rn H b) < 2 * #P₀
  · -- flip one qubit `(i₀, b)` with `i₀ ∉ Q₀`
    obtain ⟨i₀, hi₀⟩ : (UA \ Q₀).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hQ₀]; omega
    rw [mem_sdiff] at hi₀
    refine ⟨∅, {i₀}, empty_subset _, by simpa using hi₀.1, by simp, ?_⟩
    have hd := drop_flipVec_ge σ hUA hUB (P := ∅) (Q := {i₀}) (empty_subset _)
      (by simpa using hi₀.1)
    rw [sum_sgn_single_B σ hUA hUB hi₀.1] at hd
    have hin : ∑ j ∈ UB, (if σ (i₀, j) = 0 then (-1 : ℤ) else 1) =
        ∑ j ∈ UB, (if j ∈ P₀ then (1 : ℤ) else -1) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hσ i₀ hi₀.1 j hj]
      by_cases hjP : j ∈ P₀ <;> simp [hjP, hi₀.2]
    rw [hin, sum_ite_mem_eq UB P₀ hP₀] at hd
    simp only [card_singleton, card_empty, Nat.cast_one, Nat.cast_zero] at hd ⊢
    have : (#(rn H b) : ℤ) + 1 ≤ 2 * #P₀ := by have := h2.2; omega
    push_cast at hd ⊢
    linarith
  -- otherwise flip `P₀ ∪ Q₀`
  have hpu : #P₀ < #UB := by
    by_contra hpu
    have hPeq : P₀ = UB := eq_of_subset_of_card_le hP₀ (by omega)
    by_cases hqu : #Q₀ < #UA
    · exact h2 ⟨hqu, by omega⟩
    · exact hfull ⟨hPeq, eq_of_subset_of_card_le hQ₀ (by omega)⟩
  have hqu : #Q₀ < #UA := by
    by_contra hqu
    have hQeq : Q₀ = UA := eq_of_subset_of_card_le hQ₀ (by omega)
    exact h1 ⟨hpu, by omega⟩
  have h1' : 2 * #Q₀ ≤ #(FlipDecoder.nbr H a) := by omega
  have h2' : 2 * #P₀ ≤ #(rn H b) := by omega
  refine ⟨P₀, Q₀, hP₀, hQ₀, hne, ?_⟩
  have hd := drop_flipVec_ge σ hUA hUB hP₀ hQ₀
  have hin : ∑ k ∈ UA ×ˢ UB, sgn σ (hgpHX H H *ᵥ flipVec a b P₀ Q₀) k =
      (#Q₀ : ℤ) * (#UB - #P₀) + ((#UA : ℤ) - #Q₀) * #P₀ := by
    rw [Finset.sum_product]
    have hrow : ∀ i ∈ UA, ∑ j ∈ UB, sgn σ (hgpHX H H *ᵥ flipVec a b P₀ Q₀) (i, j) =
        if i ∈ Q₀ then ((#UB : ℤ) - #P₀) else (#P₀ : ℤ) := by
      intro i hi
      have e : ∀ j ∈ UB, sgn σ (hgpHX H H *ᵥ flipVec a b P₀ Q₀) (i, j) =
          if i ∈ Q₀ then (if j ∈ P₀ then (0 : ℤ) else 1) else (if j ∈ P₀ then 1 else 0) := by
        intro j hj
        rw [sgn, hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi hj, hσ i hi j hj]
        by_cases hjP : j ∈ P₀ <;> by_cases hiQ : i ∈ Q₀ <;> simp [hjP, hiQ, F2.add_self]
      rw [sum_congr rfl e]
      split_ifs with hiQ
      · rw [sum_ite_mem_eq UB P₀ hP₀]; ring
      · rw [sum_ite_mem_eq UB P₀ hP₀]; ring
    rw [sum_congr rfl hrow, sum_ite_mem_eq UA Q₀ hQ₀]; ring
  rw [hin] at hd
  have k1 : (1 : ℤ) ≤ 2 * #UB - #P₀ - #(rn H b) := by
    have : (3 * #(rn H b) + 2 : ℤ) ≤ 4 * #UB := by exact_mod_cast huB
    have : (2 * #P₀ : ℤ) ≤ #(rn H b) := by exact_mod_cast h2'
    linarith
  have k2 : (1 : ℤ) ≤ 2 * #UA - #Q₀ - #(FlipDecoder.nbr H a) := by
    have : (3 * #(FlipDecoder.nbr H a) + 2 : ℤ) ≤ 4 * #UA := by exact_mod_cast huA
    have : (2 * #Q₀ : ℤ) ≤ #(FlipDecoder.nbr H a) := by exact_mod_cast h1'
    linarith
  have k3 : (#Q₀ : ℤ) ≤ #Q₀ * (2 * #UB - #P₀ - #(rn H b)) :=
    le_mul_of_one_le_right (by positivity) k1
  have k4 : (#P₀ : ℤ) ≤ #P₀ * (2 * #UA - #Q₀ - #(FlipDecoder.nbr H a)) :=
    le_mul_of_one_le_right (by positivity) k2
  push_cast
  nlinarith

/-- A single flip `(a, j)` lowers the syndrome weight when the syndrome is `1` on more than three
quarters of the column `Γ(a) × {j}`. -/
theorem single_A (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} (hUA : UA ⊆ FlipDecoder.nbr H a)
    (huA : 3 * #(FlipDecoder.nbr H a) + 2 ≤ 4 * #UA) {j : ι} (hjb : H b j ≠ 0)
    (hσ : ∀ i ∈ UA, σ (i, j) ≠ 0) :
    ((#({j} : Finset ι) + #(∅ : Finset κ) : ℕ) : ℤ) ≤
      (hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b {j} ∅) := by
  have hUB : ({j} : Finset ι) ⊆ rn H b := singleton_subset_iff.2 (by simpa [rn] using hjb)
  have hd := drop_flipVec_ge σ hUA hUB (P := {j}) (Q := ∅) subset_rfl (empty_subset _)
  rw [sum_sgn_single_A σ hUA hUB (mem_singleton_self j)] at hd
  have hin : ∑ i ∈ UA, (if σ (i, j) = 0 then (-1 : ℤ) else 1) = #UA := by
    rw [sum_congr rfl fun i hi => by rw [ite_eq_right_iff.2 fun h => absurd h (hσ i hi)]]
    simp
  rw [hin] at hd
  have hcA : (#UA : ℤ) ≤ #(FlipDecoder.nbr H a) := by exact_mod_cast card_le_card hUA
  have h3 : (3 * #(FlipDecoder.nbr H a) + 2 : ℤ) ≤ 4 * #UA := by exact_mod_cast huA
  have h0 : (0 : ℤ) ≤ #(FlipDecoder.nbr H a) := by positivity
  simp only [card_singleton, card_empty] at hd ⊢
  push_cast at hd ⊢
  linarith

/-- A single flip `(i, b)` lowers the syndrome weight when the syndrome is `1` on more than three
quarters of the row `{i} × Γ(b)`. -/
theorem single_B (σ : κ × ι → F2) {a : ι} {b : κ} {UB : Finset ι} (hUB : UB ⊆ rn H b)
    (huB : 3 * #(rn H b) + 2 ≤ 4 * #UB) {i : κ} (hia : H i a ≠ 0)
    (hσ : ∀ j ∈ UB, σ (i, j) ≠ 0) :
    ((#(∅ : Finset ι) + #({i} : Finset κ) : ℕ) : ℤ) ≤
      (hammingNorm σ : ℤ) - hammingNorm (σ + hgpHX H H *ᵥ flipVec a b ∅ {i}) := by
  have hUA : ({i} : Finset κ) ⊆ FlipDecoder.nbr H a := singleton_subset_iff.2
      (by simpa [FlipDecoder.nbr] using hia)
  have hd := drop_flipVec_ge σ hUA hUB (P := ∅) (Q := {i}) (empty_subset _) subset_rfl
  rw [sum_sgn_single_B σ hUA hUB (mem_singleton_self i)] at hd
  have hin : ∑ j ∈ UB, (if σ (i, j) = 0 then (-1 : ℤ) else 1) = #UB := by
    rw [sum_congr rfl fun j hj => by rw [ite_eq_right_iff.2 fun h => absurd h (hσ j hj)]]
    simp
  rw [hin] at hd
  have hcB : (#UB : ℤ) ≤ #(rn H b) := by exact_mod_cast card_le_card hUB
  have h3 : (3 * #(rn H b) + 2 : ℤ) ≤ 4 * #UB := by exact_mod_cast huB
  have h0 : (0 : ℤ) ≤ #(rn H b) := by positivity
  simp only [card_singleton, card_empty] at hd ⊢
  push_cast at hd ⊢
  linarith

/-! ### The weight of a vector after adding a flip -/

omit [Fintype κ] [Fintype ι] in
theorem flipVec_inl_ne_zero {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ} {j₁ j₂ : ι} :
    flipVec a b P Q (Sum.inl (j₁, j₂)) ≠ 0 ↔ j₁ = a ∧ j₂ ∈ P := by
  simp [flipVec]

omit [Fintype κ] [Fintype ι] in
theorem flipVec_inr_ne_zero {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ} {i₁ i₂ : κ} :
    flipVec a b P Q (Sum.inr (i₁, i₂)) ≠ 0 ↔ i₂ = b ∧ i₁ ∈ Q := by
  simp [flipVec]

variable (H) in
/-- The `Z`-generator `(a, b)` is the full flip `flipVec a b Γ(b) Γ(a)`. -/
theorem hgpHZ_eq_flipVec (a : ι) (b : κ) :
    hgpHZ H H (a, b) = flipVec a b (rn H b) (FlipDecoder.nbr H a) := by
  funext q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · simp only [hgpHZ_apply_inl, flipVec, Sum.elim_inl, rn, mem_filter, mem_univ, true_and]
    by_cases h : j₁ = a
    · subst h; rcases F2.eq_zero_or_eq_one (H b j₂) with h' | h' <;> simp [h']
    · simp [h, Ne.symm h]
  · simp only [hgpHZ_apply_inr, flipVec, Sum.elim_inr, FlipDecoder.nbr, mem_filter, mem_univ,
        true_and]
    by_cases h : i₂ = b
    · subst h; rcases F2.eq_zero_or_eq_one (H i₁ a) with h' | h' <;> simp [h']
    · simp [h, Ne.symm h]

omit [Fintype κ] [Fintype ι] in
theorem flipVec_ne_zero_mono {a : ι} {b : κ} {P P' : Finset ι} {Q Q' : Finset κ}
    (hP : P' ⊆ P) (hQ : Q' ⊆ Q) (q : Qb κ ι) (hq : flipVec a b P' Q' q ≠ 0) :
    flipVec a b P Q q ≠ 0 := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · rw [flipVec_inl_ne_zero] at hq ⊢; exact ⟨hq.1, hP hq.2⟩
  · rw [flipVec_inr_ne_zero] at hq ⊢; exact ⟨hq.1, hQ hq.2⟩

omit [DecidableEq κ] [DecidableEq ι] in
theorem card_support_eq_hammingNorm {α : Type*} [Fintype α] (x : α → F2) :
    #(univ.filter (x · ≠ 0)) = hammingNorm x := rfl

/-- Adding the flip `flipVec a b P Q` to `x` lowers its weight by at least `|P'| + |Q'|` minus
the rest `|P \ P'| + |Q \ Q'|` of the flip, when `x` is nonzero on the part `(P', Q')`. -/
theorem weight_add_flipVec_ge (x : Qb κ ι → F2) (a : ι) (b : κ) {P P' : Finset ι}
    {Q Q' : Finset κ} (hP : P' ⊆ P) (hQ : Q' ⊆ Q) (hxP : ∀ j ∈ P', x (Sum.inl (a, j)) ≠ 0)
    (hxQ : ∀ i ∈ Q', x (Sum.inr (i, b)) ≠ 0) :
    ((#P' + #Q' : ℕ) : ℤ) - ((#P + #Q : ℕ) - (#P' + #Q' : ℕ)) ≤
      (hammingNorm x : ℤ) - hammingNorm (x + flipVec a b P Q) := by
  set R := univ.filter (flipVec (κ := κ) a b P' Q' · ≠ 0)
  refine le_trans ?_ (drop_ge x (flipVec a b P Q) R)
  have hRcard : #R = #P' + #Q' := hammingNorm_flipVec a b P' Q'
  have hsum : ∑ k ∈ R, sgn x (flipVec a b P Q) k = #R := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun k hk => ?_
    simp only [R, mem_filter, mem_univ, true_and] at hk
    have hd := flipVec_ne_zero_mono hP hQ k hk
    have hx : x k ≠ 0 := by
      rcases k with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
      · rw [flipVec_inl_ne_zero] at hk; obtain ⟨rfl, hj⟩ := hk; exact hxP _ hj
      · rw [flipVec_inr_ne_zero] at hk; obtain ⟨rfl, hi⟩ := hk; exact hxQ _ hi
    simp [sgn, hd, hx]
  have hRsub : R ⊆ univ.filter (flipVec (κ := κ) a b P Q · ≠ 0) := by
    intro k hk
    simp only [R, mem_filter, mem_univ, true_and] at hk ⊢
    exact flipVec_ne_zero_mono hP hQ k hk
  have hcompl : Rᶜ.filter (flipVec a b P Q · ≠ 0) =
      univ.filter (flipVec (κ := κ) a b P Q · ≠ 0) \ R := by
    ext k; simp [and_comm]
  have hfull : #(univ.filter (flipVec (κ := κ) a b P Q · ≠ 0)) = #P + #Q :=
    hammingNorm_flipVec a b P Q
  have hle := card_le_card hRsub
  rw [hfull, hRcard] at hle
  rw [hsum, hcompl, card_sdiff_of_subset hRsub, hfull, hRcard]
  omega

/-! ### Unique-neighbour expansion -/

variable (H) in
/-- The checks of the bit `a` that see no other bit of `S`. -/
def uA (S : Finset ι) (a : ι) : Finset κ :=
  FlipDecoder.nbr H a \ (S.erase a).biUnion (FlipDecoder.nbr H)

variable (H) in
/-- The bits of the check `b` that see no other check of `T`. -/
def uB (T : Finset κ) (b : κ) : Finset ι :=
  rn H b \ (T.erase b).biUnion (rn H)

omit [Fintype ι] in
theorem uA_subset (S : Finset ι) (a : ι) : uA H S a ⊆ FlipDecoder.nbr H a := sdiff_subset

omit [Fintype κ] in
theorem uB_subset (T : Finset κ) (b : κ) : uB H T b ⊆ rn H b := sdiff_subset

variable (H) in
/-- **Unique-neighbour expansion of the bits** below `W`: every nonempty set `S` of fewer than
`W` bits has a bit `a` more than three quarters of whose checks see no other bit of `S`. -/
def UniqA (W : ℕ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, 3 * #(FlipDecoder.nbr H a) + 2 ≤ 4 * #(uA H S a)

variable (H) in
/-- **Unique-neighbour expansion of the checks** below `W`: every nonempty set `T` of fewer than
`W` checks has a check `b` more than three quarters of whose bits see no other check of `T`. -/
def UniqB (W : ℕ) : Prop :=
  ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, 3 * #(rn H b) + 2 ≤ 4 * #(uB H T b)

omit [Fintype ι] in
theorem UniqA.exists_check {W : ℕ} (hA : UniqA H W) (hW : 1 < W) (j : ι) : ∃ b, H b j ≠ 0 := by
  obtain ⟨a, ha, hc⟩ := hA {j} (singleton_nonempty j) (by simpa using hW)
  rw [mem_singleton] at ha; subst ha
  have := card_le_card (uA_subset (H := H) {a} a)
  obtain ⟨b, hb⟩ : (FlipDecoder.nbr H a).Nonempty := by rw [← card_pos]; omega
  exact ⟨b, by simpa [FlipDecoder.nbr] using hb⟩

omit [Fintype κ] in
theorem UniqB.exists_bit {W : ℕ} (hB : UniqB H W) (hW : 1 < W) (i : κ) : ∃ a, H i a ≠ 0 := by
  obtain ⟨b, hb, hc⟩ := hB {i} (singleton_nonempty i) (by simpa using hW)
  rw [mem_singleton] at hb; subst hb
  have := card_le_card (uB_subset (H := H) {b} b)
  obtain ⟨a, ha⟩ : (rn H b).Nonempty := by rw [← card_pos]; omega
  exact ⟨a, by simpa [rn] using ha⟩

/-! ### The distance from unique neighbours -/

/-- **A unique neighbour bounds the distance** (Leverrier–Tillich–Zémor, Proposition 4, after
Sipser–Spielman). If every nonempty set `S` of fewer than `W` bits has a bit with a check that
sees no other bit of `S`, every nonzero word of `ker H` has weight at least `W`. -/
theorem le_hammingNorm_of_uniq {W : ℕ}
    (hU : ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, (uA H S a).Nonempty)
    {x : ι → F2} (hx : x ≠ 0) (hHx : H *ᵥ x = 0) : W ≤ hammingNorm x := by
  by_contra hW
  push Not at hW
  set S := univ.filter (x · ≠ 0)
  obtain ⟨a, haS, i, hi⟩ := hU S (card_pos.1 (hammingNorm_pos_iff.2 hx)) hW
  have hxa : x a ≠ 0 := by simpa [S] using haS
  simp only [uA, mem_sdiff, mem_biUnion, not_exists, not_and] at hi
  have hsum : (H *ᵥ x) i = x a := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single a]
    · rw [F2.eq_one_of_ne_zero (show H i a ≠ 0 by simpa [FlipDecoder.nbr] using hi.1), one_mul]
    · intro j _ hne
      by_cases hxj : x j = 0
      · rw [hxj, mul_zero]
      · have : H i j = 0 := by
          by_contra h
          exact hi.2 j (mem_erase.2 ⟨hne, by
              simpa [S] using hxj⟩) (by simpa [FlipDecoder.nbr] using h)
        rw [this, zero_mul]
    · simp
  exact hxa (by rw [← hsum, hHx, Pi.zero_apply])

/-- The minimum distance of `ker H` is at least `W` under the hypothesis of
`le_hammingNorm_of_uniq`. -/
theorem le_minDist_of_uniq {W : ℕ}
    (hU : ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, (uA H S a).Nonempty) :
    (W : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (ι → F2)) := by
  refine ClassicalCode.le_minDist_iff.2 fun x hx y hy hxy => ?_
  rw [hammingDist_eq_hammingNorm, neg_add_eq_sub]
  have hsub : H *ᵥ (y - x) = 0 := by
    rw [mulVec_sub, LinearCode.mem_ofCheck.1 hx, LinearCode.mem_ofCheck.1 hy, sub_zero]
  exact_mod_cast le_hammingNorm_of_uniq hU (sub_ne_zero.2 (Ne.symm hxy)) hsub

/-- **The `Z`-distance of `hgp H H` from unique neighbours** (Leverrier–Tillich–Zémor,
Corollary 5). If every nonempty set of fewer than `W` bits has a bit with a unique neighbour, and
every nonempty set of fewer than `W` checks has a check with a unique neighbour, the `Z`-distance
of `hgp H H` is at least `W`. -/
theorem zDistGE_of_uniq {W : ℕ}
    (hA : ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, (uA H S a).Nonempty)
    (hB : ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, (uB H T b).Nonempty) :
    (CSSCode.hgp H H).ZDistGE W := by
  rw [← CSSCode.le_zDistance_iff]
  exact le_trans (le_min (le_minDist_of_uniq hA) (le_minDist_of_uniq (H := Hᵀ) hB))
    (CSSCode.min_minDist_le_zDistance_hgp H H)

omit [Fintype ι] in
theorem UniqA.exists_uniq {W : ℕ} (hA : UniqA H W) :
    ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, (uA H S a).Nonempty := by
  intro S hS hW
  obtain ⟨a, ha, hc⟩ := hA S hS hW
  exact ⟨a, ha, by rw [← card_pos]; omega⟩

omit [Fintype κ] in
theorem UniqB.exists_uniq {W : ℕ} (hB : UniqB H W) :
    ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, (uB H T b).Nonempty := by
  intro T hT hW
  obtain ⟨b, hb, hc⟩ := hB T hT hW
  exact ⟨b, hb, by rw [← card_pos]; omega⟩

/-! ### The syndrome on the unique neighbours -/

theorem sum_row_eq (x : Qb κ ι → F2) {S : Finset ι} {a j : ι}
    (hS : ∀ j₁, x (Sum.inl (j₁, j)) ≠ 0 → j₁ ∈ S) {i : κ} (hi : i ∈ uA H S a) :
    ∑ j₁, H i j₁ * x (Sum.inl (j₁, j)) = x (Sum.inl (a, j)) := by
  simp only [uA, mem_sdiff, mem_biUnion, not_exists, not_and] at hi
  rw [Finset.sum_eq_single a]
  · rw [F2.eq_one_of_ne_zero (show H i a ≠ 0 by simpa [FlipDecoder.nbr] using hi.1), one_mul]
  · intro j₁ _ hne
    by_cases hx : x (Sum.inl (j₁, j)) = 0
    · rw [hx, mul_zero]
    · have : H i j₁ = 0 := by
        by_contra h; exact hi.2 j₁ (mem_erase.2 ⟨hne, hS j₁ hx⟩) (by simpa [FlipDecoder.nbr] using
            h)
      rw [this, zero_mul]
  · simp

theorem sum_col_eq (x : Qb κ ι → F2) {T : Finset κ} {b i : κ}
    (hT : ∀ i₂, x (Sum.inr (i, i₂)) ≠ 0 → i₂ ∈ T) {j : ι} (hj : j ∈ uB H T b) :
    ∑ i₂, H i₂ j * x (Sum.inr (i, i₂)) = x (Sum.inr (i, b)) := by
  simp only [uB, mem_sdiff, mem_biUnion, not_exists, not_and] at hj
  rw [Finset.sum_eq_single b]
  · rw [F2.eq_one_of_ne_zero (show H b j ≠ 0 by simpa [rn] using hj.1), one_mul]
  · intro i₂ _ hne
    by_cases hx : x (Sum.inr (i, i₂)) = 0
    · rw [hx, mul_zero]
    · have : H i₂ j = 0 := by
        by_contra h; exact hj.2 i₂ (mem_erase.2 ⟨hne, hT i₂ hx⟩) (by simpa [rn] using h)
      rw [this, zero_mul]
  · simp

omit [DecidableEq κ] [DecidableEq ι] in
theorem card_inl_le (x : Qb κ ι → F2) :
    #(univ.filter fun p : ι × ι => x (Sum.inl p) ≠ 0) ≤ hammingNorm x := by
  rw [← card_support_eq_hammingNorm, ← card_map Function.Embedding.inl]
  apply card_le_card
  intro q hq
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inl_apply] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq; exact hp

omit [DecidableEq κ] [DecidableEq ι] in
theorem card_inr_le (x : Qb κ ι → F2) :
    #(univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0) ≤ hammingNorm x := by
  rw [← card_support_eq_hammingNorm, ← card_map Function.Embedding.inr]
  apply card_le_card
  intro q hq
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inr_apply] at hq ⊢
  obtain ⟨p, hp, rfl⟩ := hq; exact hp

/-- **Good flips for a locally reduced error.** Let `x` have nonzero syndrome, weight below `W`,
and no `Z`-generator lowering its weight. Under unique-neighbour expansion of both the bits and
the checks below `W`, some flip inside one generator lowers the syndrome weight by at least its
own weight. -/
theorem exists_good_flip_of_reduced {W : ℕ} (hA : UniqA H W) (hB : UniqB H W)
    (x : Qb κ ι → F2) (hx : hgpHX H H *ᵥ x ≠ 0) (hW : hammingNorm x < W)
    (hred : ∀ g, hammingNorm x ≤ hammingNorm (x + hgpHZ H H g)) :
    ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤ (hammingNorm (hgpHX H H *ᵥ x) : ℤ) -
        hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P Q) := by
  set σ := hgpHX H H *ᵥ x with hσdef
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (by simp [σ])
  have hW1 : 1 < W := by have := hammingNorm_pos_iff.2 hx0; omega
  by_cases hMA : ∃ p : ι × ι, x (Sum.inl p) ≠ 0
  · -- the first part is nonzero
    set SA := (univ.filter fun p : ι × ι => x (Sum.inl p) ≠ 0).image Prod.fst
    have hSA : ∀ j₁ j, x (Sum.inl (j₁, j)) ≠ 0 → j₁ ∈ SA := fun j₁ j h =>
      mem_image.2 ⟨(j₁, j), by simpa using h, rfl⟩
    obtain ⟨p, hp⟩ := hMA
    have hSAne : SA.Nonempty := ⟨p.1, hSA p.1 p.2 hp⟩
    have hSAc : #SA < W := (card_image_le.trans (card_inl_le x)).trans_lt hW
    obtain ⟨a, haS, huA⟩ := hA SA hSAne hSAc
    set UA := uA H SA a
    have hrowA : ∀ i ∈ UA, ∀ j, ∑ j₁, H i j₁ * x (Sum.inl (j₁, j)) = x (Sum.inl (a, j)) :=
      fun i hi j => sum_row_eq x (hSA · j) hi
    obtain ⟨j, hj⟩ : ∃ j, x (Sum.inl (a, j)) ≠ 0 := by
      obtain ⟨⟨a', j⟩, hq, rfl⟩ := mem_image.1 haS
      exact ⟨j, by simpa using hq⟩
    set E := ((univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0).filter (·.1 ∈ UA)).image Prod.snd
    have hE : ∀ i ∈ UA, ∀ i₂, x (Sum.inr (i, i₂)) ≠ 0 → i₂ ∈ E := fun i hi i₂ h =>
      mem_image.2 ⟨(i, i₂), by simpa [hi] using h, rfl⟩
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · -- no second-part error next to `U_A`: flip `(a, j)`
      obtain ⟨b, hb⟩ := hA.exists_check hW1 j
      refine ⟨a, b, {j}, ∅, singleton_subset_iff.2 (by simpa [rn] using hb), empty_subset _,
        by simp, single_A σ (uA_subset SA a) huA hb fun i hi => ?_⟩
      rw [hσdef, hgpHX_mulVec_apply, hrowA i hi j, Finset.sum_eq_zero, add_zero]
      · exact hj
      · intro i₂ _
        by_cases h : x (Sum.inr (i, i₂)) = 0
        · rw [h, mul_zero]
        · have := hE i hi i₂ h; rw [hE0] at this; exact absurd this (notMem_empty _)
    · have hEc : #E < W := (card_image_le.trans ((card_filter_le _ _).trans
        (card_inr_le x))).trans_lt hW
      obtain ⟨b, hbE, huB⟩ := hB E hEne hEc
      set UB := uB H E b
      have hcolB : ∀ i ∈ UA, ∀ j ∈ UB, ∑ i₂, H i₂ j * x (Sum.inr (i, i₂)) = x (Sum.inr (i, b)) :=
        fun i hi j hj => sum_col_eq x (hE i hi) hj
      set P₀ := UB.filter fun j => x (Sum.inl (a, j)) ≠ 0
      set Q₀ := UA.filter fun i => x (Sum.inr (i, b)) ≠ 0
      have hσ : ∀ i ∈ UA, ∀ j ∈ UB,
          σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0) := by
        intro i hi j hj
        rw [hσdef, hgpHX_mulVec_apply, hrowA i hi j, hcolB i hi j hj]
        simp only [P₀, Q₀, mem_filter, hi, hj, true_and]
        rcases F2.eq_zero_or_eq_one (x (Sum.inl (a, j))) with h1 | h1 <;>
          rcases F2.eq_zero_or_eq_one (x (Sum.inr (i, b))) with h2 | h2 <;> simp [h1, h2]
      have hne : 0 < #P₀ + #Q₀ := by
        obtain ⟨⟨i, b'⟩, hq, rfl⟩ := mem_image.1 hbE
        simp only [mem_filter, mem_univ, true_and] at hq
        have : i ∈ Q₀ := mem_filter.2 ⟨hq.2, hq.1⟩
        have := card_pos.2 ⟨i, this⟩
        omega
      have hfull : ¬ (P₀ = UB ∧ Q₀ = UA) := by
        rintro ⟨hP, hQ⟩
        have hw := weight_add_flipVec_ge x a b (P' := UB) (Q' := UA) (uB_subset E b)
          (uA_subset SA a) (fun j hj => by rw [← hP] at hj; exact (mem_filter.1 hj).2)
          (fun i hi => by rw [← hQ] at hi; exact (mem_filter.1 hi).2)
        have h1 := card_le_card (uA_subset (H := H) SA a)
        have h2 := card_le_card (uB_subset (H := H) E b)
        have hr := hred (a, b)
        rw [hgpHZ_eq_flipVec] at hr
        have hr' : (hammingNorm x : ℤ) ≤ hammingNorm (x + flipVec a b (rn H b) (FlipDecoder.nbr H
            a)) := by
          exact_mod_cast hr
        push_cast at hw
        have h1' : (#UA : ℤ) ≤ #(FlipDecoder.nbr H a) := by exact_mod_cast h1
        have h2' : (#UB : ℤ) ≤ #(rn H b) := by exact_mod_cast h2
        have h3 : (3 * #(FlipDecoder.nbr H a) + 2 : ℤ) ≤ 4 * #UA := by exact_mod_cast huA
        have h4 : (3 * #(rn H b) + 2 : ℤ) ≤ 4 * #UB := by exact_mod_cast huB
        linarith
      obtain ⟨P, Q, hP, hQ, hpos, hd⟩ := exists_flip_local σ (uA_subset SA a) (uB_subset E b)
        huA huB (filter_subset _ _) (filter_subset _ _) hσ hne hfull
      exact ⟨a, b, P, Q, hP.trans (uB_subset E b), hQ.trans (uA_subset SA a), hpos, hd⟩
  · -- the first part vanishes
    push Not at hMA
    obtain ⟨p, hp⟩ : ∃ p : κ × κ, x (Sum.inr p) ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext fun q => by rcases q with q | q <;> simp [hMA, h])
    set TB := (univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0).image Prod.snd
    have hTB : ∀ i i₂, x (Sum.inr (i, i₂)) ≠ 0 → i₂ ∈ TB := fun i i₂ h =>
      mem_image.2 ⟨(i, i₂), by simpa using h, rfl⟩
    have hTBc : #TB < W := (card_image_le.trans (card_inr_le x)).trans_lt hW
    obtain ⟨b, hbT, huB⟩ := hB TB ⟨p.2, hTB p.1 p.2 hp⟩ hTBc
    obtain ⟨i, hi⟩ : ∃ i, x (Sum.inr (i, b)) ≠ 0 := by
      obtain ⟨⟨i, b'⟩, hq, rfl⟩ := mem_image.1 hbT
      exact ⟨i, by simpa using hq⟩
    obtain ⟨a, ha⟩ := hB.exists_bit hW1 i
    refine ⟨a, b, ∅, {i}, empty_subset _, singleton_subset_iff.2 (by simpa [FlipDecoder.nbr] using
        ha),
      by simp, single_B σ (uB_subset TB b) huB ha fun j hj => ?_⟩
    rw [hσdef, hgpHX_mulVec_apply, sum_col_eq x (hTB i) hj, Finset.sum_eq_zero, zero_add]
    · exact hi
    · intro j₁ _; rw [hMA, mul_zero]

/-- **Good flips exist** (the key lemma of small-set-flip decoding of the hypergraph product,
Leverrier–Tillich–Zémor, Lemmas 7–8, with ratio `β = 1`): under unique-neighbour expansion of
both the bits and the checks below `W`, every vector `x` of weight below `W` with nonzero syndrome
admits a flip inside one generator which lowers the syndrome weight by at least its own weight.
The proof replaces `x` by a reduced representative modulo the generators. -/
theorem exists_good_flip {W : ℕ} (hA : UniqA H W) (hB : UniqB H W)
    (x : Qb κ ι → F2) (hx : hgpHX H H *ᵥ x ≠ 0) (hW : hammingNorm x < W) :
    ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
      ((#P + #Q : ℕ) : ℤ) ≤ (hammingNorm (hgpHX H H *ᵥ x) : ℤ) -
        hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P Q) := by
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hred : ∃ g, hammingNorm (x + hgpHZ H H g) < hammingNorm x
    · obtain ⟨g, hg⟩ := hred
      have hs : hgpHX H H *ᵥ (x + hgpHZ H H g) = hgpHX H H *ᵥ x := by
        rw [mulVec_add, hgpHX_mulVec_hgpHZ, add_zero]
      have := ih _ (by omega) (x + hgpHZ H H g) (by rwa [hs]) (by omega) rfl
      rwa [hs] at this
    · push Not at hred
      exact exists_good_flip_of_reduced hA hB x hx hW hred

/-! ### The small-set-flip decoder for the hypergraph product -/

/-- Each qubit of `hgp H H` lies in at most `D` of its `X`-checks when every bit and every check of
`H` has degree at most `D`. -/
theorem card_nbr_hgpHX_le {D : ℕ} (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (q : Qb κ ι) : #(FlipDecoder.nbr (hgpHX H H) q) ≤ D := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · refine (card_le_card (t := (FlipDecoder.nbr H j₁).image fun i => (i, j₂)) ?_).trans
      (card_image_le.trans (hcn j₁))
    rintro ⟨i, j⟩ h
    simp only [FlipDecoder.nbr, mem_filter, mem_univ, true_and, hgpHX_apply_inl] at h
    split_ifs at h with hj
    · subst hj; exact mem_image.2 ⟨i, by simpa [FlipDecoder.nbr] using h, rfl⟩
    · exact absurd rfl h
  · refine (card_le_card (t := (rn H i₂).image fun j => (i₁, j)) ?_).trans
      (card_image_le.trans (hrn i₂))
    rintro ⟨i, j⟩ h
    simp only [FlipDecoder.nbr, mem_filter, mem_univ, true_and, hgpHX_apply_inr] at h
    split_ifs at h with hi
    · subst hi; exact mem_image.2 ⟨j, by simpa [rn] using h, rfl⟩
    · exact absurd rfl h

/-- The hypotheses of the small-set-flip decoding theorem hold for `hgp H H` with ratio `β = 1`,
under unique-neighbour expansion of `H` and `Hᵀ` below `W`, degrees at most `D`, and an error of
weight below `W / (1 + D)`. -/
theorem hyp {W D : ℕ} (hA : UniqA H W) (hB : UniqB H W) (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {e : Qb κ ι → F2} (he : (1 + D) * hammingNorm e < W) :
    SmallSetFlip.Hyp (hgpHX H H) (gen H) 1 D W e where
  key x hx hW := by
    obtain ⟨a, b, P, Q, hP, hQ, hpos, hd⟩ := exists_good_flip hA hB x hx hW
    refine ⟨flipVec a b P Q, small_flipVec H hP hQ hpos, by omega, ?_⟩
    rw [hammingNorm_flipVec, one_mul, SmallSetFlip.drop]
    omega
  col := FlipDecoder.hammingNorm_mulVec_le (card_nbr_hgpHX_le hcn hrn)
  small := by simpa using he

/-- Small-set-flip decoding of the hypergraph product, with the `Z`-distance as a hypothesis.
`decodes_of_uniq` derives that hypothesis from the expansion. Let `H` and `Hᵀ` have
unique-neighbour expansion below `W`, all degrees at most `D`, and let the `Z`-distance of
`hgp H H` be at least `W`. Then for every `X`-error `e` with `(1 + D) |e| < W`, the decoder started
from the syndrome of `e` stops, and every stopped run corrects `e` up to a `Z`-stabilizer. -/
theorem decodes {W D : ℕ} (hA : UniqA H W) (hB : UniqB H W) (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) (hdist : (CSSCode.hgp H H).ZDistGE W) {e : Qb κ ι → F2}
    (he : (1 + D) * hammingNorm e < W) :
    (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHX H H) (gen H) s) ∧
      ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHX H H) (gen H) s →
        e + s.2 ∈ LinearCode.ofGenerator (hgpHZ H H) := by
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  exact SmallSetFlip.decodes (hyp hA hB hcn hrn he) hdist

/-- **Small-set-flip decoding of the hypergraph product** (Leverrier–Tillich–Zémor, Theorem 2,
under a stronger expansion hypothesis). Let `H` and `Hᵀ` have unique-neighbour expansion below `W`
(`UniqA`, `UniqB`) and all degrees at most `D`. Then for every `X`-error `e` with
`(1 + D) |e| < W`, the decoder started from the syndrome of `e` stops, and every stopped run
corrects `e` up to a `Z`-stabilizer. The distance bound that LTZ take from Corollary 5 is derived
here (`zDistGE_of_uniq`).

Compared with Theorem 2 of LTZ:
* `UniqA` asks that some bit of each small set have more than three quarters of its checks as
  unique neighbours. From `(γ, δ)`-expansion this follows for `δ ≤ 1/8 - 1/(4Δ)`; LTZ need only
  `δ < 1/6`.
* Only `X`-errors are treated, and no bound on the running time is proved.
* The radius `(1 + D) |e| < W` is larger than LTZ's `3 (1 + Δ_B) |e| < W`, because the flips found
  by `exists_good_flip` have ratio `1` instead of `1/3`. -/
theorem decodes_of_uniq {W D : ℕ} (hA : UniqA H W) (hB : UniqB H W) (hcn : ∀ j,
    #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {e : Qb κ ι → F2} (he : (1 + D) * hammingNorm e < W) :
    (∃ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s ∧ SmallSetFlip.Terminal (hgpHX H H) (gen H) s) ∧
      ∀ s, Relation.ReflTransGen (SmallSetFlip.Step (hgpHX H H) (gen H))
        (hgpHX H H *ᵥ e, 0) s → SmallSetFlip.Terminal (hgpHX H H) (gen H) s →
        e + s.2 ∈ LinearCode.ofGenerator (hgpHZ H H) :=
  decodes hA hB hcn hrn (zDistGE_of_uniq hA.exists_uniq hB.exists_uniq) he

end HGPSSF
