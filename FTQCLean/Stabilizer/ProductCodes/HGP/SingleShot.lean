/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.SmallSetFlip
import FTQCLean.Classical.LDPC.SingleShot

/-!
# Single-shot small-set-flip decoding of the hypergraph product

For a reduced vector `x` on the qubits of `hgp H H`, the flip found in the proof of
`HGPSSF.exists_good_flip` can be chosen inside `x`: with `U_A × U_B` the grid of unique
neighbours, the part `P₀ ∪ Q₀` of `x` on the generator `(a, b)` has the same syndrome as `x` on
the grid. When more than `39/40` of the checks of `a` and the bits of `b` are unique neighbours
(`UniqA40`, `UniqB40`), the syndrome of this flip lies mostly inside that of `x`: removing it
lowers the syndrome weight by at least `4/5` of its own syndrome weight (`key40`). This is the
hypothesis `SingleShot.Key` of single-shot decoding, so the noisy-syndrome small-set-flip decoder
leaves a residual within `100 |D|` of the stabilizers for every syndrome error `D` (`round`).

Two facts make the flip good. Reducedness bounds its weight by half the generator:
`2 (p + q) ≤ |Γ(a)| + |Γ(b)|`, and then `8 p q ≤ 3 (p |Γ(a)| + q |Γ(b)|)`
(`eight_mul_le`), so the syndrome of the flip on the grid has weight at least a quarter of
`p |Γ(a)| + q |Γ(b)|`, while its syndrome outside the grid weighs at most a `40`-th of it.

The `Z`-distance that `SingleShot.round` needs follows from the expansion
(`HGPSSF.zDistGE_of_uniq`), so `round_of_uniq` and `round_preserves_of_uniq` have no distance
hypothesis.

## Comparison with the source

The adversarial single-shot statement of Fawzi–Grospellier–Leverrier is Proposition 14 with
Corollary 16 of arXiv:1808.03821 (residual `|E ⊕ Ê| ≤ c₀ |D ∩ σ_X(E ⊕ Ê)|`, for `δ < 1/16`).
The statements here differ in four ways.
* Expansion: `UniqA40` asks for more than `39/40` unique neighbours, which corresponds to
  `δ` of about `1/80`, not `δ < 1/16`.
* Decoder: the flips allowed by `SingleShot.Adm` are those with `|F| ≤ 5 |σ_X(F)|` and syndrome
  drop at least `|σ_X(F)| / 2`. This is Algorithm 2 of FGL with `β = 1/2` and a larger set of
  flips than their `𝓕` (`|σ_X(F)| ≥ (d_A / 2) |F|`), so a stopped run here is also stopped there,
  but not conversely.
* Constant: the residual is within `100 |D|` of the stabilizers, with all of `D` in place of
  `D ∩ σ_X(E ⊕ Ê)` and a constant independent of the degrees.
* Weight: Hamming weight and Hamming-reduced vectors in place of FGL's normalised weight `‖·‖`.

`HGPSingleShotFGL` proves Lemmas 15 and 18 and Corollary 16 with the paper's constants, for
Algorithm 2 with `𝓕` and `β`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Lemma 18 (with unique-neighbour expansion in place of
the critical-generator lemma), Proposition 14 and Corollary 16.
-/

open Finset Matrix SingleShot

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### Arithmetic -/

/-- If `p + q` is at most half of `c + r`, `p ≤ r` and `q ≤ c`, then `8 p q ≤ 3 (p c + q r)`. -/
theorem eight_mul_le {p q c r : ℕ} (h : 2 * (p + q) ≤ c + r) (hp : p ≤ r) (hq : q ≤ c) :
    8 * (p * q) ≤ 3 * (p * c + q * r) := by
  obtain ⟨α, rfl⟩ : ∃ α, c = q + α := ⟨c - q, by omega⟩
  obtain ⟨β, rfl⟩ : ∃ β, r = p + β := ⟨r - p, by omega⟩
  have hab : p + q ≤ α + β := by omega
  rcases le_total p q with hpq | hpq
  · have h1 : p * (p + q) ≤ p * (α + β) := Nat.mul_le_mul_left p hab
    have h2 : β * p ≤ β * q := Nat.mul_le_mul_left β hpq
    nlinarith
  · have h1 : q * (p + q) ≤ q * (α + β) := Nat.mul_le_mul_left q hab
    have h2 : α * q ≤ α * p := Nat.mul_le_mul_left α hpq
    nlinarith

/-! ### Counting on the grid -/

omit [DecidableEq κ] [DecidableEq ι] in
theorem hammingNorm_eq_card_add_card {α : Type*} [Fintype α] [DecidableEq α] (d : α → F2)
    (R : Finset α) : hammingNorm d = #(R.filter (d · ≠ 0)) + #(Rᶜ.filter (d · ≠ 0)) := by
  unfold hammingNorm
  rw [card_filter, card_filter, card_filter, sum_add_sum_compl]

/-- The flip touches at most `|P| (|Γ(a)| - |U_A|) + |Q| (|Γ(b)| - |U_B|)` checks outside the
grid. -/
theorem card_out_le {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) {P : Finset ι} {Q : Finset κ} (hP : P ⊆ UB)
    (hQ : Q ⊆ UA) :
    #((UA ×ˢ UB)ᶜ.filter ((hgpHX H H *ᵥ flipVec a b P Q) · ≠ 0)) ≤
      (#(FlipDecoder.nbr H a) - #UA) * #P + #Q * (#(rn H b) - #UB) := by
  set d := hgpHX H H *ᵥ flipVec a b P Q
  have hsub : (UA ×ˢ UB)ᶜ.filter (d · ≠ 0) ⊆ ((FlipDecoder.nbr H a \ UA) ×ˢ P) ∪
      (Q ×ˢ (rn H b \ UB)) := by
    rintro ⟨i, j⟩ hk
    simp only [mem_filter, mem_compl, mem_product, not_and] at hk
    obtain ⟨hR, hd⟩ := hk
    simp only [d, hgpHX_mulVec_flipVec] at hd
    simp only [mem_union, mem_product, mem_sdiff]
    by_cases h1 : H i a ≠ 0 ∧ j ∈ P
    · left
      exact ⟨⟨by simpa [FlipDecoder.nbr] using h1.1, fun hi => hR hi (hP h1.2)⟩, h1.2⟩
    · have h2 : i ∈ Q ∧ H b j ≠ 0 := by
        by_contra h2
        simp [h1, h2] at hd
      right
      exact ⟨h2.1, by simpa [rn] using h2.2, fun hj => hR (hQ h2.1) hj⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rwa [card_product, card_product, card_sdiff_of_subset hUA, card_sdiff_of_subset hUB] at hcard

/-- The flip touches exactly `|Q| (|U_B| - |P|) + (|U_A| - |Q|) |P|` checks of the grid. -/
theorem card_in_eq {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) {P : Finset ι} {Q : Finset κ} (hP : P ⊆ UB)
    (hQ : Q ⊆ UA) :
    ((#((UA ×ˢ UB).filter ((hgpHX H H *ᵥ flipVec a b P Q) · ≠ 0)) : ℕ) : ℤ) =
      #Q * (#UB - #P) + (#UA - #Q) * #P := by
  set d := hgpHX H H *ᵥ flipVec a b P Q
  have hrow : ∀ i ∈ UA, (∑ j ∈ UB, if d (i, j) ≠ 0 then (1 : ℤ) else 0) =
      if i ∈ Q then ((#UB : ℤ) - #P) else (#P : ℤ) := by
    intro i hi
    have e : ∀ j ∈ UB, (if d (i, j) ≠ 0 then (1 : ℤ) else 0) =
        if i ∈ Q then (if j ∈ P then (0 : ℤ) else 1) else (if j ∈ P then 1 else 0) := by
      intro j hj
      simp only [d, hgpHX_mulVec_flipVec_of_mem hUA hUB P Q hi hj]
      by_cases hjP : j ∈ P <;> by_cases hiQ : i ∈ Q <;> simp [hjP, hiQ, F2.add_self]
    rw [sum_congr rfl e]
    split_ifs
    · rw [sum_ite_mem_eq UB P hP]; ring
    · rw [sum_ite_mem_eq UB P hP]; ring
  rw [card_filter]
  push_cast
  rw [sum_product, sum_congr rfl hrow, sum_ite_mem_eq UA Q hQ]
  ring

/-- **A flip with the syndrome of `σ` on the grid.** If `σ` equals the syndrome change
`[j ∈ P] + [i ∈ Q]` of the flip on the grid, and the grid part `ι₀` of the flip's syndrome is at
least nine times the bound on its part outside, then `9 |d| ≤ 10 ov(σ, d)` for the syndrome change
`d` of the flip, and `ι₀ ≤ |d|`. -/
theorem grid_flip (σ : κ × ι → F2) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) {P : Finset ι} {Q : Finset κ} (hP : P ⊆ UB)
    (hQ : Q ⊆ UA)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      σ (i, j) = (if j ∈ P then 1 else 0) + (if i ∈ Q then 1 else 0))
    (h9 : 9 * ((#(FlipDecoder.nbr H a) - #UA) * #P + #Q * (#(rn H b) - #UB)) ≤
      #((UA ×ˢ UB).filter ((hgpHX H H *ᵥ flipVec a b P Q) · ≠ 0))) :
    9 * hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) ≤
        10 * ov σ (hgpHX H H *ᵥ flipVec a b P Q) ∧
      #((UA ×ˢ UB).filter ((hgpHX H H *ᵥ flipVec a b P Q) · ≠ 0)) ≤
        hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) := by
  have hout := card_out_le hUA hUB hP hQ
  set d := hgpHX H H *ᵥ flipVec a b P Q
  have hsplit := hammingNorm_eq_card_add_card d (UA ×ˢ UB)
  have hov : #((UA ×ˢ UB).filter (d · ≠ 0)) ≤ ov σ d := by
    unfold ov
    refine card_le_card fun k hk => ?_
    obtain ⟨i, j⟩ := k
    simp only [mem_filter, mem_product, mem_univ, true_and] at hk ⊢
    refine ⟨?_, hk.2⟩
    rw [hσ i hk.1.1 j hk.1.2]
    have := hk.2
    simp only [d] at this
    rwa [hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hk.1.1 hk.1.2] at this
  constructor <;> omega

/-! ### Strong unique-neighbour expansion -/

variable (H) in
/-- **Unique-neighbour expansion of the bits with fraction `39/40`** below `W`: every nonempty
set `S` of fewer than `W` bits has a bit `a` more than `39/40` of whose checks see no other bit
of `S`. -/
def UniqA40 (W : ℕ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, 39 * #(FlipDecoder.nbr H a) < 40 * #(uA H S a)

variable (H) in
/-- **Unique-neighbour expansion of the checks with fraction `39/40`** below `W`. -/
def UniqB40 (W : ℕ) : Prop :=
  ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, 39 * #(rn H b) < 40 * #(uB H T b)

omit [Fintype ι] in
theorem UniqA40.exists_check {W : ℕ} (hA : UniqA40 H W) (hW : 1 < W) (j : ι) :
    ∃ b, H b j ≠ 0 := by
  obtain ⟨a, ha, hc⟩ := hA {j} (singleton_nonempty j) (by simpa using hW)
  rw [mem_singleton] at ha; subst ha
  have := card_le_card (uA_subset (H := H) {a} a)
  obtain ⟨b, hb⟩ : (FlipDecoder.nbr H a).Nonempty := by rw [← card_pos]; omega
  exact ⟨b, by simpa [FlipDecoder.nbr] using hb⟩

omit [Fintype κ] in
theorem UniqB40.exists_bit {W : ℕ} (hB : UniqB40 H W) (hW : 1 < W) (i : κ) :
    ∃ a, H i a ≠ 0 := by
  obtain ⟨b, hb, hc⟩ := hB {i} (singleton_nonempty i) (by simpa using hW)
  rw [mem_singleton] at hb; subst hb
  have := card_le_card (uB_subset (H := H) {b} b)
  obtain ⟨a, ha⟩ : (rn H b).Nonempty := by rw [← card_pos]; omega
  exact ⟨a, by simpa [rn] using ha⟩

/-! ### Good flips inside a reduced vector -/

/-- The stabilizers: the span of the `Z`-generators. -/
abbrev stab (H : Matrix κ ι F2) : Submodule F2 (Qb κ ι → F2) :=
  LinearCode.ofGenerator (hgpHZ H H)

theorem hgpHX_mulVec_of_mem_stab {z : Qb κ ι → F2} (hz : z ∈ stab H) : hgpHX H H *ᵥ z = 0 := by
  have hle : stab H ≤ LinearMap.ker (hgpHX H H).mulVecLin := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact hgpHX_mulVec_hgpHZ H g
  exact hle hz

omit [Fintype κ] [Fintype ι] in
theorem hgpHZ_mem_stab (g : ι × κ) : hgpHZ H H g ∈ stab H :=
  LinearCode.row_mem_ofGenerator _ g

/-- From the grid inequality to the conclusion of `SingleShot.Key`. -/
theorem key_of_grid (x : Qb κ ι → F2) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b) {P : Finset ι} {Q : Finset κ} (hP : P ⊆ UB)
    (hQ : Q ⊆ UA) (hne : 0 < #P + #Q)
    (hxP : ∀ j ∈ P, x (Sum.inl (a, j)) ≠ 0) (hxQ : ∀ i ∈ Q, x (Sum.inr (i, b)) ≠ 0)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      (hgpHX H H *ᵥ x) (i, j) = (if j ∈ P then 1 else 0) + (if i ∈ Q then 1 else 0))
    (h9 : 9 * ((#(FlipDecoder.nbr H a) - #UA) * #P + #Q * (#(rn H b) - #UB)) ≤
      #((UA ×ˢ UB).filter ((hgpHX H H *ᵥ flipVec a b P Q) · ≠ 0)))
    (h5 : #P + #Q ≤ 5 * #((UA ×ˢ UB).filter ((hgpHX H H *ᵥ flipVec a b P Q) · ≠ 0))) :
    ∃ F, SmallSetFlip.Small (gen H) F ∧ Sub F x ∧
      hammingNorm F ≤ 5 * hammingNorm (hgpHX H H *ᵥ F) ∧
      4 * hammingNorm (hgpHX H H *ᵥ F) + 5 * hammingNorm (hgpHX H H *ᵥ (x + F)) ≤
        5 * hammingNorm (hgpHX H H *ᵥ x) := by
  obtain ⟨g1, g2⟩ := grid_flip (hgpHX H H *ᵥ x) hUA hUB hP hQ hσ h9
  refine ⟨flipVec a b P Q, small_flipVec H (hP.trans hUB) (hQ.trans hUA) hne, ?_, ?_, ?_⟩
  · rintro (⟨j₁, j₂⟩ | ⟨i₁, i₂⟩) hk
    · rw [flipVec_inl_ne_zero] at hk; obtain ⟨rfl, hj⟩ := hk; exact hxP _ hj
    · rw [flipVec_inr_ne_zero] at hk; obtain ⟨rfl, hi⟩ := hk; exact hxQ _ hi
  · rw [hammingNorm_flipVec]; omega
  · have hid := hammingNorm_add_add_two_mul_ov (hgpHX H H *ᵥ x) (hgpHX H H *ᵥ flipVec a b P Q)
    rw [mulVec_add]
    omega

/-- **Good flips inside reduced vectors** (`SingleShot.Key` for `hgp H H`, with `K = 5`). Under
`39/40`-unique-neighbour expansion of the bits and the checks below `W`, every reduced vector of
weight below `W` with nonzero syndrome contains a flip inside one generator, with
`|F| ≤ 5 |HX F|`, whose removal lowers the syndrome weight by at least `4/5` of `|HX F|`. -/
theorem key40 {W : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W) :
    Key (hgpHX H H) (gen H) (stab H) 5 W := by
  intro x hred hW hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (by simp)
  have hW1 : 1 < W := by have := hammingNorm_pos_iff.2 hx0; omega
  set σ := hgpHX H H *ᵥ x with hσdef
  by_cases hMA : ∃ p : ι × ι, x (Sum.inl p) ≠ 0
  · set SA := (univ.filter fun p : ι × ι => x (Sum.inl p) ≠ 0).image Prod.fst
    have hSA : ∀ j₁ j, x (Sum.inl (j₁, j)) ≠ 0 → j₁ ∈ SA := fun j₁ j h =>
      mem_image.2 ⟨(j₁, j), by simpa using h, rfl⟩
    obtain ⟨p, hp⟩ := hMA
    have hSAc : #SA < W := (card_image_le.trans (card_inl_le x)).trans_lt hW
    obtain ⟨a, haS, huA⟩ := hA SA ⟨p.1, hSA p.1 p.2 hp⟩ hSAc
    set UA := uA H SA a
    have hUA : UA ⊆ FlipDecoder.nbr H a := uA_subset SA a
    have hcA := card_le_card hUA
    have hrowA : ∀ i ∈ UA, ∀ j, ∑ j₁, H i j₁ * x (Sum.inl (j₁, j)) = x (Sum.inl (a, j)) :=
      fun i hi j => sum_row_eq x (hSA · j) hi
    obtain ⟨j, hj⟩ : ∃ j, x (Sum.inl (a, j)) ≠ 0 := by
      obtain ⟨⟨a', j⟩, hq, rfl⟩ := mem_image.1 haS
      exact ⟨j, by simpa using hq⟩
    set E := ((univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0).filter (·.1 ∈ UA)).image Prod.snd
    have hE : ∀ i ∈ UA, ∀ i₂, x (Sum.inr (i, i₂)) ≠ 0 → i₂ ∈ E := fun i hi i₂ h =>
      mem_image.2 ⟨(i, i₂), by simpa [hi] using h, rfl⟩
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · -- the single flip `(a, j)`
      obtain ⟨b, hb⟩ := hA.exists_check hW1 j
      have hUB : ({j} : Finset ι) ⊆ rn H b := singleton_subset_iff.2 (by simpa [rn] using hb)
      have hin := card_in_eq hUA hUB (P := {j}) (Q := ∅) subset_rfl (empty_subset _)
      simp only [card_singleton, card_empty, Nat.cast_zero, zero_mul, zero_add, sub_zero,
        Nat.cast_one, mul_one] at hin
      have hin' : #((UA ×ˢ {j}).filter ((hgpHX H H *ᵥ flipVec a b {j} ∅) · ≠ 0)) = #UA := by
        exact_mod_cast hin
      refine key_of_grid x hUA hUB subset_rfl (empty_subset _) (by simp)
        (fun j' hj' => by rw [mem_singleton] at hj'; subst hj'; exact hj) (by simp)
        (fun i hi j' hj' => ?_) ?_ ?_
      · rw [mem_singleton] at hj'
        subst hj'
        rw [hgpHX_mulVec_apply, hrowA i hi, Finset.sum_eq_zero, add_zero]
        · rw [F2.eq_one_of_ne_zero hj]; simp
        · intro i₂ _
          by_cases h : x (Sum.inr (i, i₂)) = 0
          · rw [h, mul_zero]
          · have := hE i hi i₂ h; rw [hE0] at this; exact absurd this (notMem_empty _)
      · rw [hin', card_singleton, card_empty, zero_mul, add_zero, mul_one]; omega
      · rw [hin', card_singleton, card_empty]; omega
    · have hEc : #E < W := (card_image_le.trans ((card_filter_le _ _).trans
        (card_inr_le x))).trans_lt hW
      obtain ⟨b, hbE, huB⟩ := hB E hEne hEc
      set UB := uB H E b
      have hUB : UB ⊆ rn H b := uB_subset E b
      have hcB := card_le_card hUB
      have hcolB : ∀ i ∈ UA, ∀ j ∈ UB, ∑ i₂, H i₂ j * x (Sum.inr (i, i₂)) = x (Sum.inr (i, b)) :=
        fun i hi j hj => sum_col_eq x (hE i hi) hj
      set P₀ := UB.filter fun j => x (Sum.inl (a, j)) ≠ 0
      set Q₀ := UA.filter fun i => x (Sum.inr (i, b)) ≠ 0
      have hP₀ : P₀ ⊆ UB := filter_subset _ _
      have hQ₀ : Q₀ ⊆ UA := filter_subset _ _
      have hp := card_le_card hP₀
      have hq := card_le_card hQ₀
      have hσ : ∀ i ∈ UA, ∀ j ∈ UB,
          σ (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0) := by
        intro i hi j hj
        rw [hσdef, hgpHX_mulVec_apply, hrowA i hi j, hcolB i hi j hj]
        simp only [P₀, Q₀, mem_filter, hi, hj, true_and]
        rcases F2.eq_zero_or_eq_one (x (Sum.inl (a, j))) with h1 | h1 <;>
          rcases F2.eq_zero_or_eq_one (x (Sum.inr (i, b))) with h2 | h2 <;> simp [h1, h2]
      have hne : 0 < #P₀ + #Q₀ := by
        have : ∃ i ∈ UA, x (Sum.inr (i, b)) ≠ 0 := by
          simp only [E, mem_image, mem_filter, mem_univ, true_and] at hbE
          obtain ⟨⟨i, b'⟩, ⟨hq1, hq2⟩, rfl⟩ := hbE
          exact ⟨i, hq2, hq1⟩
        obtain ⟨i, hi, hxi⟩ := this
        have hiQ : i ∈ Q₀ := by simp only [Q₀, mem_filter]; exact ⟨hi, hxi⟩
        have := card_pos.2 ⟨i, hiQ⟩
        omega
      -- reducedness: the flip weighs at most half the generator
      have hhalf : 2 * (#P₀ + #Q₀) ≤ #(FlipDecoder.nbr H a) + #(rn H b) := by
        have hw := weight_add_flipVec_ge x a b (P' := P₀) (Q' := Q₀) (hP₀.trans hUB)
          (hQ₀.trans hUA) (fun j hj => (mem_filter.1 hj).2) (fun i hi => (mem_filter.1 hi).2)
        have hr := hred _ (hgpHZ_mem_stab (H := H) (a, b))
        rw [hgpHZ_eq_flipVec] at hr
        have hr' : (hammingNorm x : ℤ) ≤ hammingNorm (x + flipVec a b (rn H b) (FlipDecoder.nbr H
            a)) := by
          exact_mod_cast hr
        have h1 := card_le_card (hP₀.trans hUB)
        have h2 := card_le_card (hQ₀.trans hUA)
        push_cast at hw
        have : ((#P₀ + #Q₀ : ℕ) : ℤ) * 2 ≤ #(FlipDecoder.nbr H a) + #(rn H b) := by
            push_cast; linarith
        omega
      have hin := card_in_eq hUA hUB hP₀ hQ₀
      have h8 := eight_mul_le hhalf (hp.trans hcB) (hq.trans hcA)
      refine key_of_grid x hUA hUB hP₀ hQ₀ hne (fun j hj => (mem_filter.1 hj).2)
        (fun i hi => (mem_filter.1 hi).2) hσ ?_ ?_
      · zify [hcA, hcB] at huA huB h8 ⊢
        rw [hin]
        have e1 : (40 * ((#(FlipDecoder.nbr H a) : ℤ) - #UA)) * #P₀ ≤ #(FlipDecoder.nbr H a) * #P₀
            :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e2 : (40 * ((#(rn H b) : ℤ) - #UB)) * #Q₀ ≤ #(rn H b) * #Q₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith
      · zify [hcA, hcB] at huA huB h8 ⊢
        rw [hin]
        have hc1 : (1 : ℤ) ≤ #(FlipDecoder.nbr H a) := by
          have : (0 : ℤ) ≤ #UA := by positivity
          linarith
        have hr1 : (1 : ℤ) ≤ #(rn H b) := by
          have : (0 : ℤ) ≤ #UB := by positivity
          linarith
        have e1 : (40 * ((#(FlipDecoder.nbr H a) : ℤ) - #UA)) * #P₀ ≤ #(FlipDecoder.nbr H a) * #P₀
            :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e2 : (40 * ((#(rn H b) : ℤ) - #UB)) * #Q₀ ≤ #(rn H b) * #Q₀ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have e3 : (#P₀ : ℤ) ≤ #(FlipDecoder.nbr H a) * #P₀ := le_mul_of_one_le_left (by positivity)
            hc1
        have e4 : (#Q₀ : ℤ) ≤ #(rn H b) * #Q₀ := le_mul_of_one_le_left (by positivity) hr1
        nlinarith
  · -- the first part vanishes: the single flip `(i, b)`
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
    set UB := uB H TB b
    have hUB : UB ⊆ rn H b := uB_subset TB b
    have hcB := card_le_card hUB
    obtain ⟨i, hi⟩ : ∃ i, x (Sum.inr (i, b)) ≠ 0 := by
      obtain ⟨⟨i, b'⟩, hq, rfl⟩ := mem_image.1 hbT
      exact ⟨i, by simpa using hq⟩
    obtain ⟨a, ha⟩ := hB.exists_bit hW1 i
    have hUA : ({i} : Finset κ) ⊆ FlipDecoder.nbr H a := singleton_subset_iff.2
        (by simpa [FlipDecoder.nbr] using ha)
    have hin := card_in_eq hUA hUB (P := ∅) (Q := {i}) (empty_subset _) subset_rfl
    simp only [card_singleton, card_empty, Nat.cast_zero, mul_zero, add_zero, sub_zero,
      Nat.cast_one, one_mul, sub_self] at hin
    have hin' : #(({i} ×ˢ UB).filter ((hgpHX H H *ᵥ flipVec a b ∅ {i}) · ≠ 0)) = #UB := by
      exact_mod_cast hin
    refine key_of_grid x hUA hUB (empty_subset _) subset_rfl (by simp) (by simp)
      (fun i' hi' => by rw [mem_singleton] at hi'; subst hi'; exact hi)
      (fun i' hi' j hj => ?_) ?_ ?_
    · rw [mem_singleton] at hi'
      subst hi'
      rw [hgpHX_mulVec_apply, sum_col_eq x (hTB i') hj, Finset.sum_eq_zero, zero_add]
      · rw [F2.eq_one_of_ne_zero hi]; simp
      · intro j₁ _; rw [hMA, mul_zero]
    · rw [hin', card_singleton, card_empty, mul_zero, zero_add, one_mul]; omega
    · rw [hin', card_singleton, card_empty]; omega

/-! ### Single-shot decoding of the hypergraph product -/

/-- Single-shot small-set-flip decoding of the hypergraph product, with the `Z`-distance as a
hypothesis (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Proposition 14 and Corollary 16, with
the differences listed in the module documentation). `round_of_uniq` derives the distance.
Let the bits and the checks of `H` have
`39/40`-unique-neighbour expansion below `W`, and let the `Z`-distance of `hgp H H` be at least
`W`. Let `e` be an `X`-error and `D` a syndrome error with
`|e| + 10 |HX e + D| < W`. Then the noisy-syndrome decoder run on `HX e + D` stops, and every
stopped run leaves a residual within `100 |D|` of a `Z`-stabilizer. -/
theorem round {W : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hdist : (CSSCode.hgp H H).ZDistGE W) {e : Qb κ ι → F2} {D : κ × ι → F2}
    (hsmall : hammingNorm e + 5 * (2 * hammingNorm (hgpHX H H *ᵥ e + D)) < W) :
    (∃ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5) (hgpHX H H *ᵥ e + D, 0) s ∧
        Terminal (hgpHX H H) (gen H) 5 s) ∧
      ∀ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5) (hgpHX H H *ᵥ e + D, 0) s →
        Terminal (hgpHX H H) (gen H) 5 s →
        ∃ y ∈ stab H, hammingNorm (e + s.2 + y) ≤ 100 * hammingNorm D := by
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  exact SingleShot.round (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist (key40 hA hB) hsmall

/-- Repeated single-shot rounds, with the `Z`-distance as a hypothesis (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Proposition 14 and Corollary 16, with the differences listed in the module
documentation). `round_preserves_of_uniq` derives the distance.
Let the degrees of `H` and `Hᵀ` be at most `Δ`. If the residual `e₀` left by
the previous round has weight at most `100 B`, the new qubit errors `n` weigh at most `B'`, and
the syndrome error `D` weighs at most `B`, and `W` exceeds
`(100 B + B') + 10 (Δ (100 B + B') + B)`, then the next round again leaves a residual of
weight at most `100 B`, up to a `Z`-stabilizer. The residual does not grow from round to
round. -/
theorem round_preserves {W Δ B B' : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ Δ) (hrn : ∀ i, #(rn H i) ≤ Δ)
    (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hW : (100 * B + B') + 5 * (2 * (Δ * (100 * B + B') + B)) < W)
    {e₀ n : Qb κ ι → F2} {D : κ × ι → F2} (he₀ : hammingNorm e₀ ≤ 100 * B)
    (hn : hammingNorm n ≤ B') (hD : hammingNorm D ≤ B) :
    (∃ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5)
        (hgpHX H H *ᵥ (e₀ + n) + D, 0) s ∧ Terminal (hgpHX H H) (gen H) 5 s) ∧
      ∀ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5)
        (hgpHX H H *ᵥ (e₀ + n) + D, 0) s → Terminal (hgpHX H H) (gen H) 5 s →
        ∃ y ∈ stab H, hammingNorm (e₀ + n + s.2 + y) ≤ 100 * B := by
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have h := SingleShot.round_preserves (K := 5) (G := gen H) (B := B) (B' := B')
    (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist (key40 hA hB)
    (FlipDecoder.hammingNorm_mulVec_le (card_nbr_hgpHX_le hcn hrn)) (by simpa using hW)
    (e₀ := e₀) (by simpa using he₀) hn hD
  simpa using h

omit [Fintype ι] in
theorem UniqA40.exists_uniq {W : ℕ} (hA : UniqA40 H W) :
    ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, (uA H S a).Nonempty := by
  intro S hS hW
  obtain ⟨a, ha, hc⟩ := hA S hS hW
  exact ⟨a, ha, by rw [← card_pos]; omega⟩

omit [Fintype κ] in
theorem UniqB40.exists_uniq {W : ℕ} (hB : UniqB40 H W) :
    ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, (uB H T b).Nonempty := by
  intro T hT hW
  obtain ⟨b, hb, hc⟩ := hB T hT hW
  exact ⟨b, hb, by rw [← card_pos]; omega⟩

/-- **Single-shot small-set-flip decoding of the hypergraph product** (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Proposition 14 and Corollary 16, under a stronger expansion hypothesis, for a
variant of their Algorithm 2 and with a larger constant; see the module documentation). Let the
bits and the checks of `H` have `39/40`-unique-neighbour expansion below `W`. Let `e` be an
`X`-error and `D` a syndrome error with `|e| + 10 |HX e + D| < W`. Then the noisy-syndrome decoder
run on `HX e + D` stops, and every stopped run leaves a residual within `100 |D|` of a
`Z`-stabilizer. -/
theorem round_of_uniq {W : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W) {e : Qb κ ι → F2}
    {D : κ × ι → F2} (hsmall : hammingNorm e + 5 * (2 * hammingNorm (hgpHX H H *ᵥ e + D)) < W) :
    (∃ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5) (hgpHX H H *ᵥ e + D, 0) s ∧
        Terminal (hgpHX H H) (gen H) 5 s) ∧
      ∀ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5) (hgpHX H H *ᵥ e + D, 0) s →
        Terminal (hgpHX H H) (gen H) 5 s →
        ∃ y ∈ stab H, hammingNorm (e + s.2 + y) ≤ 100 * hammingNorm D :=
  round hA hB (zDistGE_of_uniq hA.exists_uniq hB.exists_uniq) hsmall

/-- **Repeated single-shot rounds** (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Proposition 14
and Corollary 16, under the restrictions of `round_of_uniq`). Let the degrees of `H` and `Hᵀ` be at
most `Δ`. If the residual `e₀` left by the previous round has weight at most `100 B`, the new
qubit errors `n` weigh at most `B'`, the syndrome error `D` weighs at most `B`, and `W` exceeds
`(100 B + B') + 10 (Δ (100 B + B') + B)`, then the next round again leaves a residual of weight at
most `100 B`, up to a `Z`-stabilizer. -/
theorem round_preserves_of_uniq {W Δ B B' : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ Δ) (hrn : ∀ i, #(rn H i) ≤ Δ)
    (hW : (100 * B + B') + 5 * (2 * (Δ * (100 * B + B') + B)) < W)
    {e₀ n : Qb κ ι → F2} {D : κ × ι → F2} (he₀ : hammingNorm e₀ ≤ 100 * B)
    (hn : hammingNorm n ≤ B') (hD : hammingNorm D ≤ B) :
    (∃ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5)
        (hgpHX H H *ᵥ (e₀ + n) + D, 0) s ∧ Terminal (hgpHX H H) (gen H) 5 s) ∧
      ∀ s, Relation.ReflTransGen (Step (hgpHX H H) (gen H) 5)
        (hgpHX H H *ᵥ (e₀ + n) + D, 0) s → Terminal (hgpHX H H) (gen H) 5 s →
        ∃ y ∈ stab H, hammingNorm (e₀ + n + s.2 + y) ≤ 100 * B :=
  round_preserves hA hB hcn hrn (zDistGE_of_uniq hA.exists_uniq hB.exists_uniq) hW he₀ hn hD

end HGPSSF
