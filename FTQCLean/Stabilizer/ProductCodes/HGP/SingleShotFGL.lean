/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.SingleShot
import FTQCLean.Stabilizer.ProductCodes.HGP.SmallSetFlipLTZ

/-!
# Single-shot small-set-flip decoding with the constants of Fawzi–Grospellier–Leverrier

This file proves Lemma 15, Lemma 18 and Corollary 16 of Fawzi–Grospellier–Leverrier,
*Constant overhead quantum fault-tolerance with quantum expander codes* (arXiv:1808.03821), with
their constants: expansion `δ < 1/16`, Algorithm 2 with parameter `β < β₁ = 1 - 16 δ` and set of
flips `𝓕`, and the residual bound `|E ⊕ Ê| ≤ c₀ |D ∩ σ_X(E ⊕ Ê)|`,
`c₀ = 4 / (d_A (β₁ - β))`. `HGPSingleShot` proves a single-shot statement of the same shape
under the stronger expansion `39/40` with other constants.

Throughout, every bit of `H` has degree `d_A = cA` and every check degree `d_B = cB`, with
`cA ≤ cB` as in FGL, Section 2.2. The normalised weight `‖E‖` of FGL is `nw cA cB E / (cA cB)`.

## The argument, checked against the source

1. `NRed.of_sub`: subvectors of `‖·‖`-reduced vectors are reduced (FGL, Lemma 17).
2. `lemma18`: a `‖·‖`-reduced `E ≠ 0` of weight below `W` contains a flip `F ∈ 𝓕` inside one
   generator with (i) `|σ_X(F)| ≥ ‖F‖ d_A d_B / 2` and (ii)
   `Δ(σ_X(E), F) ≥ |σ_X(F)| - 4 δ d_A d_B ‖F‖` (FGL, Lemma 18). The critical generator comes
   from unique-neighbour expansion with ratio `1 - 2 δ` (`UniqAδ`, `UniqBδ`), which follows from
   `(γ, δ)`-expansion (`uniqAδ_of_expansion`; LTZ, Lemma 7).
3. `claim`: removing the flips of Lemma 18 one at a time decomposes a reduced `E₀` into disjoint
   flips `F_i` with `∑ |σ_X(F_i)| ≤ |σ_X(E₀)| + 4 δ d_A d_B ‖E₀‖` and
   `d_A d_B ‖E₀‖ ≤ 2 ∑ |σ_X(F_i)|` (FGL, proof of Proposition 14 and Lemma 15, equations
   (eq:rewrite sigma) and (eq:disjoint)).
4. `lemma15`: robustness, `|σ_X(E_R)| ≥ (β₀ d_A / 2) |E_R|` for a reduced `E_R`, `δ < 1/8`.
5. `corollary16`, `corollary16_run`: the residual bound.
6. `Step.hammingNorm_lt`, `exists_terminal`: every step of Algorithm 2 lowers the syndrome
   weight, so Algorithm 2 stops. `corollary16_stopped`, `algorithm2_of_expansion`: the residual
   bound for every stopped run, up to a stabilizer, without assuming the residual reduced.

The argument of the paper is correct as written; no step needed a repair. It uses `d_A ≤ d_B`
three times (for `F ∈ 𝓕`, for `d_A ‖E‖ ≤ |E|` and for the size bound), which FGL assume in
Section 2.2.

## Not formalized

* Proposition 14 in the form of a lower bound on `∑_{F ∈ G} |σ_X(F)|` over all valid flips. Its
  contrapositive, which is what Corollary 16 uses, is proved (`claim` with `θ = (1 + β)/2`).
* Theorem 13 (residual error local stochastic for random noise) and the percolation argument of
  Section 3.3, with these constants. `FTQCLean.FT.ConstantOverhead.HGP.Random` proves Theorem 13
  under the stronger expansion `39/40`.
* The running time of Algorithm 2.
-/

open Finset Matrix SingleShot

namespace HGPSSF.FGL

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### The normalised weight -/

/-- `d_A d_B ‖x‖ = d_A |x ∩ A²| + d_B |x ∩ B²|`, where `A² = ι × ι` and `B² = κ × κ`. -/
def nw (cA cB : ℕ) (x : Qb κ ι → F2) : ℕ :=
  cA * hammingNorm (x ∘ Sum.inl) + cB * hammingNorm (x ∘ Sum.inr)

/-- The weighted overlap. -/
def nov (cA cB : ℕ) (x y : Qb κ ι → F2) : ℕ :=
  cA * ov (x ∘ Sum.inl) (y ∘ Sum.inl) + cB * ov (x ∘ Sum.inr) (y ∘ Sum.inr)

omit [DecidableEq κ] [DecidableEq ι] in
theorem nw_add_add_two_mul_nov (cA cB : ℕ) (x y : Qb κ ι → F2) :
    nw cA cB (x + y) + 2 * nov cA cB x y = nw cA cB x + nw cA cB y := by
  have h1 := hammingNorm_add_add_two_mul_ov (x ∘ Sum.inl) (y ∘ Sum.inl)
  have h2 := hammingNorm_add_add_two_mul_ov (x ∘ Sum.inr) (y ∘ Sum.inr)
  have e1 : (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl := rfl
  have e2 : (x + y) ∘ Sum.inr = x ∘ Sum.inr + y ∘ Sum.inr := rfl
  unfold nw nov
  rw [e1, e2]
  calc cA * hammingNorm (x ∘ Sum.inl + y ∘ Sum.inl) + cB * hammingNorm (x ∘ Sum.inr + y ∘ Sum.inr)
        + 2 * (cA * ov (x ∘ Sum.inl) (y ∘ Sum.inl) + cB * ov (x ∘ Sum.inr) (y ∘ Sum.inr))
      = cA * (hammingNorm (x ∘ Sum.inl + y ∘ Sum.inl) + 2 * ov (x ∘ Sum.inl) (y ∘ Sum.inl)) +
          cB * (hammingNorm (x ∘ Sum.inr + y ∘ Sum.inr) + 2 * ov (x ∘ Sum.inr) (y ∘ Sum.inr)) := by
        ring
    _ = _ := by rw [h1, h2]; ring

omit [DecidableEq κ] [DecidableEq ι] in
theorem hammingNorm_eq_parts (x : Qb κ ι → F2) :
    hammingNorm x = hammingNorm (x ∘ Sum.inl) + hammingNorm (x ∘ Sum.inr) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Function.comp]

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem sub_inl {F x : Qb κ ι → F2} (h : Sub F x) : Sub (F ∘ Sum.inl) (x ∘ Sum.inl) :=
  fun _ hk => h _ hk

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem sub_inr {F x : Qb κ ι → F2} (h : Sub F x) : Sub (F ∘ Sum.inr) (x ∘ Sum.inr) :=
  fun _ hk => h _ hk

omit [DecidableEq κ] [DecidableEq ι] in
theorem nov_le_of_sub {cA cB : ℕ} {x y : Qb κ ι → F2} (h : Sub y x) (z : Qb κ ι → F2) :
    nov cA cB y z ≤ nov cA cB x z :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (ov_le_of_sub (sub_inl h) _))
    (Nat.mul_le_mul_left _ (ov_le_of_sub (sub_inr h) _))

omit [DecidableEq κ] [DecidableEq ι] in
/-- A common subvector `F` of `x` and `g` bounds their overlap from below. -/
theorem nw_le_nov {cA cB : ℕ} {F x g : Qb κ ι → F2} (hx : Sub F x) (hg : Sub F g) :
    nw cA cB F ≤ nov cA cB x g := by
  refine le_trans (le_of_eq ?_) (nov_le_of_sub hx g)
  unfold nw nov
  rw [ov_comm (F ∘ Sum.inl), ov_comm (F ∘ Sum.inr), (sub_inl hg).ov_eq, (sub_inr hg).ov_eq]

omit [DecidableEq κ] [DecidableEq ι] in
/-- Removing a subvector removes its normalised weight. -/
theorem sub_nw_add {cA cB : ℕ} {F x : Qb κ ι → F2} (h : Sub F x) :
    nw cA cB (x + F) + nw cA cB F = nw cA cB x := by
  have := nw_add_add_two_mul_nov cA cB x F
  have e : nov cA cB x F = nw cA cB F := by
    unfold nov nw; rw [(sub_inl h).ov_eq, (sub_inr h).ov_eq]
  omega

omit [DecidableEq κ] [DecidableEq ι] in
theorem mul_hammingNorm_le_nw {cA cB : ℕ} (hc : cA ≤ cB) (x : Qb κ ι → F2) :
    cA * hammingNorm x ≤ nw cA cB x := by
  rw [hammingNorm_eq_parts, nw, mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

omit [DecidableEq κ] [DecidableEq ι] in
theorem nw_le_mul_hammingNorm {cA cB : ℕ} (hc : cA ≤ cB) (x : Qb κ ι → F2) :
    nw cA cB x ≤ cB * hammingNorm x := by
  rw [hammingNorm_eq_parts, nw, mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _

theorem nw_flipVec (cA cB : ℕ) (a : ι) (b : κ) (P : Finset ι) (Q : Finset κ) :
    nw cA cB (flipVec (κ := κ) a b P Q) = cA * #P + cB * #Q := by
  have hP := hammingNorm_flipVec (κ := κ) a b P ∅
  have hQ := hammingNorm_flipVec (κ := κ) a b ∅ Q
  rw [hammingNorm_eq_parts] at hP hQ
  have e1 : flipVec (κ := κ) a b P ∅ ∘ Sum.inr = 0 := by funext p; simp [flipVec]
  have e2 : flipVec (κ := κ) a b ∅ Q ∘ Sum.inl = 0 := by funext p; simp [flipVec]
  have e3 : flipVec (κ := κ) a b P Q ∘ Sum.inl = flipVec (κ := κ) a b P ∅ ∘ Sum.inl := rfl
  have e4 : flipVec (κ := κ) a b P Q ∘ Sum.inr = flipVec (κ := κ) a b ∅ Q ∘ Sum.inr := rfl
  rw [e1, hammingNorm_zero] at hP
  rw [e2, hammingNorm_zero] at hQ
  simp only [card_empty, add_zero, zero_add] at hP hQ
  rw [nw, e3, e4, hP, hQ]

variable (H) in
/-- `E` is **`‖·‖`-reduced**: no stabilizer lowers its normalised weight. -/
def NRed (cA cB : ℕ) (x : Qb κ ι → F2) : Prop :=
  ∀ z ∈ stab H, nw cA cB x ≤ nw cA cB (x + z)

/-- Subvectors of `‖·‖`-reduced vectors are `‖·‖`-reduced (FGL, Lemma 17). -/
theorem NRed.of_sub {cA cB : ℕ} {x y : Qb κ ι → F2} (hx : NRed H cA cB x) (h : Sub y x) :
    NRed H cA cB y := by
  intro z hz
  have h1 := nw_add_add_two_mul_nov cA cB x z
  have h2 := nw_add_add_two_mul_nov cA cB y z
  have h3 := hx z hz
  have h4 := nov_le_of_sub (cA := cA) (cB := cB) h z
  omega

/-- Every vector has a `‖·‖`-reduced representative of no larger normalised weight. -/
theorem exists_nred (cA cB : ℕ) (x : Qb κ ι → F2) :
    ∃ y ∈ stab H, NRed H cA cB (x + y) ∧ nw cA cB (x + y) ≤ nw cA cB x := by
  obtain ⟨y, hy, hmin⟩ := (Set.toFinite (stab H : Set (Qb κ ι → F2))).toFinset.exists_min_image
    (fun y => nw cA cB (x + y)) ⟨0, by simp⟩
  simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hy hmin
  refine ⟨y, hy, fun z hz => ?_, by simpa using hmin 0 (stab H).zero_mem⟩
  rw [add_assoc]
  exact hmin _ ((stab H).add_mem hy hz)

/-! ### Unique neighbours with ratio `1 - 2δ` -/

variable (H) in
/-- Every nonempty set `S` of fewer than `W` bits has a bit `a` at least `(1 - 2δ) |Γ(a)|` of
whose checks see no other bit of `S`. -/
def UniqAδ (δ : ℝ) (W : ℕ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → #S < W → ∃ a ∈ S, (1 - 2 * δ) * #(FlipDecoder.nbr H a) ≤ #(uA H S a)

variable (H) in
/-- Every nonempty set `T` of fewer than `W` checks has a check `b` at least `(1 - 2δ) |Γ(b)|`
of whose bits see no other check of `T`. -/
def UniqBδ (δ : ℝ) (W : ℕ) : Prop :=
  ∀ T : Finset κ, T.Nonempty → #T < W → ∃ b ∈ T, (1 - 2 * δ) * #(rn H b) ≤ #(uB H T b)

omit [Fintype κ] in
theorem uniqBδ_of_uniqAδ_transpose {δ : ℝ} {W : ℕ} (h : UniqAδ Hᵀ δ W) : UniqBδ H δ W := h

omit [Fintype ι] in
/-- **A critical bit from expansion** (LTZ, Lemma 7, one side). If every bit has degree `c` and
every nonempty set `S` of fewer than `W` bits has at least `(1 - δ) c |S|` checks, some bit of
every such `S` has at least `(1 - 2 δ) c` unique neighbours. -/
theorem uniqAδ_of_expansion {c W : ℕ} {δ : ℝ} (hdeg : ∀ a, #(FlipDecoder.nbr H a) = c)
    (hexp : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * c * #S ≤ #(FlipDecoder.nbhd H S)) :
    UniqAδ H δ W := by
  intro S hS hW
  by_contra h
  push Not at h
  have hlt : ∑ a ∈ S, (#(uA H S a) : ℝ) < ∑ _a ∈ S, (1 - 2 * δ) * c :=
    sum_lt_sum_of_nonempty hS fun a ha => by simpa [hdeg a] using h a ha
  rw [sum_const, nsmul_eq_mul] at hlt
  have hU : (#(FlipDecoder.uniq H S) : ℝ) ≤ ∑ a ∈ S, (#(uA H S a) : ℝ) := by
    exact_mod_cast (card_le_card (uniq_subset_biUnion S)).trans card_biUnion_le
  have h2 := FlipDecoder.two_mul_card_nbhd_le (H := H) S
  have hsum : ∑ q ∈ S, #(FlipDecoder.nbr H q) = #S * c := by
    rw [sum_congr rfl fun q _ => hdeg q, sum_const, smul_eq_mul]
  rw [hsum] at h2
  have h2' : (2 : ℝ) * #(FlipDecoder.nbhd H S) ≤ #(FlipDecoder.uniq H S) + #S * c := by
    exact_mod_cast h2
  have he := hexp S hS hW
  nlinarith

/-! ### Lemma 18 -/

/-- The syndrome weight of a flip inside the generator `(a, b)`:
`|σ_X(F)| = |P| |Γ(a)| + |Q| |Γ(b)| - 2 |P| |Q|`. -/
theorem hammingNorm_mulVec_flipVec {a : ι} {b : κ} {P : Finset ι} {Q : Finset κ}
    (hP : P ⊆ rn H b) (hQ : Q ⊆ FlipDecoder.nbr H a) :
    hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) + 2 * (#P * #Q) =
      #P * #(FlipDecoder.nbr H a) + #Q * #(rn H b) := by
  set u : κ × ι → F2 := fun k => if H k.1 a ≠ 0 ∧ k.2 ∈ P then 1 else 0
  set v : κ × ι → F2 := fun k => if k.1 ∈ Q ∧ H b k.2 ≠ 0 then 1 else 0
  have he : hgpHX H H *ᵥ flipVec a b P Q = u + v :=
    funext fun k => hgpHX_mulVec_flipVec H a b P Q k.1 k.2
  have hu : hammingNorm u = #P * #(FlipDecoder.nbr H a) := by
    rw [mul_comm, ← card_product]
    unfold hammingNorm; congr 1; ext ⟨i, j⟩; simp [u, FlipDecoder.nbr]
  have hv : hammingNorm v = #Q * #(rn H b) := by
    rw [← card_product]
    unfold hammingNorm; congr 1; ext ⟨i, j⟩; simp [v, rn]
  have hov : ov u v = #P * #Q := by
    rw [mul_comm, ← card_product]
    unfold ov; congr 1; ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, u, v, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not]
    constructor
    · rintro ⟨⟨-, hj⟩, hi, -⟩; exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      have h1 := hQ hi; have h2 := hP hj
      simp only [FlipDecoder.nbr, rn, mem_filter, mem_univ, true_and] at h1 h2
      exact ⟨⟨h1, hj⟩, hi, h2⟩
  have hid := hammingNorm_add_add_two_mul_ov u v
  rw [he]
  omega

/-- The conclusion of Lemma 18 for a flip `F` of `x`: `F` lies in one generator, is a subvector
of `x`, satisfies (i) `d_A d_B ‖F‖ ≤ 2 |σ_X(F)|`, and (ii)
`Δ(σ_X(x), F) ≥ |σ_X(F)| - 4 δ d_A d_B ‖F‖`. -/
def Good (cA cB : ℕ) (δ : ℝ) (x F : Qb κ ι → F2) : Prop :=
  (∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧ F = flipVec a b P Q) ∧ Sub F x ∧
    nw cA cB F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) ∧
    (hammingNorm (hgpHX H H *ᵥ F) : ℝ) - 4 * δ * nw cA cB F ≤
      (hammingNorm (hgpHX H H *ᵥ x) : ℝ) - hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ F)

/-- **Lemma 18 on a critical generator.** Let `U_A × U_B ⊆ Γ(a) × Γ(b)` miss at most
`2 δ |Γ(a)|` and `2 δ |Γ(b)|` on the two sides, let the syndrome of `x` on it be
`[j ∈ P₀] + [i ∈ Q₀]` where `P₀ ∪ Q₀` is part of `x`, and let no generator lower `‖x‖`. Then the
flip `P₀ ∪ Q₀` is good. -/
theorem good_of_grid {cA cB : ℕ} {δ : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcB : 0 < cB) (x : Qb κ ι → F2)
    (hred : NRed H cA cB x) {a : ι} {b : κ} {UA : Finset κ} {UB : Finset ι}
    (hUA : UA ⊆ FlipDecoder.nbr H a) (hUB : UB ⊆ rn H b)
    (hT : (#(FlipDecoder.nbr H a) : ℝ) - #UA ≤ 2 * δ * #(FlipDecoder.nbr H a))
    (hZ : (#(rn H b) : ℝ) - #UB ≤ 2 * δ * #(rn H b))
    {P₀ : Finset ι} {Q₀ : Finset κ} (hP₀ : P₀ ⊆ UB) (hQ₀ : Q₀ ⊆ UA)
    (hσ : ∀ i ∈ UA, ∀ j ∈ UB,
      (hgpHX H H *ᵥ x) (i, j) = (if j ∈ P₀ then 1 else 0) + (if i ∈ Q₀ then 1 else 0))
    (hxP : ∀ j ∈ P₀, x (Sum.inl (a, j)) ≠ 0) (hxQ : ∀ i ∈ Q₀, x (Sum.inr (i, b)) ≠ 0)
    (hne : 0 < #P₀ + #Q₀) :
    Good (H := H) cA cB δ x (flipVec a b P₀ Q₀) := by
  have hP := hP₀.trans hUB
  have hQ := hQ₀.trans hUA
  have hsub : Sub (flipVec a b P₀ Q₀) x := by
    rintro (⟨j₁, j₂⟩ | ⟨i₁, i₂⟩) hk
    · rw [flipVec_inl_ne_zero] at hk; obtain ⟨rfl, hj⟩ := hk; exact hxP _ hj
    · rw [flipVec_inr_ne_zero] at hk; obtain ⟨rfl, hi⟩ := hk; exact hxQ _ hi
  have hc := hammingNorm_mulVec_flipVec hP hQ
  rw [hdegA a, hdegB b] at hc
  have hnwF := nw_flipVec cA cB a b P₀ Q₀
  refine ⟨⟨a, b, P₀, Q₀, hP, hQ, hne, rfl⟩, hsub, ?_, ?_⟩
  · -- (i): the flip fills at most half of the generator, since `x` is reduced
    have hg : Sub (flipVec a b P₀ Q₀) (flipVec a b (rn H b) (FlipDecoder.nbr H a)) :=
      fun q hq => flipVec_ne_zero_mono hP hQ q hq
    have h1 := nw_le_nov (cA := cA) (cB := cB) hsub hg
    have h2 := nw_add_add_two_mul_nov cA cB x (flipVec a b (rn H b) (FlipDecoder.nbr H a))
    have h3 := hred _ (hgpHZ_mem_stab (a, b))
    rw [hgpHZ_eq_flipVec] at h3
    have h4 := nw_flipVec cA cB a b (rn H b) (FlipDecoder.nbr H a)
    rw [hdegA a, hdegB b] at h4
    have hs : cA * #P₀ + cB * #Q₀ ≤ cA * cB := by
      have : nw cA cB (flipVec (κ := κ) a b P₀ Q₀) ≤ cA * cB := by
        have : nov cA cB x (flipVec a b (rn H b) (FlipDecoder.nbr H a)) ≤ cA * cB := by
          have : cA * cB + cB * cA = 2 * (cA * cB) := by ring
          omega
        omega
      omega
    rw [hnwF]
    have hpos : 0 < cA * cB := Nat.mul_pos hcA hcB
    have hsq : 4 * (cA * cB) * (#P₀ * #Q₀) ≤ (cA * #P₀ + cB * #Q₀) * (cA * cB) := by
      have h5 : 4 * (cA * cB) * (#P₀ * #Q₀) ≤ (cA * #P₀ + cB * #Q₀) * (cA * #P₀ + cB * #Q₀) := by
        zify
        nlinarith [sq_nonneg ((cA : ℤ) * #P₀ - cB * #Q₀)]
      exact h5.trans (Nat.mul_le_mul_left _ hs)
    have h6 : 4 * (#P₀ * #Q₀) ≤ cA * #P₀ + cB * #Q₀ := by
      have : (cA * cB) * (4 * (#P₀ * #Q₀)) ≤ (cA * cB) * (cA * #P₀ + cB * #Q₀) := by
        calc (cA * cB) * (4 * (#P₀ * #Q₀)) = 4 * (cA * cB) * (#P₀ * #Q₀) := by ring
          _ ≤ (cA * #P₀ + cB * #Q₀) * (cA * cB) := hsq
          _ = (cA * cB) * (cA * #P₀ + cB * #Q₀) := by ring
      exact Nat.le_of_mul_le_mul_left this hpos
    have e : #P₀ * cA + #Q₀ * cB = cA * #P₀ + cB * #Q₀ := by ring
    omega
  · -- (ii): the drop of the flip, from the grid
    have hd := drop_flipVec_ge (hgpHX H H *ᵥ x) hUA hUB hP₀ hQ₀
    rw [sum_sgn_eq_of_eq _ _ hP₀ hQ₀ hσ fun i hi j hj => by
      rw [hgpHX_mulVec_flipVec_of_mem hUA hUB _ _ hi hj, hσ i hi j hj]] at hd
    rw [hnwF]
    rw [hdegA a] at hT hd
    rw [hdegB b] at hZ hd
    have hd' : ((hammingNorm (hgpHX H H *ᵥ flipVec a b P₀ Q₀) : ℕ) : ℝ) -
        2 * ((#P₀ : ℝ) * (cA - #UA) + #Q₀ * (cB - #UB)) ≤
        (hammingNorm (hgpHX H H *ᵥ x) : ℝ) -
          hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P₀ Q₀) := by
      have hc' : ((hammingNorm (hgpHX H H *ᵥ flipVec a b P₀ Q₀) : ℕ) : ℝ) + 2 * (#P₀ * #Q₀) =
          #P₀ * cA + #Q₀ * cB := by exact_mod_cast hc
      have hd'' : ((#Q₀ : ℝ) * (#UB - #P₀) + ((#UA : ℝ) - #Q₀) * #P₀) -
          ((#P₀ : ℝ) * (cA - #UA) + #Q₀ * (cB - #UB)) ≤
          (hammingNorm (hgpHX H H *ᵥ x) : ℝ) -
            hammingNorm (hgpHX H H *ᵥ x + hgpHX H H *ᵥ flipVec a b P₀ Q₀) := by
        exact_mod_cast hd
      nlinarith
    have hP0 : (0 : ℝ) ≤ #P₀ := by positivity
    have hQ0 : (0 : ℝ) ≤ #Q₀ := by positivity
    have k1 := mul_le_mul_of_nonneg_left hT hP0
    have k2 := mul_le_mul_of_nonneg_left hZ hQ0
    push_cast
    nlinarith

/-- **Lemma 18 of Fawzi–Grospellier–Leverrier** (LTZ, Lemma 8, revisited). Let every bit have
degree `cA > 0` and every check degree `cB > 0`, and let the bits and the checks have unique
neighbours with ratio `1 - 2 δ` below `W`. Every nonzero `‖·‖`-reduced `x` of weight below `W`
contains a flip `F` inside one generator with (i) `d_A d_B ‖F‖ ≤ 2 |σ_X(F)|` and (ii)
`Δ(σ_X(x), F) ≥ |σ_X(F)| - 4 δ d_A d_B ‖F‖`. -/
theorem lemma18 {W cA cB : ℕ} {δ : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcB : 0 < cB) (hδ0 : 0 ≤ δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) (x : Qb κ ι → F2) (hx0 : x ≠ 0) (hW : hammingNorm x < W)
    (hred : NRed H cA cB x) : ∃ F, Good (H := H) cA cB δ x F := by
  set σ := hgpHX H H *ᵥ x with hσdef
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
    have hT : (#(FlipDecoder.nbr H a) : ℝ) - #UA ≤ 2 * δ * #(FlipDecoder.nbr H a) := by linarith
    have hrowA : ∀ i ∈ UA, ∀ j, ∑ j₁, H i j₁ * x (Sum.inl (j₁, j)) = x (Sum.inl (a, j)) :=
      fun i hi j => sum_row_eq x (hSA · j) hi
    obtain ⟨j, hj⟩ : ∃ j, x (Sum.inl (a, j)) ≠ 0 := by
      obtain ⟨⟨a', j⟩, hq, rfl⟩ := mem_image.1 haS
      exact ⟨j, by simpa using hq⟩
    set E := ((univ.filter fun p : κ × κ => x (Sum.inr p) ≠ 0).filter (·.1 ∈ UA)).image Prod.snd
    have hE : ∀ i ∈ UA, ∀ i₂, x (Sum.inr (i, i₂)) ≠ 0 → i₂ ∈ E := fun i hi i₂ h =>
      mem_image.2 ⟨(i, i₂), by simpa [hi] using h, rfl⟩
    rcases E.eq_empty_or_nonempty with hE0 | hEne
    · -- no second-part error next to `U_A`: flip the part of `x` on the row `a` of a generator
      obtain ⟨b, hb⟩ : ∃ b, H b j ≠ 0 := by
        obtain ⟨b, hb⟩ : (FlipDecoder.nbr H j).Nonempty := by rw [← card_pos, hdegA j]; exact hcA
        exact ⟨b, by simpa [FlipDecoder.nbr] using hb⟩
      set P₀ := (rn H b).filter fun j' => x (Sum.inl (a, j')) ≠ 0
      refine ⟨_, good_of_grid (b := b) (UB := rn H b) (P₀ := P₀) (Q₀ := ∅) hdegA hdegB hcA hcB x
        hred (uA_subset SA a) subset_rfl hT
        (by simp only [sub_self]; positivity) (filter_subset _ _) (empty_subset _)
        (fun i hi j' _ => ?_)
        (fun j' hj' => (mem_filter.1 hj').2) (by simp) ?_⟩
      · rw [hgpHX_mulVec_apply, hrowA i hi j', Finset.sum_eq_zero, add_zero]
        · simp only [P₀, mem_filter, notMem_empty, ite_false, add_zero]
          rcases F2.eq_zero_or_eq_one (x (Sum.inl (a, j'))) with h1 | h1 <;> simp [*]
        · intro i₂ _
          by_cases h : x (Sum.inr (i, i₂)) = 0
          · rw [h, mul_zero]
          · have := hE i hi i₂ h; rw [hE0] at this; exact absurd this (notMem_empty _)
      · have : j ∈ P₀ := mem_filter.2 ⟨by simpa [rn] using hb, hj⟩
        have := card_pos.2 ⟨j, this⟩
        simp only [card_empty]; omega
    · have hEc : #E < W := (card_image_le.trans ((card_filter_le _ _).trans
        (card_inr_le x))).trans_lt hW
      obtain ⟨b, hbE, huB⟩ := hB E hEne hEc
      set UB := uB H E b
      have hZ : (#(rn H b) : ℝ) - #UB ≤ 2 * δ * #(rn H b) := by linarith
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
      exact ⟨_, good_of_grid hdegA hdegB hcA hcB x hred (uA_subset SA a) (uB_subset E b) hT hZ
        (filter_subset _ _) (filter_subset _ _) hσ (fun j hj => (mem_filter.1 hj).2)
        (fun i hi => (mem_filter.1 hi).2) hne⟩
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
    have hZ : (#(rn H b) : ℝ) - #(uB H TB b) ≤ 2 * δ * #(rn H b) := by linarith
    obtain ⟨i, hi⟩ : ∃ i, x (Sum.inr (i, b)) ≠ 0 := by
      obtain ⟨⟨i, b'⟩, hq, rfl⟩ := mem_image.1 hbT
      exact ⟨i, by simpa using hq⟩
    obtain ⟨a, ha⟩ : ∃ a, H i a ≠ 0 := by
      obtain ⟨a, ha⟩ : (rn H i).Nonempty := by rw [← card_pos, hdegB i]; exact hcB
      exact ⟨a, by simpa [rn] using ha⟩
    set Q₀ := (FlipDecoder.nbr H a).filter fun i' => x (Sum.inr (i', b)) ≠ 0
    refine ⟨_, good_of_grid (a := a) (UA := FlipDecoder.nbr H a) (P₀ := ∅) (Q₀ := Q₀) hdegA hdegB
        hcA hcB x hred
      subset_rfl (uB_subset TB b)
      (by simp only [sub_self]; positivity) hZ (empty_subset _) (filter_subset _ _)
      (fun i' _ j hj => ?_)
      (by simp) (fun i' hi' => (mem_filter.1 hi').2) ?_⟩
    · rw [hgpHX_mulVec_apply, sum_col_eq x (hTB i') hj, Finset.sum_eq_zero, zero_add]
      · simp only [Q₀, mem_filter, notMem_empty, ite_false, zero_add]
        rcases F2.eq_zero_or_eq_one (x (Sum.inr (i', b))) with h1 | h1 <;> simp [*]
      · intro j₁ _; rw [hMA, mul_zero]
    · have : i ∈ Q₀ := mem_filter.2 ⟨by simpa [FlipDecoder.nbr] using ha, hi⟩
      have := card_pos.2 ⟨i, this⟩
      simp only [card_empty]; omega

/-! ### The decomposition and robustness -/

/-- **The decomposition** (FGL, proofs of Proposition 14 and Lemma 15). Removing the flips of
Lemma 18 one at a time from a `‖·‖`-reduced `x` of weight below `W` gives disjoint flips `F_i`
whose syndrome weights sum to some `T` with `T ≤ |σ_X(x)| + 4 δ d_A d_B ‖x‖` and
`d_A d_B ‖x‖ ≤ 2 T`. If moreover every flip `F ∈ 𝓕` inside `x` meets the syndrome `s` in at most
`θ |σ_X(F)|`, then `s` meets `σ_X(x)` in at most `θ T`. -/
theorem claim {W cA cB : ℕ} {δ θ : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcB : 0 < cB) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) (s : κ × ι → F2) :
    ∀ x : Qb κ ι → F2, NRed H cA cB x → hammingNorm x < W →
      (∀ F, Sub F x → (∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧
          F = flipVec a b P Q) → cA * hammingNorm F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) →
        (ov s (hgpHX H H *ᵥ F) : ℝ) ≤ θ * hammingNorm (hgpHX H H *ᵥ F)) →
      ∃ T : ℝ, T ≤ hammingNorm (hgpHX H H *ᵥ x) + 4 * δ * nw cA cB x ∧
        (nw cA cB x : ℝ) ≤ 2 * T ∧ (ov s (hgpHX H H *ᵥ x) : ℝ) ≤ θ * T := by
  intro x
  induction hn : hammingNorm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hred hW hθ
    subst hn
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨0, ?_, ?_, ?_⟩
      · have : nw cA cB (0 : Qb κ ι → F2) = 0 := by simp [nw]
        simp [this]
      · have : nw cA cB (0 : Qb κ ι → F2) = 0 := by simp [nw]
        simp [this]
      · simp [ov_zero_right]
    obtain ⟨F, ⟨a, b, P, Q, hP, hQ, hne, rfl⟩, hsub, hi, hii⟩ :=
      lemma18 hdegA hdegB hcA hcB hδ0 hA hB x hx0 hW hred
    set F := flipVec a b P Q
    have hw := hsub.hammingNorm_add
    have hnw := sub_nw_add (cA := cA) (cB := cB) hsub
    have hF0 : 0 < hammingNorm F := by rw [hammingNorm_flipVec]; exact hne
    obtain ⟨T', h1, h2, h3⟩ := ih (hammingNorm (x + F)) (by omega) (x + F) rfl
      (hred.of_sub hsub.add_sub) (by omega) fun F' hF' hF'g hF'F =>
        hθ F' (hF'.trans hsub.add_sub) hF'g hF'F
    have hσ : hgpHX H H *ᵥ x + hgpHX H H *ᵥ F = hgpHX H H *ᵥ (x + F) := (mulVec_add _ _ _).symm
    have hσ' : hgpHX H H *ᵥ x = hgpHX H H *ᵥ (x + F) + hgpHX H H *ᵥ F := by
      rw [← mulVec_add, add_assoc, F2.vec_add_self, add_zero]
    have hov := ov_add_le s (hgpHX H H *ᵥ (x + F)) (hgpHX H H *ᵥ F)
    rw [← hσ'] at hov
    have hF𝓕 : cA * hammingNorm F ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) :=
      (mul_hammingNorm_le_nw hcAB F).trans hi
    have hθF := hθ F hsub ⟨a, b, P, Q, hP, hQ, hne, rfl⟩ hF𝓕
    rw [hσ] at hii
    refine ⟨T' + hammingNorm (hgpHX H H *ᵥ F), ?_, ?_, ?_⟩
    · have : (nw cA cB x : ℝ) = nw cA cB (x + F) + nw cA cB F := by exact_mod_cast hnw.symm
      have : δ * (nw cA cB x : ℝ) = δ * nw cA cB (x + F) + δ * nw cA cB F := by rw [this]; ring
      linarith
    · have : (nw cA cB x : ℝ) = nw cA cB (x + F) + nw cA cB F := by exact_mod_cast hnw.symm
      have : (nw cA cB F : ℝ) ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) := by exact_mod_cast hi
      linarith
    · have : (ov s (hgpHX H H *ᵥ x) : ℝ) ≤
          ov s (hgpHX H H *ᵥ (x + F)) + ov s (hgpHX H H *ᵥ F) := by exact_mod_cast hov
      linarith

/-- **Robustness** (Fawzi–Grospellier–Leverrier, Lemma 15). Let every bit have degree `d_A > 0`
and every check degree `d_B ≥ d_A`, let `0 ≤ δ < 1/8`, and let the bits and checks have unique
neighbours with ratio `1 - 2 δ` below `W`. A reduced `E_R` with `d_B |E_R| < d_A W` (FGL:
`|E_R| ≤ γ₀ √n`) has `|σ_X(E_R)| ≥ (β₀ d_A / 2) |E_R|`, `β₀ = 1 - 8 δ`. -/
theorem lemma15 {W cA cB : ℕ} {δ : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 8)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) {R : Qb κ ι → F2} (hR : Red (stab H) R)
    (hsize : cB * hammingNorm R < cA * W) :
    (1 - 8 * δ) * cA / 2 * hammingNorm R ≤ hammingNorm (hgpHX H H *ᵥ R) := by
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  obtain ⟨z, hz, hred, hle⟩ := exists_nred (H := H) cA cB R
  have hσ : hgpHX H H *ᵥ (R + z) = hgpHX H H *ᵥ R := by
    rw [mulVec_add, hgpHX_mulVec_of_mem_stab hz, add_zero]
  have hRx := hR z hz
  have hx1 := mul_hammingNorm_le_nw hcAB (R + z)
  have hx2 := nw_le_mul_hammingNorm hcAB R
  have hW : hammingNorm (R + z) < W := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left cA h
    omega
  obtain ⟨T, h1, h2, -⟩ := claim (θ := 1) hdegA hdegB hcA hcB hcAB hδ0 hA hB 0 (R + z) hred hW
    fun F _ _ _ => by simp [ov_comm, ov_zero_right]
  rw [hσ] at h1
  have k1 : (cA : ℝ) * hammingNorm R ≤ nw cA cB (R + z) := by
    have : cA * hammingNorm R ≤ nw cA cB (R + z) := (Nat.mul_le_mul_left cA hRx).trans hx1
    exact_mod_cast this
  have k2 : (0 : ℝ) ≤ 1 - 8 * δ := by linarith
  nlinarith

/-! ### Corollary 16 -/

theorem ov_add_add_ov {α : Type*} [Fintype α] (y D : α → F2) :
    ov (y + D) y + ov D y = hammingNorm y := by
  unfold ov hammingNorm
  simp only [card_filter_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases F2.eq_zero_or_eq_one (y k) with h | h <;>
    rcases F2.eq_zero_or_eq_one (D k) with h' | h' <;> simp [h, h', F2.add_self]

/-- **Single-shot decoding** (Fawzi–Grospellier–Leverrier, Corollary 16). Let every bit have
degree `d_A > 0` and every check degree `d_B ≥ d_A`, let `0 ≤ δ < 1/16` and `0 < β < β₁ = 1 - 16 δ`,
and let the bits and checks have unique neighbours with ratio `1 - 2 δ` below `W`. Let the
residual `R = E ⊕ Ê` be reduced with `d_B |R| < d_A W` (FGL: `|R| ≤ γ₀ √n`), and let no flip
`F ∈ 𝓕` (inside a generator, with `|σ_X(F)| ≥ (d_A / 2) |F|`) satisfy
`Δ(σ_X(R) ⊕ D, F) ≥ β |σ_X(F)|`: the stopping condition of Algorithm 2 on the syndrome
`σ_X(R) ⊕ D`. Then `|R| ≤ c₀ |D ∩ σ_X(R)|` with `c₀ = 4 / (d_A (β₁ - β))`. -/
theorem corollary16 {W cA cB : ℕ} {δ β : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ) (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) {R : Qb κ ι → F2}
    (hR : Red (stab H) R) (hsize : cB * hammingNorm R < cA * W) (D : κ × ι → F2)
    (hstop : ∀ a b P Q, P ⊆ rn H b → Q ⊆ FlipDecoder.nbr H a → 0 < #P + #Q →
      cA * (#P + #Q) ≤ 2 * hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) →
      (hammingNorm (hgpHX H H *ᵥ R + D) : ℝ) -
          hammingNorm (hgpHX H H *ᵥ R + D + hgpHX H H *ᵥ flipVec a b P Q) <
        β * hammingNorm (hgpHX H H *ᵥ flipVec a b P Q)) :
    (hammingNorm R : ℝ) ≤ 4 / (cA * (1 - 16 * δ - β)) * ov D (hgpHX H H *ᵥ R) := by
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  set s := hgpHX H H *ᵥ R + D
  obtain ⟨z, hz, hred, hle⟩ := exists_nred (H := H) cA cB R
  have hσ : hgpHX H H *ᵥ (R + z) = hgpHX H H *ᵥ R := by
    rw [mulVec_add, hgpHX_mulVec_of_mem_stab hz, add_zero]
  have hRx := hR z hz
  have hx1 := mul_hammingNorm_le_nw hcAB (R + z)
  have hx2 := nw_le_mul_hammingNorm hcAB R
  have hW : hammingNorm (R + z) < W := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left cA h
    omega
  obtain ⟨T, h1, h2, h3⟩ := claim (θ := (1 + β) / 2) hdegA hdegB hcA hcB hcAB hδ0 hA hB s (R + z)
    hred hW fun F _ ⟨a, b, P, Q, hP, hQ, hne, hF⟩ hF𝓕 => by
      subst hF
      rw [hammingNorm_flipVec] at hF𝓕
      have h := hstop a b P Q hP hQ hne hF𝓕
      have hid := hammingNorm_add_add_two_mul_ov s (hgpHX H H *ᵥ flipVec a b P Q)
      have hid' : (hammingNorm (s + hgpHX H H *ᵥ flipVec a b P Q) : ℝ) +
          2 * ov s (hgpHX H H *ᵥ flipVec a b P Q) =
          hammingNorm s + hammingNorm (hgpHX H H *ᵥ flipVec a b P Q) := by exact_mod_cast hid
      linarith
  rw [hσ] at h1 h3
  have hsplit := ov_add_add_ov (hgpHX H H *ᵥ R) D
  have hsplit' : (ov s (hgpHX H H *ᵥ R) : ℝ) + ov D (hgpHX H H *ᵥ R) =
      hammingNorm (hgpHX H H *ᵥ R) := by exact_mod_cast hsplit
  have k1 : (cA : ℝ) * hammingNorm R ≤ nw cA cB (R + z) := by
    have : cA * hammingNorm R ≤ nw cA cB (R + z) := (Nat.mul_le_mul_left cA hRx).trans hx1
    exact_mod_cast this
  set n : ℝ := ((nw cA cB (R + z) : ℕ) : ℝ)
  set σn : ℝ := ((hammingNorm (hgpHX H H *ᵥ R) : ℕ) : ℝ)
  set d : ℝ := ((ov D (hgpHX H H *ᵥ R) : ℕ) : ℝ)
  have hβ1 : 0 < 1 - 16 * δ - β := by linarith
  have hcA' : (0 : ℝ) < cA := by exact_mod_cast hcA
  -- robustness: `(1 - 8 δ) n ≤ 2 |σ_X(R)|`
  have hrob : (1 - 8 * δ) * n ≤ 2 * σn := by linarith
  -- the residual bound before dividing: `(β₁ - β) n ≤ 4 |D ∩ σ_X(R)|`
  have hkey : (1 - 16 * δ - β) * n ≤ 4 * d := by
    have hT : T ≤ σn + 4 * δ * n := h1
    have h1β : 0 ≤ 1 - β := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hrob h1β,
      mul_nonneg hδ0 (show (0 : ℝ) ≤ 1 + β by linarith)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left k1 hβ1.le]

/-! ### Algorithm 2 -/

variable (H) in
/-- A flip of FGL's set `𝓕` that Algorithm 2 with parameter `β` may apply to the syndrome `s`: a
nonempty part `F` of one generator with `|σ_X(F)| ≥ (d_A / 2) |F|` and
`Δ(s, F) ≥ β |σ_X(F)|`. -/
def Valid (cA : ℕ) (β : ℝ) (s : κ × ι → F2) (F : Qb κ ι → F2) : Prop :=
  ∃ a b P Q, P ⊆ rn H b ∧ Q ⊆ FlipDecoder.nbr H a ∧ 0 < #P + #Q ∧ F = flipVec a b P Q ∧
    cA * (#P + #Q) ≤ 2 * hammingNorm (hgpHX H H *ᵥ F) ∧
    β * hammingNorm (hgpHX H H *ᵥ F) ≤
      (hammingNorm s : ℝ) - hammingNorm (s + hgpHX H H *ᵥ F)

variable (H) in
/-- **One step of Algorithm 2 of FGL**: apply a valid flip, updating the syndrome and the
correction. -/
inductive Step (cA : ℕ) (β : ℝ) : (κ × ι → F2) × (Qb κ ι → F2) →
    (κ × ι → F2) × (Qb κ ι → F2) → Prop
  | flip (s : κ × ι → F2) (C F : Qb κ ι → F2) (hF : Valid H cA β s F) :
      Step cA β (s, C) (s + hgpHX H H *ᵥ F, C + F)

variable (H) in
/-- Algorithm 2 stops when no flip is valid. -/
def Terminal (cA : ℕ) (β : ℝ) (st : (κ × ι → F2) × (Qb κ ι → F2)) : Prop :=
  ∀ F, ¬ Valid H cA β st.1 F

theorem syndrome_of_run {cA : ℕ} {β : ℝ} {e : Qb κ ι → F2} {D : κ × ι → F2}
    {st : (κ × ι → F2) × (Qb κ ι → F2)}
    (h : Relation.ReflTransGen (Step H cA β) (hgpHX H H *ᵥ e + D, 0) st) :
    st.1 = hgpHX H H *ᵥ (e + st.2) + D := by
  induction h with
  | refl => simp
  | tail _ hstep ih =>
    cases hstep with
    | flip s C F _ =>
      simp only at ih ⊢
      rw [ih, ← add_assoc, mulVec_add, mulVec_add, mulVec_add]
      abel

/-- **Corollary 16 of Fawzi–Grospellier–Leverrier for Algorithm 2.** With the hypotheses of
`corollary16`, let Algorithm 2 with parameter `β` run from the syndrome `σ_X(E) ⊕ D` and stop
with output `Ê`. If the residual `E ⊕ Ê` is reduced with `d_B |E ⊕ Ê| < d_A W`, then
`|E ⊕ Ê| ≤ c₀ |D ∩ σ_X(E ⊕ Ê)|`, `c₀ = 4 / (d_A (β₁ - β))`. -/
theorem corollary16_run {W cA cB : ℕ} {δ β : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ) (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) {e : Qb κ ι → F2}
    {D : κ × ι → F2} {st : (κ × ι → F2) × (Qb κ ι → F2)}
    (hrun : Relation.ReflTransGen (Step H cA β) (hgpHX H H *ᵥ e + D, 0) st)
    (hterm : Terminal H cA β st) (hR : Red (stab H) (e + st.2))
    (hsize : cB * hammingNorm (e + st.2) < cA * W) :
    (hammingNorm (e + st.2) : ℝ) ≤
      4 / (cA * (1 - 16 * δ - β)) * ov D (hgpHX H H *ᵥ (e + st.2)) := by
  have hs := syndrome_of_run hrun
  refine corollary16 hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hR hsize D
    fun a b P Q hP hQ hne hF => ?_
  by_contra h
  push Not at h
  rw [← hs] at h
  exact hterm _ ⟨a, b, P, Q, hP, hQ, hne, rfl, hF, h⟩

/-- **Corollary 16 from expansion.** The hypotheses `UniqAδ` and `UniqBδ` of
`corollary16_run` follow from `(γ, δ)`-expansion of the bits and the checks below `W`
(FGL, Definition 3 with `|S| ≤ γ n` read as `|S| < W`). -/
theorem corollary16_of_expansion {W cA cB : ℕ} {δ β : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    {e : Qb κ ι → F2} {D : κ × ι → F2} {st : (κ × ι → F2) × (Qb κ ι → F2)}
    (hrun : Relation.ReflTransGen (Step H cA β) (hgpHX H H *ᵥ e + D, 0) st)
    (hterm : Terminal H cA β st) (hR : Red (stab H) (e + st.2))
    (hsize : cB * hammingNorm (e + st.2) < cA * W) :
    (hammingNorm (e + st.2) : ℝ) ≤
      4 / (cA * (1 - 16 * δ - β)) * ov D (hgpHX H H *ᵥ (e + st.2)) :=
  corollary16_run hdegA hdegB hcA hcAB hδ0 hβ0 hβ (uniqAδ_of_expansion hdegA hexpA)
    (uniqBδ_of_uniqAδ_transpose (uniqAδ_of_expansion (H := Hᵀ) hdegB hexpB)) hrun hterm hR
    hsize

/-! ### Termination of Algorithm 2 -/

/-- Every step of Algorithm 2 strictly lowers the weight of the syndrome: a valid flip has
`0 < |σ_X(F)|` and drop at least `β |σ_X(F)|`. -/
theorem Step.hammingNorm_lt {cA : ℕ} {β : ℝ} (hcA : 0 < cA) (hβ0 : 0 < β)
    {st st' : (κ × ι → F2) × (Qb κ ι → F2)} (h : Step H cA β st st') :
    hammingNorm st'.1 < hammingNorm st.1 := by
  cases h with
  | flip s C F hF =>
    obtain ⟨a, b, P, Q, -, -, hne, -, hF1, hF2⟩ := hF
    have h1 : 0 < hammingNorm (hgpHX H H *ᵥ F) := by
      have := Nat.mul_pos hcA hne
      omega
    have h2 : (0 : ℝ) < β * hammingNorm (hgpHX H H *ᵥ F) := mul_pos hβ0 (by exact_mod_cast h1)
    have h3 : (hammingNorm (s + hgpHX H H *ᵥ F) : ℝ) < hammingNorm s := by linarith
    exact_mod_cast h3

/-- **Algorithm 2 terminates**: there is no infinite run. -/
theorem wellFounded_step {cA : ℕ} {β : ℝ} (hcA : 0 < cA) (hβ0 : 0 < β) :
    WellFounded (flip (Step H cA β)) :=
  Subrelation.wf (fun h => Step.hammingNorm_lt hcA hβ0 h)
    (measure fun st : (κ × ι → F2) × (Qb κ ι → F2) => hammingNorm st.1).wf

/-- Every state of Algorithm 2 leads to a stopped state. -/
theorem exists_terminal {cA : ℕ} {β : ℝ} (hcA : 0 < cA) (hβ0 : 0 < β)
    (st : (κ × ι → F2) × (Qb κ ι → F2)) :
    ∃ st', Relation.ReflTransGen (Step H cA β) st st' ∧ Terminal H cA β st' := by
  refine (wellFounded_step (H := H) hcA hβ0).induction
    (C := fun st => ∃ st', Relation.ReflTransGen (Step H cA β) st st' ∧ Terminal H cA β st') st
    fun st ih => ?_
  by_cases h : Terminal H cA β st
  · exact ⟨st, .refl, h⟩
  · simp only [Terminal, not_forall, not_not] at h
    obtain ⟨F, hF⟩ := h
    obtain ⟨st', h1, h2⟩ := ih _ (Step.flip st.1 st.2 F hF)
    exact ⟨st', .head (Step.flip _ _ F hF) h1, h2⟩

/-- **Corollary 16 of Fawzi–Grospellier–Leverrier for every stopped run of Algorithm 2.** As
`corollary16_run`, without assuming the residual reduced: some representative `e + C + z`,
`z ∈ stab`, of the residual has weight at most `4 / (d_A (β₁ - β)) |D ∩ σ_X(e + C)|`. -/
theorem corollary16_stopped {W cA cB : ℕ} {δ β : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ) (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) {e : Qb κ ι → F2}
    {D : κ × ι → F2} {st : (κ × ι → F2) × (Qb κ ι → F2)}
    (hrun : Relation.ReflTransGen (Step H cA β) (hgpHX H H *ᵥ e + D, 0) st)
    (hterm : Terminal H cA β st) (hsize : cB * hammingNorm (e + st.2) < cA * W) :
    ∃ z ∈ stab H, (hammingNorm (e + st.2 + z) : ℝ) ≤
      4 / (cA * (1 - 16 * δ - β)) * ov D (hgpHX H H *ᵥ (e + st.2)) := by
  obtain ⟨z, hz, hred, hle⟩ := exists_red (stab H) (e + st.2)
  have hσ : hgpHX H H *ᵥ (e + st.2 + z) = hgpHX H H *ᵥ (e + st.2) := by
    rw [mulVec_add, hgpHX_mulVec_of_mem_stab hz, add_zero]
  have hs := syndrome_of_run hrun
  refine ⟨z, hz, ?_⟩
  rw [← hσ]
  refine corollary16 hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hred
    (lt_of_le_of_lt (Nat.mul_le_mul_left cB hle) hsize) D fun a b P Q hP hQ hne hF => ?_
  by_contra h
  push Not at h
  rw [hσ, ← hs] at h
  exact hterm _ ⟨a, b, P, Q, hP, hQ, hne, rfl, hF, h⟩

/-- **Algorithm 2 with Corollary 16, from expansion** (Fawzi–Grospellier–Leverrier, Algorithm 2
and Corollary 16). Under `(γ, δ)`-expansion of the bits and the checks below `W` with degrees
`d_A ≤ d_B`, `0 ≤ δ` and `0 < β < 1 - 16 δ`, Algorithm 2 run from the syndrome `σ_X(e) + D`
stops, and every stopped run whose residual satisfies `d_B |e + C| < d_A W` leaves, up to a
stabilizer, a residual of weight at most `4 / (d_A (β₁ - β)) |D ∩ σ_X(e + C)|`. -/
theorem algorithm2_of_expansion {W cA cB : ℕ} {δ β : ℝ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ)
    (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (e : Qb κ ι → F2) (D : κ × ι → F2) :
    (∃ st, Relation.ReflTransGen (Step H cA β) (hgpHX H H *ᵥ e + D, 0) st ∧
        Terminal H cA β st) ∧
      ∀ st, Relation.ReflTransGen (Step H cA β) (hgpHX H H *ᵥ e + D, 0) st →
        Terminal H cA β st → cB * hammingNorm (e + st.2) < cA * W →
        ∃ z ∈ stab H, (hammingNorm (e + st.2 + z) : ℝ) ≤
          4 / (cA * (1 - 16 * δ - β)) * ov D (hgpHX H H *ᵥ (e + st.2)) :=
  ⟨exists_terminal hcA hβ0 _, fun _ hrun hterm hsize =>
    corollary16_stopped hdegA hdegB hcA hcAB hδ0 hβ0 hβ (uniqAδ_of_expansion hdegA hexpA)
      (uniqBδ_of_uniqAδ_transpose (uniqAδ_of_expansion (H := Hᵀ) hdegB hexpB)) hrun hterm
      hsize⟩

end HGPSSF.FGL
