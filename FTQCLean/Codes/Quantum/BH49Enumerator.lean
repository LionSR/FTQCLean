/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.BH49
import FTQCLean.Classical.MacWilliams

/-!
# The weight enumerator and the output error of the 49-qubit code

Bravyi and Haah state, for the `[[49, 1, 5]]` code of their Appendix "49-to-1 protocol", that the
weight enumerator of `𝒢₀` (the span of the 13 printed rows) is
`W₄₉(x) = 1 + 32 x⁸ + 442 x¹⁶ + 6696 x²⁴ + 1021 x³²` and that the output error of the protocol has
the leading term `q₄₉(p) = 1411 p⁵`. Both were computed numerically in the source.

This file proves both. The `2¹³` codewords are enumerated by a kernel-checked evaluation
(`decide +kernel`, no `native_decide`) on bit-packed natural numbers: a codeword `b G₀` is the
exclusive or of the packed rows selected by the bits of `b`, and its weight is the number of set
bits. The bridge between the packed computation and `hammingNorm (b ᵥ* G₀)` is proved once
(`hammingNorm_vecMul_eq_popAux`). The MacWilliams identity of the library then gives the
number of words of weight `5` in `𝒢₀^⊥`, `1411`; all of them have odd weight and so are
undetected logical errors, and the expansion of `CSSCode.logicalZErrProb` to order `d = 5`
(`CSSCode.abs_logicalZErrProb_sub_le_pow`) gives `1411 p⁵ + O(p⁶)`, also after post-selection.

The weight-`4` words of `𝒢₀^⊥` (`377` of them) are stabilizers: they have even weight and so
commute with the logical `X̄ = X^{⊗49}`.

Source: S. Bravyi, J. Haah, *Magic state distillation with low overhead*, PRA 86 (2012) 052329,
arXiv:1209.2426v1, Appendix `app49` (`W₄₉`, `q₄₉(p) = 1411 p⁵ + ⋯`).

## Main definitions

* `BH49.xorRows n k`: the exclusive or of the packed rows `r < k` of `G₀` with bit `r` of `n`
  set; `BH49.popAux k c`: the number of set bits of `c` below `k`.
* `BH49.w49`: the coefficients of `W₄₉`.

## Main statements

* `BH49.weightCount_C_X`: the weight enumerator of `𝒢₀` is `W₄₉`.
* `BH49.weightCount_C_X_dual_five`, `BH49.weightCount_C_X_dual_four`: `𝒢₀^⊥` has `1411` words
  of weight `5` and `377` of weight `4` (MacWilliams).
* `BH49.card_logical_weight_five`: there are `1411` undetected logical `Z` errors of weight `5`.
* `BH49.logicalZErrProb_expansion`, `BH49.postSelected_expansion`: the output error is
  `1411 p⁵ + O(p⁶)`, before and after post-selection.
-/

open Finset Matrix

namespace BH49

/-! ### Packed rows -/

/-- Row `r` of `G` as a packed natural number, `0` past the last row. -/
def code' (r : ℕ) : ℕ := if h : r < 14 then bh49Code ⟨r, h⟩ else 0

/-- The exclusive or of the packed rows `r < k` for which bit `r` of `n` is set: the packed
codeword `b G₀` for the bits `b` of `n`. -/
def xorRows (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => xorRows n k ^^^ (if n.testBit k then code' k else 0)

/-- The number of set bits of `c` among the bits `0, …, k − 1`. -/
def popAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, c => c % 2 + popAux k (c / 2)

/-- Bit `i` of `c` as an element of `F₂`. -/
def bitF2 (c i : ℕ) : F2 := if c.testBit i then 1 else 0

theorem bitF2_xor (a b i : ℕ) : bitF2 (a ^^^ b) i = bitF2 a i + bitF2 b i := by
  unfold bitF2
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem bitF2_xorRows (n i k : ℕ) :
    bitF2 (xorRows n k) i = ∑ r ∈ range k, if n.testBit r then bitF2 (code' r) i else 0 := by
  induction k with
  | zero => simp [xorRows, bitF2]
  | succ k ih =>
    rw [xorRows, bitF2_xor, ih, sum_range_succ]
    congr 1
    split_ifs <;> simp [bitF2]

theorem popAux_eq (k c : ℕ) : popAux k c = ∑ i ∈ range k, if c.testBit i then 1 else 0 := by
  induction k generalizing c with
  | zero => simp [popAux]
  | succ k ih =>
    rw [popAux, ih, sum_range_succ', Nat.testBit_zero]
    simp_rw [Nat.testBit_succ]
    rw [add_comm]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

/-- The entries of `G₀` read off the packed rows. -/
theorem bh49G₀_eq_bitF2 (r : Fin 13) (j : Fin 49) : bh49G₀ r j = bitF2 (code' r) (48 - j) := by
  have hr : (r : ℕ) < 14 := by omega
  simp only [bh49G₀, Matrix.of_apply, bh49Row, bitF2, code', dif_pos hr]
  rfl

/-- The coefficient vector with the bits of `n`. -/
def bitsOf (n : Fin (2 ^ 13)) : Fin 13 → F2 := finFunctionFinEquiv.symm n

theorem bitsOf_apply (n : Fin (2 ^ 13)) (r : Fin 13) :
    bitsOf n r = if (n : ℕ).testBit r then 1 else 0 := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := 13) n r
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Fin.ext
  rw [bitsOf, h]
  rcases Nat.mod_two_eq_zero_or_one ((n : ℕ) / 2 ^ (r : ℕ)) with h' | h' <;> simp [h']

/-- **The codeword `b G₀` is the packed exclusive or of the selected rows.** -/
theorem vecMul_bitsOf (n : Fin (2 ^ 13)) (j : Fin 49) :
    (bitsOf n ᵥ* bh49G₀) j = bitF2 (xorRows n 13) (48 - j) := by
  rw [bitF2_xorRows, Matrix.vecMul, dotProduct]
  rw [← Fin.sum_univ_eq_sum_range (fun r => if (n : ℕ).testBit r then bitF2 (code' r) (48 - j)
    else 0) 13]
  refine sum_congr rfl fun r _ => ?_
  rw [bitsOf_apply, bh49G₀_eq_bitF2]
  split_ifs <;> simp

/-- **The weight of `b G₀` is the number of set bits of the packed codeword.** -/
theorem hammingNorm_vecMul_eq_popAux (n : Fin (2 ^ 13)) :
    hammingNorm (bitsOf n ᵥ* bh49G₀) = popAux 49 (xorRows n 13) := by
  rw [popAux_eq, hammingNorm, card_filter]
  rw [← sum_range_reflect (fun i => if (xorRows n 13).testBit i then 1 else 0) 49]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if (xorRows n 13).testBit (49 - 1 - i) then 1
    else 0) 49]
  refine sum_congr rfl fun j _ => ?_
  rw [vecMul_bitsOf, bitF2]
  split_ifs <;> simp_all

/-! ### Counting the codewords -/

/-- The number of `n < N` whose packed codeword has weight `w`. -/
def countWeight (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countWeight w n + if popAux 49 (xorRows n 13) = w then 1 else 0

theorem countWeight_eq (w N : ℕ) :
    countWeight w N = ∑ n ∈ range N, if popAux 49 (xorRows n 13) = w then 1 else 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [countWeight, ih, sum_range_succ]

theorem card_weight_eq_countWeight (w : ℕ) :
    #({b : Fin 13 → F2 | hammingNorm (b ᵥ* bh49G₀) = w} : Finset (Fin 13 → F2)) =
      countWeight w (2 ^ 13) := by
  have h : #({b : Fin 13 → F2 | hammingNorm (b ᵥ* bh49G₀) = w} : Finset (Fin 13 → F2)) =
      #({n : Fin (2 ^ 13) | popAux 49 (xorRows n 13) = w} : Finset (Fin (2 ^ 13))) := by
    refine card_equiv finFunctionFinEquiv fun b => ?_
    have hb : b = bitsOf (finFunctionFinEquiv b) := by
      rw [bitsOf, Equiv.symm_apply_apply]
    simp only [mem_filter, mem_univ, true_and]
    conv_lhs => rw [hb]
    rw [hammingNorm_vecMul_eq_popAux]
  rw [h, card_filter, countWeight_eq,
    ← Fin.sum_univ_eq_sum_range (fun n => if popAux 49 (xorRows n 13) = w then 1 else 0)]

/-- The coefficients of `W₄₉(x) = 1 + 32 x⁸ + 442 x¹⁶ + 6696 x²⁴ + 1021 x³²`. -/
def w49 (w : ℕ) : ℕ :=
  if w = 0 then 1 else if w = 8 then 32 else if w = 16 then 442 else if w = 24 then 6696
  else if w = 32 then 1021 else 0

set_option maxRecDepth 100000 in
theorem countWeight_zero : countWeight 0 (2 ^ 13) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem countWeight_eight : countWeight 8 (2 ^ 13) = 32 := by decide +kernel

set_option maxRecDepth 100000 in
theorem countWeight_sixteen : countWeight 16 (2 ^ 13) = 442 := by decide +kernel

set_option maxRecDepth 100000 in
theorem countWeight_twentyFour : countWeight 24 (2 ^ 13) = 6696 := by decide +kernel

set_option maxRecDepth 100000 in
theorem countWeight_thirtyTwo : countWeight 32 (2 ^ 13) = 1021 := by decide +kernel

/-- Every weight count is `W₄₉`: the five computed counts already exhaust the `2¹³` codewords. -/
theorem card_weight_eq_w49 (w : ℕ) :
    #({b : Fin 13 → F2 | hammingNorm (b ᵥ* bh49G₀) = w} : Finset (Fin 13 → F2)) = w49 w := by
  classical
  have hval : ∀ w ∈ ({0, 8, 16, 24, 32} : Finset ℕ),
      #({b : Fin 13 → F2 | hammingNorm (b ᵥ* bh49G₀) = w} : Finset (Fin 13 → F2)) = w49 w := by
    intro w hw
    rw [card_weight_eq_countWeight]
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact countWeight_zero
    · exact countWeight_eight
    · exact countWeight_sixteen
    · exact countWeight_twentyFour
    · exact countWeight_thirtyTwo
  by_cases hw : w ∈ ({0, 8, 16, 24, 32} : Finset ℕ)
  · exact hval w hw
  · have hw49 : w49 w = 0 := by
      simp only [mem_insert, mem_singleton, not_or] at hw
      simp [w49, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2]
    rw [hw49]
    -- the fibres over `insert w {0, 8, 16, 24, 32}` are disjoint and fill at most `2¹³`
    set f : (Fin 13 → F2) → ℕ := fun b => hammingNorm (b ᵥ* bh49G₀)
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 13 → F2)))
      (t := insert w ({0, 8, 16, 24, 32} : Finset ℕ)) (f := f)
    have hle : #((univ : Finset (Fin 13 → F2)).filter fun b =>
        f b ∈ insert w ({0, 8, 16, 24, 32} : Finset ℕ)) ≤ 2 ^ 13 := by
      refine (card_filter_le _ _).trans ?_
      simp
    rw [← card_filter_le_iff] at hle
    have hsplit := Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset (Fin 13 → F2)).filter fun b =>
        f b ∈ insert w ({0, 8, 16, 24, 32} : Finset ℕ))
      (t := insert w ({0, 8, 16, 24, 32} : Finset ℕ)) (f := f) (fun b hb => (mem_filter.1 hb).2)
    clear hsum
    rw [sum_insert hw] at hsplit
    have hfib : ∀ v, ({b ∈ (univ : Finset (Fin 13 → F2)).filter fun b =>
        f b ∈ insert w ({0, 8, 16, 24, 32} : Finset ℕ) | f b = v} : Finset (Fin 13 → F2)) =
        ({b | f b = v} : Finset (Fin 13 → F2)) ∨ v ∉ insert w ({0, 8, 16, 24, 32} : Finset ℕ) := by
      intro v
      by_cases hv : v ∈ insert w ({0, 8, 16, 24, 32} : Finset ℕ)
      · left; ext b; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
      · right; exact hv
    have h1 := (hfib w).resolve_right (by simp)
    rw [h1, sum_congr rfl fun v hv => ((hfib v).resolve_right (by simp [hv])) ▸ rfl] at hsplit
    have h5 : ∑ v ∈ ({0, 8, 16, 24, 32} : Finset ℕ), #({b | f b = v} : Finset (Fin 13 → F2)) =
        2 ^ 13 := by
      rw [sum_congr rfl fun v hv => hval v hv]
      decide
    have hcard : #((univ : Finset (Fin 13 → F2)).filter fun b =>
        f b ∈ insert w ({0, 8, 16, 24, 32} : Finset ℕ)) ≤ 2 ^ 13 :=
      (card_filter_le _ _).trans (by simp)
    omega

/-! ### The weight enumerator of `𝒢₀` and of its dual -/

theorem injective_vecMul_bh49G₀ : Function.Injective fun b : Fin 13 → F2 => b ᵥ* bh49G₀ :=
  Matrix.vecMul_injective_iff.2 bh49.linearIndependent_G₀

/-- **The weight enumerator of `𝒢₀`** (Bravyi–Haah, arXiv:1209.2426v1, Appendix `app49`:
`W₄₉(x) = 1 + 32 x⁸ + 442 x¹⁶ + 6696 x²⁴ + 1021 x³²`, "computed numerically"). -/
theorem weightCount_C_X (w : ℕ) :
    ClassicalCode.weightCount (bh49.toCSSCode.C_X : Set (Fin 49 → F2)) w = w49 w := by
  classical
  rw [← card_weight_eq_w49, ClassicalCode.weightCount]
  have hset : {x : Fin 49 → F2 | x ∈ (bh49.toCSSCode.C_X : Set (Fin 49 → F2)) ∧
      hammingNorm x = w} = (fun b : Fin 13 → F2 => b ᵥ* bh49G₀) ''
        ({b : Fin 13 → F2 | hammingNorm (b ᵥ* bh49G₀) = w} : Finset (Fin 13 → F2)) := by
    ext x
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Set.mem_image, coe_filter, mem_univ,
      true_and]
    rw [TriorthogonalMatrix.toCSSCode_C_X, LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨⟨b, rfl⟩, hw⟩; exact ⟨b, hw, rfl⟩
    · rintro ⟨b, hw, rfl⟩; exact ⟨⟨b, rfl⟩, hw⟩
  rw [hset, Set.ncard_image_of_injective _ injective_vecMul_bh49G₀, Set.ncard_coe_finset]

theorem natCard_C_X : Nat.card bh49.toCSSCode.C_X = 2 ^ 13 := by
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F2), bh49.finrank_C_X]
  simp

/-- The MacWilliams sum `∑_i A_i K_j(i)` for `W₄₉`, with `q = 2` and length `49`. -/
theorem sum_w49_krawtchouk (j : ℕ) :
    ∑ i ∈ range (Fintype.card (Fin 49) + 1),
        (ClassicalCode.weightCount (bh49.toCSSCode.C_X : Set (Fin 49 → F2)) i : ℤ) *
          krawtchouk (Fintype.card F2 - 1) (Fintype.card (Fin 49)) j i =
      ∑ i ∈ range 50, (w49 i : ℤ) * krawtchouk 1 49 j i := by
  simp only [weightCount_C_X, Fintype.card_fin, ZMod.card]

theorem weightCount_C_X_dual_eq (j : ℕ) :
    (2 ^ 13 : ℤ) *
        (ClassicalCode.weightCount (bh49.toCSSCode.C_X.dual : Set (Fin 49 → F2)) j : ℤ) =
      ∑ i ∈ range 50, (w49 i : ℤ) * krawtchouk 1 49 j i := by
  have h := LinearCode.macWilliams bh49.toCSSCode.C_X j
  rw [natCard_C_X, sum_w49_krawtchouk] at h
  exact_mod_cast h

/-- **`𝒢₀^⊥` has `1411` words of weight `5`** (MacWilliams; Bravyi–Haah, Appendix `app49`, the
coefficient of `q₄₉(p) = 1411 p⁵ + ⋯`). -/
theorem weightCount_C_X_dual_five :
    ClassicalCode.weightCount (bh49.toCSSCode.C_X.dual : Set (Fin 49 → F2)) 5 = 1411 := by
  have h := weightCount_C_X_dual_eq 5
  have hsum : ∑ i ∈ range 50, (w49 i : ℤ) * krawtchouk 1 49 5 i = 2 ^ 13 * 1411 := by
    decide +kernel
  rw [hsum] at h
  exact_mod_cast mul_left_cancel₀ (by norm_num) h

/-- `𝒢₀^⊥` has `377` words of weight `4`. -/
theorem weightCount_C_X_dual_four :
    ClassicalCode.weightCount (bh49.toCSSCode.C_X.dual : Set (Fin 49 → F2)) 4 = 377 := by
  have h := weightCount_C_X_dual_eq 4
  have hsum : ∑ i ∈ range 50, (w49 i : ℤ) * krawtchouk 1 49 4 i = 2 ^ 13 * 377 := by
    decide +kernel
  rw [hsum] at h
  exact_mod_cast mul_left_cancel₀ (by norm_num) h

/-! ### The output error -/

/-- An odd-weight error with trivial syndrome is a logical error: it anticommutes with
`X̄ = X^{⊗49}`. -/
theorem notMem_C_Z_of_odd {z : Fin 49 → F2} (hz : z ∈ bh49.toCSSCode.C_X.dual)
    (hodd : hammingNorm z % 2 = 1) : z ∉ bh49.toCSSCode.C_Z := by
  rw [TriorthogonalMatrix.notMem_C_Z_iff bh49 hz]
  intro h
  have h0 := congrFun h 0
  have hones : ∀ q, bh49G₁ 0 q = 1 := fun q => bh49Row_thirteen q
  have : (bh49G₁ *ᵥ z) 0 = ((hammingNorm z : ℕ) : F2) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [hones, one_mul]
    rw [← sum_zmod_two_eq_hammingNorm]
  change (bh49G₁ *ᵥ z) 0 = 0 at h0
  rw [this, ← Nat.mod_add_div (hammingNorm z) 2, hodd] at h0
  push_cast at h0
  rw [show (2 : F2) = 0 from rfl, zero_mul, add_zero] at h0
  exact one_ne_zero h0

open Classical in
/-- **There are `1411` undetected logical `Z` errors of weight `5`.** -/
theorem card_logical_weight_five :
    #(({Φ | #Φ = 5 ∧ CSSCode.faultVec Φ ∈ bh49.toCSSCode.C_X.dual ∧
        CSSCode.faultVec Φ ∉ bh49.toCSSCode.C_Z} : Finset (Finset (Fin 49)))) = 1411 := by
  rw [← weightCount_C_X_dual_five, ClassicalCode.weightCount_eq_card_filter]
  refine card_bij (fun Φ _ => CSSCode.faultVec Φ) ?_ ?_ ?_
  · intro Φ hΦ
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    exact ⟨hΦ.2.1, by rw [CSSCode.hammingNorm_faultVec, hΦ.1]⟩
  · intro Φ _ Ψ _ h
    ext q
    have := congrFun h q
    by_cases hq : q ∈ Φ <;> by_cases hq' : q ∈ Ψ <;>
      simp_all [CSSCode.faultVec]
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    refine ⟨univ.filter fun q => z q ≠ 0, ?_, ?_⟩
    · have hzS : z = CSSCode.faultVec (univ.filter fun q => z q ≠ 0) := by
        ext q
        rcases F2.eq_zero_or_eq_one (z q) with h | h <;> simp [CSSCode.faultVec, h]
      simp only [mem_filter, mem_univ, true_and]
      rw [← hzS]
      refine ⟨?_, hz.1, notMem_C_Z_of_odd hz.1 (by rw [hz.2])⟩
      rw [← CSSCode.hammingNorm_faultVec, ← hzS, hz.2]
    · ext q
      rcases F2.eq_zero_or_eq_one (z q) with h | h <;> simp [CSSCode.faultVec, h]

/-- **The output error of the 49-to-1 protocol is `1411 p⁵ + O(p⁶)`** (Bravyi–Haah,
arXiv:1209.2426v1, Appendix `app49`: `q₄₉(p) = 1411 p⁵ + ⋯`), before post-selection: the
probability of an undetected logical error under independent `Z` errors of rate `p`. -/
theorem logicalZErrProb_expansion {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |bh49.toCSSCode.logicalZErrProb p - 1411 * p ^ 5| ≤ (49 * 1411 + 2 ^ 49) * p ^ 6 := by
  have h := bh49.toCSSCode.abs_logicalZErrProb_sub_le_pow bh49_zDistGE_five hp0 hp1
  rw [card_logical_weight_five, Fintype.card_fin] at h
  exact_mod_cast h

/-- Every single `Z` fault on the 49-qubit code is detected. -/
theorem single_detected (q : Fin 49) :
    CSSCode.faultVec {q} ∉ bh49.toCSSCode.C_X.dual := by
  rw [TriorthogonalMatrix.mem_C_X_dual_iff]
  intro h
  obtain ⟨r, hr⟩ := bh49G₀_col_ne_zero q
  apply hr
  have := congrFun h r
  simpa [CSSCode.faultVec, Matrix.mulVec, dotProduct] using this

/-- **The output error after post-selection is `1411 p⁵ + O(p⁶)`** (Bravyi–Haah,
arXiv:1209.2426v1, Appendix `app49`), for `0 ≤ p ≤ 1/98`. -/
theorem postSelected_expansion {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 98) :
    |bh49.toCSSCode.logicalZErrProb p / bh49.toCSSCode.acceptProb p - 1411 * p ^ 5| ≤
      2 * ((49 * 1411 + 2 ^ 49) + 1411 * (49 + (49 ^ 2 + 2 ^ 49))) * p ^ 6 := by
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hacc := bh49.toCSSCode.abs_acceptProb_sub_le single_detected hp0 hp1
  rw [Fintype.card_fin] at hacc
  have hhalf : 1 / 2 ≤ bh49.toCSSCode.acceptProb p := by
    have hge := bh49.toCSSCode.acceptProb_ge hp0 hp1
    rw [Fintype.card_fin] at hge
    have hbern := (CSSCode.one_sub_pow_bounds hp0 hp1 49).1
    push_cast at hbern
    linarith
  refine CSSCode.abs_div_acceptProb_sub_le_pow hp0 hp1 (by norm_num) (by norm_num)
    (by positivity) (logicalZErrProb_expansion hp0 hp1) ?_ hhalf
  exact_mod_cast hacc

end BH49
