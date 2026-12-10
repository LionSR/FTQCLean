/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.GallagerCode
import FTQCLean.Classical.LDPC.FlipDecoder
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Vertex expansion of Gallager's ensemble

For the Gallager parity-check matrix `checkMatrix σ` with `c` layers, a set `S` of `s` bits has
at most `c s` checks. This file shows that some choice of the permutations `σ` makes all small
sets expand almost fully.

`exists_expanding`: **if `K s + 2 s ≤ c s` for all `s`, `c ≤ r`, and `4 (2 c A² r)^c ≤ n`, there
are permutations for which every nonempty set `S` of at most `A` bits has more than `K |S|`
checks.**

The proof is a union bound. If `S` has at most `K` checks, they lie in a set `M` of exactly `K`
checks, and every layer `σᵢ` maps `S` into the `|Mᵢ| r` bits of the blocks of `Mᵢ`. Since all
images of `S` are equally likely (`card_filter_map_mul_choose`), this has probability
`C(|Mᵢ| r, s) / C(n, s)` in layer `i`. Vandermonde's inequality
`∏ C(aᵢ, s) ≤ C(∑ aᵢ, c s)` (`prod_choose_le`) bounds the product over layers by
`C(K r, c s) / C(n, s)^c`, and there are `C(c b, K)` choices of `M`
(`card_bad_mul_le`).

The checks expand in the same way (`exists_expandingT`): if `L t + 2 t ≤ r t`, `c ≤ r` and
`4 (r A)^r ≤ n`, every nonempty set `T` of at most `A` checks reads more than `L |T|` bits. If
`T` reads at most `L` bits, they lie in a set `Λ` of `L` bits, and each layer maps `Λ` onto a
superset of the blocks of `Tᵢ`; this has probability at most `(L/n)^{|Tᵢ| r}`
(`card_subset_map_mul_pow_le`). Each union bound leaves fewer than half of the permutation tuples
bad, so one tuple makes bits and checks expand at once (`exists_expanding_both`), as the
small-set-flip decoder of quantum expander codes requires.

With `K s = ⌊3 c s / 4⌋` and `c ≥ 8` this is the expansion of the Sipser–Spielman flip decoder
(`exists_flipDecodable`): **some Gallager code with `c ≥ 8` layers and `4 (2 c A² r)^c ≤ n` has
distance greater than `A`, and its flip decoder corrects every error of weight at most `A/2`.**
The expansion range `A` is of order `n^{1/(2c)}`; Gallager's and Sipser–Spielman's estimates
give a linear range.

Sources: R. G. Gallager, *Low-Density Parity-Check Codes* (1963), Chapter 2; M. Sipser and
D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42 (1996), Section 3.
-/

open Finset Equiv Matrix Nat

namespace Gallager

/-! ### Vandermonde's inequality -/

theorem choose_mul_choose_le (x y s k : ℕ) :
    x.choose s * y.choose k ≤ (x + y).choose (s + k) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => x.choose ij.1 * y.choose ij.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.2 (rfl : (s, k).1 + (s, k).2 = s + k))

/-- **Vandermonde's inequality**: `∏ᵢ C(aᵢ, s) ≤ C(∑ᵢ aᵢ, c s)`. -/
theorem prod_choose_le {c : ℕ} (a : Fin c → ℕ) (s : ℕ) :
    ∏ i, (a i).choose s ≤ (∑ i, a i).choose (c * s) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, add_mul, one_mul, add_comm (c * s) s]
    exact (Nat.mul_le_mul_left _ (ih _)).trans (choose_mul_choose_le _ _ _ _)

/-! ### Counting -/

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of permutations mapping `S` into `X`, times `C(n, #S)`, is `C(#X, #S) n!`. -/
theorem card_map_subset_mul_choose (S X : Finset α) :
    #(univ.filter fun τ : Perm α => S.map τ.toEmbedding ⊆ X) * (Fintype.card α).choose #S =
      (#X).choose #S * (Fintype.card α)! := by
  rw [card_filter_map_mul_choose S (· ⊆ X), ← card_powersetCard]
  congr 2
  ext T
  simp [mem_powersetCard, and_comm]

end Count

variable {b r c : ℕ}

/-- The bits of the blocks that a set `M` of checks has in layer `i`. -/
def slab (M : Finset (Fin c × Fin b)) (i : Fin c) : Finset (Fin b × Fin r) :=
  (univ.filter fun j => (i, j) ∈ M) ×ˢ univ

theorem card_slab (M : Finset (Fin c × Fin b)) (i : Fin c) :
    #(slab (r := r) M i) = #(univ.filter fun j => (i, j) ∈ M) * r := by
  simp [slab, card_product]

theorem sum_card_row (M : Finset (Fin c × Fin b)) :
    ∑ i, #(univ.filter fun j : Fin b => (i, j) ∈ M) = #M := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type' (f := fun i j => if (i, j) ∈ M then 1 else 0), sum_boole]
  simp

/-- The permutations for which the set `S` of bits has at most `K` checks. -/
def badExp (K : ℕ) (S : Finset (Fin b × Fin r)) : Finset (Fin c → Perm (Fin b × Fin r)) :=
  univ.filter fun σ => #(FlipDecoder.nbhd (checkMatrix σ) S) ≤ K

/-- **The per-set estimate**: `#bad(S) · C(n, s)^c ≤ C(c b, K) · C(K r, c s) · (n!)^c`. -/
theorem card_badExp_mul_le {K : ℕ} (hK : K ≤ c * b) (S : Finset (Fin b × Fin r)) :
    #(badExp (c := c) K S) * ((b * r).choose #S) ^ c ≤
      (c * b).choose K * (K * r).choose (c * #S) * ((b * r)!) ^ c := by
  set s := #S
  set E : Finset (Fin c × Fin b) → Fin c → Finset (Perm (Fin b × Fin r)) :=
    fun M i => univ.filter fun τ => S.map τ.toEmbedding ⊆ slab M i
  have hsub : badExp K S ⊆ (powersetCard K univ).biUnion fun M => Fintype.piFinset (E M) := by
    intro σ hσ
    simp only [badExp, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨M, hNM, -, hM⟩ := exists_subsuperset_card_eq (subset_univ _) hσ
      (by simpa using hK)
    refine mem_biUnion.2 ⟨M, mem_powersetCard.2 ⟨subset_univ _, hM⟩,
      Fintype.mem_piFinset.2 fun i => ?_⟩
    simp only [E, mem_filter, mem_univ, true_and]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
    have : (i, (σ i q).1) ∈ FlipDecoder.nbhd (checkMatrix σ) S :=
      mem_biUnion.2 ⟨q, hq, by simp [FlipDecoder.nbr, checkMatrix]⟩
    simp [slab, hNM this]
  have hE : ∀ M ∈ powersetCard K (univ : Finset (Fin c × Fin b)),
      (∏ i, #(E M i)) * ((b * r).choose s) ^ c ≤ (K * r).choose (c * s) * ((b * r)!) ^ c := by
    intro M hM
    have h1 : ∀ i, #(E M i) * (b * r).choose s =
        (#(univ.filter fun j => (i, j) ∈ M) * r).choose s * (b * r)! := by
      intro i
      have := card_map_subset_mul_choose S (slab (r := r) M i)
      rwa [card_slab, card_points] at this
    calc (∏ i, #(E M i)) * ((b * r).choose s) ^ c
        = ∏ i, (#(E M i) * (b * r).choose s) := by
          rw [prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ i, ((#(univ.filter fun j => (i, j) ∈ M) * r).choose s * (b * r)!) :=
          prod_congr rfl fun i _ => h1 i
      _ = (∏ i, (#(univ.filter fun j => (i, j) ∈ M) * r).choose s) * ((b * r)!) ^ c := by
          rw [prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (K * r).choose (c * s) * ((b * r)!) ^ c := by
          refine Nat.mul_le_mul_right _ ((prod_choose_le _ s).trans (le_of_eq ?_))
          rw [← sum_mul, sum_card_row, (mem_powersetCard.1 hM).2]
  calc #(badExp K S) * ((b * r).choose s) ^ c
      ≤ #((powersetCard K univ).biUnion fun M => Fintype.piFinset (E M)) *
          ((b * r).choose s) ^ c := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ M ∈ powersetCard K (univ : Finset (Fin c × Fin b)), ∏ i, #(E M i)) *
          ((b * r).choose s) ^ c :=
        Nat.mul_le_mul_right _ (card_biUnion_le.trans
          (le_of_eq (sum_congr rfl fun M _ => Fintype.card_piFinset _)))
    _ = ∑ M ∈ powersetCard K (univ : Finset (Fin c × Fin b)),
          (∏ i, #(E M i)) * ((b * r).choose s) ^ c := sum_mul _ _ _
    _ ≤ ∑ _M ∈ powersetCard K (univ : Finset (Fin c × Fin b)),
          (K * r).choose (c * s) * ((b * r)!) ^ c := sum_le_sum hE
    _ = (c * b).choose K * (K * r).choose (c * s) * ((b * r)!) ^ c := by
        rw [sum_const, card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul, mul_assoc]

/-! ### Arithmetic -/

theorem two_mul_two_pow_le {s : ℕ} (hs : 0 < s) : 2 * 2 ^ s ≤ 4 ^ s := by
  have h : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  calc 2 * 2 ^ s ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ h
    _ = 4 ^ s := by rw [← mul_pow]; norm_num

/-- The per-size estimate: `2 · 2^s C(n, s) C(c b, K) C(K r, c s) ≤ C(n, s)^c`. -/
theorem two_pow_mul_expansion_le {s K : ℕ} (hs : 0 < s) (hc : c ≤ r) (hK : K + 2 * s ≤ c * s)
    (hn : 4 * (2 * c * s ^ 2 * r) ^ c ≤ b * r) :
    2 * 2 ^ s * (b * r).choose s * (c * b).choose K * (K * r).choose (c * s) ≤
      ((b * r).choose s) ^ c := by
  set n := b * r
  have hc2 : 2 ≤ c := by
    by_contra h
    have : c * s ≤ 1 * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hr : 0 < r := by omega
  have hKc : K ≤ c * s := by omega
  obtain ⟨x, hxdef⟩ : ∃ x, x = 2 * c * s ^ 2 * r := ⟨_, rfl⟩
  rw [← hxdef] at hn
  have hx1 : 1 ≤ x := by
    have : 0 < 2 * c * s ^ 2 * r := by positivity
    omega
  have hxc : x ≤ x ^ c := Nat.le_self_pow (by omega) x
  have hsn : 2 * s ≤ n := by
    have : s ≤ x := by
      have h1 : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
      have h2 : 0 < 2 * c * r := by positivity
      calc s ≤ s ^ 2 := h1
        _ ≤ 2 * c * r * s ^ 2 := Nat.le_mul_of_pos_left _ h2
        _ = x := by rw [hxdef]; ring
    omega
  have hn1 : 1 ≤ n := by omega
  have hcb : c * b ≤ n := Nat.mul_le_mul_right b hc |>.trans (le_of_eq (mul_comm r b))
  have h1 : (b * r).choose s ≤ n ^ s := choose_le_pow' _ _
  have h2 : (c * b).choose K ≤ n ^ K :=
    (choose_le_pow' _ _).trans (Nat.pow_le_pow_left hcb K)
  have h3 : (K * r).choose (c * s) ≤ (c * s * r) ^ (c * s) :=
    (choose_le_pow' _ _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right r hKc) _)
  have h4 : n ^ s ≤ (b * r).choose s * (2 * s) ^ s := pow_le_choose_mul (by omega)
  have h5 : 2 * 2 ^ s * x ^ (c * s) ≤ n ^ s := by
    calc 2 * 2 ^ s * x ^ (c * s) ≤ 4 ^ s * x ^ (c * s) :=
          Nat.mul_le_mul_right _ (two_mul_two_pow_le hs)
      _ = (4 * x ^ c) ^ s := by rw [mul_pow, ← pow_mul]
      _ ≤ n ^ s := Nat.pow_le_pow_left hn s
  have h6 : n ^ (2 * s + K) ≤ n ^ (c * s) := Nat.pow_le_pow_right hn1 (by omega)
  have hpos : 0 < (2 * s) ^ (c * s) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 * 2 ^ s * (b * r).choose s * (c * b).choose K * (K * r).choose (c * s) *
        (2 * s) ^ (c * s)
      ≤ 2 * 2 ^ s * n ^ s * n ^ K * (c * s * r) ^ (c * s) * (2 * s) ^ (c * s) := by
        gcongr
    _ = n ^ s * n ^ K * (2 * 2 ^ s * x ^ (c * s)) := by
        rw [show x = c * s * r * (2 * s) by rw [hxdef]; ring, mul_pow]
        ring
    _ ≤ n ^ s * n ^ K * n ^ s := Nat.mul_le_mul_left _ h5
    _ = n ^ (2 * s + K) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ n ^ (c * s) := h6
    _ = (n ^ s) ^ c := by rw [← pow_mul, mul_comm]
    _ ≤ ((b * r).choose s * (2 * s) ^ s) ^ c := Nat.pow_le_pow_left h4 c
    _ = ((b * r).choose s) ^ c * (2 * s) ^ (c * s) := by
        rw [mul_pow, ← pow_mul, mul_comm s c]

/-! ### The union bound -/

/-- The permutations for which some nonempty set of at most `A` bits has at most `K |S|`
checks. -/
def badL (K : ℕ → ℕ) (A : ℕ) : Finset (Fin c → Perm (Fin b × Fin r)) :=
  (range A).biUnion fun w => (powersetCard (w + 1) univ).biUnion fun S => badExp (K #S) S

theorem mem_badL {K : ℕ → ℕ} {A : ℕ} {σ : Fin c → Perm (Fin b × Fin r)}
    {S : Finset (Fin b × Fin r)} (hS : S.Nonempty) (hSA : #S ≤ A)
    (hle : #(FlipDecoder.nbhd (checkMatrix σ) S) ≤ K #S) : σ ∈ badL K A := by
  have hS1 : 1 ≤ #S := Finset.card_pos.2 hS
  refine mem_biUnion.2 ⟨#S - 1, mem_range.2 (by omega), mem_biUnion.2 ⟨S,
    mem_powersetCard.2 ⟨subset_univ _, by omega⟩, ?_⟩⟩
  exact mem_filter.2 ⟨mem_univ _, hle⟩

/-- **The union bound for bits, from a per-size estimate**: if for each size `w ≤ A` the
estimate `2 · 2^w C(n, w) C(c b, K w) C(K w · r, c w) ≤ C(n, w)^c` holds, fewer than half of all
permutation tuples are bad. -/
theorem two_mul_card_badL_lt_of {A : ℕ} (K : ℕ → ℕ)
    (hest : ∀ w, 1 ≤ w → w ≤ A → w ≤ b * r ∧ K w ≤ c * b ∧
      2 * 2 ^ w * (b * r).choose w * (c * b).choose (K w) * (K w * r).choose (c * w) ≤
        ((b * r).choose w) ^ c) :
    2 * #(badL (b := b) (r := r) (c := c) K A) < ((b * r)!) ^ c := by
  classical
  set M := ((b * r)!) ^ c
  calc 2 * #(badL (b := b) (r := r) (c := c) K A)
      ≤ 2 * ∑ w ∈ range A, #((powersetCard (w + 1) univ).biUnion fun S =>
          badExp (c := c) (K #S) S) := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ w ∈ range A, 2 * ∑ S ∈ powersetCard (w + 1) (univ : Finset (Fin b × Fin r)),
          #(badExp (c := c) (K #S) S) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun w _ => Nat.mul_le_mul_left _ card_biUnion_le
    _ < M := by
      refine sum_lt_of_two_pow_mul_le (X := fun w => 2 * ∑ S ∈ powersetCard w
        (univ : Finset (Fin b × Fin r)), #(badExp (c := c) (K #S) S)) (by positivity)
        fun w hw1 hwA => ?_
      obtain ⟨hwn, hKw, hw⟩ := hest w hw1 hwA
      have hC : 0 < (b * r).choose w := Nat.choose_pos hwn
      have hCc : 0 < ((b * r).choose w) ^ c := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hCc
      calc 2 ^ w * (2 * ∑ S ∈ powersetCard w (univ : Finset (Fin b × Fin r)),
              #(badExp (c := c) (K #S) S)) * ((b * r).choose w) ^ c
          = ∑ S ∈ powersetCard w (univ : Finset (Fin b × Fin r)),
              2 * 2 ^ w * (#(badExp (c := c) (K #S) S) * ((b * r).choose #S) ^ c) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(mem_powersetCard.1 hS).2]
            ring
        _ ≤ ∑ _S ∈ powersetCard w (univ : Finset (Fin b × Fin r)),
              2 * 2 ^ w * ((c * b).choose (K w) * (K w * r).choose (c * w) * M) := by
            refine Finset.sum_le_sum fun S hS => Nat.mul_le_mul_left _ ?_
            have hSw := (mem_powersetCard.1 hS).2
            have := card_badExp_mul_le (c := c) (K := K #S) (hSw ▸ hKw) S
            rw [hSw] at this ⊢
            exact this
        _ = (2 * 2 ^ w * (b * r).choose w * (c * b).choose (K w) *
              (K w * r).choose (c * w)) * M := by
            rw [Finset.sum_const, card_powersetCard, Finset.card_univ, card_points, smul_eq_mul]
            ring
        _ ≤ ((b * r).choose w) ^ c * M := Nat.mul_le_mul_right _ hw
        _ = M * ((b * r).choose w) ^ c := mul_comm _ _

/-- **The union bound for bits**: under `K s + 2 s ≤ c s`, `c ≤ r` and `4 (2 c A² r)^c ≤ n`,
fewer than half of all permutation tuples are bad. -/
theorem two_mul_card_badL_lt {A : ℕ} (K : ℕ → ℕ) (hc : c ≤ r) (hK : ∀ s, K s + 2 * s ≤ c * s)
    (hA : 4 * (2 * c * A ^ 2 * r) ^ c ≤ b * r) :
    2 * #(badL (b := b) (r := r) (c := c) K A) < ((b * r)!) ^ c := by
  have hc2 : 2 ≤ c := by have := hK 1; omega
  have hr : 0 < r := by omega
  refine two_mul_card_badL_lt_of K fun w hw1 hwA => ?_
  have hw : 4 * (2 * c * w ^ 2 * r) ^ c ≤ b * r :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwA 2))) c)) hA
  have hwb : w ≤ b := by
    have hsq : w ≤ w ^ 2 := Nat.le_self_pow (by norm_num) w
    have h2 : 2 * c * w ^ 2 * r ≤ (2 * c * w ^ 2 * r) ^ c :=
      Nat.le_self_pow (by omega) _
    have h4 : 2 * c * w ^ 2 * r ≤ b * r := by omega
    have h5 : 2 * c * w ^ 2 ≤ b := Nat.le_of_mul_le_mul_right h4 hr
    have : w ≤ 2 * c * w ^ 2 := by nlinarith
    omega
  have hKw : K w ≤ c * b := by
    have := hK w
    have : c * w ≤ c * b := Nat.mul_le_mul_left c hwb
    omega
  exact ⟨hwb.trans (Nat.le_mul_of_pos_right b hr), hKw,
    two_pow_mul_expansion_le hw1 hc (hK w) hw⟩

theorem card_tuples : Fintype.card (Fin c → Perm (Fin b × Fin r)) = ((b * r)!) ^ c := by
  simp [Fintype.card_perm]

/-- **Gallager's ensemble expands for some choice of permutations.** If `K s + 2 s ≤ c s` for
every `s`, `c ≤ r` and `4 (2 c A² r)^c ≤ n = b r`, there are permutations for which every
nonempty set of at most `A` bits has more than `K |S|` checks. -/
theorem exists_expanding {A : ℕ} (K : ℕ → ℕ) (hc : c ≤ r) (hK : ∀ s, K s + 2 * s ≤ c * s)
    (hA : 4 * (2 * c * A ^ 2 * r) ^ c ≤ b * r) :
    ∃ σ : Fin c → Perm (Fin b × Fin r), ∀ S : Finset (Fin b × Fin r), S.Nonempty → #S ≤ A →
      K #S < #(FlipDecoder.nbhd (checkMatrix σ) S) := by
  have h := two_mul_card_badL_lt K hc hK hA
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := badL (b := b) (r := r) (c := c) K A) (t := univ)
    (by rw [Finset.card_univ, card_tuples]; omega)
  exact ⟨σ, fun S hS hSA => by
    by_contra hle
    exact hσ (mem_badL hS hSA (not_lt.1 hle))⟩

/-! ### Expansion of the checks -/

/-- The ratio estimate `C(n - x, m) nˣ ≤ C(n, m) (n - m)ˣ`, i.e. a random `(n - m)`-set
contains a fixed `x`-set with probability at most `((n - m)/n)ˣ`. -/
theorem choose_sub_mul_pow_le (n m : ℕ) {x : ℕ} (hx : x ≤ n) :
    (n - x).choose m * n ^ x ≤ n.choose m * (n - m) ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have ih := ih (by omega)
    obtain ⟨N, hN⟩ : ∃ N, n - x = N + 1 := ⟨n - x - 1, by omega⟩
    have hstep : (n - (x + 1)).choose m * n ≤ (n - x).choose m * (n - m) := by
      rw [show n - (x + 1) = N by omega, hN]
      have hid := Nat.choose_mul_succ_eq N m
      rcases le_or_gt m (N + 1) with hm | hm
      · have hpos : 0 < N + 1 := Nat.succ_pos N
        refine Nat.le_of_mul_le_mul_right ?_ hpos
        calc N.choose m * n * (N + 1) = (N + 1).choose m * (N + 1 - m) * n := by
              rw [mul_right_comm, hid]
          _ ≤ (N + 1).choose m * (n - m) * (N + 1) := by
              rw [mul_assoc, mul_assoc]
              refine Nat.mul_le_mul_left _ ?_
              have hNn : N + 1 ≤ n := by omega
              have h1 : (N + 1 - m) * n + m * n = (N + 1) * n := by
                rw [← add_mul, Nat.sub_add_cancel hm]
              have h2 : (n - m) * (N + 1) + m * (N + 1) = n * (N + 1) := by
                rw [← add_mul, Nat.sub_add_cancel (hm.trans hNn)]
              have h3 : m * (N + 1) ≤ m * n := Nat.mul_le_mul_left m hNn
              nlinarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : N < m)]
        simp
    calc (n - (x + 1)).choose m * n ^ (x + 1) = (n - (x + 1)).choose m * n * n ^ x := by
          rw [pow_succ]; ring
      _ ≤ (n - x).choose m * (n - m) * n ^ x := Nat.mul_le_mul_right _ hstep
      _ = (n - x).choose m * n ^ x * (n - m) := by ring
      _ ≤ n.choose m * (n - m) ^ x * (n - m) := Nat.mul_le_mul_right _ ih
      _ = n.choose m * (n - m) ^ (x + 1) := by rw [pow_succ]; ring

section Superset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **A random image of `Λ` contains `X` with probability at most `(#Λ / n)^{#X}`.** -/
theorem card_subset_map_mul_pow_le (Λ X : Finset α) :
    #(univ.filter fun τ : Perm α => X ⊆ Λ.map τ.toEmbedding) * (Fintype.card α) ^ #X ≤
      (#Λ) ^ #X * (Fintype.card α)! := by
  set n := Fintype.card α
  have hset : (univ.filter fun τ : Perm α => X ⊆ Λ.map τ.toEmbedding) =
      univ.filter fun τ : Perm α => Λᶜ.map τ.toEmbedding ⊆ Xᶜ := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, subset_iff, mem_map_equiv, mem_compl]
    constructor
    · intro h p hp hpX
      exact hp (by simpa using h hpX)
    · intro h p hpX
      by_contra hp
      exact h hp (by simpa using hpX)
  have hcount := card_map_subset_mul_choose Λᶜ Xᶜ
  rw [← hset, card_compl, card_compl] at hcount
  have hΛ : #Λ ≤ n := card_le_univ Λ
  have hX : #X ≤ n := card_le_univ X
  have hratio := choose_sub_mul_pow_le n (n - #Λ) hX
  rw [Nat.sub_sub_self hΛ] at hratio
  have hC : 0 < n.choose (n - #Λ) := Nat.choose_pos (Nat.sub_le _ _)
  refine Nat.le_of_mul_le_mul_right ?_ hC
  calc #(univ.filter fun τ : Perm α => X ⊆ Λ.map τ.toEmbedding) * n ^ #X * n.choose (n - #Λ)
      = (n - #X).choose (n - #Λ) * n ^ #X * n ! := by rw [mul_right_comm, hcount]; ring
    _ ≤ n.choose (n - #Λ) * #Λ ^ #X * n ! := Nat.mul_le_mul_right _ hratio
    _ = #Λ ^ #X * n ! * n.choose (n - #Λ) := by ring

end Superset

/-- The permutations for which the set `T` of checks reads at most `L` bits. -/
def badExpT (L : ℕ) (T : Finset (Fin c × Fin b)) : Finset (Fin c → Perm (Fin b × Fin r)) :=
  univ.filter fun σ => #(FlipDecoder.nbhd (checkMatrix σ)ᵀ T) ≤ L

/-- **The per-set estimate for checks**: `#bad(T) · n^{r t} ≤ C(n, L) · L^{r t} · (n!)^c`. -/
theorem card_badExpT_mul_le {L : ℕ} (hL : L ≤ b * r) (T : Finset (Fin c × Fin b)) :
    #(badExpT (r := r) L T) * (b * r) ^ (#T * r) ≤
      (b * r).choose L * L ^ (#T * r) * ((b * r)!) ^ c := by
  set E : Finset (Fin b × Fin r) → Fin c → Finset (Perm (Fin b × Fin r)) :=
    fun Λ i => univ.filter fun τ => slab T i ⊆ Λ.map τ.toEmbedding
  have hsub : badExpT L T ⊆ (powersetCard L univ).biUnion fun Λ => Fintype.piFinset (E Λ) := by
    intro σ hσ
    simp only [badExpT, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨Λ, hNΛ, -, hΛ⟩ := exists_subsuperset_card_eq (subset_univ _) hσ
      (by simpa using hL)
    refine mem_biUnion.2 ⟨Λ, mem_powersetCard.2 ⟨subset_univ _, hΛ⟩,
      Fintype.mem_piFinset.2 fun i => ?_⟩
    simp only [E, mem_filter, mem_univ, true_and]
    intro p hp
    have hpT : (i, p.1) ∈ T := by
      simp only [slab, mem_product, mem_filter, mem_univ, true_and, and_true] at hp
      exact hp
    have : (σ i).symm p ∈ FlipDecoder.nbhd (checkMatrix σ)ᵀ T :=
      mem_biUnion.2 ⟨(i, p.1), hpT, by simp [FlipDecoder.nbr, checkMatrix]⟩
    exact mem_map_equiv.2 (hNΛ this)
  have hE : ∀ Λ ∈ powersetCard L (univ : Finset (Fin b × Fin r)),
      (∏ i, #(E Λ i)) * (b * r) ^ (#T * r) ≤ L ^ (#T * r) * ((b * r)!) ^ c := by
    intro Λ hΛ
    have hΛL := (mem_powersetCard.1 hΛ).2
    have h1 : ∀ i, #(E Λ i) * (b * r) ^ (#(univ.filter fun j => (i, j) ∈ T) * r) ≤
        L ^ (#(univ.filter fun j => (i, j) ∈ T) * r) * (b * r)! := by
      intro i
      have := card_subset_map_mul_pow_le Λ (slab (r := r) T i)
      rwa [card_slab, card_points, hΛL] at this
    have hsum : ∑ i, #(univ.filter fun j => (i, j) ∈ T) * r = #T * r := by
      rw [← sum_mul, sum_card_row]
    calc (∏ i, #(E Λ i)) * (b * r) ^ (#T * r)
        = ∏ i, (#(E Λ i) * (b * r) ^ (#(univ.filter fun j => (i, j) ∈ T) * r)) := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, hsum]
      _ ≤ ∏ i, (L ^ (#(univ.filter fun j => (i, j) ∈ T) * r) * (b * r)!) :=
          Finset.prod_le_prod fun i _ => h1 i
      _ = L ^ (#T * r) * ((b * r)!) ^ c := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, hsum, prod_const, Finset.card_univ,
            Fintype.card_fin]
  calc #(badExpT L T) * (b * r) ^ (#T * r)
      ≤ #((powersetCard L univ).biUnion fun Λ => Fintype.piFinset (E Λ)) *
          (b * r) ^ (#T * r) := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ Λ ∈ powersetCard L (univ : Finset (Fin b × Fin r)), ∏ i, #(E Λ i)) *
          (b * r) ^ (#T * r) :=
        Nat.mul_le_mul_right _ (card_biUnion_le.trans
          (le_of_eq (sum_congr rfl fun Λ _ => Fintype.card_piFinset _)))
    _ = ∑ Λ ∈ powersetCard L (univ : Finset (Fin b × Fin r)),
          (∏ i, #(E Λ i)) * (b * r) ^ (#T * r) := sum_mul _ _ _
    _ ≤ ∑ _Λ ∈ powersetCard L (univ : Finset (Fin b × Fin r)),
          L ^ (#T * r) * ((b * r)!) ^ c := sum_le_sum hE
    _ = (b * r).choose L * L ^ (#T * r) * ((b * r)!) ^ c := by
        rw [sum_const, card_powersetCard, Finset.card_univ, card_points, smul_eq_mul, mul_assoc]

/-- The per-size estimate for checks: `2 · 2^t C(c b, t) C(n, L) L^{r t} ≤ n^{r t}`. -/
theorem two_pow_mul_expansionT_le {t L : ℕ} (ht : 0 < t) (hc : c ≤ r) (hL : L + 2 * t ≤ t * r)
    (hn : 4 * L ^ r ≤ b * r) :
    2 * 2 ^ t * (c * b).choose t * (b * r).choose L * L ^ (t * r) ≤ (b * r) ^ (t * r) := by
  set n := b * r
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hL; omega
    · exact h
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp [Nat.choose_eq_zero_of_lt ht]
  have hn1 : 1 ≤ n := Nat.mul_pos hb hr
  have hcb : c * b ≤ n := (Nat.mul_le_mul_right b hc).trans (le_of_eq (mul_comm r b))
  have h1 : (c * b).choose t ≤ n ^ t :=
    (choose_le_pow' _ _).trans (Nat.pow_le_pow_left hcb t)
  have h2 : (b * r).choose L ≤ n ^ L := choose_le_pow' _ _
  have h3 : 2 * 2 ^ t * L ^ (t * r) ≤ n ^ t := by
    calc 2 * 2 ^ t * L ^ (t * r) ≤ 4 ^ t * L ^ (t * r) :=
          Nat.mul_le_mul_right _ (two_mul_two_pow_le ht)
      _ = (4 * L ^ r) ^ t := by rw [mul_pow, ← pow_mul, mul_comm t r]
      _ ≤ n ^ t := Nat.pow_le_pow_left hn t
  calc 2 * 2 ^ t * (c * b).choose t * (b * r).choose L * L ^ (t * r)
      ≤ 2 * 2 ^ t * n ^ t * n ^ L * L ^ (t * r) := by gcongr
    _ = n ^ t * n ^ L * (2 * 2 ^ t * L ^ (t * r)) := by ring
    _ ≤ n ^ t * n ^ L * n ^ t := Nat.mul_le_mul_left _ h3
    _ = n ^ (2 * t + L) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ n ^ (t * r) := Nat.pow_le_pow_right hn1 (by omega)

/-- The permutations for which some nonempty set of at most `A` checks reads at most
`L |T|` bits. -/
def badR (L : ℕ → ℕ) (A : ℕ) : Finset (Fin c → Perm (Fin b × Fin r)) :=
  (range A).biUnion fun w => (powersetCard (w + 1) univ).biUnion fun T => badExpT (L #T) T

theorem mem_badR {L : ℕ → ℕ} {A : ℕ} {σ : Fin c → Perm (Fin b × Fin r)}
    {T : Finset (Fin c × Fin b)} (hT : T.Nonempty) (hTA : #T ≤ A)
    (hle : #(FlipDecoder.nbhd (checkMatrix σ)ᵀ T) ≤ L #T) : σ ∈ badR L A := by
  have hT1 : 1 ≤ #T := Finset.card_pos.2 hT
  refine mem_biUnion.2 ⟨#T - 1, mem_range.2 (by omega), mem_biUnion.2 ⟨T,
    mem_powersetCard.2 ⟨subset_univ _, by omega⟩, ?_⟩⟩
  exact mem_filter.2 ⟨mem_univ _, hle⟩

/-- **The union bound for checks, from a per-size estimate**: if for each size `w ≤ A` the
estimate `2 · 2^w C(c b, w) C(n, L w) (L w)^{w r} ≤ n^{w r}` holds, fewer than half of all
permutation tuples are bad. -/
theorem two_mul_card_badR_lt_of {A : ℕ} (L : ℕ → ℕ)
    (hest : ∀ w, 1 ≤ w → w ≤ A → 0 < b * r ∧ L w ≤ b * r ∧
      2 * 2 ^ w * (c * b).choose w * (b * r).choose (L w) * L w ^ (w * r) ≤
        (b * r) ^ (w * r)) :
    2 * #(badR (b := b) (c := c) (r := r) L A) < ((b * r)!) ^ c := by
  classical
  set M := ((b * r)!) ^ c
  calc 2 * #(badR (b := b) (c := c) (r := r) L A)
      ≤ 2 * ∑ w ∈ range A, #((powersetCard (w + 1) univ).biUnion fun T =>
          badExpT (r := r) (L #T) T) := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ w ∈ range A, 2 * ∑ T ∈ powersetCard (w + 1) (univ : Finset (Fin c × Fin b)),
          #(badExpT (r := r) (L #T) T) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun w _ => Nat.mul_le_mul_left _ card_biUnion_le
    _ < M := by
      refine sum_lt_of_two_pow_mul_le (X := fun w => 2 * ∑ T ∈ powersetCard w
        (univ : Finset (Fin c × Fin b)), #(badExpT (r := r) (L #T) T)) (by positivity)
        fun w hw1 hwA => ?_
      obtain ⟨hn, hLn, hw⟩ := hest w hw1 hwA
      have hpos : 0 < (b * r) ^ (w * r) := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 2 ^ w * (2 * ∑ T ∈ powersetCard w (univ : Finset (Fin c × Fin b)),
              #(badExpT (r := r) (L #T) T)) * (b * r) ^ (w * r)
          = ∑ T ∈ powersetCard w (univ : Finset (Fin c × Fin b)),
              2 * 2 ^ w * (#(badExpT (r := r) (L #T) T) * (b * r) ^ (#T * r)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [(mem_powersetCard.1 hT).2]
            ring
        _ ≤ ∑ _T ∈ powersetCard w (univ : Finset (Fin c × Fin b)),
              2 * 2 ^ w * ((b * r).choose (L w) * L w ^ (w * r) * M) := by
            refine Finset.sum_le_sum fun T hT => Nat.mul_le_mul_left _ ?_
            have hTw := (mem_powersetCard.1 hT).2
            have := card_badExpT_mul_le (r := r) (L := L #T) (hTw ▸ hLn) T
            rw [hTw] at this ⊢
            exact this
        _ = (2 * 2 ^ w * (c * b).choose w * (b * r).choose (L w) * L w ^ (w * r)) * M := by
            rw [Finset.sum_const, card_powersetCard, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
            ring
        _ ≤ (b * r) ^ (w * r) * M := Nat.mul_le_mul_right _ hw
        _ = M * (b * r) ^ (w * r) := mul_comm _ _

/-- **The union bound for checks**: under `L t + 2 t ≤ t r`, `c ≤ r` and `4 (r A)^r ≤ n`, fewer
than half of all permutation tuples are bad. -/
theorem two_mul_card_badR_lt {A : ℕ} (L : ℕ → ℕ) (hc : c ≤ r) (hL : ∀ t, L t + 2 * t ≤ t * r)
    (hA : 4 * (r * A) ^ r ≤ b * r) :
    2 * #(badR (b := b) (c := c) (r := r) L A) < ((b * r)!) ^ c := by
  have h2r : 2 ≤ r := by have := hL 1; omega
  have hr : 0 < r := by omega
  refine two_mul_card_badR_lt_of L fun w hw1 hwA => ?_
  have hLw : L w ≤ r * A := by
    have := hL w
    have : w * r ≤ r * A := by rw [mul_comm]; exact Nat.mul_le_mul_left r hwA
    omega
  have hw : 4 * L w ^ r ≤ b * r :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLw r)) hA
  have hrA : r * A ≤ (r * A) ^ r := Nat.le_self_pow (by omega) _
  have hb : 0 < b := by
    by_contra hb
    have hb0 : b = 0 := by omega
    have : 1 ≤ r * A := Nat.mul_pos hr (by omega)
    rw [hb0] at hA
    omega
  exact ⟨Nat.mul_pos hb hr, by omega, two_pow_mul_expansionT_le hw1 hc (hL w) hw⟩

/-- **Gallager's ensemble expands on the checks for some choice of permutations.** -/
theorem exists_expandingT {A : ℕ} (L : ℕ → ℕ) (hc : c ≤ r) (hL : ∀ t, L t + 2 * t ≤ t * r)
    (hA : 4 * (r * A) ^ r ≤ b * r) :
    ∃ σ : Fin c → Perm (Fin b × Fin r), ∀ T : Finset (Fin c × Fin b), T.Nonempty → #T ≤ A →
      L #T < #(FlipDecoder.nbhd (checkMatrix σ)ᵀ T) := by
  have h := two_mul_card_badR_lt (c := c) L hc hL hA
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := badR (b := b) (c := c) (r := r) L A) (t := univ)
    (by rw [Finset.card_univ, card_tuples]; omega)
  exact ⟨σ, fun T hT hTA => by
    by_contra hle
    exact hσ (mem_badR hT hTA (not_lt.1 hle))⟩

/-- **Two-sided expansion**: one choice of permutations makes both the small sets of bits and
the small sets of checks expand. -/
theorem exists_expanding_both {A B : ℕ} (K L : ℕ → ℕ) (hc : c ≤ r)
    (hK : ∀ s, K s + 2 * s ≤ c * s) (hL : ∀ t, L t + 2 * t ≤ t * r)
    (hA : 4 * (2 * c * A ^ 2 * r) ^ c ≤ b * r) (hB : 4 * (r * B) ^ r ≤ b * r) :
    ∃ σ : Fin c → Perm (Fin b × Fin r),
      (∀ S : Finset (Fin b × Fin r), S.Nonempty → #S ≤ A →
        K #S < #(FlipDecoder.nbhd (checkMatrix σ) S)) ∧
      ∀ T : Finset (Fin c × Fin b), T.Nonempty → #T ≤ B →
        L #T < #(FlipDecoder.nbhd (checkMatrix σ)ᵀ T) := by
  have h1 := two_mul_card_badL_lt K hc hK hA
  have h2 := two_mul_card_badR_lt (c := c) L hc hL hB
  have hU := card_union_le (badL (b := b) (r := r) (c := c) K A)
    (badR (b := b) (c := c) (r := r) L B)
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := badL (b := b) (r := r) (c := c) K A ∪ badR (b := b) (c := c) (r := r) L B) (t := univ)
    (by rw [Finset.card_univ, card_tuples]; omega)
  refine ⟨σ, fun S hS hSA => ?_, fun T hT hTB => ?_⟩
  · by_contra hle
    exact hσ (mem_union_left _ (mem_badL hS hSA (not_lt.1 hle)))
  · by_contra hle
    exact hσ (mem_union_right _ (mem_badR hT hTB (not_lt.1 hle)))

/-! ### Flip-decodable Gallager codes -/

theorem card_nbr_checkMatrix (σ : Fin c → Perm (Fin b × Fin r)) (q : Fin b × Fin r) :
    #(FlipDecoder.nbr (checkMatrix σ) q) = c :=
  hammingNorm_col σ q

/-- **Flip-decodable Gallager codes exist.** For `8 ≤ c ≤ r` and `4 (2 c A² r)^c ≤ n = b r`,
some Gallager code (row weight `r`, column weight `c`, dimension at least `n - c b`) is an
`(A, c)`-expander. Its distance is greater than `A`, and the Sipser–Spielman flip decoder
corrects every error of weight at most `A / 2` (`FlipDecoder.flip_decodes`). -/
theorem exists_flipDecodable {A : ℕ} (hc8 : 8 ≤ c) (hc : c ≤ r)
    (hA : 4 * (2 * c * A ^ 2 * r) ^ c ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ ij, hammingNorm (H ij) = r) ∧ (∀ q, #(FlipDecoder.nbr H q) = c) ∧
      b * r ≤ Module.finrank F2 (LinearMap.ker H.mulVecLin) + c * b ∧
      FlipDecoder.Expands H c A ∧
      (∀ x, x ≠ 0 → H *ᵥ x = 0 → A < hammingNorm x) ∧
      ∀ e : Fin b × Fin r → F2, 2 * hammingNorm e ≤ A →
        (∃ s, Relation.ReflTransGen (FlipDecoder.Step H) (H *ᵥ e, 0) s ∧
          FlipDecoder.Terminal H s) ∧
        ∀ s, Relation.ReflTransGen (FlipDecoder.Step H) (H *ᵥ e, 0) s →
          FlipDecoder.Terminal H s → s.2 = e := by
  have hK : ∀ s, 3 * (c * s) / 4 + 2 * s ≤ c * s := by
    intro s
    have : 8 * s ≤ c * s := Nat.mul_le_mul_right s hc8
    omega
  obtain ⟨σ, hσ⟩ := exists_expanding (fun s => 3 * (c * s) / 4) hc hK hA
  have hexp : FlipDecoder.Expands (checkMatrix σ) c A := by
    intro S hS hSA
    have := hσ S hS hSA
    omega
  have hdeg : ∀ q, #(FlipDecoder.nbr (checkMatrix σ) q) ≤ c :=
    fun q => (card_nbr_checkMatrix σ q).le
  exact ⟨checkMatrix σ, hammingNorm_row σ, card_nbr_checkMatrix σ, finrank_ker_add σ, hexp,
    fun x hx hHx => FlipDecoder.lt_hammingNorm_of_mulVec_eq_zero hdeg hexp hx hHx,
    fun e he => FlipDecoder.flip_decodes hdeg hexp he⟩

end Gallager
