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

`exists_expanding`: **if `K s + 2 s ≤ c s` for all `s`, `c ≤ r`, and `2 (2 c A² r)^c ≤ n`, there
are permutations for which every nonempty set `S` of at most `A` bits has more than `K |S|`
checks.**

The proof is a union bound. If `S` has at most `K` checks, they lie in a set `M` of exactly `K`
checks, and every layer `σᵢ` maps `S` into the `|Mᵢ| r` bits of the blocks of `Mᵢ`. Since all
images of `S` are equally likely (`card_filter_map_mul_choose`), this has probability
`C(|Mᵢ| r, s) / C(n, s)` in layer `i`. Vandermonde's inequality
`∏ C(aᵢ, s) ≤ C(∑ aᵢ, c s)` (`prod_choose_le`) bounds the product over layers by
`C(K r, c s) / C(n, s)^c`, and there are `C(c b, K)` choices of `M`
(`card_bad_mul_le`).

With `K s = ⌊3 c s / 4⌋` and `c ≥ 8` this is the expansion of the Sipser–Spielman flip decoder
(`exists_flipDecodable`): **some Gallager code with `c ≥ 8` layers and `2 (2 c A² r)^c ≤ n` has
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

/-- The per-size estimate: `2^s C(n, s) C(c b, K) C(K r, c s) ≤ C(n, s)^c`. -/
theorem two_pow_mul_expansion_le {s K : ℕ} (hc : c ≤ r) (hK : K + 2 * s ≤ c * s)
    (hn : 2 * (2 * c * s ^ 2 * r) ^ c ≤ b * r) :
    2 ^ s * (b * r).choose s * (c * b).choose K * (K * r).choose (c * s) ≤
      ((b * r).choose s) ^ c := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : K = 0 := by omega
    subst this
    simp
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
  have h5 : 2 ^ s * x ^ (c * s) ≤ n ^ s := by
    calc 2 ^ s * x ^ (c * s) = (2 * x ^ c) ^ s := by rw [mul_pow, ← pow_mul]
      _ ≤ n ^ s := Nat.pow_le_pow_left hn s
  have h6 : n ^ (2 * s + K) ≤ n ^ (c * s) := Nat.pow_le_pow_right hn1 (by omega)
  have hpos : 0 < (2 * s) ^ (c * s) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ s * (b * r).choose s * (c * b).choose K * (K * r).choose (c * s) * (2 * s) ^ (c * s)
      ≤ 2 ^ s * n ^ s * n ^ K * (c * s * r) ^ (c * s) * (2 * s) ^ (c * s) := by
        gcongr
    _ = n ^ s * n ^ K * (2 ^ s * x ^ (c * s)) := by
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

/-- **Gallager's ensemble expands for some choice of permutations.** If `K s + 2 s ≤ c s` for
every `s`, `c ≤ r` and `2 (2 c A² r)^c ≤ n = b r`, there are permutations for which every
nonempty set of at most `A` bits has more than `K |S|` checks. -/
theorem exists_expanding {A : ℕ} (K : ℕ → ℕ) (hc : c ≤ r) (hK : ∀ s, K s + 2 * s ≤ c * s)
    (hA : 2 * (2 * c * A ^ 2 * r) ^ c ≤ b * r) :
    ∃ σ : Fin c → Perm (Fin b × Fin r), ∀ S : Finset (Fin b × Fin r), S.Nonempty → #S ≤ A →
      K #S < #(FlipDecoder.nbhd (checkMatrix σ) S) := by
  classical
  have hc2 : 2 ≤ c := by have := hK 1; omega
  have hr : 0 < r := by omega
  set M := ((b * r)!) ^ c
  let bad : Finset (Fin c → Perm (Fin b × Fin r)) :=
    (range A).biUnion fun w => (powersetCard (w + 1) univ).biUnion fun S => badExp (K #S) S
  have hbad : #bad < Fintype.card (Fin c → Perm (Fin b × Fin r)) := by
    have hcard : Fintype.card (Fin c → Perm (Fin b × Fin r)) = M := by
      simp [M, Fintype.card_perm]
    rw [hcard]
    calc #bad ≤ ∑ w ∈ range A, #((powersetCard (w + 1) univ).biUnion fun S =>
          badExp (c := c) (K #S) S) := card_biUnion_le
      _ ≤ ∑ w ∈ range A, ∑ S ∈ powersetCard (w + 1) (univ : Finset (Fin b × Fin r)),
          #(badExp (c := c) (K #S) S) :=
        Finset.sum_le_sum fun w _ => card_biUnion_le
      _ < M := by
        refine sum_lt_of_two_pow_mul_le (X := fun w => ∑ S ∈ powersetCard w
          (univ : Finset (Fin b × Fin r)), #(badExp (c := c) (K #S) S)) (by positivity)
          fun w hw1 hwA => ?_
        have hw : 2 * (2 * c * w ^ 2 * r) ^ c ≤ b * r :=
          le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwA 2))) c)) hA
        have hwb : w ≤ b := by
          have h1 : w ≤ 2 * c * w ^ 2 * r := by
            have : w ≤ w ^ 2 := Nat.le_self_pow (by norm_num) w
            have : 0 < 2 * c * r := by positivity
            nlinarith
          have h2 : 2 * c * w ^ 2 * r ≤ (2 * c * w ^ 2 * r) ^ c :=
            Nat.le_self_pow (by omega) _
          have h3 : 2 * c * w ^ 2 * r = (2 * c * w ^ 2) * r := rfl
          have h4 : 2 * c * w ^ 2 * r ≤ b * r := by omega
          have h5 : 2 * c * w ^ 2 ≤ b := Nat.le_of_mul_le_mul_right (h3 ▸ h4) hr
          have : w ≤ 2 * c * w ^ 2 := by
            have : w ≤ w ^ 2 := Nat.le_self_pow (by norm_num) w
            nlinarith
          omega
        have hC : 0 < (b * r).choose w :=
          Nat.choose_pos (hwb.trans (Nat.le_mul_of_pos_right b hr))
        have hCc : 0 < ((b * r).choose w) ^ c := by positivity
        have hKw : K w ≤ c * b := by
          have := hK w
          have : c * w ≤ c * b := Nat.mul_le_mul_left c hwb
          omega
        refine Nat.le_of_mul_le_mul_right ?_ hCc
        calc 2 ^ w * (∑ S ∈ powersetCard w (univ : Finset (Fin b × Fin r)),
                #(badExp (c := c) (K #S) S)) * ((b * r).choose w) ^ c
            = ∑ S ∈ powersetCard w (univ : Finset (Fin b × Fin r)),
                2 ^ w * (#(badExp (c := c) (K #S) S) * ((b * r).choose #S) ^ c) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun S hS => ?_
              rw [(mem_powersetCard.1 hS).2]
              ring
          _ ≤ ∑ _S ∈ powersetCard w (univ : Finset (Fin b × Fin r)),
                2 ^ w * ((c * b).choose (K w) * (K w * r).choose (c * w) * M) := by
              refine Finset.sum_le_sum fun S hS => Nat.mul_le_mul_left _ ?_
              have hSw := (mem_powersetCard.1 hS).2
              have := card_badExp_mul_le (c := c) (K := K #S) (hSw ▸ hKw) S
              rw [hSw] at this ⊢
              exact this
          _ = (2 ^ w * (b * r).choose w * (c * b).choose (K w) * (K w * r).choose (c * w)) *
                M := by
              rw [Finset.sum_const, card_powersetCard, Finset.card_univ, card_points, smul_eq_mul]
              ring
          _ ≤ ((b * r).choose w) ^ c * M :=
              Nat.mul_le_mul_right _ (two_pow_mul_expansion_le hc (hK w) hw)
          _ = M * ((b * r).choose w) ^ c := mul_comm _ _
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad) (t := univ)
    (by simpa using hbad)
  refine ⟨σ, fun S hS hSA => ?_⟩
  by_contra hle
  push Not at hle
  apply hσ
  have hS1 : 1 ≤ #S := Finset.card_pos.2 hS
  refine mem_biUnion.2 ⟨#S - 1, mem_range.2 (by omega), mem_biUnion.2 ⟨S,
    mem_powersetCard.2 ⟨subset_univ _, by omega⟩, ?_⟩⟩
  exact mem_filter.2 ⟨mem_univ _, hle⟩

/-! ### Flip-decodable Gallager codes -/

theorem card_nbr_checkMatrix (σ : Fin c → Perm (Fin b × Fin r)) (q : Fin b × Fin r) :
    #(FlipDecoder.nbr (checkMatrix σ) q) = c :=
  hammingNorm_col σ q

/-- **Flip-decodable Gallager codes exist.** For `8 ≤ c ≤ r` and `2 (2 c A² r)^c ≤ n = b r`,
some Gallager code (row weight `r`, column weight `c`, dimension at least `n - c b`) is an
`(A, c)`-expander. Its distance is greater than `A`, and the Sipser–Spielman flip decoder
corrects every error of weight at most `A / 2` (`FlipDecoder.flip_decodes`). -/
theorem exists_flipDecodable {A : ℕ} (hc8 : 8 ≤ c) (hc : c ≤ r)
    (hA : 2 * (2 * c * A ^ 2 * r) ^ c ≤ b * r) :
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
