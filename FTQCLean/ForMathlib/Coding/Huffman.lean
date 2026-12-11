/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.NoiselessCoding
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Optimality of Huffman coding

Let `w : Fin m → ℝ` be nonnegative symbol weights (e.g. probabilities). A binary prefix code
with codeword lengths `ℓ : Fin m → ℕ` exists iff Kraft's inequality `∑ᵢ 2^{-ℓᵢ} ≤ 1` holds
(Mathlib's Kraft inequality and `KraftConverse.exists_prefixFree`), so the optimal expected
codeword length is the minimum of `∑ᵢ wᵢ ℓᵢ` over Kraft-feasible `ℓ`.

**Huffman's algorithm** (`Huffman.huff`): repeatedly merge the two smallest weights `a ≤ b`
into one weight `a + b`, paying `a + b`, until one weight remains.

**Theorem** (`Huffman.optimal`; Huffman 1952). The Huffman cost `H(w)` is the optimal
expected length: every Kraft-feasible `ℓ` has `H(w) ≤ ∑ wᵢ ℓᵢ` (`Huffman.le_cost`), and some
Kraft-feasible `ℓ` attains it (`Huffman.exists_cost_eq`). Consequently
`H₂(p) ≤ H(p) < H₂(p) + 1` for a probability vector `p` (`Huffman.entropy_le_H`,
`Huffman.H_lt_entropy_add_one`).

**Proof of the lower bound**, by induction on `m`. Sort the weights increasingly and, by the
rearrangement inequality, the lengths decreasingly. Lowering `ℓ₀` to `ℓ₁` keeps Kraft's
inequality: all other terms are multiples of `2^{-ℓ₁}`, so a Kraft sum below `1` stays below
`1 - 2^{-ℓ₁}` before adding the new term (`Huffman.kraft_lower`). Now the two smallest weights
have equal length `M ≥ 1`; replace them by one symbol of weight `w₀ + w₁` and length `M - 1`.
This keeps the Kraft sum and lowers the cost by exactly `w₀ + w₁`.

## References

* D. A. Huffman, *A method for the construction of minimum-redundancy codes*, Proc. IRE 40
  (1952).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §5.8.
-/

open Finset

namespace Huffman

/-- Huffman's algorithm with fuel `k`: sort, merge the two smallest weights, recurse. -/
noncomputable def huffAux : ℕ → List ℝ → ℝ
  | 0, _ => 0
  | k + 1, l =>
    match l.insertionSort (· ≤ ·) with
    | a :: b :: t => a + b + huffAux k ((a + b) :: t)
    | _ => 0

/-- The total cost of Huffman's algorithm on a list of weights. -/
noncomputable def huff (l : List ℝ) : ℝ := huffAux l.length l

theorem huffAux_perm {l l' : List ℝ} (h : l.Perm l') (k : ℕ) : huffAux k l = huffAux k l' := by
  cases k with
  | zero => rfl
  | succ k =>
    have : l.insertionSort (· ≤ ·) = l'.insertionSort (· ≤ ·) :=
      ((List.perm_insertionSort _ l).trans
        (h.trans (List.perm_insertionSort _ l').symm)).eq_of_sortedLE
          List.sortedLE_insertionSort List.sortedLE_insertionSort
    simp only [huffAux, this]

theorem huff_perm {l l' : List ℝ} (h : l.Perm l') : huff l = huff l' := by
  unfold huff
  rw [h.length_eq]
  exact huffAux_perm h _

theorem huff_sorted {a b : ℝ} {t : List ℝ} (hs : (a :: b :: t).Pairwise (· ≤ ·)) :
    huff (a :: b :: t) = a + b + huff ((a + b) :: t) := by
  simp only [huff, List.length_cons, huffAux, hs.insertionSort_eq]

theorem huff_nil : huff [] = 0 := rfl

theorem huff_single (a : ℝ) : huff [a] = 0 := by
  simp [huff, huffAux, List.insertionSort]

/-- The Huffman cost of a weight vector. -/
noncomputable def H {m : ℕ} (w : Fin m → ℝ) : ℝ := huff (List.ofFn w)

/-- The Kraft sum `∑ᵢ 2^{-ℓᵢ}`. -/
noncomputable def kraft {m : ℕ} (ℓ : Fin m → ℕ) : ℝ := ∑ i, (1 / 2 : ℝ) ^ ℓ i

/-- The expected codeword length `∑ᵢ wᵢ ℓᵢ`. -/
noncomputable def cost {m : ℕ} (w : Fin m → ℝ) (ℓ : Fin m → ℕ) : ℝ := ∑ i, w i * ℓ i

variable {n m : ℕ}

theorem H_comp {w : Fin m → ℝ} (σ : Equiv.Perm (Fin m)) : H (w ∘ σ) = H w :=
  huff_perm (σ.ofFn_comp_perm w)

theorem kraft_comp (ℓ : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) : kraft (ℓ ∘ σ) = kraft ℓ :=
  Equiv.sum_comp σ (fun i => (1 / 2 : ℝ) ^ ℓ i)

theorem cost_comp (w : Fin m → ℝ) (ℓ : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    cost (w ∘ σ) (ℓ ∘ σ) = cost w ℓ :=
  Equiv.sum_comp σ (fun i => w i * ℓ i)

theorem cost_nonneg {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (ℓ : Fin m → ℕ) : 0 ≤ cost w ℓ :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)

/-- The merged weight vector: `w₀ + w₁` followed by `w₂, w₃, …`. -/
def merge (w : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (w 0 + w 1) fun k => w k.succ.succ

theorem H_sorted {w : Fin (n + 2) → ℝ} (hw : Monotone w) : H w = w 0 + w 1 + H (merge w) := by
  have hl : List.ofFn w = w 0 :: w 1 :: List.ofFn fun k : Fin n => w k.succ.succ := by
    simp [List.ofFn_succ]
  have hs : (List.ofFn w).Pairwise (· ≤ ·) := hw.sortedLE_ofFn.pairwise
  rw [hl] at hs
  have hm : List.ofFn (merge w) = (w 0 + w 1) :: List.ofFn fun k : Fin n => w k.succ.succ := by
    simp [merge, List.ofFn_succ]
  unfold H
  rw [hl, huff_sorted hs, hm]

theorem H_short {w : Fin m → ℝ} (hm : m ≤ 1) : H w = 0 := by
  unfold H
  match m, hm with
  | 0, _ => simp [huff_nil]
  | 1, _ => simp [huff_single]

/-- **Lowering the longest codeword** (the divisibility argument): if `ℓ₀ ≥ ℓ₁` and every
`ℓ_k` (`k ≥ 1`) is at most `ℓ₁`, then `2^{-ℓ₁} + ∑_{k ≥ 1} 2^{-ℓ_k} ≤ 1` follows from
`2^{-ℓ₀} + ∑_{k ≥ 1} 2^{-ℓ_k} ≤ 1`. -/
theorem kraft_lower (ℓ₀ K : ℕ) (r : Fin n → ℕ) (hr : ∀ k, r k ≤ K)
    (h : (1 / 2 : ℝ) ^ ℓ₀ + ∑ k, (1 / 2 : ℝ) ^ r k ≤ 1) :
    (1 / 2 : ℝ) ^ K + ∑ k, (1 / 2 : ℝ) ^ r k ≤ 1 := by
  set N : ℕ := ∑ k, 2 ^ (K - r k)
  have hN : (∑ k, (1 / 2 : ℝ) ^ r k) * 2 ^ K = N := by
    rw [sum_mul]
    push_cast [N]
    refine sum_congr rfl fun k _ => ?_
    have : (2 : ℝ) ^ K = 2 ^ (K - r k) * 2 ^ r k := by
      rw [← pow_add, Nat.sub_add_cancel (hr k)]
    rw [this, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ (K - r k)), mul_assoc, ← mul_pow]
    norm_num
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have hpos : (0 : ℝ) < (1 / 2) ^ ℓ₀ * 2 ^ K := by positivity
  have hlt : (N : ℝ) < 2 ^ K := by
    have := mul_le_mul_of_nonneg_right h h2K.le
    rw [add_mul, hN, one_mul] at this
    linarith
  have hlt' : N < 2 ^ K := by exact_mod_cast hlt
  have hle : (N : ℝ) + 1 ≤ 2 ^ K := by exact_mod_cast hlt'
  have : ((1 / 2 : ℝ) ^ K + ∑ k, (1 / 2 : ℝ) ^ r k) * 2 ^ K ≤ 1 * 2 ^ K := by
    rw [add_mul, hN, one_mul, ← mul_pow]
    norm_num
    linarith
  exact le_of_mul_le_mul_right this h2K

theorem kraft_succ (ℓ : Fin (n + 1) → ℕ) :
    kraft ℓ = (1 / 2 : ℝ) ^ ℓ 0 + ∑ k : Fin n, (1 / 2 : ℝ) ^ ℓ k.succ := by
  simp [kraft, Fin.sum_univ_succ]

theorem cost_succ (w : Fin (n + 1) → ℝ) (ℓ : Fin (n + 1) → ℕ) :
    cost w ℓ = w 0 * ℓ 0 + ∑ k : Fin n, w k.succ * ℓ k.succ := by
  simp [cost, Fin.sum_univ_succ]

/-- **The merge step**: for increasing nonnegative weights and decreasing Kraft-feasible
lengths, there is a Kraft-feasible code for `merge w` cheaper by at least `w₀ + w₁`. -/
theorem merge_step {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) {ℓ : Fin (n + 2) → ℕ}
    (hℓ : Antitone ℓ) (hk : kraft ℓ ≤ 1) :
    ∃ ℓ' : Fin (n + 1) → ℕ, kraft ℓ' ≤ 1 ∧ cost (merge w) ℓ' + (w 0 + w 1) ≤ cost w ℓ := by
  set M := ℓ 1
  have h01 : ℓ 1 ≤ ℓ 0 := hℓ (Fin.zero_le 1)
  have hrest : ∀ k : Fin n, ℓ k.succ.succ ≤ M := fun k => hℓ (by
    rw [Fin.le_def]; simp)
  rw [kraft_succ, Fin.sum_univ_succ] at hk
  simp only [Fin.succ_zero_eq_one] at hk
  -- `M ≥ 1`
  have hM : 1 ≤ M := by
    by_contra h0
    push Not at h0
    have hM0 : M = 0 := by omega
    have : (0 : ℝ) < (1 / 2) ^ ℓ 0 := by positivity
    have : (0 : ℝ) ≤ ∑ k : Fin n, (1 / 2 : ℝ) ^ ℓ k.succ.succ := sum_nonneg fun _ _ => by
      positivity
    have : (1 / 2 : ℝ) ^ M = 1 := by rw [hM0]; simp
    simp only [M] at this
    linarith
  -- the Kraft sum with `ℓ₀` lowered to `M`
  have hk' : (1 / 2 : ℝ) ^ M + ((1 / 2 : ℝ) ^ M + ∑ k : Fin n, (1 / 2 : ℝ) ^ ℓ k.succ.succ) ≤ 1 :=
    by
    have := kraft_lower (ℓ 0) M (fun k : Fin (n + 1) => ℓ k.succ) (fun k => hℓ (by
      rw [Fin.le_def]; simp)) (by rw [Fin.sum_univ_succ]; simpa using hk)
    rw [Fin.sum_univ_succ] at this
    simpa using this
  refine ⟨Fin.cons (M - 1) fun k => ℓ k.succ.succ, ?_, ?_⟩
  · rw [kraft_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : (1 / 2 : ℝ) ^ (M - 1) = 2 * (1 / 2) ^ M := by
      conv_rhs => rw [← Nat.sub_add_cancel hM]
      rw [pow_succ]; ring
    rw [this]; linarith
  · rw [cost_succ, cost_succ, Fin.sum_univ_succ]
    simp only [merge, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
    have hc : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub hM]; simp
    rw [hc]
    have : w 0 * M ≤ w 0 * ℓ 0 := mul_le_mul_of_nonneg_left (by exact_mod_cast h01) (hw0 0)
    nlinarith

/-- The lower bound for increasing weights, given the bound for one weight fewer. -/
theorem le_cost_sorted {w : Fin (n + 2) → ℝ} (hws : Monotone w) (hws0 : ∀ i, 0 ≤ w i)
    (ih : ∀ w' : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w' i) → ∀ ℓ' : Fin (n + 1) → ℕ, kraft ℓ' ≤ 1 →
      H w' ≤ cost w' ℓ')
    (ℓ : Fin (n + 2) → ℕ) (hk : kraft ℓ ≤ 1) : H w ≤ cost w ℓ := by
  -- sort the lengths decreasingly
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (n + 2)), Antitone (ℓ ∘ σ) :=
    ⟨_, monotone_toDual_comp_iff.mp (Tuple.monotone_sort (fun i => OrderDual.toDual (ℓ i)))⟩
  have hkσ : kraft (ℓ ∘ σ) ≤ 1 := by rw [kraft_comp]; exact hk
  -- rearrangement: pairing decreasing lengths with increasing weights is cheaper
  have hre : cost w (ℓ ∘ σ) ≤ cost w ℓ := by
    have hav : Antivary w (fun i => ((ℓ ∘ σ) i : ℝ)) :=
      hws.antivary fun i j hij => Nat.cast_le.mpr (hσ hij)
    have := hav.sum_smul_le_sum_smul_comp_perm (σ := σ.symm)
    simp only [smul_eq_mul, Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this
  obtain ⟨ℓ', hk', hc'⟩ := merge_step hws0 hσ hkσ
  have hm0 : ∀ i, 0 ≤ merge w i := fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [merge, Fin.cons_zero]; linarith [hws0 0, hws0 1]
    · simp only [merge, Fin.cons_succ]; exact hws0 _
  have := ih (merge w) hm0 ℓ' hk'
  rw [H_sorted hws]
  linarith

/-- **Huffman's lower bound**: `H(w) ≤ ∑ wᵢ ℓᵢ` for every Kraft-feasible `ℓ`. -/
theorem le_cost (m : ℕ) : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → ∀ ℓ : Fin m → ℕ,
    kraft ℓ ≤ 1 → H w ≤ cost w ℓ := by
  induction m with
  | zero => intro w hw ℓ _; rw [H_short (by omega)]; exact cost_nonneg hw ℓ
  | succ m ih =>
    intro w hw ℓ hk
    match m, ih, w, hw, ℓ, hk with
    | 0, _, w, hw, ℓ, _ => rw [H_short (by omega)]; exact cost_nonneg hw ℓ
    | n + 1, ih, w, hw, ℓ, hk =>
      -- sort the weights increasingly
      have hws : Monotone (w ∘ Tuple.sort w) := Tuple.monotone_sort w
      have h := le_cost_sorted hws (fun i => hw _) ih (ℓ ∘ Tuple.sort w)
        (by rw [kraft_comp]; exact hk)
      rwa [H_comp, cost_comp] at h

/-- **Huffman's code attains `H(w)`**: some Kraft-feasible `ℓ` has `∑ wᵢ ℓᵢ = H(w)`. -/
theorem exists_cost_eq (m : ℕ) : ∀ w : Fin m → ℝ, ∃ ℓ : Fin m → ℕ,
    kraft ℓ ≤ 1 ∧ cost w ℓ = H w := by
  induction m with
  | zero => intro w; exact ⟨Fin.elim0, by simp [kraft], by simp [cost, H_short]⟩
  | succ m ih =>
    intro w
    match m, ih, w with
    | 0, _, w => exact ⟨fun _ => 0, by simp [kraft], by simp [cost, H_short]⟩
    | n + 1, ih, w =>
      set τ := Tuple.sort w
      set ws := w ∘ τ
      have hws : Monotone ws := Tuple.monotone_sort w
      obtain ⟨ℓ', hk', hc'⟩ := ih (merge ws)
      -- split the merged symbol into two symbols one level deeper
      set ℓs : Fin (n + 2) → ℕ := Fin.cons (ℓ' 0 + 1) (Fin.cons (ℓ' 0 + 1) fun k => ℓ' k.succ)
      have h1 : ℓs 1 = ℓ' 0 + 1 := rfl
      have hks : kraft ℓs = kraft ℓ' := by
        rw [kraft_succ, kraft_succ, Fin.sum_univ_succ]
        simp only [ℓs, Fin.cons_zero, Fin.cons_succ]
        rw [pow_succ]; ring
      have hcs : cost ws ℓs = cost (merge ws) ℓ' + (ws 0 + ws 1) := by
        rw [cost_succ, cost_succ, Fin.sum_univ_succ]
        simp only [Fin.succ_zero_eq_one, h1]
        simp only [ℓs, merge, Fin.cons_zero, Fin.cons_succ]
        push_cast; ring
      refine ⟨ℓs ∘ τ.symm, by rw [kraft_comp, hks]; exact hk', ?_⟩
      have : cost w (ℓs ∘ τ.symm) = cost ws ℓs := by
        rw [← cost_comp w (ℓs ∘ τ.symm) τ]
        simp [ws, Function.comp_def]
      rw [this, hcs, hc', ← H_comp (w := w) τ, H_sorted hws]
      ring

/-- **Huffman's theorem**: `H(w)` is the minimum expected codeword length over Kraft-feasible
length assignments, i.e. over binary prefix codes. -/
theorem optimal {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∃ ℓ : Fin m → ℕ, kraft ℓ ≤ 1 ∧ cost w ℓ = H w) ∧
      ∀ ℓ : Fin m → ℕ, kraft ℓ ≤ 1 → H w ≤ cost w ℓ :=
  ⟨exists_cost_eq m w, le_cost m w hw⟩

/-! ### The entropy bounds -/

/-- **Entropy sandwich, lower half**: the Huffman cost of a probability vector is at least its
binary entropy. -/
theorem entropy_le_H {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    NoiselessCoding.entropy 2 p ≤ H p := by
  obtain ⟨ℓ, hk, hc⟩ := exists_cost_eq m p
  rw [← hc]
  refine NoiselessCoding.entropy_le_of_kraft le_rfl hp0 hp1 ℓ ?_
  simpa [kraft] using hk

/-- **Entropy sandwich, upper half**: if all probabilities are positive, the Huffman cost is
less than the binary entropy plus one (compare with the Shannon code). -/
theorem H_lt_entropy_add_one {p : Fin m → ℝ} [NeZero m] (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) : H p < NoiselessCoding.entropy 2 p + 1 := by
  classical
  obtain ⟨c, hinj, hpf, hlt⟩ := NoiselessCoding.exists_prefixFree_lt (D := 2) le_rfl hp hp1
  have hk : kraft (fun i => (c i).length) ≤ 1 := by
    have := InformationTheory.IsPrefixFree.finsetSum_one_div_card_pow_length_le_one
      (S := univ.image c) (by rwa [coe_image, coe_univ, Set.image_univ])
    rw [sum_image fun i _ j _ h => hinj h, Fintype.card_fin] at this
    simpa [kraft] using this
  exact (le_cost m p (fun i => (hp i).le) _ hk).trans_lt hlt

end Huffman
