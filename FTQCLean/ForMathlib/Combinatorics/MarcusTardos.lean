/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Marcus–Tardos theorem (Füredi–Hajnal conjecture)

A 0-1 matrix is a finite set `M ⊆ ℕ × ℕ` of positions of ones. It **contains** a permutation
`π` of `Fin k` if there are increasing rows `r₀ < ⋯ < r_{k-1}` and increasing columns
`c₀ < ⋯ < c_{k-1}` with a one at `(rᵢ, c_{π i})` for every `i`.

**Theorem** (`MarcusTardos.card_le`, Marcus–Tardos 2004). An `n × n` matrix avoiding `π` has at
most `2 k⁶ (k² choose k) n` ones.

**Proof.** Put `s = k²` and first take `n = s N`. Cut the matrix into `N²` blocks of size `s × s`
and let `B` be the `N × N` matrix of nonempty blocks; `B` avoids `π`
(`MarcusTardos.contains_of_contract`). Call a block *wide* if its ones meet at least `k` columns
and *tall* if they meet at least `k` rows.

* A block column contains at most `(k - 1) (s choose k)` wide blocks
  (`MarcusTardos.card_wide_le`): otherwise `k` of them share `k` columns, and these blocks
  contain `π`. Tall blocks are wide blocks of the transpose.
* A block that is neither wide nor tall has at most `(k - 1)²` ones; any block has at most `s²`.

So `|M| ≤ (k - 1)² |B| + 2 s² N (k - 1) (s choose k)`, and induction on `j` gives
`|M| ≤ 2 k⁴ (k² choose k) n` for `n = s^j` (`MarcusTardos.card_le_pow`). General `n` lies
between `s^{j-1}` and `s^j`.

## References

* A. Marcus and G. Tardos, *Excluded permutation matrices and the Stanley–Wilf conjecture*,
  J. Combin. Theory Ser. A 107 (2004).
* Z. Füredi and P. Hajnal, *Davenport–Schinzel theory of matrices*, Discrete Math. 103 (1992).
-/

open Finset

namespace MarcusTardos

variable {k : ℕ}

/-- The matrix `M` contains the permutation pattern `π`. -/
def Contains (π : Equiv.Perm (Fin k)) (M : Finset (ℕ × ℕ)) : Prop :=
  ∃ r c : Fin k → ℕ, StrictMono r ∧ StrictMono c ∧ ∀ i, (r i, c (π i)) ∈ M

/-- The block containing a position. -/
def blk (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / s, p.2 / s)

/-- The contracted matrix of nonempty blocks. -/
def contract (s : ℕ) (M : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := M.image (blk s)

/-- The ones of `M` in block `b`. -/
def fib (s : ℕ) (M : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  M.filter fun p => blk s p = b

/-- The column offsets of the ones in block `b`. -/
def cols (s : ℕ) (M : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : Finset ℕ := (fib s M b).image fun p => p.2 % s

/-- The row offsets of the ones in block `b`. -/
def rows (s : ℕ) (M : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : Finset ℕ := (fib s M b).image fun p => p.1 % s

theorem lt_of_div_lt {s a b : ℕ} (h : a / s < b / s) : a < b :=
  lt_of_not_ge fun hab => absurd (Nat.div_le_div_right hab) (not_le.2 h)

/-- A pattern in the contracted matrix lifts to the matrix. -/
theorem contains_of_contract {π : Equiv.Perm (Fin k)} {s : ℕ} {M : Finset (ℕ × ℕ)}
    (h : Contains π (contract s M)) : Contains π M := by
  obtain ⟨R, C, hR, hC, hRC⟩ := h
  choose p hpM hpb using fun i => mem_image.1 (hRC i)
  have h1 : ∀ i, (p i).1 / s = R i := fun i => congrArg Prod.fst (hpb i)
  have h2 : ∀ i, (p i).2 / s = C (π i) := fun i => congrArg Prod.snd (hpb i)
  refine ⟨fun i => (p i).1, fun j => (p (π.symm j)).2, fun i i' hii' => ?_,
    fun j j' hjj' => ?_, fun i => ?_⟩
  · exact lt_of_div_lt (s := s) (by rw [h1, h1]; exact hR hii')
  · refine lt_of_div_lt (s := s) ?_
    rw [h2, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hC hjj'
  · simp only [Equiv.symm_apply_apply]
    exact hpM i

theorem card_fib_le (s : ℕ) (M : Finset (ℕ × ℕ)) (b : ℕ × ℕ) :
    #(fib s M b) ≤ #(rows s M b) * #(cols s M b) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => (p.1 % s, p.2 % s)) (fun p hp => ?_) ?_
  · exact mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  · intro p hp q hq hpq
    have hp' := (mem_filter.1 hp).2
    have hq' := (mem_filter.1 hq).2
    simp only [blk] at hp' hq'
    rw [← hq'] at hp'
    simp only [Prod.mk.injEq] at hp' hpq
    refine Prod.ext ?_ ?_
    · rw [← Nat.div_add_mod p.1 s, ← Nat.div_add_mod q.1 s, hp'.1, hpq.1]
    · rw [← Nat.div_add_mod p.2 s, ← Nat.div_add_mod q.2 s, hp'.2, hpq.2]

theorem card_cols_le {s : ℕ} (hs : 0 < s) (M : Finset (ℕ × ℕ)) (b : ℕ × ℕ) :
    #(cols s M b) ≤ s := by
  refine (card_le_card fun x hx => ?_).trans_eq (card_range s)
  obtain ⟨p, -, rfl⟩ := mem_image.1 hx
  exact mem_range.2 (Nat.mod_lt _ hs)

theorem card_rows_le {s : ℕ} (hs : 0 < s) (M : Finset (ℕ × ℕ)) (b : ℕ × ℕ) :
    #(rows s M b) ≤ s := by
  refine (card_le_card fun x hx => ?_).trans_eq (card_range s)
  obtain ⟨p, -, rfl⟩ := mem_image.1 hx
  exact mem_range.2 (Nat.mod_lt _ hs)

/-- **Few wide blocks per block column.** -/
theorem card_wide_le {π : Equiv.Perm (Fin k)} {s : ℕ} (hs : 0 < s) {M : Finset (ℕ × ℕ)}
    (hπ : ¬Contains π M) (J : ℕ) :
    #((contract s M).filter fun b => k ≤ #(cols s M b) ∧ b.2 = J) ≤ (k - 1) * s.choose k := by
  set S := (contract s M).filter fun b => k ≤ #(cols s M b) ∧ b.2 = J
  by_contra hlt
  push Not at hlt
  have hex : ∀ b ∈ S, ∃ T, T ∈ powersetCard k (range s) ∧ T ⊆ cols s M b := by
    intro b hb
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (mem_filter.1 hb).2.1
    refine ⟨T, mem_powersetCard.2 ⟨fun x hx => ?_, hTc⟩, hT⟩
    obtain ⟨p, -, rfl⟩ := mem_image.1 (hT hx)
    exact mem_range.2 (Nat.mod_lt _ hs)
  choose! f hf hfc using hex
  obtain ⟨T, hT, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    (by rw [card_powersetCard, card_range, mul_comm]; exact hlt)
  have hTk : #T = k := (mem_powersetCard.1 hT).2
  set Fb := S.filter fun b => f b = T
  have hFJ : ∀ b ∈ Fb, b.2 = J := fun b hb => (mem_filter.1 (mem_filter.1 hb).1).2.2
  have hinj : Set.InjOn Prod.fst (Fb : Set (ℕ × ℕ)) := fun b hb b' hb' h =>
    Prod.ext h ((hFJ b hb).trans (hFJ b' hb').symm)
  have hkF : k ≤ #(Fb.image Prod.fst) := by
    rw [card_image_of_injOn hinj]
    omega
  obtain ⟨G, hGF, hGk⟩ := exists_subset_card_eq hkF
  set I := G.orderEmbOfFin hGk
  set t := T.orderEmbOfFin hTk
  have hblock : ∀ i, (I i, J) ∈ Fb := by
    intro i
    obtain ⟨b, hb, hbI⟩ := mem_image.1 (hGF (G.orderEmbOfFin_mem hGk i))
    have : b = (I i, J) := Prod.ext hbI (hFJ b hb)
    rw [← this]
    exact hb
  have hpt : ∀ i, ∃ p ∈ fib s M (I i, J), p.2 % s = t (π i) := by
    intro i
    have hb := hblock i
    have hTsub := hfc _ (mem_filter.1 hb).1
    rw [(mem_filter.1 hb).2] at hTsub
    obtain ⟨p, hp, hpt⟩ := mem_image.1 (hTsub (T.orderEmbOfFin_mem hTk (π i)))
    exact ⟨p, hp, hpt⟩
  choose p hp hpt using hpt
  have hpb : ∀ i, blk s (p i) = (I i, J) := fun i => (mem_filter.1 (hp i)).2
  apply hπ
  refine ⟨fun i => (p i).1, fun j => s * J + t j, fun i i' hii' => ?_,
    fun j j' hjj' => ?_, fun i => ?_⟩
  · refine lt_of_div_lt (s := s) ?_
    rw [show (p i).1 / s = I i from congrArg Prod.fst (hpb i),
      show (p i').1 / s = I i' from congrArg Prod.fst (hpb i')]
    exact I.strictMono hii'
  · simp only [add_lt_add_iff_left]
    exact t.strictMono hjj'
  · have hM := (mem_filter.1 (hp i)).1
    convert hM using 1
    refine Prod.ext rfl ?_
    simp only
    have hJ : (p i).2 / s = J := congrArg Prod.snd (hpb i)
    rw [← hpt i, ← hJ]
    exact Nat.div_add_mod _ _

/-- The transpose. -/
def tr (M : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := M.image Prod.swap

theorem contains_of_tr {π : Equiv.Perm (Fin k)} {M : Finset (ℕ × ℕ)}
    (h : Contains π.symm (tr M)) : Contains π M := by
  obtain ⟨r, c, hr, hc, h⟩ := h
  refine ⟨c, r, hc, hr, fun j => ?_⟩
  have := h (π j)
  rw [Equiv.symm_apply_apply] at this
  obtain ⟨q, hq, hqe⟩ := mem_image.1 this
  have : q = (c j, r (π j)) := by rw [← Prod.swap_swap q, hqe]; rfl
  rw [← this]
  exact hq

theorem cols_tr (s : ℕ) (M : Finset (ℕ × ℕ)) (b : ℕ × ℕ) :
    cols s (tr M) b.swap = rows s M b := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq1
    refine mem_image.2 ⟨p, mem_filter.2 ⟨hp, ?_⟩, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq2
    exact Prod.ext h2 h1
  · intro hx
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    refine mem_image.2 ⟨p.swap, mem_filter.2 ⟨mem_image_of_mem _ hp1, ?_⟩, rfl⟩
    rw [← hp2]
    rfl

theorem mem_contract_tr {s : ℕ} {M : Finset (ℕ × ℕ)} {b : ℕ × ℕ} (hb : b ∈ contract s M) :
    b.swap ∈ contract s (tr M) := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
  exact mem_image.2 ⟨p.swap, mem_image_of_mem _ hp, rfl⟩

theorem card_contract_filter_le {π : Equiv.Perm (Fin k)} {s N : ℕ} (hs : 0 < s)
    {M : Finset (ℕ × ℕ)} (hM : ∀ p ∈ M, p.1 < s * N ∧ p.2 < s * N) (hπ : ¬Contains π M) :
    #((contract s M).filter fun b => k ≤ #(cols s M b)) ≤ N * ((k - 1) * s.choose k) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := range N) fun b hb => ?_]
  · calc ∑ J ∈ range N, #(((contract s M).filter fun b => k ≤ #(cols s M b)).filter
          fun b => b.2 = J)
        ≤ ∑ _J ∈ range N, (k - 1) * s.choose k := sum_le_sum fun J _ => by
          rw [filter_filter]
          exact card_wide_le hs hπ J
      _ = N * ((k - 1) * s.choose k) := by rw [sum_const, card_range, smul_eq_mul]
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_filter.1 hb).1
    exact mem_range.2 ((Nat.div_lt_iff_lt_mul hs).2 (by rw [mul_comm]; exact (hM p hp).2))

/-- **The block recurrence**: `|M| ≤ (k - 1)² |B| + 2 s² N (k - 1) (s choose k)`. -/
theorem card_le_contract {π : Equiv.Perm (Fin k)} {s N : ℕ} (hs : 0 < s) {M : Finset (ℕ × ℕ)}
    (hM : ∀ p ∈ M, p.1 < s * N ∧ p.2 < s * N) (hπ : ¬Contains π M) :
    #M ≤ (k - 1) ^ 2 * #(contract s M) + 2 * (s ^ 2 * (N * ((k - 1) * s.choose k))) := by
  set B := contract s M
  have hwide := card_contract_filter_le hs hM hπ
  have htall : #(B.filter fun b => k ≤ #(rows s M b)) ≤ N * ((k - 1) * s.choose k) := by
    have hM' : ∀ p ∈ tr M, p.1 < s * N ∧ p.2 < s * N := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      exact ⟨(hM q hq).2, (hM q hq).1⟩
    have hπ' : ¬Contains π.symm (tr M) := fun h => hπ (contains_of_tr h)
    refine le_trans ?_ (card_contract_filter_le hs hM' hπ')
    refine card_le_card_of_injOn Prod.swap (fun b hb => ?_) (Prod.swap_injective.injOn)
    rw [mem_coe, mem_filter] at hb ⊢
    exact ⟨mem_contract_tr hb.1, by rw [cols_tr]; exact hb.2⟩
  have hsum : #M = ∑ b ∈ B, #(fib s M b) :=
    card_eq_sum_card_fiberwise fun p hp => mem_image_of_mem _ hp
  have hpt : ∀ b ∈ B, #(fib s M b) ≤ (k - 1) ^ 2 +
      ((if k ≤ #(cols s M b) then s ^ 2 else 0) + (if k ≤ #(rows s M b) then s ^ 2 else 0)) := by
    intro b _
    refine (card_fib_le s M b).trans ?_
    have hc := card_cols_le hs M b
    have hr := card_rows_le hs M b
    have hss : #(rows s M b) * #(cols s M b) ≤ s ^ 2 := (Nat.mul_le_mul hr hc).trans_eq (sq s).symm
    by_cases hw : k ≤ #(cols s M b)
    · simp only [hw, ↓reduceIte]
      exact hss.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    by_cases ht : k ≤ #(rows s M b)
    · simp only [ht, ↓reduceIte]
      exact hss.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
    simp only [hw, ht, ↓reduceIte, add_zero]
    push Not at hw ht
    calc #(rows s M b) * #(cols s M b) ≤ (k - 1) * (k - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = (k - 1) ^ 2 := (sq _).symm
  rw [hsum]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
  simp only [sum_const, smul_eq_mul]
  have h1 := Nat.mul_le_mul_left (s ^ 2) hwide
  have h2 := Nat.mul_le_mul_left (s ^ 2) htall
  rw [mul_comm (#B)]
  nlinarith

/-- The constant `2 k⁴ (k² choose k)`. -/
def cst (k : ℕ) : ℕ := 2 * k ^ 4 * (k ^ 2).choose k

/-- **Marcus–Tardos for `n = k^{2j}`**: at most `2 k⁴ (k² choose k) n` ones. -/
theorem card_le_pow {π : Equiv.Perm (Fin k)} (hk : 2 ≤ k) :
    ∀ (j : ℕ) (M : Finset (ℕ × ℕ)), (∀ p ∈ M, p.1 < (k ^ 2) ^ j ∧ p.2 < (k ^ 2) ^ j) →
      ¬Contains π M → #M ≤ cst k * (k ^ 2) ^ j
  | 0, M, hM, _ => by
    have hsub : M ⊆ {(0, 0)} := fun p hp => by
      have := hM p hp
      simp only [pow_zero, Nat.lt_one_iff] at this
      simp [Prod.ext_iff, this.1, this.2]
    have hc : 1 ≤ cst k := by
      unfold cst
      have : 0 < (k ^ 2).choose k := Nat.choose_pos (by nlinarith)
      have : 0 < 2 * k ^ 4 * (k ^ 2).choose k := by positivity
      omega
    calc #M ≤ 1 := (card_le_card hsub).trans (by simp)
      _ ≤ cst k * (k ^ 2) ^ 0 := by simpa using hc
  | j + 1, M, hM, hπ => by
    set s := k ^ 2
    have hs : 0 < s := by positivity
    have hM' : ∀ p ∈ M, p.1 < s * s ^ j ∧ p.2 < s * s ^ j := fun p hp => by
      rw [← pow_succ']
      exact hM p hp
    have hB : ∀ b ∈ contract s M, b.1 < s ^ j ∧ b.2 < s ^ j := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
      exact ⟨(Nat.div_lt_iff_lt_mul hs).2 (by rw [mul_comm]; exact (hM' p hp).1),
        (Nat.div_lt_iff_lt_mul hs).2 (by rw [mul_comm]; exact (hM' p hp).2)⟩
    have hIH := card_le_pow hk j (contract s M) hB fun h => hπ (contains_of_contract h)
    have hrec := card_le_contract hs hM' hπ
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [add_tsub_cancel_right] at hrec
    set C := ((k' + 1) ^ 2).choose (k' + 1)
    set N := s ^ j
    have hsq : s = (k' + 1) ^ 2 := rfl
    calc #M ≤ k' ^ 2 * #(contract s M) + 2 * (s ^ 2 * (N * (k' * C))) := hrec
      _ ≤ k' ^ 2 * (cst (k' + 1) * N) + 2 * (s ^ 2 * (N * (k' * C))) := by gcongr
      _ = 2 * (k' + 1) ^ 4 * C * N * (k' ^ 2 + k') := by
          simp only [cst, hsq]
          ring
      _ ≤ 2 * (k' + 1) ^ 4 * C * N * (k' + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = cst (k' + 1) * s ^ (j + 1) := by
          simp only [cst, hsq, N]
          ring

/-- **The Marcus–Tardos theorem**: an `n × n` 0-1 matrix avoiding a `k × k` permutation matrix
has at most `2 k⁶ (k² choose k) n` ones. -/
theorem card_le (π : Equiv.Perm (Fin k)) (n : ℕ) (M : Finset (ℕ × ℕ))
    (hM : ∀ p ∈ M, p.1 < n ∧ p.2 < n) (hπ : ¬Contains π M) :
    #M ≤ cst k * k ^ 2 * n := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · -- `k ≤ 1`: the pattern is a single cell or empty, so `M` is empty.
    have hM0 : M = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.1 hne
      apply hπ
      refine ⟨fun _ => p.1, fun _ => p.2, fun i j hij => ?_, fun i j hij => ?_, fun _ => hp⟩
      · exact absurd hij (by have := i.isLt; have := j.isLt; omega)
      · exact absurd hij (by have := i.isLt; have := j.isLt; omega)
    simp [hM0]
  have hs : 2 ≤ k ^ 2 := by nlinarith
  set s := k ^ 2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : M = ∅ := eq_empty_of_forall_notMem fun p hp => by have := hM p hp; omega
    simp [this]
  have hex : ∃ j, n ≤ s ^ j := ⟨n, (Nat.lt_pow_self (by omega)).le⟩
  set j := Nat.find hex
  have hj : n ≤ s ^ j := Nat.find_spec hex
  have hjle : s ^ j ≤ s * n := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero]
      nlinarith
    · have hlt : ¬n ≤ s ^ (j - 1) := Nat.find_min hex (by omega)
      push Not at hlt
      calc s ^ j = s * s ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ s * n := Nat.mul_le_mul_left _ hlt.le
  have hM' : ∀ p ∈ M, p.1 < s ^ j ∧ p.2 < s ^ j := fun p hp =>
    ⟨(hM p hp).1.trans_le hj, (hM p hp).2.trans_le hj⟩
  calc #M ≤ cst k * s ^ j := card_le_pow hk j M hM' hπ
    _ ≤ cst k * (s * n) := Nat.mul_le_mul_left _ hjle
    _ = cst k * k ^ 2 * n := by ring

end MarcusTardos
