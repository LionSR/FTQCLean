/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Counting connected subsets and cluster covers in bounded-degree graphs

Explicit non-asymptotic upper bounds on the number of connected subsets and cluster covers of a
given size in a finite graph of maximum degree at most `Δ`.

A *cluster cover* of a root set `R` is a vertex subset `S ⊇ R` every connected component of which
meets `R`. Running depth-first search from `R` using a fixed local ordering of each vertex's
neighbors encodes each cluster cover `S` of size `s` injectively as a subset of `Fin s × Fin Δ` of
cardinality `s - R.card` whose step-wise net stack changes have all proper prefix sums strictly
greater than `-R.card`. By Raney's cycle lemma, double-counting over cyclic shifts of the `s`
blocks yields the exact combinatorial bound
`s * #{S | S.card = s ∧ G.IsClusterCover R S} ≤ R.card * (Δ * s).choose (s - R.card)`.
Combining this with the elementary inequality `t * (m + t)^(m - 1) / m! ≤ exp (m + t - 1)` yields
the standard Peierls / percolation bounds `exp (t - 1) * (e * Δ) ^ (s - t)` and `(e * Δ) ^ (s - 1)`.

Sources:
* P. Aliferis, D. Gottesman, J. Preskill, *Accuracy threshold for postselected quantum computation*
  (`quant-ph/0703264v2`), Lemma 5;
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Lemma 2;
* H. Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing* (`2406.17653v2`),
  SI Lemma 9;
* O. Fawzi, A. Grospellier, A. Leverrier, *Efficient decoding of random errors for quantum
  expander codes* (`1711.08351v2`), Lemma 27 and Corollary 28.

## Main definitions

* `SimpleGraph.IsClusterCover`: `R ⊆ S` and every vertex in `S` is reachable in `G.induce S` from
  some vertex of `R`.
* `SimpleGraph.IsConnectedFinset`: the induced subgraph `G.induce S` is connected.
* `SimpleGraph.fglK`: the tight connected-set growth constant
  `K(d) = (d - 1) * (1 + 1 / (d - 2)) ^ (d - 2)`.

## Main statements

* `SimpleGraph.card_clusterCover_mul_le_choose`:
  `s * #{S | S.card = s ∧ G.IsClusterCover R S} ≤ R.card * (Δ * s).choose (s - R.card)`.
* `SimpleGraph.card_clusterCover_le`:
  `#{S | S.card = s ∧ G.IsClusterCover R S} ≤ exp (R.card - 1) * (e * Δ) ^ (s - R.card)`.
* `SimpleGraph.card_connectedFinset_subset_le`:
  `#{S | S.card = s ∧ R ⊆ S ∧ G.IsConnectedFinset S} ≤ exp (R.card - 1) * (e * Δ) ^ (s - R.card)`.
* `SimpleGraph.card_connectedFinset_mem_le`:
  `#{S | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} ≤ (e * Δ) ^ (s - 1)`.
* `SimpleGraph.card_connectedFinset_le`:
  `#{S | S.card = s ∧ G.IsConnectedFinset S} ≤ Fintype.card V * (e * Δ) ^ (s - 1)`.
* `SimpleGraph.card_connectedFinset_mem_mul_le_choose` (FGL17 Lemma 27):
  `(s * (d - 2) + 2) * #{S | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S}`
  is at most `d * (s * (d - 1)).choose (s - 1)`.
* `SimpleGraph.card_connectedFinset_mem_le_fglK`, `SimpleGraph.card_connectedFinset_le_fglK`
  (FGL17 Corollary 28):
  `#{S | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} ≤ fglK d ^ s` and
  `#{S | S.card = s ∧ G.IsConnectedFinset S} ≤ Fintype.card V * fglK d ^ s`.
-/

open Finset

namespace ConnectedSetCount

/-! ### Raney's cycle lemma and good block configurations -/

/-- Periodic prefix sums of a sequence `a : Fin s → ℤ`, wrapping indices modulo `s`. -/
private def wrapPrefixSum {s : ℕ} (hs : 0 < s) (a : Fin s → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => wrapPrefixSum hs a n + a ⟨n % s, Nat.mod_lt n hs⟩

/-- Cyclic shift of a sequence `a : Fin s → ℤ` by `r : Fin s`. -/
private def shiftSeq {s : ℕ} (hs : 0 < s) (r : Fin s) (a : Fin s → ℤ) : Fin s → ℤ :=
  fun i => a ⟨(r.val + i.val) % s, Nat.mod_lt _ hs⟩

/-- A sequence `a : Fin s → ℤ` is `t`-good if all proper prefix sums exceed `-t`. -/
private def IsGoodSeq {s : ℕ} (hs : 0 < s) (t : ℕ) (a : Fin s → ℤ) : Prop :=
  ∀ k : Fin s, -(t : ℤ) < wrapPrefixSum hs a k.val

private instance {s : ℕ} (hs : 0 < s) (t : ℕ) (a : Fin s → ℤ) :
    Decidable (IsGoodSeq hs t a) :=
  Fintype.decidableForallFintype

private lemma wrapPrefixSum_eq_sum_range {s : ℕ} (hs : 0 < s) (a : Fin s → ℤ) :
    ∀ k ≤ s, wrapPrefixSum hs a k = ∑ i ∈ range k, if h : i < s then a ⟨i, h⟩ else 0
  | 0, _ => by simp [wrapPrefixSum]
  | k + 1, hk => by
    have hk' : k < s := hk
    rw [wrapPrefixSum, wrapPrefixSum_eq_sum_range hs a k hk'.le, sum_range_succ,
      dite_eq_left hk']
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hk')

private lemma wrapPrefixSum_self {s : ℕ} (hs : 0 < s) (a : Fin s → ℤ) :
    wrapPrefixSum hs a s = ∑ i : Fin s, a i := by
  rw [wrapPrefixSum_eq_sum_range hs a s le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp [i.isLt]

private lemma wrapPrefixSum_add_period {s t : ℕ} (hs : 0 < s) (a : Fin s → ℤ)
    (hsum : ∑ i : Fin s, a i = -(t : ℤ)) :
    ∀ n : ℕ, wrapPrefixSum hs a (n + s) = wrapPrefixSum hs a n - t
  | 0 => by
    rw [zero_add, wrapPrefixSum_self, hsum, wrapPrefixSum, zero_sub]
  | n + 1 => by
    rw [Nat.succ_add, wrapPrefixSum, wrapPrefixSum_add_period hs a hsum n, wrapPrefixSum]
    have hmod : (⟨(n + s) % s, Nat.mod_lt _ hs⟩ : Fin s) = ⟨n % s, Nat.mod_lt _ hs⟩ :=
      Fin.ext (Nat.add_mod_right n s)
    rw [hmod]
    ring

private lemma wrapPrefixSum_shift {s : ℕ} (hs : 0 < s) (r : Fin s) (a : Fin s → ℤ) :
    ∀ k : ℕ,
      wrapPrefixSum hs (shiftSeq hs r a) k =
        wrapPrefixSum hs a (r.val + k) - wrapPrefixSum hs a r.val
  | 0 => by simp [wrapPrefixSum]
  | k + 1 => by
    rw [wrapPrefixSum, wrapPrefixSum_shift hs r a k, Nat.add_succ, wrapPrefixSum]
    have hmod :
        shiftSeq hs r a ⟨k % s, Nat.mod_lt k hs⟩ = a ⟨(r.val + k) % s, Nat.mod_lt _ hs⟩ := by
      simp only [shiftSeq]
      congr 1
      exact Fin.ext (Nat.add_mod_mod r.val k s)
    rw [hmod]
    ring

/-- **Raney's cycle lemma** (upper bound): if `a : Fin s → ℤ` has total sum `-t`, then at most `t`
of its `s` cyclic shifts have all proper prefix sums strictly greater than `-t`. -/
private lemma card_good_shifts_le {s t : ℕ} (hs : 0 < s) (a : Fin s → ℤ)
    (hsum : ∑ i : Fin s, a i = -(t : ℤ)) :
    (univ.filter fun r : Fin s => IsGoodSeq hs t (shiftSeq hs r a)).card ≤ t := by
  set G := univ.filter fun r : Fin s => IsGoodSeq hs t (shiftSeq hs r a)
  have hmem : ∀ {r : Fin s}, r ∈ G →
      ∀ k : Fin s, wrapPrefixSum hs a r.val - t < wrapPrefixSum hs a (r.val + k.val) := by
    intro r hr k
    have hk := (mem_filter.1 hr).2 k
    rw [wrapPrefixSum_shift] at hk
    linarith
  have hpair : ∀ {r₁ r₂ : Fin s}, r₁ ∈ G → r₂ ∈ G → r₁ < r₂ →
      wrapPrefixSum hs a r₁.val - t < wrapPrefixSum hs a r₂.val ∧
        wrapPrefixSum hs a r₂.val < wrapPrefixSum hs a r₁.val := by
    intro r₁ r₂ hr₁ hr₂ hlt
    have h1 := hmem hr₁ ⟨r₂.val - r₁.val, by omega⟩
    have h1eq : r₁.val + (r₂.val - r₁.val) = r₂.val := by omega
    rw [h1eq] at h1
    have h2 := hmem hr₂ ⟨s + r₁.val - r₂.val, by omega⟩
    have h2eq : r₂.val + (s + r₁.val - r₂.val) = r₁.val + s := by omega
    rw [h2eq, wrapPrefixSum_add_period hs a hsum r₁.val] at h2
    exact ⟨h1, by linarith⟩
  rcases G.eq_empty_or_nonempty with hG | hG
  · simp [hG]
  set r₀ := G.min' hG
  have hr₀ : r₀ ∈ G := G.min'_mem hG
  have ht_pos : (0 : ℤ) < t := by
    have h0 := hmem hr₀ ⟨0, hs⟩
    simp only [add_zero] at h0
    linarith
  have hr₀_le : ∀ r ∈ G, wrapPrefixSum hs a r₀.val - t < wrapPrefixSum hs a r.val ∧
      wrapPrefixSum hs a r.val ≤ wrapPrefixSum hs a r₀.val := by
    intro r hr
    rcases (G.min'_le r hr).eq_or_lt with hEq | hlt
    · rw [show r₀ = r from hEq]
      omega
    · exact ⟨(hpair hr₀ hr hlt).1, (hpair hr₀ hr hlt).2.le⟩
  refine (card_le_card_of_injOn
    (fun r => (wrapPrefixSum hs a r₀.val - wrapPrefixSum hs a r.val).toNat) (fun r hr => ?_)
    fun r₁ hr₁ r₂ hr₂ heq => ?_).trans_eq (card_range t)
  · have := hr₀_le r hr
    rw [mem_coe, mem_range]
    dsimp only
    omega
  · have h₁ := hr₀_le r₁ hr₁
    have h₂ := hr₀_le r₂ hr₂
    dsimp only at heq
    rcases lt_trichotomy r₁ r₂ with hlt | hEq | hlt
    · have := (hpair hr₁ hr₂ hlt).2
      omega
    · exact hEq
    · have := (hpair hr₂ hr₁ hlt).2
      omega

/-- Net stack-length change at block `i` for a configuration `A ⊆ Fin s × Fin Δ`. -/
private def blockWeight {s Δ : ℕ} (A : Finset (Fin s × Fin Δ)) (i : Fin s) : ℤ :=
  ((univ.filter fun j : Fin Δ => (i, j) ∈ A).card : ℤ) - 1

/-- A configuration `A ⊆ Fin s × Fin Δ` is `t`-good if its block weights form a `t`-good
sequence. -/
private def IsGoodBlock {s Δ : ℕ} (hs : 0 < s) (t : ℕ) (A : Finset (Fin s × Fin Δ)) : Prop :=
  IsGoodSeq hs t (blockWeight A)

private instance {s Δ : ℕ} (hs : 0 < s) (t : ℕ) (A : Finset (Fin s × Fin Δ)) :
    Decidable (IsGoodBlock hs t A) :=
  inferInstanceAs (Decidable (IsGoodSeq hs t (blockWeight A)))

private lemma sum_blockWeight {s Δ : ℕ} (A : Finset (Fin s × Fin Δ)) :
    ∑ i : Fin s, blockWeight A i = (A.card : ℤ) - s := by
  simp only [blockWeight, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  congr 1
  have hcard : ∑ i : Fin s, (univ.filter fun j : Fin Δ => (i, j) ∈ A).card = A.card := by
    simp_rw [card_filter]
    rw [← Fintype.sum_prod_type', ← card_filter, filter_mem_eq_inter, univ_inter]
  exact_mod_cast hcard

/-- Cyclic shift equivalence `i ↦ i - r` on `Fin s`, with inverse `i ↦ i + r`. -/
private def rotFinEquiv {s : ℕ} (hs : 0 < s) (r : Fin s) : Fin s ≃ Fin s where
  toFun i := ⟨(i.val + (s - r.val)) % s, Nat.mod_lt _ hs⟩
  invFun i := ⟨(i.val + r.val) % s, Nat.mod_lt _ hs⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel r.isLt.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, add_assoc, add_comm r.val, Nat.sub_add_cancel r.isLt.le,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic shift of the first coordinate of a configuration `A ⊆ Fin s × Fin Δ` by `r : Fin s`. -/
private def rotBlock {s Δ : ℕ} (hs : 0 < s) (r : Fin s) (A : Finset (Fin s × Fin Δ)) :
    Finset (Fin s × Fin Δ) :=
  A.map ((rotFinEquiv hs r).prodCongr (Equiv.refl (Fin Δ))).toEmbedding

private lemma mem_rotBlock {s Δ : ℕ} (hs : 0 < s) (r : Fin s) (A : Finset (Fin s × Fin Δ))
    (i : Fin s) (j : Fin Δ) :
    (i, j) ∈ rotBlock hs r A ↔ (⟨(r.val + i.val) % s, Nat.mod_lt _ hs⟩, j) ∈ A := by
  simp only [rotBlock, mem_map_equiv]
  have h :
      (((rotFinEquiv hs r).prodCongr (Equiv.refl (Fin Δ))).symm (i, j)) =
        (⟨(r.val + i.val) % s, Nat.mod_lt _ hs⟩, j) := by
    ext
    · simp [rotFinEquiv, add_comm]
    · rfl
  rw [h]

private lemma blockWeight_rotBlock {s Δ : ℕ} (hs : 0 < s) (r : Fin s)
    (A : Finset (Fin s × Fin Δ)) :
    blockWeight (rotBlock hs r A) = shiftSeq hs r (blockWeight A) := by
  funext i
  simp only [blockWeight, shiftSeq, mem_rotBlock]

private lemma card_filter_rotBlock {s Δ k : ℕ} (hs : 0 < s) (t : ℕ) (r : Fin s) :
    ((powersetCard k (univ : Finset (Fin s × Fin Δ))).filter (IsGoodBlock hs t)).card =
      ((powersetCard k (univ : Finset (Fin s × Fin Δ))).filter fun A =>
        IsGoodBlock hs t (rotBlock hs r A)).card := by
  symm
  refine card_bij (fun A _ => rotBlock hs r A) ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hA ⊢
    exact ⟨by rw [rotBlock, card_map, hA.1], hA.2⟩
  · intro A₁ _ A₂ _ heq
    exact map_injective _ heq
  · intro B hB
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hB
    let e := (rotFinEquiv hs r).prodCongr (Equiv.refl (Fin Δ))
    have hback : rotBlock hs r (B.map e.symm.toEmbedding) = B := by
      ext p
      simp only [rotBlock, mem_map_equiv]
      change e (e.symm p) ∈ B ↔ p ∈ B
      rw [Equiv.apply_symm_apply]
    refine ⟨B.map e.symm.toEmbedding, ?_, hback⟩
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨by rw [card_map, hB.1], by rw [hback]; exact hB.2⟩

/-- Double-counting bound on `t`-good configurations of weight `s - t` in `Fin s × Fin Δ`. -/
private lemma card_goodBlock_mul_le_choose {s Δ t : ℕ} (hs : 0 < s) (hts : t ≤ s) :
    s * ((powersetCard (s - t) (univ : Finset (Fin s × Fin Δ))).filter (IsGoodBlock hs t)).card ≤
      t * (Δ * s).choose (s - t) := by
  set B := powersetCard (s - t) (univ : Finset (Fin s × Fin Δ))
  calc s * (B.filter (IsGoodBlock hs t)).card
      = ∑ _r : Fin s, (B.filter (IsGoodBlock hs t)).card := by simp
    _ = ∑ r : Fin s, (B.filter fun A => IsGoodBlock hs t (rotBlock hs r A)).card :=
        sum_congr rfl fun r _ => card_filter_rotBlock hs t r
    _ = ∑ r : Fin s, ∑ A ∈ B, if IsGoodBlock hs t (rotBlock hs r A) then 1 else 0 := by
        simp_rw [card_filter]
    _ = ∑ A ∈ B, ∑ r : Fin s, if IsGoodBlock hs t (rotBlock hs r A) then 1 else 0 :=
        sum_comm
    _ = ∑ A ∈ B, (univ.filter fun r : Fin s =>
          IsGoodSeq hs t (shiftSeq hs r (blockWeight A))).card := by
        refine sum_congr rfl fun A _ => ?_
        rw [card_filter]
        refine sum_congr rfl fun r _ => ?_
        simp only [IsGoodBlock, blockWeight_rotBlock]
    _ ≤ ∑ _A ∈ B, t := by
        refine sum_le_sum fun A hA => card_good_shifts_le hs (blockWeight A) ?_
        rw [sum_blockWeight, (mem_powersetCard.1 hA).2]
        omega
    _ = B.card * t := by simp
    _ = t * (Δ * s).choose (s - t) := by
        rw [mul_comm, card_powersetCard, card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, mul_comm s Δ]

/-! ### Analytic estimate for the Raney binomial ratio -/

/-- Elementary estimate `t * C(Δ * s, s - t) ≤ s * exp (t - 1) * (e * Δ) ^ (s - t)` for
`1 ≤ t ≤ s`. -/
private lemma cast_mul_choose_le_mul_exp_pow {Δ t s : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) :
    (t : ℝ) * ((Δ * s).choose (s - t) : ℝ) ≤
      (s : ℝ) * (Real.exp ((t : ℝ) - 1) * (Real.exp 1 * (Δ : ℝ)) ^ (s - t)) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = t + m := ⟨s - t, by omega⟩
  rw [Nat.add_sub_cancel_left]
  -- multiply `x ≤ e ^ (x - 1)` for `x = t / m` and, `m - 1` times, for `x = (t + m) / m`
  have key : (t : ℝ) * ((t + m : ℕ) : ℝ) ^ m ≤
      ((t + m : ℕ) : ℝ) * ((m : ℝ) ^ m * Real.exp ((t : ℝ) - 1)) := by
    rcases m with _ | n
    · have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      simpa using le_mul_of_one_le_right (Nat.cast_nonneg t) (Real.one_le_exp (sub_nonneg.2 this))
    · set u : ℝ := (t : ℝ) / ((n + 1 : ℕ) : ℝ)
      have hu : (t : ℝ) = ((n + 1 : ℕ) : ℝ) * u := by simp only [u]; field_simp
      have hs : ((t + (n + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (1 + u) := by
        rw [Nat.cast_add, hu]; ring
      have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
      have h2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h3 : Real.exp (u - 1) * Real.exp u ^ n = Real.exp ((t : ℝ) - 1) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, hu]
        congr 1
        push_cast
        ring
      calc (t : ℝ) * ((t + (n + 1) : ℕ) : ℝ) ^ (n + 1)
          = ((t + (n + 1) : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (n + 1) * (u * (1 + u) ^ n)) := by
            rw [hs, mul_pow, hu]; ring
        _ ≤ ((t + (n + 1) : ℕ) : ℝ) *
              (((n + 1 : ℕ) : ℝ) ^ (n + 1) * (Real.exp (u - 1) * Real.exp u ^ n)) := by gcongr
        _ = _ := by rw [h3]
  calc (t : ℝ) * ((Δ * (t + m)).choose m : ℝ)
      ≤ (t : ℝ) * (((Δ * (t + m) : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) := by
        gcongr; exact Nat.choose_le_pow_div _ _
    _ = (Δ : ℝ) ^ m / m.factorial * ((t : ℝ) * ((t + m : ℕ) : ℝ) ^ m) := by
        rw [Nat.cast_mul, mul_pow]; ring
    _ ≤ (Δ : ℝ) ^ m / m.factorial *
          (((t + m : ℕ) : ℝ) * ((m : ℝ) ^ m * Real.exp ((t : ℝ) - 1))) := by gcongr
    _ = ((t + m : ℕ) : ℝ) * (Real.exp ((t : ℝ) - 1) *
          ((m : ℝ) ^ m / m.factorial * (Δ : ℝ) ^ m)) := by ring
    _ ≤ ((t + m : ℕ) : ℝ) * (Real.exp ((t : ℝ) - 1) * (Real.exp m * (Δ : ℝ) ^ m)) := by
        gcongr; exact Real.pow_div_factorial_le_exp _ m.cast_nonneg _
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, mul_one]

/-! ### Auxiliary list and walk lemmas for the DFS encoding -/

private lemma length_filterMap_eq_length_filter_isSome {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length = (l.filter fun x => (f x).isSome).length
  | [] => rfl
  | x :: xs => by
    cases h : f x <;> simp [h, length_filterMap_eq_length_filter_isSome f xs]

private lemma length_filterMap_finRange {α : Type*} {Δ : ℕ} (f : Fin Δ → Option α) :
    ((List.finRange Δ).filterMap f).length =
      (univ.filter fun j : Fin Δ => (f j).isSome).card := by
  rw [length_filterMap_eq_length_filter_isSome]
  have hnodup : ((List.finRange Δ).filter fun j : Fin Δ => (f j).isSome).Nodup :=
    (List.nodup_finRange Δ).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp

private lemma exists_adj_of_walk_mem_notMem {V : Type*} {G : SimpleGraph V} {S U : Finset V}
    {a b : (S : Set V)} (W : (G.induce (S : Set V)).Walk a b) (ha : a.val ∈ U) (hb : b.val ∉ U) :
    ∃ p ∈ U, ∃ w ∈ S, w ∉ U ∧ G.Adj p w := by
  induction W with
  | nil => exact (hb ha).elim
  | @cons u v c hadj W' ih =>
    by_cases hv : v.val ∈ U
    · exact ih hv hb
    · exact ⟨u.val, ha, v.val, v.property, hv, hadj⟩

end ConnectedSetCount

namespace SimpleGraph

section Definitions

variable {V : Type*}

/-- A finset `S` is a *cluster cover* of `R` in `G` if `R ⊆ S` and every vertex of `S` is
reachable from some vertex of `R` within the induced subgraph `G.induce S` (equivalently, every
connected component of `G.induce S` meets `R`). -/
def IsClusterCover (G : SimpleGraph V) (R S : Finset V) : Prop :=
  ∃ hRS : R ⊆ S, ∀ v (hv : v ∈ S), ∃ r, ∃ hr : r ∈ R,
    (G.induce (S : Set V)).Reachable ⟨r, hRS hr⟩ ⟨v, hv⟩

/-- A finset `S` is connected in `G` if the induced subgraph `G.induce S` is connected. -/
def IsConnectedFinset (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected

/-- A cluster cover of `R` contains `R`. -/
lemma IsClusterCover.subset {G : SimpleGraph V} {R S : Finset V} (h : G.IsClusterCover R S) :
    R ⊆ S :=
  h.1

/-- Every finset `R` is a cluster cover of itself. -/
lemma isClusterCover_self (G : SimpleGraph V) (R : Finset V) : G.IsClusterCover R R :=
  ⟨Subset.rfl, fun v hv => ⟨v, hv, Reachable.refl _⟩⟩

/-- A connected finset is nonempty. -/
lemma IsConnectedFinset.nonempty {G : SimpleGraph V} {S : Finset V}
    (h : G.IsConnectedFinset S) : S.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := SimpleGraph.Connected.nonempty h
  exact ⟨v, hv⟩

/-- Every connected finset `S` containing a nonempty root set `R` is a cluster cover of `R`. -/
lemma IsConnectedFinset.isClusterCover {G : SimpleGraph V} {R S : Finset V}
    (hconn : G.IsConnectedFinset S) (hR : R.Nonempty) (hRS : R ⊆ S) :
    G.IsClusterCover R S := by
  obtain ⟨r, hr⟩ := hR
  exact ⟨hRS, fun v hv => ⟨r, hr, hconn.preconnected ⟨r, hRS hr⟩ ⟨v, hv⟩⟩⟩

/-- A finset `S` containing `v` is connected if and only if it is a cluster cover of `{v}`. -/
theorem isConnectedFinset_iff_isClusterCover_singleton {G : SimpleGraph V} {v : V} {S : Finset V}
    (hv : v ∈ S) : G.IsConnectedFinset S ↔ G.IsClusterCover {v} S := by
  constructor
  · intro hconn
    exact hconn.isClusterCover (singleton_nonempty v) (singleton_subset_iff.2 hv)
  · rintro ⟨hRS, hreach⟩
    have : Nonempty (S : Set V) := ⟨⟨v, hv⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨ra, hra, ha⟩ := hreach a.val a.property
    obtain ⟨rb, hrb, hb⟩ := hreach b.val b.property
    have hra' : ra = v := mem_singleton.1 hra
    have hrb' : rb = v := mem_singleton.1 hrb
    subst hra'
    subst hrb'
    exact ha.symm.trans hb

/-- A finset `S` is connected if and only if it is a cluster cover of some singleton `{v}` with
`v ∈ S`. -/
theorem isConnectedFinset_iff_exists_isClusterCover {G : SimpleGraph V} {S : Finset V} :
    G.IsConnectedFinset S ↔ ∃ v ∈ S, G.IsClusterCover {v} S := by
  constructor
  · intro hconn
    obtain ⟨v, hv⟩ := hconn.nonempty
    exact ⟨v, hv, (isConnectedFinset_iff_isClusterCover_singleton hv).1 hconn⟩
  · rintro ⟨v, hv, hcov⟩
    exact (isConnectedFinset_iff_isClusterCover_singleton hv).2 hcov

end Definitions

/-! ### DFS encoding and decoding of cluster covers -/

section DFSEncoding

open ConnectedSetCount

section LocalNeighbors

variable {V : Type*} [Fintype V]

/-- Local indexing of the neighbors of `v` into `Fin Δ`, padded with `none`. -/
private noncomputable def nbr (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (v : V) (j : Fin Δ) : Option V :=
  if hj : j.val < (G.neighborFinset v).card then
    some ((G.neighborFinset v).equivFin.symm ⟨j.val, hj⟩).val
  else
    none

private lemma nbr_adj {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {v w : V} {j : Fin Δ}
    (h : nbr G Δ v j = some w) : G.Adj v w := by
  unfold nbr at h
  split_ifs at h with hj
  have hw := Option.some.inj h
  rw [← hw]
  exact (mem_neighborFinset G v _).1 ((G.neighborFinset v).equivFin.symm ⟨j.val, hj⟩).property

private lemma nbr_surj {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) {v w : V} (hadj : G.Adj v w) :
    ∃ j : Fin Δ, nbr G Δ v j = some w := by
  have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).2 hadj
  set idx := (G.neighborFinset v).equivFin ⟨w, hw⟩
  refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (hΔ v)⟩, ?_⟩
  unfold nbr
  rw [dite_eq_left idx.isLt]
  simp only [Fin.eta, idx, Equiv.symm_apply_apply]

private lemma nbr_inj {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {v w : V} {j₁ j₂ : Fin Δ}
    (h₁ : nbr G Δ v j₁ = some w) (h₂ : nbr G Δ v j₂ = some w) : j₁ = j₂ := by
  unfold nbr at h₁ h₂
  split_ifs at h₁ with hj₁
  split_ifs at h₂ with hj₂
  have hval :
      ((G.neighborFinset v).equivFin.symm ⟨j₁.val, hj₁⟩).val =
        ((G.neighborFinset v).equivFin.symm ⟨j₂.val, hj₂⟩).val :=
    (Option.some.inj h₁).trans (Option.some.inj h₂).symm
  have hsub := Subtype.ext hval
  have hfin := (G.neighborFinset v).equivFin.symm.injective hsub
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

end LocalNeighbors

/-- Invariant maintained at step `k ≤ S.card` of `encRun`. -/
private structure EncInv {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R S : Finset V) (k : ℕ)
    (st : List V × Finset V × Finset V) : Prop where
  nodup : st.1.Nodup
  roots_sub : R ⊆ st.2.1
  visited_sub : st.2.1 ⊆ S
  visited_eq : st.2.1 = st.2.2 ∪ st.1.toFinset
  disj : Disjoint st.2.2 st.1.toFinset
  popped_card : st.2.2.card = k
  closed : ∀ p ∈ st.2.2, ∀ w ∈ S, G.Adj p w → w ∈ st.2.1

private lemma EncInv.stack_ne_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {R S : Finset V} {k : ℕ} {st : List V × Finset V × Finset V}
    (hinv : EncInv G R S k st) (hcov : G.IsClusterCover R S)
    (hk : k < S.card) : st.1 ≠ [] := by
  intro hnil
  have hvis_eq : st.2.1 = st.2.2 := by
    rw [hinv.visited_eq, hnil]
    simp
  have hlt : st.2.1.card < S.card := by
    rw [hvis_eq, hinv.popped_card]
    exact hk
  obtain ⟨v, hvS, hvnot⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
    ⟨hinv.visited_sub, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩)
  obtain ⟨r, hrR, hreach⟩ := hcov.2 v hvS
  obtain ⟨W⟩ := hreach
  obtain ⟨p, hp, w, hwS, hwnot, hadj⟩ :=
    exists_adj_of_walk_mem_notMem W (hinv.roots_sub hrR) hvnot
  rw [hvis_eq] at hp
  exact hwnot (hinv.closed p hp w hwS hadj)

section Traversal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indicator bit for whether neighbor slot `j` of `u` yields an unvisited vertex in `S`. -/
private noncomputable def childBit (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (S visited : Finset V) (u : V) (j : Fin Δ) : Bool :=
  match nbr G Δ u j with
  | some w => decide (w ∈ S ∧ w ∉ visited)
  | none => false

/-- Unvisited neighbors of `u` inside `S`, listed in local neighbor order. -/
private noncomputable def childrenOf (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (S visited : Finset V) (u : V) : List V :=
  (List.finRange Δ).filterMap fun j =>
    match nbr G Δ u j with
    | some w => if w ∈ S ∧ w ∉ visited then some w else none
    | none => none

private lemma mem_childrenOf {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) {S visited : Finset V} {u w : V} :
    w ∈ childrenOf G Δ S visited u ↔ G.Adj u w ∧ w ∈ S ∧ w ∉ visited := by
  simp only [childrenOf, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hnbr : nbr G Δ u j with
    | none => simp [hnbr] at hj
    | some x =>
      simp only [hnbr] at hj
      split_ifs at hj with hx
      have hxw : x = w := Option.some.inj hj
      subst hxw
      exact ⟨nbr_adj hnbr, hx⟩
  · rintro ⟨hadj, hwS, hwv⟩
    obtain ⟨j, hj⟩ := nbr_surj hΔ hadj
    exact ⟨j, by simp [hj, hwS, hwv]⟩

private lemma nodup_childrenOf (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (S visited : Finset V) (u : V) : (childrenOf G Δ S visited u).Nodup := by
  refine (List.nodup_finRange Δ).filterMap fun j₁ j₂ w h₁ h₂ => ?_
  have hnbr₁ : nbr G Δ u j₁ = some w := by
    cases h : nbr G Δ u j₁ with
    | none => simp [h] at h₁
    | some x =>
      simp only [h] at h₁
      split_ifs at h₁ with hx
      · simpa using h₁
      · simp at h₁
  have hnbr₂ : nbr G Δ u j₂ = some w := by
    cases h : nbr G Δ u j₂ with
    | none => simp [h] at h₂
    | some x =>
      simp only [h] at h₂
      split_ifs at h₂ with hx
      · simpa using h₂
      · simp at h₂
  exact nbr_inj hnbr₁ hnbr₂

private lemma length_childrenOf (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (S visited : Finset V) (u : V) :
    (childrenOf G Δ S visited u).length =
      (univ.filter fun j : Fin Δ => childBit G Δ S visited u j = true).card := by
  unfold childrenOf
  rw [length_filterMap_finRange]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, childBit]
  cases hnbr : nbr G Δ u j with
  | none => simp [hnbr]
  | some w =>
    by_cases h : w ∈ S ∧ w ∉ visited <;> simp [hnbr, h]

/-- One step of DFS on `(stack, visited, popped)`. -/
private noncomputable def encStep (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (S : Finset V) : List V × Finset V × Finset V → List V × Finset V × Finset V
  | ([], visited, popped) => ([], visited, popped)
  | (u :: rest, visited, popped) =>
    let cs := childrenOf G Δ S visited u
    (cs ++ rest, visited ∪ cs.toFinset, insert u popped)

/-- State `(stack, visited, popped)` after `k` steps of DFS initialized from `R.toList`. -/
private noncomputable def encRun (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (R S : Finset V) : ℕ → List V × Finset V × Finset V
  | 0 => (R.toList, R, ∅)
  | k + 1 => encStep G Δ S (encRun G Δ R S k)

/-- Bit indicator at step `p.1` and slot `p.2` during `encRun`. -/
private noncomputable def encBit (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (R S : Finset V) (s : ℕ) (p : Fin s × Fin Δ) : Bool :=
  match encRun G Δ R S p.1.val with
  | ([], _, _) => false
  | (u :: _, visited, _) => childBit G Δ S visited u p.2

/-- The `Fin s × Fin Δ` configuration recording which neighbor slots of the `k`-th popped vertex
are newly discovered children in `S`. -/
private noncomputable def encBlock (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (R S : Finset V) (s : ℕ) : Finset (Fin s × Fin Δ) :=
  univ.filter fun p : Fin s × Fin Δ => encBit G Δ R S s p = true

private lemma encRun_inv {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) {R S : Finset V} (hcov : G.IsClusterCover R S) :
    ∀ k ≤ S.card, EncInv G R S k (encRun G Δ R S k)
  | 0, _ => by
    dsimp only [encRun]
    refine ⟨R.nodup_toList, Subset.rfl, hcov.subset, ?_, disjoint_empty_left _, card_empty, ?_⟩
    · ext x; simp
    · intro p hp; exact (notMem_empty p hp).elim
  | k + 1, hk => by
    have hprev := encRun_inv hΔ hcov k (Nat.le_of_succ_le hk)
    have hne := hprev.stack_ne_nil hcov hk
    rw [encRun]
    cases hrun : encRun G Δ R S k with
    | mk stack rest2 =>
      rcases rest2 with ⟨visited, popped⟩
      rw [hrun] at hprev hne
      cases stack with
      | nil => exact (hne rfl).elim
      | cons u rest =>
        dsimp only [encStep]
        have hvis_eq : visited = popped ∪ (u :: rest).toFinset := hprev.visited_eq
        have hnodup_u : u ∉ rest ∧ rest.Nodup := List.nodup_cons.1 hprev.nodup
        have hu_vis : u ∈ visited := by
          rw [hvis_eq]
          simp
        have hu_not_pop : u ∉ popped :=
          Finset.disjoint_right.1 hprev.disj (by simp)
        set cs := childrenOf G Δ S visited u
        have hcs_nodup : cs.Nodup := nodup_childrenOf G Δ S visited u
        have hcs_mem : ∀ w ∈ cs, G.Adj u w ∧ w ∈ S ∧ w ∉ visited := fun w hw =>
          (mem_childrenOf hΔ).1 hw
        have hrest_vis : ∀ w ∈ rest, w ∈ visited := fun w hw => by
          rw [hvis_eq]
          simp [hw]
        have hpop_vis : ∀ p ∈ popped, p ∈ visited := fun p hp => by
          rw [hvis_eq]
          exact mem_union_left _ hp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hcs_nodup, hnodup_u.2, fun a ha b hb hab => ?_⟩
          subst hab
          exact (hcs_mem a ha).2.2 (hrest_vis a hb)
        · exact hprev.roots_sub.trans subset_union_left
        · refine union_subset hprev.visited_sub ?_
          intro w hw
          exact (hcs_mem w (List.mem_toFinset.1 hw)).2.1
        · ext x
          simp only [mem_union, List.mem_toFinset, mem_insert, List.mem_append]
          have hx : x ∈ visited ↔ x ∈ popped ∨ x = u ∨ x ∈ rest := by
            rw [hvis_eq]
            simp
            tauto
          tauto
        · rw [Finset.disjoint_left]
          intro x hxpop hxst
          simp only [List.mem_toFinset, List.mem_append] at hxst
          rcases mem_insert.1 hxpop with hxu | hxp
          · rw [hxu] at hxst
            rcases hxst with hcs | hrest
            · exact (hcs_mem u hcs).2.2 hu_vis
            · exact hnodup_u.1 hrest
          · rcases hxst with hcs | hrest
            · exact (hcs_mem x hcs).2.2 (hpop_vis x hxp)
            · exact Finset.disjoint_left.1 hprev.disj hxp (by simp [hrest])
        · rw [card_insert_of_notMem hu_not_pop, hprev.popped_card]
        · intro p hp w hwS hadj
          rcases mem_insert.1 hp with rfl | hxp
          · by_cases hwv : w ∈ visited
            · exact mem_union_left _ hwv
            · exact mem_union_right _ (List.mem_toFinset.2
                ((mem_childrenOf hΔ).2 ⟨hadj, hwS, hwv⟩))
          · exact mem_union_left _ (hprev.closed p hxp w hwS hadj)

private lemma encRun_final {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) {R S : Finset V} (hcov : G.IsClusterCover R S) :
    (encRun G Δ R S S.card).1 = [] ∧ (encRun G Δ R S S.card).2.1 = S := by
  have hinv := encRun_inv hΔ hcov S.card le_rfl
  have hpop_sub : (encRun G Δ R S S.card).2.2 ⊆ S := by
    intro x hx
    exact hinv.visited_sub (by rw [hinv.visited_eq]; exact mem_union_left _ hx)
  have hpop_eq : (encRun G Δ R S S.card).2.2 = S :=
    eq_of_subset_of_card_le hpop_sub (by rw [hinv.popped_card])
  have hvis_eq : (encRun G Δ R S S.card).2.1 = S := by
    refine Subset.antisymm hinv.visited_sub ?_
    calc S = (encRun G Δ R S S.card).2.2 := hpop_eq.symm
      _ ⊆ (encRun G Δ R S S.card).2.1 := by rw [hinv.visited_eq]; exact subset_union_left
  have hnil : (encRun G Δ R S S.card).1 = [] := by
    cases hst : (encRun G Δ R S S.card).1 with
    | nil => rfl
    | cons u rest =>
      have hu_st : u ∈ (encRun G Δ R S S.card).1.toFinset := by simp [hst]
      have hu_S : u ∈ S := hinv.visited_sub (by rw [hinv.visited_eq]; exact mem_union_right _ hu_st)
      have hu_pop : u ∈ (encRun G Δ R S S.card).2.2 := hpop_eq.symm ▸ hu_S
      exact (Finset.disjoint_left.1 hinv.disj hu_pop hu_st).elim
  exact ⟨hnil, hvis_eq⟩

private lemma encRun_stack_length {G : SimpleGraph V} [DecidableRel G.Adj] {Δ s : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) {R S : Finset V} (hcov : G.IsClusterCover R S)
    (hS : S.card = s) (hs : 0 < s) :
    ∀ k ≤ s, ((encRun G Δ R S k).1.length : ℤ) =
      (R.card : ℤ) + wrapPrefixSum hs (blockWeight (encBlock G Δ R S s)) k
  | 0, _ => by
    simp [encRun, wrapPrefixSum]
  | k + 1, hk => by
    have hk_lt : k < s := hk
    have hih := encRun_stack_length hΔ hcov hS hs k hk_lt.le
    have hinv := encRun_inv hΔ hcov k (by omega)
    have hne := hinv.stack_ne_nil hcov (by omega)
    rw [wrapPrefixSum]
    have hmod : (⟨k % s, Nat.mod_lt k hs⟩ : Fin s) = ⟨k, hk_lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk_lt)
    rw [hmod]
    cases hrun : encRun G Δ R S k with
    | mk stack rest2 =>
      rcases rest2 with ⟨visited, popped⟩
      cases stack with
      | nil =>
        rw [hrun] at hne
        exact (hne rfl).elim
      | cons u rest =>
        rw [hrun] at hih
        have hstep : encRun G Δ R S (k + 1) =
            (childrenOf G Δ S visited u ++ rest,
              visited ∪ (childrenOf G Δ S visited u).toFinset, insert u popped) := by
          simp [encRun, hrun, encStep]
        have hbw : blockWeight (encBlock G Δ R S s) ⟨k, hk_lt⟩ =
            ((childrenOf G Δ S visited u).length : ℤ) - 1 := by
          rw [blockWeight, length_childrenOf]
          congr 3
          ext j
          rw [mem_filter, mem_filter, encBlock, mem_filter]
          simp [encBit, hrun]
        rw [hstep, hbw]
        simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one] at hih ⊢
        linarith

private lemma encBlock_mem_good {G : SimpleGraph V} [DecidableRel G.Adj] {Δ s : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) {R S : Finset V} (hcov : G.IsClusterCover R S)
    (hS : S.card = s) (hs : 0 < s) :
    encBlock G Δ R S s ∈
      (powersetCard (s - R.card) (univ : Finset (Fin s × Fin Δ))).filter
        (IsGoodBlock hs R.card) := by
  have hgood : IsGoodBlock hs R.card (encBlock G Δ R S s) := by
    intro k
    have hinv := encRun_inv hΔ hcov k.val (by omega)
    have hne := hinv.stack_ne_nil hcov (by omega)
    have hlen_pos : 0 < (encRun G Δ R S k.val).1.length := List.length_pos_of_ne_nil hne
    have hlen := encRun_stack_length hΔ hcov hS hs k.val k.isLt.le
    omega
  have hcard : (encBlock G Δ R S s).card = s - R.card := by
    have hlen := encRun_stack_length hΔ hcov hS hs s le_rfl
    have hnil := (encRun_final hΔ hcov).1
    rw [hS] at hnil
    rw [hnil, List.length_nil, Nat.cast_zero, wrapPrefixSum_self, sum_blockWeight] at hlen
    have hRs : R.card ≤ s := hS ▸ card_le_card hcov.subset
    omega
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨hcard, hgood⟩

/-- One step of the decoder, replaying DFS using only the configuration `A ⊆ Fin s × Fin Δ`. -/
private noncomputable def decStep (G : SimpleGraph V) [DecidableRel G.Adj] (Δ s : ℕ)
    (A : Finset (Fin s × Fin Δ)) (k : Fin s) : List V × Finset V → List V × Finset V
  | ([], visited) => ([], visited)
  | (u :: rest, visited) =>
    let cs := (List.finRange Δ).filterMap fun j =>
      if (k, j) ∈ A then nbr G Δ u j else none
    (cs ++ rest, visited ∪ cs.toFinset)

/-- Decoder state `(stack, visited)` after `k ≤ s` steps, starting from `(R.toList, R)`. -/
private noncomputable def decRun (G : SimpleGraph V) [DecidableRel G.Adj] (Δ s : ℕ)
    (R : Finset V) (A : Finset (Fin s × Fin Δ)) : (k : ℕ) → k ≤ s → List V × Finset V
  | 0, _ => (R.toList, R)
  | k + 1, hk => decStep G Δ s A ⟨k, hk⟩ (decRun G Δ s R A k (Nat.le_of_succ_le hk))

private lemma decRun_eq_encRun (G : SimpleGraph V) [DecidableRel G.Adj] (Δ s : ℕ)
    (R S : Finset V) :
    ∀ (k : ℕ) (hk : k ≤ s),
      decRun G Δ s R (encBlock G Δ R S s) k hk =
        ((encRun G Δ R S k).1, (encRun G Δ R S k).2.1)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [decRun, decRun_eq_encRun G Δ s R S k (Nat.le_of_succ_le hk)]
    cases hrun : encRun G Δ R S k with
    | mk stack rest2 =>
      rcases rest2 with ⟨visited, popped⟩
      cases stack with
      | nil => simp [decStep, encRun, hrun, encStep]
      | cons u rest =>
        have hstep : encRun G Δ R S (k + 1) =
            (childrenOf G Δ S visited u ++ rest,
              visited ∪ (childrenOf G Δ S visited u).toFinset, insert u popped) := by
          simp [encRun, hrun, encStep]
        rw [hstep]
        dsimp only [decStep]
        have hcs :
            ((List.finRange Δ).filterMap fun j =>
              if (⟨k, hk⟩, j) ∈ encBlock G Δ R S s then nbr G Δ u j else none) =
              childrenOf G Δ S visited u := by
          unfold childrenOf
          congr 1
          funext j
          have hmem :
              (⟨k, hk⟩, j) ∈ encBlock G Δ R S s ↔ childBit G Δ S visited u j = true := by
            rw [encBlock, mem_filter]
            simp [encBit, hrun]
          rw [if_congr hmem rfl rfl]
          cases hnbr : nbr G Δ u j with
          | none => simp [childBit, hnbr]
          | some w =>
            by_cases hw : w ∈ S ∧ w ∉ visited <;> simp [childBit, hnbr, hw]
        rw [hcs]

private lemma encBlock_injOn {G : SimpleGraph V} [DecidableRel G.Adj] {Δ s : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (R : Finset V)
    {S₁ S₂ : Finset V} (h₁ : S₁.card = s ∧ G.IsClusterCover R S₁)
    (h₂ : S₂.card = s ∧ G.IsClusterCover R S₂)
    (heq : encBlock G Δ R S₁ s = encBlock G Δ R S₂ s) : S₁ = S₂ := by
  have hd₁ : (decRun G Δ s R (encBlock G Δ R S₁ s) s le_rfl).2 = S₁ := by
    rw [decRun_eq_encRun]
    have hf := (encRun_final hΔ h₁.2).2
    rwa [h₁.1] at hf
  have hd₂ : (decRun G Δ s R (encBlock G Δ R S₂ s) s le_rfl).2 = S₂ := by
    rw [decRun_eq_encRun]
    have hf := (encRun_final hΔ h₂.2).2
    rwa [h₂.1] at hf
  rw [← hd₁, heq, hd₂]

end Traversal

end DFSEncoding

/-! ### Main counting theorems -/

section MainTheorems

open ConnectedSetCount

variable {V : Type*} [Fintype V]

/-- **Exact Raney / cycle-lemma bound for cluster covers**: in a graph of maximum degree at most
`Δ`, the number of cluster covers `S` of `R` of cardinality `s` satisfies
`s * #{S | S.card = s ∧ G.IsClusterCover R S} ≤ R.card * (Δ * s).choose (s - R.card)`. -/
theorem card_clusterCover_mul_le_choose (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (R : Finset V) [DecidablePred (G.IsClusterCover R)] (s : ℕ) :
    s * #{S : Finset V | S.card = s ∧ G.IsClusterCover R S} ≤
      R.card * (Δ * s).choose (s - R.card) := by
  let _ := Classical.decEq V
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  by_cases hRs : R.card ≤ s
  · by_cases hR : R.Nonempty
    · have hinj :
          #{S : Finset V | S.card = s ∧ G.IsClusterCover R S} ≤
            ((powersetCard (s - R.card) (univ : Finset (Fin s × Fin Δ))).filter
              (IsGoodBlock hs R.card)).card := by
        refine card_le_card_of_injOn (fun S => encBlock G Δ R S s) ?_ ?_
        · intro S hS
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
          exact mem_coe.2 (encBlock_mem_good hΔ hS.2 hS.1 hs)
        · intro S₁ h₁ S₂ h₂ heq
          simp only [mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
          exact encBlock_injOn hΔ R h₁ h₂ heq
      calc s * #{S : Finset V | S.card = s ∧ G.IsClusterCover R S}
          ≤ s * ((powersetCard (s - R.card) (univ : Finset (Fin s × Fin Δ))).filter
              (IsGoodBlock hs R.card)).card := Nat.mul_le_mul_left s hinj
        _ ≤ R.card * (Δ * s).choose (s - R.card) := card_goodBlock_mul_le_choose hs hRs
    · rw [not_nonempty_iff_eq_empty] at hR
      have hempty : (univ.filter fun S : Finset V => S.card = s ∧ G.IsClusterCover R S) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S _ ⟨hS, hcov⟩
        obtain ⟨v, hv⟩ := card_pos.1 (hS.symm ▸ hs)
        obtain ⟨r, hr, _⟩ := hcov.2 v hv
        rw [hR] at hr
        exact notMem_empty r hr
      simp [hempty]
  · have hempty : (univ.filter fun S : Finset V => S.card = s ∧ G.IsClusterCover R S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ ⟨hS, hcov⟩
      have := card_le_card hcov.subset
      omega
    simp [hempty]

/-- **Cluster-cover counting bound** (Aliferis–Gottesman–Preskill Lemma 5; Zhou et al. SI Lemma 9):
for any nonempty root set `R` in a graph of maximum degree at most `Δ`, the number of cluster
covers of `R` of cardinality `s` is at most `exp (R.card - 1) * (e * Δ) ^ (s - R.card)`. -/
theorem card_clusterCover_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (R : Finset V) [DecidablePred (G.IsClusterCover R)] (hR : R.Nonempty) (s : ℕ) :
    (#{S : Finset V | S.card = s ∧ G.IsClusterCover R S} : ℝ) ≤
      Real.exp ((R.card : ℝ) - 1) * (Real.exp 1 * (Δ : ℝ)) ^ (s - R.card) := by
  by_cases hRs : R.card ≤ s
  · have hR1 : 1 ≤ R.card := hR.card_pos
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (lt_of_lt_of_le hR.card_pos hRs)
    have hcomb :
        (s : ℝ) * (#{S : Finset V | S.card = s ∧ G.IsClusterCover R S} : ℝ) ≤
          (R.card : ℝ) * ((Δ * s).choose (s - R.card) : ℝ) := by
      exact_mod_cast card_clusterCover_mul_le_choose G hΔ R s
    have hbound := hcomb.trans (cast_mul_choose_le_mul_exp_pow hR1 hRs)
    exact le_of_mul_le_mul_left hbound hs_pos
  · have hempty : (univ.filter fun S : Finset V => S.card = s ∧ G.IsClusterCover R S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ ⟨hS, hcov⟩
      have := card_le_card hcov.subset
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- **Multi-root connected-subset counting bound**: for any nonempty set `R` in a graph of maximum
degree at most `Δ`, the number of connected finsets `S` of cardinality `s` containing `R` is at
most `exp (R.card - 1) * (e * Δ) ^ (s - R.card)`. -/
theorem card_connectedFinset_subset_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (R : Finset V) (hR : R.Nonempty) (s : ℕ) [DecidablePred G.IsConnectedFinset] :
    (#{S : Finset V | S.card = s ∧ R ⊆ S ∧ G.IsConnectedFinset S} : ℝ) ≤
      Real.exp ((R.card : ℝ) - 1) * (Real.exp 1 * (Δ : ℝ)) ^ (s - R.card) := by
  let _ := Classical.decPred (G.IsClusterCover R)
  have hle :
      #{S : Finset V | S.card = s ∧ R ⊆ S ∧ G.IsConnectedFinset S} ≤
        #{S : Finset V | S.card = s ∧ G.IsClusterCover R S} := by
    refine card_le_card fun S hS => ?_
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact ⟨hS.1, hS.2.2.isClusterCover hR hS.2.1⟩
  exact (Nat.cast_le.2 hle).trans (card_clusterCover_le G hΔ R hR s)

/-- **Single-root connected-subset counting bound** (Aliferis–Gottesman–Preskill Lemma 5;
Gottesman Lemma 2): in a graph of maximum degree at most `Δ`, the number of connected finsets of
cardinality `s` containing a fixed vertex `v` is at most `(e * Δ) ^ (s - 1)`. -/
theorem card_connectedFinset_mem_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (v : V) (s : ℕ) [DecidablePred G.IsConnectedFinset] :
    (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ) ≤
      (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
  have heq :
      (univ.filter fun S : Finset V => S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S) =
        univ.filter fun S : Finset V => S.card = s ∧ {v} ⊆ S ∧ G.IsConnectedFinset S := by
    ext S
    simp [singleton_subset_iff]
  rw [heq]
  have h := card_connectedFinset_subset_le G hΔ {v} (singleton_nonempty v) s
  simpa using h

/-- Summing over roots, `s` times the number of connected finsets of cardinality `s` is at most
`Fintype.card V * (e * Δ) ^ (s - 1)`. -/
theorem mul_card_connectedFinset_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (s : ℕ) [DecidablePred G.IsConnectedFinset] :
    (s : ℝ) * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) ≤
      (Fintype.card V : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
  let _ := Classical.decEq V
  have hdouble :
      s * #{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} =
        ∑ v : V, #{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} := by
    calc s * #{S : Finset V | S.card = s ∧ G.IsConnectedFinset S}
        = ∑ S with S.card = s ∧ G.IsConnectedFinset S, S.card := by
            rw [mul_comm, ← sum_const_nat (fun S hS => (mem_filter.1 hS).2.1)]
      _ = ∑ S with S.card = s ∧ G.IsConnectedFinset S, ∑ v : V, if v ∈ S then 1 else 0 := by
            refine sum_congr rfl fun S _ => ?_
            rw [← card_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ v : V, ∑ S with S.card = s ∧ G.IsConnectedFinset S, if v ∈ S then 1 else 0 :=
            sum_comm
      _ = ∑ v : V, #{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} := by
            refine sum_congr rfl fun v _ => ?_
            rw [card_filter, sum_filter]
            refine sum_congr rfl fun S _ => ?_
            by_cases hS : S.card = s <;> by_cases hv : v ∈ S <;>
              by_cases hc : G.IsConnectedFinset S <;> simp [hS, hv, hc]
  have hdoubleR :
      (s : ℝ) * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) =
        ∑ v : V, (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ) := by
    exact_mod_cast hdouble
  rw [hdoubleR]
  calc ∑ v : V, (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ)
      ≤ ∑ _v : V, (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) :=
        sum_le_sum fun v _ => card_connectedFinset_mem_le G hΔ v s
    _ = (Fintype.card V : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by simp

/-- Total number of connected finsets of cardinality `s` in a graph of maximum degree at most
`Δ` is at most `Fintype.card V * (e * Δ) ^ (s - 1)`. -/
theorem card_connectedFinset_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (s : ℕ) [DecidablePred G.IsConnectedFinset] :
    (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) ≤
      (Fintype.card V : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hempty :
        (univ.filter fun S : Finset V => S.card = 0 ∧ G.IsConnectedFinset S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ ⟨hS, hconn⟩
      exact hconn.nonempty.ne_empty (card_eq_zero.1 hS)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ)
      = 1 * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) := (one_mul _).symm
    _ ≤ (s : ℝ) * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) := by gcongr
    _ ≤ (Fintype.card V : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) :=
        mul_card_connectedFinset_le G hΔ s

end MainTheorems

/-! ### Tight parent-aware DFS encoding (FGL17 Lemma 27 and Corollary 28) -/

section TightDFSEncoding

open ConnectedSetCount

section LocalNeighborsExcl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local indexing of the neighbors of `u` other than its DFS parent `p` into `Fin (d - 1)`,
padded with `none`. -/
private noncomputable def nbrExcl (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (u p : V) (j : Fin (d - 1)) : Option V :=
  if hj : j.val < ((G.neighborFinset u).erase p).card then
    some (((G.neighborFinset u).erase p).equivFin.symm ⟨j.val, hj⟩).val
  else
    none

private lemma nbrExcl_adj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {u p w : V}
    {j : Fin (d - 1)} (h : nbrExcl G d u p j = some w) : G.Adj u w ∧ w ≠ p := by
  unfold nbrExcl at h
  split_ifs at h with hj
  have hw := Option.some.inj h
  rw [← hw]
  have hmem := mem_erase.1 (((G.neighborFinset u).erase p).equivFin.symm ⟨j.val, hj⟩).property
  exact ⟨(mem_neighborFinset G u _).1 hmem.2, hmem.1⟩

private lemma nbrExcl_surj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {u p w : V} (hadjp : G.Adj u p)
    (hadjw : G.Adj u w) (hne : w ≠ p) :
    ∃ j : Fin (d - 1), nbrExcl G d u p j = some w := by
  have hp : p ∈ G.neighborFinset u := (mem_neighborFinset G u p).2 hadjp
  have hw : w ∈ (G.neighborFinset u).erase p :=
    mem_erase.2 ⟨hne, (mem_neighborFinset G u w).2 hadjw⟩
  have hcard : ((G.neighborFinset u).erase p).card ≤ d - 1 := by
    rw [card_erase_of_mem hp]
    have := hΔ u
    omega
  set idx := ((G.neighborFinset u).erase p).equivFin ⟨w, hw⟩
  refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hcard⟩, ?_⟩
  unfold nbrExcl
  rw [dite_eq_left idx.isLt]
  simp only [Fin.eta, idx, Equiv.symm_apply_apply]

private lemma nbrExcl_inj {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {u p w : V}
    {j₁ j₂ : Fin (d - 1)}
    (h₁ : nbrExcl G d u p j₁ = some w) (h₂ : nbrExcl G d u p j₂ = some w) : j₁ = j₂ := by
  unfold nbrExcl at h₁ h₂
  split_ifs at h₁ with hj₁
  split_ifs at h₂ with hj₂
  have hval :
      (((G.neighborFinset u).erase p).equivFin.symm ⟨j₁.val, hj₁⟩).val =
        (((G.neighborFinset u).erase p).equivFin.symm ⟨j₂.val, hj₂⟩).val :=
    (Option.some.inj h₁).trans (Option.some.inj h₂).symm
  have hsub := Subtype.ext hval
  have hfin := ((G.neighborFinset u).erase p).equivFin.symm.injective hsub
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

end LocalNeighborsExcl

/-- Invariant maintained at step `k ≤ S.card - 1` of the parent-aware DFS `encRunP`. -/
private structure EncInvP {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) (S : Finset V)
    (k : ℕ) (st : List (V × V) × Finset V × Finset V) : Prop where
  nodup : (st.1.map Prod.fst).Nodup
  root_popped : v ∈ st.2.2
  parent_info : ∀ up ∈ st.1, up.2 ∈ st.2.2 ∧ G.Adj up.1 up.2
  visited_sub : st.2.1 ⊆ S
  visited_eq : st.2.1 = st.2.2 ∪ (st.1.map Prod.fst).toFinset
  disj : Disjoint st.2.2 (st.1.map Prod.fst).toFinset
  popped_card : st.2.2.card = k + 1
  closed : ∀ p ∈ st.2.2, ∀ w ∈ S, G.Adj p w → w ∈ st.2.1

private lemma EncInvP.stack_ne_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {S : Finset V} {k : ℕ} {st : List (V × V) × Finset V × Finset V}
    (hinv : EncInvP G v S k st) (hvS : v ∈ S) (hconn : G.IsConnectedFinset S)
    (hk : k + 1 < S.card) : st.1 ≠ [] := by
  intro hnil
  have hvis_eq : st.2.1 = st.2.2 := by
    rw [hinv.visited_eq, hnil]
    simp
  have hlt : st.2.1.card < S.card := by
    rw [hvis_eq, hinv.popped_card]
    exact hk
  obtain ⟨u, huS, hunot⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
    ⟨hinv.visited_sub, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩)
  obtain ⟨W⟩ := hconn.preconnected ⟨v, hvS⟩ ⟨u, huS⟩
  have hv_vis : v ∈ st.2.1 := by
    rw [hvis_eq]; exact hinv.root_popped
  obtain ⟨p, hp, w, hwS, hwnot, hadj⟩ := exists_adj_of_walk_mem_notMem W hv_vis hunot
  rw [hvis_eq] at hp
  exact hwnot (hinv.closed p hp w hwS hadj)

section ParentTraversal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Indicator bit for whether neighbor slot `j` of the root `v` lies in `S \ {v}`. -/
private noncomputable def rootBit (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (v : V) (j : Fin d) : Bool :=
  match nbr G d v j with
  | some w => decide (w ∈ S ∧ w ≠ v)
  | none => false

/-- The finset of root neighbor slots discovering vertices of `S \ {v}`. -/
private noncomputable def rootBlock (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (v : V) : Finset (Fin d) :=
  univ.filter fun j : Fin d => rootBit G d S v j = true

/-- The neighbors of the root `v` in `S \ {v}`, paired with their parent `v`. -/
private noncomputable def rootChildren (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (v : V) : List (V × V) :=
  (List.finRange d).filterMap fun j =>
    match nbr G d v j with
    | some w => if w ∈ S ∧ w ≠ v then some (w, v) else none
    | none => none

private lemma mem_rootChildren {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {S : Finset V} {v : V} {up : V × V} :
    up ∈ rootChildren G d S v ↔ up.2 = v ∧ G.Adj v up.1 ∧ up.1 ∈ S ∧ up.1 ≠ v := by
  simp only [rootChildren, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hnbr : nbr G d v j with
    | none => simp [hnbr] at hj
    | some w =>
      simp only [hnbr] at hj
      split_ifs at hj with hw
      have hpair : (w, v) = up := Option.some.inj hj
      subst hpair
      exact ⟨rfl, nbr_adj hnbr, hw⟩
  · rintro ⟨hp, hadj, hwS, hne⟩
    obtain ⟨j, hj⟩ := nbr_surj hΔ hadj
    rcases up with ⟨w, p⟩
    dsimp only at hp hadj hwS hne
    subst hp
    exact ⟨j, by simp [hj, hwS, hne]⟩

private lemma nodup_map_fst_rootChildren (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (v : V) : ((rootChildren G d S v).map Prod.fst).Nodup := by
  have heq : (rootChildren G d S v).map Prod.fst =
      (List.finRange d).filterMap fun j =>
        match nbr G d v j with
        | some w => if w ∈ S ∧ w ≠ v then some w else none
        | none => none := by
    unfold rootChildren
    rw [List.map_filterMap]
    congr 1
    funext j
    cases nbr G d v j with
    | none => rfl
    | some w => by_cases hw : w ∈ S ∧ w ≠ v <;> simp [hw]
  rw [heq]
  refine (List.nodup_finRange d).filterMap fun j₁ j₂ w h₁ h₂ => ?_
  have hnbr₁ : nbr G d v j₁ = some w := by
    cases h : nbr G d v j₁ with
    | none => simp [h] at h₁
    | some x =>
      simp only [h] at h₁
      split_ifs at h₁ with hx
      · simpa using h₁
      · simp at h₁
  have hnbr₂ : nbr G d v j₂ = some w := by
    cases h : nbr G d v j₂ with
    | none => simp [h] at h₂
    | some x =>
      simp only [h] at h₂
      split_ifs at h₂ with hx
      · simpa using h₂
      · simp at h₂
  exact nbr_inj hnbr₁ hnbr₂

private lemma length_rootChildren (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) (v : V) :
    (rootChildren G d S v).length = (rootBlock G d S v).card := by
  unfold rootChildren rootBlock
  rw [length_filterMap_finRange]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, rootBit]
  cases hnbr : nbr G d v j with
  | none => simp [hnbr]
  | some w => by_cases h : w ∈ S ∧ w ≠ v <;> simp [hnbr, h]

/-- Indicator bit for whether non-parent neighbor slot `j` of `u` (with parent `p`) discovers an
unvisited vertex in `S`. -/
private noncomputable def childBitP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S visited : Finset V) (u p : V) (j : Fin (d - 1)) : Bool :=
  match nbrExcl G d u p j with
  | some w => decide (w ∈ S ∧ w ∉ visited)
  | none => false

/-- Unvisited non-parent neighbors of `u` (with parent `p`) inside `S`, paired with parent `u`. -/
private noncomputable def childrenOfP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S visited : Finset V) (u p : V) : List (V × V) :=
  (List.finRange (d - 1)).filterMap fun j =>
    match nbrExcl G d u p j with
    | some w => if w ∈ S ∧ w ∉ visited then some (w, u) else none
    | none => none

private lemma mem_childrenOfP {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {S visited : Finset V} {u p : V}
    (hadjp : G.Adj u p) (hpv : p ∈ visited) {wq : V × V} :
    wq ∈ childrenOfP G d S visited u p ↔
      wq.2 = u ∧ G.Adj u wq.1 ∧ wq.1 ∈ S ∧ wq.1 ∉ visited := by
  simp only [childrenOfP, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    cases hnbr : nbrExcl G d u p j with
    | none => simp [hnbr] at hj
    | some w =>
      simp only [hnbr] at hj
      split_ifs at hj with hw
      have hpair : (w, u) = wq := Option.some.inj hj
      subst hpair
      exact ⟨rfl, (nbrExcl_adj hnbr).1, hw⟩
  · rintro ⟨hq, hadj, hwS, hwv⟩
    have hne : wq.1 ≠ p := fun h => hwv (h ▸ hpv)
    obtain ⟨j, hj⟩ := nbrExcl_surj hΔ hadjp hadj hne
    rcases wq with ⟨w, q⟩
    dsimp only at hq hadj hwS hwv
    subst hq
    exact ⟨j, by simp [hj, hwS, hwv]⟩

private lemma nodup_map_fst_childrenOfP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S visited : Finset V) (u p : V) : ((childrenOfP G d S visited u p).map Prod.fst).Nodup := by
  have heq : (childrenOfP G d S visited u p).map Prod.fst =
      (List.finRange (d - 1)).filterMap fun j =>
        match nbrExcl G d u p j with
        | some w => if w ∈ S ∧ w ∉ visited then some w else none
        | none => none := by
    unfold childrenOfP
    rw [List.map_filterMap]
    congr 1
    funext j
    cases nbrExcl G d u p j with
    | none => rfl
    | some w => by_cases hw : w ∈ S ∧ w ∉ visited <;> simp [hw]
  rw [heq]
  refine (List.nodup_finRange (d - 1)).filterMap fun j₁ j₂ w h₁ h₂ => ?_
  have hnbr₁ : nbrExcl G d u p j₁ = some w := by
    cases h : nbrExcl G d u p j₁ with
    | none => simp [h] at h₁
    | some x =>
      simp only [h] at h₁
      split_ifs at h₁ with hx
      · simpa using h₁
      · simp at h₁
  have hnbr₂ : nbrExcl G d u p j₂ = some w := by
    cases h : nbrExcl G d u p j₂ with
    | none => simp [h] at h₂
    | some x =>
      simp only [h] at h₂
      split_ifs at h₂ with hx
      · simpa using h₂
      · simp at h₂
  exact nbrExcl_inj hnbr₁ hnbr₂

private lemma length_childrenOfP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S visited : Finset V) (u p : V) :
    (childrenOfP G d S visited u p).length =
      (univ.filter fun j : Fin (d - 1) => childBitP G d S visited u p j = true).card := by
  unfold childrenOfP
  rw [length_filterMap_finRange]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, childBitP]
  cases hnbr : nbrExcl G d u p j with
  | none => simp [hnbr]
  | some w => by_cases h : w ∈ S ∧ w ∉ visited <;> simp [hnbr, h]

/-- One step of parent-aware DFS on `(stack, visited, popped)`. -/
private noncomputable def encStepP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S : Finset V) :
    List (V × V) × Finset V × Finset V → List (V × V) × Finset V × Finset V
  | ([], visited, popped) => ([], visited, popped)
  | ((u, p) :: rest, visited, popped) =>
    let cs := childrenOfP G d S visited u p
    (cs ++ rest, visited ∪ (cs.map Prod.fst).toFinset, insert u popped)

/-- State `(stack, visited, popped)` after `k` non-root steps of parent-aware DFS from root `v`. -/
private noncomputable def encRunP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (S : Finset V) : ℕ → List (V × V) × Finset V × Finset V
  | 0 =>
    let rc := rootChildren G d S v
    (rc, insert v (rc.map Prod.fst).toFinset, {v})
  | k + 1 => encStepP G d S (encRunP G d v S k)

/-- Bit indicator at non-root step `q.1` and slot `q.2 : Fin (d - 1)` during `encRunP`. -/
private noncomputable def encBitP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (S : Finset V) (s' : ℕ) (q : Fin s' × Fin (d - 1)) : Bool :=
  match encRunP G d v S q.1.val with
  | ([], _, _) => false
  | ((u, p) :: _, visited, _) => childBitP G d S visited u p q.2

/-- The `Fin s' × Fin (d - 1)` configuration recording which non-parent neighbor slots of the
`k`-th popped non-root vertex are newly discovered children in `S`. -/
private noncomputable def encBlockP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (S : Finset V) (s' : ℕ) : Finset (Fin s' × Fin (d - 1)) :=
  univ.filter fun q : Fin s' × Fin (d - 1) => encBitP G d v S s' q = true

private lemma encRunP_inv {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {v : V} {S : Finset V}
    (hvS : v ∈ S) (hconn : G.IsConnectedFinset S) :
    ∀ k, k + 1 ≤ S.card → EncInvP G v S k (encRunP G d v S k)
  | 0, _ => by
    dsimp only [encRunP]
    set rc := rootChildren G d S v
    have hrc_mem : ∀ up ∈ rc, up.2 = v ∧ G.Adj v up.1 ∧ up.1 ∈ S ∧ up.1 ≠ v :=
      fun up hup => (mem_rootChildren hΔ).1 hup
    refine ⟨nodup_map_fst_rootChildren G d S v, mem_singleton_self v, ?_, ?_, ?_, ?_,
      card_singleton v, ?_⟩
    · intro up hup
      obtain ⟨hp, hadj, -, -⟩ := hrc_mem up hup
      rw [hp]
      exact ⟨mem_singleton_self v, hadj.symm⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx'
      · exact hvS
      · obtain ⟨up, hup, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx')
        exact (hrc_mem up hup).2.2.1
    · ext x
      simp [mem_insert]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxv : x = v := mem_singleton.1 hx1
      subst hxv
      obtain ⟨up, hup, hfst⟩ := List.mem_map.1 (List.mem_toFinset.1 hx2)
      exact (hrc_mem up hup).2.2.2 hfst
    · intro p hp w hwS hadj
      have hpv : p = v := mem_singleton.1 hp
      rw [hpv] at hadj
      have hne : w ≠ v := hadj.ne'
      have hmem : (w, v) ∈ rc := (mem_rootChildren hΔ).2 ⟨rfl, hadj, hwS, hne⟩
      exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨(w, v), hmem, rfl⟩))
  | k + 1, hk => by
    have hprev := encRunP_inv hΔ hvS hconn k (by omega)
    have hne := hprev.stack_ne_nil hvS hconn hk
    rw [encRunP]
    cases hrun : encRunP G d v S k with
    | mk stack rest2 =>
      rcases rest2 with ⟨visited, popped⟩
      rw [hrun] at hprev hne
      cases stack with
      | nil => exact (hne rfl).elim
      | cons up rest =>
        rcases up with ⟨u, p⟩
        dsimp only [encStepP]
        have hvis_eq : visited = popped ∪ (((u, p) :: rest).map Prod.fst).toFinset :=
          hprev.visited_eq
        have hnodup_u : u ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup :=
          List.nodup_cons.1 hprev.nodup
        have hu_vis : u ∈ visited := by rw [hvis_eq]; simp
        have hu_not_pop : u ∉ popped :=
          Finset.disjoint_right.1 hprev.disj (by simp)
        have hup_info := hprev.parent_info (u, p) List.mem_cons_self
        have hp_vis : p ∈ visited := by rw [hvis_eq]; exact mem_union_left _ hup_info.1
        set cs := childrenOfP G d S visited u p
        have hcs_nodup : (cs.map Prod.fst).Nodup := nodup_map_fst_childrenOfP G d S visited u p
        have hcs_mem : ∀ wq ∈ cs,
            wq.2 = u ∧ G.Adj u wq.1 ∧ wq.1 ∈ S ∧ wq.1 ∉ visited :=
          fun wq hwq => (mem_childrenOfP hΔ hup_info.2 hp_vis).1 hwq
        have hrest_vis : ∀ x ∈ rest.map Prod.fst, x ∈ visited := fun x hx => by
          rw [hvis_eq]; simp [hx]
        have hpop_vis : ∀ q ∈ popped, q ∈ visited := fun q hq => by
          rw [hvis_eq]; exact mem_union_left _ hq
        refine ⟨?_, mem_insert_of_mem hprev.root_popped, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hcs_nodup, hnodup_u.2, fun a ha b hb hab => ?_⟩
          subst hab
          obtain ⟨wq, hwq, rfl⟩ := List.mem_map.1 ha
          exact (hcs_mem wq hwq).2.2.2 (hrest_vis wq.1 hb)
        · intro wq hwq
          rcases List.mem_append.1 hwq with hwq | hwq
          · obtain ⟨hq, hadj, -, -⟩ := hcs_mem wq hwq
            rw [hq]
            exact ⟨mem_insert_self u popped, hadj.symm⟩
          · obtain ⟨hq, hadj⟩ := hprev.parent_info wq (List.mem_cons_of_mem _ hwq)
            exact ⟨mem_insert_of_mem hq, hadj⟩
        · refine union_subset hprev.visited_sub ?_
          intro x hx
          obtain ⟨wq, hwq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
          exact (hcs_mem wq hwq).2.2.1
        · ext x
          simp only [mem_union, List.map_append, List.mem_toFinset, mem_insert, List.mem_append]
          have hx : x ∈ visited ↔ x ∈ popped ∨ x = u ∨ x ∈ rest.map Prod.fst := by
            rw [hvis_eq]; simp; tauto
          tauto
        · rw [Finset.disjoint_left]
          intro x hxpop hxst
          simp only [List.map_append, List.mem_toFinset, List.mem_append] at hxst
          rcases mem_insert.1 hxpop with hxu | hxp
          · rw [hxu] at hxst
            rcases hxst with hcs | hrest
            · obtain ⟨wq, hwq, hfst⟩ := List.mem_map.1 hcs
              exact (hcs_mem wq hwq).2.2.2 (hfst ▸ hu_vis)
            · exact hnodup_u.1 hrest
          · rcases hxst with hcs | hrest
            · obtain ⟨wq, hwq, hfst⟩ := List.mem_map.1 hcs
              exact (hcs_mem wq hwq).2.2.2 (hfst ▸ hpop_vis x hxp)
            · exact Finset.disjoint_left.1 hprev.disj hxp (by simp [hrest])
        · rw [card_insert_of_notMem hu_not_pop, hprev.popped_card]
        · intro q hq w hwS hadj
          rcases mem_insert.1 hq with hqu | hqp
          · rw [hqu] at hadj
            by_cases hwv : w ∈ visited
            · exact mem_union_left _ hwv
            · have hmem : (w, u) ∈ cs :=
                (mem_childrenOfP hΔ hup_info.2 hp_vis).2 ⟨rfl, hadj, hwS, hwv⟩
              exact mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ⟨(w, u), hmem, rfl⟩))
          · exact mem_union_left _ (hprev.closed q hqp w hwS hadj)

private lemma encRunP_final {G : SimpleGraph V} [DecidableRel G.Adj] {d s' : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {v : V} {S : Finset V}
    (hvS : v ∈ S) (hconn : G.IsConnectedFinset S) (hS : S.card = s' + 1) :
    (encRunP G d v S s').1 = [] ∧ (encRunP G d v S s').2.1 = S := by
  have hinv := encRunP_inv hΔ hvS hconn s' hS.ge
  have hpop_sub : (encRunP G d v S s').2.2 ⊆ S := fun x hx =>
    hinv.visited_sub (by rw [hinv.visited_eq]; exact mem_union_left _ hx)
  have hpop_eq : (encRunP G d v S s').2.2 = S :=
    eq_of_subset_of_card_le hpop_sub (by rw [hinv.popped_card, hS])
  have hvis_eq : (encRunP G d v S s').2.1 = S :=
    Subset.antisymm hinv.visited_sub
      (hpop_eq.symm.subset.trans (by rw [hinv.visited_eq]; exact subset_union_left))
  have hnil : (encRunP G d v S s').1 = [] := by
    cases hst : (encRunP G d v S s').1 with
    | nil => rfl
    | cons up rest =>
      have hu_st : up.1 ∈ ((encRunP G d v S s').1.map Prod.fst).toFinset := by simp [hst]
      have hu_S : up.1 ∈ S :=
        hinv.visited_sub (by rw [hinv.visited_eq]; exact mem_union_right _ hu_st)
      have hu_pop : up.1 ∈ (encRunP G d v S s').2.2 := hpop_eq.symm ▸ hu_S
      exact (Finset.disjoint_left.1 hinv.disj hu_pop hu_st).elim
  exact ⟨hnil, hvis_eq⟩

private lemma encRunP_stack_length {G : SimpleGraph V} [DecidableRel G.Adj] {d s' : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {v : V} {S : Finset V}
    (hvS : v ∈ S) (hconn : G.IsConnectedFinset S) (hS : S.card = s' + 1) (hs' : 0 < s') :
    ∀ k ≤ s', ((encRunP G d v S k).1.length : ℤ) =
      ((rootBlock G d S v).card : ℤ) + wrapPrefixSum hs' (blockWeight (encBlockP G d v S s')) k
  | 0, _ => by
    simp [encRunP, wrapPrefixSum, length_rootChildren]
  | k + 1, hk => by
    have hk_lt : k < s' := hk
    have hih := encRunP_stack_length hΔ hvS hconn hS hs' k hk_lt.le
    have hinv := encRunP_inv hΔ hvS hconn k (by omega)
    have hne := hinv.stack_ne_nil hvS hconn (by omega)
    rw [wrapPrefixSum]
    have hmod : (⟨k % s', Nat.mod_lt k hs'⟩ : Fin s') = ⟨k, hk_lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk_lt)
    rw [hmod]
    cases hrun : encRunP G d v S k with
    | mk stack rest2 =>
      rcases rest2 with ⟨visited, popped⟩
      cases stack with
      | nil =>
        rw [hrun] at hne
        exact (hne rfl).elim
      | cons up rest =>
        rcases up with ⟨u, p⟩
        rw [hrun] at hih
        have hstep : encRunP G d v S (k + 1) =
            (childrenOfP G d S visited u p ++ rest,
              visited ∪ ((childrenOfP G d S visited u p).map Prod.fst).toFinset,
              insert u popped) := by
          simp [encRunP, hrun, encStepP]
        have hbw : blockWeight (encBlockP G d v S s') ⟨k, hk_lt⟩ =
            ((childrenOfP G d S visited u p).length : ℤ) - 1 := by
          rw [blockWeight, length_childrenOfP]
          congr 3
          ext j
          rw [mem_filter, mem_filter, encBlockP, mem_filter]
          simp [encBitP, hrun]
        rw [hstep, hbw]
        simp only [List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one] at hih ⊢
        linarith

private lemma rootBlock_card_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {d s' : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {v : V} {S : Finset V}
    (hvS : v ∈ S) (hconn : G.IsConnectedFinset S) (hS : S.card = s' + 1) (hs' : 0 < s') :
    1 ≤ (rootBlock G d S v).card ∧ (rootBlock G d S v).card ≤ s' := by
  have hinv := encRunP_inv hΔ hvS hconn 0 (by omega)
  have hne := hinv.stack_ne_nil hvS hconn (by omega)
  have hpos : 0 < (rootChildren G d S v).length := List.length_pos_of_ne_nil hne
  rw [length_rootChildren] at hpos
  have hle : (rootBlock G d S v).card ≤ s' := by
    rw [← length_rootChildren]
    have hnodup := nodup_map_fst_rootChildren G d S v
    have hlen : (rootChildren G d S v).length =
        ((rootChildren G d S v).map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    rw [hlen]
    have hsub : ((rootChildren G d S v).map Prod.fst).toFinset ⊆ S.erase v := by
      intro w hw
      obtain ⟨up, hup, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      have hm := (mem_rootChildren hΔ).1 hup
      exact mem_erase.2 ⟨hm.2.2.2, hm.2.2.1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hvS, hS] at this
    omega
  exact ⟨hpos, hle⟩

private lemma encBlockP_mem_good {G : SimpleGraph V} [DecidableRel G.Adj] {d s' : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) {v : V} {S : Finset V}
    (hvS : v ∈ S) (hconn : G.IsConnectedFinset S) (hS : S.card = s' + 1) (hs' : 0 < s') :
    encBlockP G d v S s' ∈
      (powersetCard (s' - (rootBlock G d S v).card)
        (univ : Finset (Fin s' × Fin (d - 1)))).filter
          (IsGoodBlock hs' (rootBlock G d S v).card) := by
  have hgood : IsGoodBlock hs' (rootBlock G d S v).card (encBlockP G d v S s') := by
    intro k
    have hinv := encRunP_inv hΔ hvS hconn k.val (by omega)
    have hne := hinv.stack_ne_nil hvS hconn (by omega)
    have hlen_pos : 0 < (encRunP G d v S k.val).1.length := List.length_pos_of_ne_nil hne
    have hlen := encRunP_stack_length hΔ hvS hconn hS hs' k.val k.isLt.le
    omega
  have hcard : (encBlockP G d v S s').card = s' - (rootBlock G d S v).card := by
    have hlen := encRunP_stack_length hΔ hvS hconn hS hs' s' le_rfl
    have hnil := (encRunP_final hΔ hvS hconn hS).1
    rw [hnil, List.length_nil, Nat.cast_zero, wrapPrefixSum_self, sum_blockWeight] at hlen
    have hrb := (rootBlock_card_bounds hΔ hvS hconn hS hs').2
    omega
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨hcard, hgood⟩

/-- Initial decoder state from the root slot set `A₀ ⊆ Fin d`. -/
private noncomputable def decInitP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (v : V) (A₀ : Finset (Fin d)) : List (V × V) × Finset V :=
  let rc := (List.finRange d).filterMap fun j =>
    if j ∈ A₀ then (nbr G d v j).map (·, v) else none
  (rc, insert v (rc.map Prod.fst).toFinset)

/-- One step of the parent-aware decoder, replaying DFS using only `A ⊆ Fin s' × Fin (d - 1)`. -/
private noncomputable def decStepP (G : SimpleGraph V) [DecidableRel G.Adj] (d s' : ℕ)
    (A : Finset (Fin s' × Fin (d - 1))) (k : Fin s') :
    List (V × V) × Finset V → List (V × V) × Finset V
  | ([], visited) => ([], visited)
  | ((u, p) :: rest, visited) =>
    let cs := (List.finRange (d - 1)).filterMap fun j =>
      if (k, j) ∈ A then (nbrExcl G d u p j).map (·, u) else none
    (cs ++ rest, visited ∪ (cs.map Prod.fst).toFinset)

/-- Parent-aware decoder state `(stack, visited)` after `k ≤ s'` steps from `(A₀, A)`. -/
private noncomputable def decRunP (G : SimpleGraph V) [DecidableRel G.Adj] (d s' : ℕ)
    (v : V) (A₀ : Finset (Fin d)) (A : Finset (Fin s' × Fin (d - 1))) :
    (k : ℕ) → k ≤ s' → List (V × V) × Finset V
  | 0, _ => decInitP G d v A₀
  | k + 1, hk => decStepP G d s' A ⟨k, hk⟩ (decRunP G d s' v A₀ A k (Nat.le_of_succ_le hk))

private lemma decRunP_eq_encRunP (G : SimpleGraph V) [DecidableRel G.Adj] (d s' : ℕ)
    (v : V) (S : Finset V) :
    ∀ (k : ℕ) (hk : k ≤ s'),
      decRunP G d s' v (rootBlock G d S v) (encBlockP G d v S s') k hk =
        ((encRunP G d v S k).1, (encRunP G d v S k).2.1)
  | 0, _ => by
    dsimp only [decRunP, decInitP, encRunP]
    have hrc :
        ((List.finRange d).filterMap fun j =>
          if j ∈ rootBlock G d S v then (nbr G d v j).map (·, v) else none) =
          rootChildren G d S v := by
      unfold rootChildren
      congr 1
      funext j
      have hmem : j ∈ rootBlock G d S v ↔ rootBit G d S v j = true := by
        simp [rootBlock]
      rw [if_congr hmem rfl rfl]
      cases hnbr : nbr G d v j with
      | none => simp [rootBit, hnbr]
      | some w => by_cases hw : w ∈ S ∧ w ≠ v <;> simp [rootBit, hnbr, hw]
    rw [hrc]
  | k + 1, hk => by
    rw [decRunP, decRunP_eq_encRunP G d s' v S k (Nat.le_of_succ_le hk)]
    cases hrun : encRunP G d v S k with
    | mk stack rest2 =>
      rcases rest2 with ⟨visited, popped⟩
      cases stack with
      | nil => simp [decStepP, encRunP, hrun, encStepP]
      | cons up rest =>
        rcases up with ⟨u, p⟩
        have hstep : encRunP G d v S (k + 1) =
            (childrenOfP G d S visited u p ++ rest,
              visited ∪ ((childrenOfP G d S visited u p).map Prod.fst).toFinset,
              insert u popped) := by
          simp [encRunP, hrun, encStepP]
        rw [hstep]
        dsimp only [decStepP]
        have hcs :
            ((List.finRange (d - 1)).filterMap fun j =>
              if (⟨k, hk⟩, j) ∈ encBlockP G d v S s' then
                (nbrExcl G d u p j).map (·, u) else none) =
              childrenOfP G d S visited u p := by
          unfold childrenOfP
          congr 1
          funext j
          have hmem :
              (⟨k, hk⟩, j) ∈ encBlockP G d v S s' ↔
                childBitP G d S visited u p j = true := by
            rw [encBlockP, mem_filter]
            simp [encBitP, hrun]
          rw [if_congr hmem rfl rfl]
          cases hnbr : nbrExcl G d u p j with
          | none => simp [childBitP, hnbr]
          | some w => by_cases hw : w ∈ S ∧ w ∉ visited <;> simp [childBitP, hnbr, hw]
        rw [hcs]

private lemma encPair_injOn {G : SimpleGraph V} [DecidableRel G.Adj] {d s' : ℕ}
    (hΔ : ∀ x, (G.neighborFinset x).card ≤ d) (v : V)
    {S₁ S₂ : Finset V} (h₁ : S₁.card = s' + 1 ∧ v ∈ S₁ ∧ G.IsConnectedFinset S₁)
    (h₂ : S₂.card = s' + 1 ∧ v ∈ S₂ ∧ G.IsConnectedFinset S₂)
    (heq₀ : rootBlock G d S₁ v = rootBlock G d S₂ v)
    (heq₁ : encBlockP G d v S₁ s' = encBlockP G d v S₂ s') : S₁ = S₂ := by
  have hd₁ :
      (decRunP G d s' v (rootBlock G d S₁ v) (encBlockP G d v S₁ s') s' le_rfl).2 = S₁ := by
    rw [decRunP_eq_encRunP]
    exact (encRunP_final hΔ h₁.2.1 h₁.2.2 h₁.1).2
  have hd₂ :
      (decRunP G d s' v (rootBlock G d S₂ v) (encBlockP G d v S₂ s') s' le_rfl).2 = S₂ := by
    rw [decRunP_eq_encRunP]
    exact (encRunP_final hΔ h₂.2.1 h₂.2.2 h₂.1).2
  rw [← hd₁, heq₀, heq₁, hd₂]

end ParentTraversal

end TightDFSEncoding

/-! ### FGL17 Lemma 27 and Corollary 28 -/

section TightCounting

open ConnectedSetCount

variable {V : Type*} [Fintype V]

/-- **FGL17 Lemma 27** (Fawzi–Grospellier–Leverrier, `1711.08351v2`, Lemma 27):
in a graph of maximum degree at most `d ≥ 2`, the number of connected finsets of cardinality
`s ≥ 1` containing a fixed vertex `v` satisfies
`(s * (d - 2) + 2) * #{S | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} ≤
  d * (s * (d - 1)).choose (s - 1)`. -/
theorem card_connectedFinset_mem_mul_le_choose [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hΔ : ∀ u, (G.neighborFinset u).card ≤ d)
    (v : V) {s : ℕ} (hs : 1 ≤ s) [DecidablePred G.IsConnectedFinset] :
    (s * (d - 2) + 2) * #{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} ≤
      d * (s * (d - 1)).choose (s - 1) := by
  rcases s with _ | s'
  · omega
  rcases s' with _ | m
  · -- `s = 1`: at most one subset `{v}` of size 1 contains `v`.
    have hle1 : #{S : Finset V | S.card = 1 ∧ v ∈ S ∧ G.IsConnectedFinset S} ≤ 1 := by
      refine (card_le_card (t := ({({v} : Finset V)} : Finset (Finset V))) fun S hS => ?_).trans_eq
        (card_singleton _)
      simp only [mem_filter, mem_univ, true_and, mem_singleton] at hS ⊢
      obtain ⟨w, rfl⟩ := card_eq_one.1 hS.1
      rw [mem_singleton.1 hS.2.1]
    have hcoeff : 1 * (d - 2) + 2 = d := by omega
    rw [hcoeff, Nat.sub_self, Nat.choose_zero_right, mul_one]
    exact (Nat.mul_le_mul_left d hle1).trans_eq (mul_one d)
  · -- `s = m + 2`, `s' = m + 1 ≥ 1`.
    set s' : ℕ := m + 1
    have hs' : 0 < s' := Nat.succ_pos m
    set 𝒞 : Finset (Finset V) :=
      univ.filter fun S : Finset V => S.card = s' + 1 ∧ v ∈ S ∧ G.IsConnectedFinset S
    set 𝒜 : Finset (Finset (Fin d)) :=
      (univ : Finset (Fin d)).powerset.filter fun A₀ => 1 ≤ A₀.card ∧ A₀.card ≤ s'
    let ℬ : Finset (Fin d) → Finset (Finset (Fin s' × Fin (d - 1))) := fun A₀ =>
      (powersetCard (s' - A₀.card) (univ : Finset (Fin s' × Fin (d - 1)))).filter
        (IsGoodBlock hs' A₀.card)
    have hinj : 𝒞.card ≤ (𝒜.sigma ℬ).card := by
      refine card_le_card_of_injOn (fun S => ⟨rootBlock G d S v, encBlockP G d v S s'⟩) ?_ ?_
      · intro S hS
        simp only [𝒞, mem_coe, mem_filter, mem_univ, true_and] at hS
        rw [mem_coe, mem_sigma]
        refine ⟨?_, encBlockP_mem_good hΔ hS.2.1 hS.2.2 hS.1 hs'⟩
        simp only [𝒜, mem_filter, mem_powerset, subset_univ, true_and]
        exact rootBlock_card_bounds hΔ hS.2.1 hS.2.2 hS.1 hs'
      · intro S₁ h₁ S₂ h₂ heq
        simp only [𝒞, mem_coe, mem_filter, mem_univ, true_and] at h₁ h₂
        have heq₀ : rootBlock G d S₁ v = rootBlock G d S₂ v := congrArg Sigma.fst heq
        have heq₁ : encBlockP G d v S₁ s' = encBlockP G d v S₂ s' := by
          have := Sigma.mk.inj_iff.1 heq
          exact eq_of_heq this.2
        exact encPair_injOn hΔ v h₁ h₂ heq₀ heq₁
    have hmul_s' : s' * 𝒞.card ≤ d * ((m + 2) * (d - 1)).choose m := by
      have h1 : s' * 𝒞.card ≤ ∑ A₀ ∈ 𝒜, s' * (ℬ A₀).card := by
        calc s' * 𝒞.card ≤ s' * (𝒜.sigma ℬ).card := Nat.mul_le_mul_left s' hinj
          _ = s' * ∑ A₀ ∈ 𝒜, (ℬ A₀).card := by rw [card_sigma]
          _ = ∑ A₀ ∈ 𝒜, s' * (ℬ A₀).card := mul_sum _ _ _
      have h2 : ∑ A₀ ∈ 𝒜, s' * (ℬ A₀).card ≤
          ∑ A₀ ∈ 𝒜, A₀.card * ((d - 1) * s').choose (s' - A₀.card) := by
        refine sum_le_sum fun A₀ hA₀ => ?_
        have hle : A₀.card ≤ s' := (mem_filter.1 hA₀).2.2
        exact card_goodBlock_mul_le_choose hs' hle
      have h3 : ∑ A₀ ∈ 𝒜, A₀.card * ((d - 1) * s').choose (s' - A₀.card) =
          ∑ k ∈ Icc 1 s', d.choose k * (k * ((d - 1) * s').choose (s' - k)) := by
        rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 s')
          (fun A₀ hA₀ => mem_Icc.2 (mem_filter.1 hA₀).2)]
        refine sum_congr rfl fun k hk => ?_
        have hfilt : 𝒜.filter (fun A₀ => A₀.card = k) =
            (univ : Finset (Fin d)).powersetCard k := by
          ext A₀
          simp only [𝒜, mem_filter, mem_powerset, mem_powersetCard, subset_univ, true_and]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨mem_Icc.1 hk, rfl⟩
        rw [hfilt]
        calc ∑ A₀ ∈ (univ : Finset (Fin d)).powersetCard k,
                A₀.card * ((d - 1) * s').choose (s' - A₀.card)
            = ∑ _A₀ ∈ (univ : Finset (Fin d)).powersetCard k,
                k * ((d - 1) * s').choose (s' - k) :=
              sum_congr rfl fun A₀ hA₀ => by rw [(mem_powersetCard.1 hA₀).2]
          _ = d.choose k * (k * ((d - 1) * s').choose (s' - k)) := by
              rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
      have h4 : ∑ k ∈ Icc 1 s', d.choose k * (k * ((d - 1) * s').choose (s' - k)) =
          d * ∑ j ∈ range (m + 1), (d - 1).choose j * ((d - 1) * s').choose (m - j) := by
        have hbij : ∑ k ∈ Icc 1 s', d.choose k * (k * ((d - 1) * s').choose (s' - k)) =
            ∑ j ∈ range (m + 1),
              d.choose (j + 1) * ((j + 1) * ((d - 1) * s').choose (m - j)) := by
          symm
          refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
          · intro j₁ _ j₂ _ h; omega
          · intro k hk
            rw [mem_Icc] at hk
            exact ⟨k - 1, mem_range.2 (by omega), by omega⟩
          · intro j _
            have : s' - (j + 1) = m - j := by omega
            rw [this]
        rw [hbij, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have hd_eq : (d - 1) + 1 = d := by omega
        have hch : d * (d - 1).choose j = d.choose (j + 1) * (j + 1) := by
          conv_lhs => rw [← hd_eq]
          conv_rhs => rw [← hd_eq]
          exact Nat.add_one_mul_choose_eq (d - 1) j
        calc d.choose (j + 1) * ((j + 1) * ((d - 1) * s').choose (m - j))
            = (d.choose (j + 1) * (j + 1)) * ((d - 1) * s').choose (m - j) := by ring
          _ = (d * (d - 1).choose j) * ((d - 1) * s').choose (m - j) := by rw [hch]
          _ = d * ((d - 1).choose j * ((d - 1) * s').choose (m - j)) := by ring
      have hvand : ∑ j ∈ range (m + 1), (d - 1).choose j * ((d - 1) * s').choose (m - j) =
          ((m + 2) * (d - 1)).choose m := by
        have h1' := Nat.add_choose_eq (d - 1) ((d - 1) * s') m
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (d - 1).choose a * ((d - 1) * s').choose b) m] at h1'
        have harg : (d - 1) + (d - 1) * s' = (m + 2) * (d - 1) := by
          simp only [s']; ring
        rw [harg] at h1'
        exact h1'.symm
      calc s' * 𝒞.card ≤ ∑ A₀ ∈ 𝒜, s' * (ℬ A₀).card := h1
        _ ≤ ∑ A₀ ∈ 𝒜, A₀.card * ((d - 1) * s').choose (s' - A₀.card) := h2
        _ = d * ((m + 2) * (d - 1)).choose m := by rw [h3, h4, hvand]
    -- Convert `C((m + 2)(d - 1), m) / (m + 1)` into
    -- `C((m + 2)(d - 1), m + 1) / ((m + 2)(d - 2) + 2)`.
    have hident : ((m + 2) * (d - 1)).choose (m + 1) * s' =
        ((m + 2) * (d - 1)).choose m * ((m + 2) * (d - 2) + 2) := by
      have hsub : (m + 2) * (d - 1) - m = (m + 2) * (d - 2) + 2 := by
        have hd1 : d - 1 = (d - 2) + 1 := by omega
        rw [hd1]
        have : (m + 2) * ((d - 2) + 1) = (m + 2) * (d - 2) + (m + 2) := by ring
        omega
      rw [← hsub]
      exact Nat.choose_succ_right_eq ((m + 2) * (d - 1)) m
    have hmul_both : s' * (((m + 2) * (d - 2) + 2) * 𝒞.card) ≤
        s' * (d * ((m + 2) * (d - 1)).choose (m + 1)) := by
      calc s' * (((m + 2) * (d - 2) + 2) * 𝒞.card)
          = ((m + 2) * (d - 2) + 2) * (s' * 𝒞.card) := by ring
        _ ≤ ((m + 2) * (d - 2) + 2) * (d * ((m + 2) * (d - 1)).choose m) :=
            Nat.mul_le_mul_left _ hmul_s'
        _ = d * (((m + 2) * (d - 1)).choose m * ((m + 2) * (d - 2) + 2)) := by ring
        _ = d * (((m + 2) * (d - 1)).choose (m + 1) * s') := by rw [hident]
        _ = s' * (d * ((m + 2) * (d - 1)).choose (m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_both hs'

/-- The tight connected-set growth constant `K(d) = (d - 1) * (1 + 1 / (d - 2)) ^ (d - 2)` of
Fawzi–Grospellier–Leverrier (`1711.08351v2`, Corollary 28 and Theorem 12). -/
noncomputable def fglK (d : ℕ) : ℝ :=
  ((d - 1 : ℕ) : ℝ) * (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2)

theorem fglK_pos {d : ℕ} (hd : 3 ≤ d) : 0 < fglK d := by
  unfold fglK
  have h1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h2 : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  positivity

/-- `K(d) = (d - 1) * (1 + 1 / (d - 2)) ^ (d - 2) < e * d` for every `d ≥ 3`. -/
theorem fglK_lt_exp_mul {d : ℕ} (hd : 3 ≤ d) : fglK d < Real.exp 1 * (d : ℝ) := by
  unfold fglK
  have hd2 : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hexp_step : 1 + 1 / ((d - 2 : ℕ) : ℝ) ≤ Real.exp (1 / ((d - 2 : ℕ) : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / ((d - 2 : ℕ) : ℝ))]
  have hpow : (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2) ≤ Real.exp 1 := by
    calc (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2)
        ≤ (Real.exp (1 / ((d - 2 : ℕ) : ℝ))) ^ (d - 2) :=
          pow_le_pow_left₀ (by positivity) hexp_step (d - 2)
      _ = Real.exp (((d - 2 : ℕ) : ℝ) * (1 / ((d - 2 : ℕ) : ℝ))) := by
          rw [← Real.exp_natCast_mul]
      _ = Real.exp 1 := by rw [mul_one_div_cancel hd2.ne']
  have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (show d - 1 < d by omega)
  have hpos : (0 : ℝ) < (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2) := by positivity
  calc ((d - 1 : ℕ) : ℝ) * (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2)
      < (d : ℝ) * (1 + 1 / ((d - 2 : ℕ) : ℝ)) ^ (d - 2) := mul_lt_mul_of_pos_right hlt hpos
    _ ≤ (d : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg d)
    _ = Real.exp 1 * (d : ℝ) := mul_comm _ _

/-- Binomial-theorem bound `C(s * (d - 1), s - 1) ≤ K(d) ^ s / (d - 2)` for `d ≥ 3, s ≥ 1`. -/
private lemma choose_mul_pred_le_fglK_pow {d s : ℕ} (hd : 3 ≤ d) (hs : 1 ≤ s) :
    ((s * (d - 1)).choose (s - 1) : ℝ) ≤ fglK d ^ s / ((d - 2 : ℕ) : ℝ) := by
  have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hd2 : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  set p : ℝ := 1 / ((d - 1 : ℕ) : ℝ)
  set q : ℝ := ((d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hp : 0 < p := by positivity
  have hq : 0 < q := by positivity
  have hpq : p + q = 1 := by
    have hcast : ((d - 2 : ℕ) : ℝ) + 1 = ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d - 2 + 1 = d - 1)
    simp only [p, q]
    field_simp [hd1.ne']
    linarith
  have hmem : s - 1 ∈ range (s * (d - 1) + 1) := by
    rw [mem_range]
    have : s ≤ s * (d - 1) := Nat.le_mul_of_pos_right s (by omega)
    omega
  have hbinom :
      p ^ (s - 1) * q ^ (s * (d - 1) - (s - 1)) * ((s * (d - 1)).choose (s - 1) : ℝ) ≤ 1 := by
    have hsum : (p + q) ^ (s * (d - 1)) =
        ∑ m ∈ range (s * (d - 1) + 1),
          p ^ m * q ^ (s * (d - 1) - m) * ((s * (d - 1)).choose m : ℝ) :=
      add_pow p q (s * (d - 1))
    rw [hpq, one_pow] at hsum
    rw [hsum]
    exact single_le_sum
      (f := fun m => p ^ m * q ^ (s * (d - 1) - m) * ((s * (d - 1)).choose m : ℝ))
      (fun m _ => by positivity) hmem
  have hexp : s * (d - 1) - (s - 1) = s * (d - 2) + 1 := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    rw [h1]
    have h2 : s * ((d - 2) + 1) = s * (d - 2) + s := by ring
    omega
  rw [hexp] at hbinom
  have hqinv : q⁻¹ = 1 + 1 / ((d - 2 : ℕ) : ℝ) := by
    have hcast : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : d - 1 = d - 2 + 1)
    simp only [q, inv_div]
    field_simp [hd2.ne']
    linarith
  have hfgl_eq : fglK d = p⁻¹ * (q⁻¹) ^ (d - 2) := by
    unfold fglK
    rw [hqinv]
    simp [p]
  have hprod_eq :
      p ^ (s - 1) * q ^ (s * (d - 2) + 1) * (fglK d ^ s / ((d - 2 : ℕ) : ℝ)) = 1 := by
    have hps : p ^ (s - 1) * p = p ^ s := by
      conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ]
    have hqdiv : q / p = ((d - 2 : ℕ) : ℝ) := by
      simp only [p, q]; field_simp [hd1.ne']
    rw [hfgl_eq, mul_pow, ← pow_mul, pow_succ, mul_comm (d - 2) s]
    have hinv_p : p ^ s * (p⁻¹) ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]
    have hinv_q : q ^ (s * (d - 2)) * (q⁻¹) ^ (s * (d - 2)) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]
    have hstep :
        p ^ (s - 1) * (q ^ (s * (d - 2)) * q) *
            ((p⁻¹) ^ s * (q⁻¹) ^ (s * (d - 2)) / ((d - 2 : ℕ) : ℝ)) =
        (p ^ (s - 1) * p) * (p⁻¹) ^ s * (q ^ (s * (d - 2)) * (q⁻¹) ^ (s * (d - 2))) *
          ((q / p) / ((d - 2 : ℕ) : ℝ)) := by
      field_simp [hp.ne', hq.ne', hd2.ne']
    rw [hstep, hps, hinv_p, hinv_q, hqdiv, div_self hd2.ne']
    ring
  have hpos : 0 < p ^ (s - 1) * q ^ (s * (d - 2) + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  rw [hprod_eq]
  exact hbinom

/-- **FGL17 Corollary 28 (single-root form, with `1 / (d - 2)` prefactor)**:
in a graph of maximum degree at most `d ≥ 3`, the number of connected finsets of cardinality
`s ≥ 1` containing a fixed vertex `v` is at most `K(d) ^ s / (d - 2)`. -/
theorem card_connectedFinset_mem_le_fglK_div [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 3 ≤ d) (hΔ : ∀ u, (G.neighborFinset u).card ≤ d)
    (v : V) {s : ℕ} (hs : 1 ≤ s) [DecidablePred G.IsConnectedFinset] :
    (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ) ≤
      fglK d ^ s / ((d - 2 : ℕ) : ℝ) := by
  have hcomb : ((s * (d - 2) + 2 : ℕ) : ℝ) *
      (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ) ≤
      (d : ℝ) * ((s * (d - 1)).choose (s - 1) : ℝ) := by
    exact_mod_cast card_connectedFinset_mem_mul_le_choose G (by omega) hΔ v hs
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd_le : (d : ℝ) ≤ ((s * (d - 2) + 2 : ℕ) : ℝ) := by
    have : d ≤ s * (d - 2) + 2 := by
      have h1 : d - 2 ≤ s * (d - 2) := Nat.le_mul_of_pos_left (d - 2) hs
      omega
    exact_mod_cast this
  have h1 :
      (d : ℝ) * (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ) ≤
      (d : ℝ) * ((s * (d - 1)).choose (s - 1) : ℝ) :=
    (mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg _)).trans hcomb
  exact (le_of_mul_le_mul_left h1 hd_pos).trans (choose_mul_pred_le_fglK_pow hd hs)

/-- **FGL17 Corollary 28 (single-root form)**:
in a graph of maximum degree at most `d ≥ 3`, the number of connected finsets of cardinality
`s ≥ 1` containing a fixed vertex `v` is at most `K(d) ^ s`. -/
theorem card_connectedFinset_mem_le_fglK [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 3 ≤ d) (hΔ : ∀ u, (G.neighborFinset u).card ≤ d)
    (v : V) {s : ℕ} (hs : 1 ≤ s) [DecidablePred G.IsConnectedFinset] :
    (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ) ≤ fglK d ^ s := by
  have hd2 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 2 by omega)
  refine (card_connectedFinset_mem_le_fglK_div G hd hΔ v hs).trans ?_
  exact div_le_self (pow_nonneg (fglK_pos hd).le s) hd2

/-- Summing over roots, `s` times the number of connected finsets of cardinality `s ≥ 1` is at
most `|V| * K(d) ^ s / (d - 2)`. -/
theorem mul_card_connectedFinset_le_fglK_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 3 ≤ d) (hΔ : ∀ u, (G.neighborFinset u).card ≤ d)
    {s : ℕ} (hs : 1 ≤ s) [DecidablePred G.IsConnectedFinset] :
    (s : ℝ) * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) ≤
      (Fintype.card V : ℝ) * (fglK d ^ s / ((d - 2 : ℕ) : ℝ)) := by
  let _ := Classical.decEq V
  have hdouble :
      s * #{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} =
        ∑ v : V, #{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} := by
    calc s * #{S : Finset V | S.card = s ∧ G.IsConnectedFinset S}
        = ∑ S with S.card = s ∧ G.IsConnectedFinset S, S.card := by
            rw [mul_comm, ← sum_const_nat (fun S hS => (mem_filter.1 hS).2.1)]
      _ = ∑ S with S.card = s ∧ G.IsConnectedFinset S, ∑ v : V, if v ∈ S then 1 else 0 := by
            refine sum_congr rfl fun S _ => ?_
            rw [← card_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ v : V, ∑ S with S.card = s ∧ G.IsConnectedFinset S, if v ∈ S then 1 else 0 :=
            sum_comm
      _ = ∑ v : V, #{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} := by
            refine sum_congr rfl fun v _ => ?_
            rw [card_filter, sum_filter]
            refine sum_congr rfl fun S _ => ?_
            by_cases hS : S.card = s <;> by_cases hv : v ∈ S <;>
              by_cases hc : G.IsConnectedFinset S <;> simp [hS, hv, hc]
  have hdoubleR :
      (s : ℝ) * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) =
        ∑ v : V, (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ) := by
    exact_mod_cast hdouble
  rw [hdoubleR]
  calc ∑ v : V, (#{S : Finset V | S.card = s ∧ v ∈ S ∧ G.IsConnectedFinset S} : ℝ)
      ≤ ∑ _v : V, fglK d ^ s / ((d - 2 : ℕ) : ℝ) :=
        sum_le_sum fun v _ => card_connectedFinset_mem_le_fglK_div G hd hΔ v hs
    _ = (Fintype.card V : ℝ) * (fglK d ^ s / ((d - 2 : ℕ) : ℝ)) := by simp

/-- **FGL17 Corollary 28 (global form, with `1 / (d - 2)` prefactor)**:
the total number of connected finsets of cardinality `s` in a graph of maximum degree at most
`d ≥ 3` is at most `|V| / (d - 2) * K(d) ^ s`. -/
theorem card_connectedFinset_le_fglK_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 3 ≤ d) (hΔ : ∀ u, (G.neighborFinset u).card ≤ d)
    (s : ℕ) [DecidablePred G.IsConnectedFinset] :
    (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) ≤
      (Fintype.card V : ℝ) / ((d - 2 : ℕ) : ℝ) * fglK d ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hempty :
        (univ.filter fun S : Finset V => S.card = 0 ∧ G.IsConnectedFinset S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ ⟨hS, hconn⟩
      exact hconn.nonempty.ne_empty (card_eq_zero.1 hS)
    rw [hempty, card_empty, Nat.cast_zero]
    have : 0 < fglK d := fglK_pos hd
    positivity
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ)
      = 1 * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) := (one_mul _).symm
    _ ≤ (s : ℝ) * (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) := by gcongr
    _ ≤ (Fintype.card V : ℝ) * (fglK d ^ s / ((d - 2 : ℕ) : ℝ)) :=
        mul_card_connectedFinset_le_fglK_div G hd hΔ hs
    _ = (Fintype.card V : ℝ) / ((d - 2 : ℕ) : ℝ) * fglK d ^ s := by ring

/-- **FGL17 Corollary 28 (global form)**:
the total number of connected finsets of cardinality `s` in a graph of maximum degree at most
`d ≥ 3` is at most `|V| * K(d) ^ s`. -/
theorem card_connectedFinset_le_fglK (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 3 ≤ d) (hΔ : ∀ u, (G.neighborFinset u).card ≤ d)
    (s : ℕ) [DecidablePred G.IsConnectedFinset] :
    (#{S : Finset V | S.card = s ∧ G.IsConnectedFinset S} : ℝ) ≤
      (Fintype.card V : ℝ) * fglK d ^ s := by
  have hd2 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d - 2 by omega)
  refine (card_connectedFinset_le_fglK_div G hd hΔ s).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (fglK_pos hd).le s)) hd2

end TightCounting

/-- Reachability in an induced subgraph persists in a larger induced subgraph. -/
theorem Reachable.induce_mono {V : Type*} {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B) {a b : V}
    {ha : a ∈ A} {hb : b ∈ A} (h : (G.induce A).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (G.induce B).Reachable ⟨a, hAB ha⟩ ⟨b, hAB hb⟩ :=
  h.map (G.induceHomOfLE hAB).toHom

end SimpleGraph
