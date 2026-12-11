/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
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
  SI Lemma 9.

## Main definitions

* `SimpleGraph.IsClusterCover`: `R ⊆ S` and every vertex in `S` is reachable in `G.induce S` from
  some vertex of `R`.
* `SimpleGraph.IsConnectedFinset`: the induced subgraph `G.induce S` is connected.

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
  let f : Fin s → ℕ := fun r => (wrapPrefixSum hs a r₀.val - wrapPrefixSum hs a r.val).toNat
  have hmaps : Set.MapsTo f (G : Set (Fin s)) (range t : Set ℕ) := by
    intro r hr
    rw [mem_coe, mem_range]
    rcases (G.min'_le r hr).eq_or_lt with hEq | hlt
    · have hEq' : r₀ = r := hEq
      simp only [f, hEq', sub_self, Int.toNat_zero]
      omega
    · have ⟨hlo, hhi⟩ := hpair hr₀ hr hlt
      have hdiff : wrapPrefixSum hs a r₀.val - wrapPrefixSum hs a r.val < t := by linarith
      dsimp only [f]
      omega
  have hinj : Set.InjOn f (G : Set (Fin s)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have hle₁ : wrapPrefixSum hs a r₁.val ≤ wrapPrefixSum hs a r₀.val := by
      rcases (G.min'_le r₁ hr₁).eq_or_lt with hEq | hlt
      · have hEq' : r₀ = r₁ := hEq
        rw [hEq']
      · exact (hpair hr₀ hr₁ hlt).2.le
    have hle₂ : wrapPrefixSum hs a r₂.val ≤ wrapPrefixSum hs a r₀.val := by
      rcases (G.min'_le r₂ hr₂).eq_or_lt with hEq | hlt
      · have hEq' : r₀ = r₂ := hEq
        rw [hEq']
      · exact (hpair hr₀ hr₂ hlt).2.le
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (hpair hr₁ hr₂ hlt).2
      dsimp only [f] at heq
      omega
    · have := (hpair hr₂ hr₁ hlt).2
      dsimp only [f] at heq
      omega
  simpa only [card_range] using card_le_card_of_injOn f hmaps hinj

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
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hexp : (1 : ℝ) ≤ Real.exp ((t : ℝ) - 1) := Real.one_le_exp ht1
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < ((t + m : ℕ) : ℝ) := by positivity
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hchoose_nat : m.factorial * (Δ * (t + m)).choose m ≤ (Δ * (t + m)) ^ m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hchoose : ((Δ * (t + m)).choose m : ℝ) ≤
      ((Δ : ℝ) * ((t + m : ℕ) : ℝ)) ^ m / (m.factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos, mul_comm]
    exact_mod_cast hchoose_nat
  -- Step 1: `m ^ m / m! ≤ exp m` (single term of the Taylor series of `exp m`).
  have hpow_fact : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hm_pos.le (m + 1)
    have hterm := single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (self_mem_range_succ m)
    exact hterm.trans hsum
  -- Step 2: `(t + m) ^ (m - 1) ≤ m ^ (m - 1) * exp (t - t / m)` with `u = t / m`.
  set u : ℝ := (t : ℝ) / (m : ℝ)
  have hu_pos : 0 < u := by positivity
  have htm_eq : ((t + m : ℕ) : ℝ) = (m : ℝ) * (1 + u) := by
    push_cast
    simp only [u]
    field_simp
    ring
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hpow_tm : ((t + m : ℕ) : ℝ) ^ (m - 1) ≤
      (m : ℝ) ^ (m - 1) * Real.exp ((t : ℝ) - u) := by
    rw [htm_eq, mul_pow]
    have h1u : (1 + u) ^ (m - 1) ≤ Real.exp u ^ (m - 1) := by
      gcongr
      linarith [Real.add_one_le_exp u]
    have hexp_eq : Real.exp u ^ (m - 1) = Real.exp ((t : ℝ) - u) := by
      rw [← Real.exp_natCast_mul, hm1_cast]
      congr 1
      simp only [u]
      field_simp
    rw [hexp_eq] at h1u
    gcongr
  -- Step 3: `u * exp (1 - u) ≤ 1` from `u = (u - 1) + 1 ≤ exp (u - 1)`.
  have hu_exp : u * Real.exp (1 - u) ≤ 1 := by
    have h1 : u ≤ Real.exp (u - 1) := by
      linarith [Real.add_one_le_exp (u - 1)]
    calc u * Real.exp (1 - u)
        ≤ Real.exp (u - 1) * Real.exp (1 - u) := by gcongr
      _ = Real.exp ((u - 1) + (1 - u)) := (Real.exp_add _ _).symm
      _ = 1 := by ring_nf; exact Real.exp_zero
  -- Step 4: combine `t * (t + m) ^ (m - 1) / m! ≤ exp (m + t - 1)`.
  have hkey : (t : ℝ) * ((t + m : ℕ) : ℝ) ^ (m - 1) / (m.factorial : ℝ) ≤
      Real.exp ((m : ℝ) + (t : ℝ) - 1) := by
    have hpow_m : (m : ℝ) * (m : ℝ) ^ (m - 1) = (m : ℝ) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc (t : ℝ) * ((t + m : ℕ) : ℝ) ^ (m - 1) / (m.factorial : ℝ)
        = u * ((m : ℝ) * ((t + m : ℕ) : ℝ) ^ (m - 1) / (m.factorial : ℝ)) := by
          simp only [u]; field_simp
      _ ≤ u * ((m : ℝ) * ((m : ℝ) ^ (m - 1) * Real.exp ((t : ℝ) - u)) / (m.factorial : ℝ)) := by
          gcongr
      _ = u * ((m : ℝ) ^ m / (m.factorial : ℝ)) * Real.exp ((t : ℝ) - u) := by
          rw [← mul_assoc (m : ℝ), hpow_m]; ring
      _ ≤ u * Real.exp (m : ℝ) * Real.exp ((t : ℝ) - u) := by gcongr
      _ = (u * Real.exp (1 - u)) * Real.exp ((m : ℝ) + (t : ℝ) - 1) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ 1 * Real.exp ((m : ℝ) + (t : ℝ) - 1) := by gcongr
      _ = Real.exp ((m : ℝ) + (t : ℝ) - 1) := one_mul _
  -- Step 5: assemble the full inequality with the `(t + m)` and `Δ ^ m` factors.
  have hpow_s : ((t + m : ℕ) : ℝ) ^ m = ((t + m : ℕ) : ℝ) * ((t + m : ℕ) : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hrhs : Real.exp ((t : ℝ) - 1) * (Real.exp 1 * (Δ : ℝ)) ^ m =
      (Δ : ℝ) ^ m * Real.exp ((m : ℝ) + (t : ℝ) - 1) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
    calc Real.exp ((t : ℝ) - 1) * (Real.exp (m : ℝ) * (Δ : ℝ) ^ m)
        = (Δ : ℝ) ^ m * (Real.exp ((t : ℝ) - 1) * Real.exp (m : ℝ)) := by ring
      _ = (Δ : ℝ) ^ m * Real.exp ((m : ℝ) + (t : ℝ) - 1) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [hrhs]
  calc (t : ℝ) * ((Δ * (t + m)).choose m : ℝ)
      ≤ (t : ℝ) * (((Δ : ℝ) * ((t + m : ℕ) : ℝ)) ^ m / (m.factorial : ℝ)) := by gcongr
    _ = ((t + m : ℕ) : ℝ) * ((Δ : ℝ) ^ m *
          ((t : ℝ) * ((t + m : ℕ) : ℝ) ^ (m - 1) / (m.factorial : ℝ))) := by
        rw [mul_pow, hpow_s]; ring
    _ ≤ ((t + m : ℕ) : ℝ) * ((Δ : ℝ) ^ m * Real.exp ((m : ℝ) + (t : ℝ) - 1)) := by gcongr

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
  · have hempty : (univ.filter fun S : Finset V => S.card = 0 ∧ G.IsConnectedFinset S) = ∅ := by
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

end SimpleGraph
