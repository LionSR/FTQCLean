/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.LinkedSets

/-!
# Walks with many faults have large linked sets

Proofs of thresholds for cellular automata find a walk of `m` steps that meets at least `m / (2 α)`
points near faults. For stochastic noise one adds the probabilities of all such walks. With signed
weights this is not possible, but the event "there is a linked set with `n₀` faults" has an
expansion (`LinkedSets.expands_linked`). Here is the step between the two.

* `card_lt_of_clusters`: if all clusters of the faults, for the gap `G s ^ 2`, have at most `M`
  points, a walk of `m` steps meets less than `4 β M + 16 β m / G` faults. Here every fault is
  counted at most `β` times.
* `exists_linked_of_walk`: so **a walk that meets at least `m / (2 α)` faults gives a linked set
  with `m / (16 α β) + 1` faults**, for `G = 64 α β`.

The clusters of about `2 ^ i` points are at distance more than `G 4 ^ i`, and the walk meets few of
them. The gap has to grow faster than linearly, so that the sum over `i` converges.
-/

open Finset ClusterBound ClusterCount

namespace LinkedSets

/-- Numbers below `m` with distances more than `K / 4`. -/
theorem card_le_of_separated {ι : Type*} {R : Finset ι} {f : ι → ℕ} {m K : ℕ} (hK : 0 < K)
    (hm : ∀ a ∈ R, f a < m) (h : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → f a ≤ f b → K < 4 * (f b - f a)) :
    #R ≤ 4 * m / K + 1 := by
  have key : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → f a ≤ f b → 4 * f a / K < 4 * f b / K :=
    fun a ha b hb hab hle => by
      have h1 := h a ha b hb hab hle
      have h2 : 4 * f a + K ≤ 4 * f b := by omega
      calc 4 * f a / K < 4 * f a / K + 1 := Nat.lt_succ_self _
        _ = (4 * f a + K) / K := (Nat.add_div_right _ hK).symm
        _ ≤ _ := Nat.div_le_div_right h2
  refine (card_le_card_of_injOn (t := range (4 * m / K + 1)) (fun a => 4 * f a / K)
    (fun a ha => ?_) fun a ha b hb hab => ?_).trans_eq (card_range _)
  · have := hm a ha
    exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
  · by_contra hne
    rcases le_total (f a) (f b) with h1 | h1
    · exact (key a ha b hb hne h1).ne hab
    · exact (key b hb a ha (Ne.symm hne) h1).ne' hab

variable {V : Type} [DecidableEq V] {δ : V → V → ℕ} {G m β : ℕ} {Φ : Finset V} {J : Finset (Fin m)}
  {c : Fin m → V}

/-- **A walk meets few faults if all clusters are small.** The `m` steps of the walk have numbers
`j`, and `c j` is a fault near the point `j ∈ J`. The distance of `c j` and `c k` is at most
`2 |j - k| + 8`, and every fault is `c j` for at most `β` numbers `j`. -/
theorem card_lt_of_clusters (hG : 16 ≤ G) (hβ : 1 ≤ β) (hc : ∀ j ∈ J, c j ∈ Φ)
    (hd : ∀ j ∈ J, ∀ k ∈ J, j ≤ k → δ (c j) (c k) ≤ 2 * (k - j : ℕ) + 8)
    (hcard : ∀ l, #{j ∈ J | c j = l} ≤ β) {D : Finset (Finset V)}
    (hD : IsDecomp (farRel δ fun s => G * s ^ 2) Φ D) {M : ℕ} (hM : 1 ≤ M)
    (hDM : ∀ S ∈ D, #S ≤ M) : (#J : ℝ) < 4 * β * M + 16 * β * m / G := by
  classical
  have hG0 : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hβ
  -- the cluster of a step, and its class
  choose! S hS hcS using fun j (hj : j ∈ J) => (hD.mem_iff (c j)).1 (hc j hj)
  let cls : Fin m → ℕ := fun j => Nat.log 2 #(S j)
  have hpos : ∀ j ∈ J, #(S j) ≠ 0 := fun j hj => (card_pos.2 (hD.nonempty _ (hS j hj))).ne'
  have hcls : ∀ j ∈ J, cls j ∈ range (Nat.log 2 M + 1) := fun j hj =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (hDM _ (hS j hj))))
  have key : ∀ i, (#{j ∈ J | cls j = i} : ℝ) ≤
      2 * β * 2 ^ i + 8 * β * m / G * (1 / 2) ^ i := by
    intro i
    set Ji := J.filter fun j => cls j = i with hJi
    have hmem : ∀ j ∈ Ji, j ∈ J ∧ cls j = i := fun j hj => mem_filter.1 hj
    -- the number of clusters
    have h1 : #(Ji.image S) ≤ 4 * m / (G * 4 ^ i) + 1 := by
      rcases Ji.eq_empty_or_nonempty with h0 | ⟨j₀, -⟩
      · simp [h0]
      have : Nonempty (Fin m) := ⟨j₀⟩
      choose! r hr hrS using fun A (hA : A ∈ Ji.image S) => mem_image.1 hA
      refine card_le_of_separated (f := fun A => (r A : ℕ)) (by positivity)
        (fun A _ => (r A).isLt) fun A hA B hB hAB hle => ?_
      obtain ⟨hA1, hA2⟩ := hmem _ (hr A hA)
      obtain ⟨hB1, hB2⟩ := hmem _ (hr B hB)
      have h2 := hD.far _ (hS _ hA1) _ (hS _ hB1) (by rwa [hrS A hA, hrS B hB])
        _ (hcS _ hA1) _ (hcS _ hB1)
      have h3 : 2 ^ i ≤ min #(S (r A)) #(S (r B)) := le_min
        (hA2 ▸ Nat.pow_log_le_self 2 (hpos _ hA1)) (hB2 ▸ Nat.pow_log_le_self 2 (hpos _ hB1))
      have h4 : G * 4 ^ i ≤ G * min #(S (r A)) #(S (r B)) ^ 2 := by
        rw [show 4 ^ i = (2 ^ i) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        gcongr
      have h5 := hd _ hA1 _ hB1 hle
      have h6 : 16 * 1 ≤ G * 4 ^ i := Nat.mul_le_mul hG (Nat.one_le_pow _ _ (by norm_num))
      dsimp only at h2 hle ⊢
      omega
    -- the number of steps in one cluster
    have h2 : #Ji ≤ β * 2 ^ (i + 1) * #(Ji.image S) := by
      refine card_le_mul_card_image _ _ fun A hA => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hA
      obtain ⟨hj1, hj2⟩ := hmem j hj
      refine (card_le_mul_card_image (f := c) _ β fun l _ => (card_le_card fun k hk => ?_).trans
        (hcard l)).trans (Nat.mul_le_mul_left β ((card_le_card fun l hl => ?_).trans
          (Nat.lt_pow_of_log_lt one_lt_two (Nat.lt_succ_of_le hj2.le)).le))
      · obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
        exact mem_filter.2 ⟨(hmem k (mem_filter.1 hk1).1).1, hk2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hl
        obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
        exact hk2 ▸ hcS k (hmem k hk1).1
    have h3 : (#(Ji.image S) : ℝ) ≤ 4 * m / (G * 4 ^ i) + 1 := by
      have h4 : ((4 * m / (G * 4 ^ i) : ℕ) : ℝ) ≤ (4 * m : ℕ) / (G * 4 ^ i : ℕ) := Nat.cast_div_le
      push_cast at h4
      have h5 : (#(Ji.image S) : ℝ) ≤ (4 * m / (G * 4 ^ i) : ℕ) + 1 := by exact_mod_cast h1
      linarith
    calc (#Ji : ℝ) ≤ β * 2 ^ (i + 1) * #(Ji.image S) := by exact_mod_cast h2
      _ ≤ β * 2 ^ (i + 1) * (4 * m / (G * 4 ^ i) + 1) := by gcongr
      _ = _ := by
        rw [show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num, one_div, inv_pow]
        field_simp
        ring
  -- the sum over the classes
  have hsum : (#J : ℝ) = ∑ i ∈ range (Nat.log 2 M + 1), (#{j ∈ J | cls j = i} : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hcls
  have h2 : ∑ i ∈ range (Nat.log 2 M + 1), (2 : ℝ) ^ i < 2 * M := by
    have h3 : (2 : ℝ) ^ Nat.log 2 M ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    rw [geom_sum_eq (by norm_num), pow_succ]
    linarith
  calc (#J : ℝ) ≤ ∑ i ∈ range (Nat.log 2 M + 1),
        (2 * β * 2 ^ i + 8 * β * m / G * (1 / 2) ^ i : ℝ) := hsum ▸ sum_le_sum fun i _ => key i
    _ = 2 * β * ∑ i ∈ range (Nat.log 2 M + 1), (2 : ℝ) ^ i +
        8 * β * m / G * ∑ i ∈ range (Nat.log 2 M + 1), (1 / 2 : ℝ) ^ i := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ < 2 * β * (2 * M) + 8 * β * m / G * 2 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h2 (by positivity))
        (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity))
    _ = _ := by ring

/-- **A walk that meets many faults gives a large linked set.** The walk has `m ≥ 1` steps, and
`m ≤ 2 α #J`. The other hypotheses are those of `card_lt_of_clusters`. -/
theorem exists_linked_of_walk {α : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hm : 1 ≤ m)
    (hδ : ∀ x y, δ x y = δ y x) (hc : ∀ j ∈ J, c j ∈ Φ)
    (hd : ∀ j ∈ J, ∀ k ∈ J, j ≤ k → δ (c j) (c k) ≤ 2 * (k - j : ℕ) + 8)
    (hcard : ∀ l, #{j ∈ J | c j = l} ≤ β) (hJ : m ≤ 2 * α * #J) :
    ∃ T ⊆ Φ, Linked δ (fun s => 64 * α * β * s ^ 2) T ∧ m / (16 * α * β) + 1 ≤ #T := by
  have hg : Monotone fun s => 64 * α * β * s ^ 2 := fun a b h => by
    dsimp only
    gcongr
  rw [exists_linked_iff hδ hg]
  obtain ⟨D, hD, hi⟩ := exists_decomp (isFar_farRel hδ hg) Φ
  by_contra! hno
  have hDM : ∀ S ∈ D, #S ≤ m / (16 * α * β) := fun S hS => by
    by_contra! h
    exact hno S h ⟨D, hD, hi, hS⟩
  have hJ0 : J.Nonempty := card_pos.1 (Nat.pos_of_ne_zero fun h => by simp [h] at hJ; omega)
  obtain ⟨j, hj⟩ := hJ0
  obtain ⟨S, hS, -⟩ := (hD.mem_iff (c j)).1 (hc j hj)
  have hM : 1 ≤ m / (16 * α * β) := le_trans (card_pos.2 (hD.nonempty S hS)) (hDM S hS)
  have hαβ : 1 ≤ α * β := Nat.mul_pos hα hβ
  have h1 := card_lt_of_clusters (by rw [mul_assoc]; omega) hβ hc hd hcard hD hM hDM
  have h2 : ((m / (16 * α * β) : ℕ) : ℝ) ≤ m / (16 * α * β) := by
    simpa using Nat.cast_div_le (α := ℝ) (m := m) (n := 16 * α * β)
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hβ
  have h3 : (m : ℝ) ≤ 2 * α * #J := by exact_mod_cast hJ
  have h4 : (4 * β * (m / (16 * α * β)) + 16 * β * m / (64 * α * β) : ℝ) = m / (2 * α) := by
    field_simp
    ring
  have h5 : (#J : ℝ) < m / (2 * α) := by
    rw [← h4]
    refine h1.trans_le ?_
    push_cast
    gcongr
  rw [lt_div_iff₀ (by positivity)] at h5
  linarith

end LinkedSets
