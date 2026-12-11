/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCoding
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# The ε-net theorem and PAC learning

Let `𝒜` be a family of subsets of a finite set `α` with VC dimension at most `d`, and let `r` be a
probability distribution on `α`. Draw `m` points independently from `r`. The **ε-net theorem**
(Haussler–Welzl) says that with probability at least `1 - 2 Φ_d(2m) 2^{-k}` the sample meets
every set of `𝒜` of mass at least `ε`, as soon as `ε m ≥ 8` and `k ≤ ε m / 2`. Here
`Φ_d(n) = ∑_{i ≤ d} (n choose i)` is the Sauer–Shelah bound.

**Proof (double sampling).** Draw a second independent sample `y`. If the first sample `x` misses a
heavy set `A`, then by Chebyshev's inequality `y` hits `A` at least `k` times with probability at
least `1/2`. So the probability of a bad `x` is at most twice the probability of the event `E₂`:
some `A ∈ 𝒜` is missed by `x` and hit `k` times by `y`.

To bound `E₂`, swap `xᵢ` and `yᵢ` for every `i` in a set `T ⊆ [m]`. Swapping preserves the law of
`(x, y)`, so `2^m Pr[E₂]` is the expected number of `T` for which the swapped pair lies in `E₂`.
For a fixed pair, whether the swapped pair lies in `E₂` through `A` depends only on the trace
of `A` on the `2m` sample points. There are at most `Φ_d(2m)` traces (Sauer–Shelah). For a fixed
trace, `T` is forced on the at least `k` coordinates where exactly one of `xᵢ, yᵢ` is in `A`,
which leaves at most `2^{m-k}` choices.

**PAC learning.** Applied to the family `{h ∆ c : h ∈ 𝒞}`, which has the VC dimension of `𝒞`, the
theorem says that with the same probability every hypothesis `h ∈ 𝒞` that agrees with the target
`c` on the sample has error `r(h ∆ c) < ε`.

## Main results

* `EpsilonNet.vcDim_trace_le`, `EpsilonNet.card_trace_le`: traces on sample points.
* `EpsilonNet.card_goodSet_mul_le`: the swapping count.
* `EpsilonNet.sum_E2_le`: the double-sample bound.
* `EpsilonNet.half_le`: a heavy set is hit `k` times with probability at least `1/2`.
* `EpsilonNet.epsNet`: the ε-net theorem.
* `EpsilonNet.exists_epsNet`: small ε-nets exist.
* `EpsilonNet.pac`: sample complexity of consistent learners.

## References

* D. Haussler and E. Welzl, *ε-nets and simplex range queries*, Discrete Comput. Geom. 2 (1987).
* A. Blumer, A. Ehrenfeucht, D. Haussler, M. Warmuth, *Learnability and the Vapnik–Chervonenkis
  dimension*, J. ACM 36 (1989).
* V. Vapnik and A. Chervonenkis, *On the uniform convergence of relative frequencies of events to
  their probabilities*, Theory Probab. Appl. 16 (1971).
-/

open Finset DiscreteEntropy

namespace EpsilonNet

variable {α : Type*}

section Trace

variable [DecidableEq α] {P : Type*} [DecidableEq P] [Fintype P]

/-- The trace of `𝒜` on the points `v : P → α`: for each set, the positions whose point is in
it. -/
def trace (v : P → α) (𝒜 : Finset (Finset α)) : Finset (Finset P) :=
  𝒜.image fun A => univ.filter fun q => v q ∈ A

/-- A set of positions shattered by the trace consists of distinct points, which `𝒜`
shatters. -/
theorem shatters_of_shatters_trace {v : P → α} {𝒜 : Finset (Finset α)} {S : Finset P}
    (hS : (trace v 𝒜).Shatters S) : Set.InjOn v S ∧ 𝒜.Shatters (S.image v) := by
  have key : ∀ t ⊆ S, ∃ A ∈ 𝒜, ∀ q ∈ S, (v q ∈ A ↔ q ∈ t) := by
    intro t ht
    obtain ⟨u, hu, hut⟩ := hS ht
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hu
    refine ⟨A, hA, fun q hq => ?_⟩
    rw [← hut]
    simp [hq]
  refine ⟨fun p hp q hq hpq => ?_, fun t' ht' => ?_⟩
  · by_contra hne
    obtain ⟨A, -, hA⟩ := key {p} (singleton_subset_iff.2 hp)
    have h1 := (hA p hp).2 (mem_singleton_self p)
    have h2 := hA q hq
    rw [← hpq] at h2
    exact hne (mem_singleton.1 (h2.1 h1)).symm
  · obtain ⟨A, hA, hAt⟩ := key (S.filter fun q => v q ∈ t') (filter_subset _ _)
    refine ⟨A, hA, ?_⟩
    ext a
    simp only [mem_inter, mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, ha⟩
      exact (mem_filter.1 ((hAt q hq).1 ha)).2
    · intro ha
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (ht' ha)
      exact ⟨⟨q, hq, rfl⟩, (hAt q hq).2 (mem_filter.2 ⟨hq, ha⟩)⟩

/-- Traces do not increase the VC dimension. -/
theorem vcDim_trace_le (v : P → α) (𝒜 : Finset (Finset α)) :
    (trace v 𝒜).vcDim ≤ 𝒜.vcDim := by
  refine Finset.sup_le fun S hS => ?_
  obtain ⟨hinj, hsh⟩ := shatters_of_shatters_trace (mem_shatterer.1 hS)
  rw [← card_image_of_injOn hinj]
  exact hsh.card_le_vcDim

/-- **Sauer–Shelah on sample points**: a family of VC dimension at most `d` has at most
`Φ_d(|P|)` traces on `|P|` points. -/
theorem card_trace_le (v : P → α) (𝒜 : Finset (Finset α)) {d : ℕ} (hd : 𝒜.vcDim ≤ d) :
    #(trace v 𝒜) ≤ ∑ i ∈ Iic d, (Fintype.card P).choose i :=
  (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans
    (sum_le_sum_of_subset (Iic_subset_Iic.2 ((vcDim_trace_le v 𝒜).trans hd))))

end Trace

section Swap

variable {m : ℕ}

/-- Swap the coordinates in `T` between the two halves of a double sample. -/
def swap (T : Finset (Fin m)) (p : (Fin m → α) × (Fin m → α)) : (Fin m → α) × (Fin m → α) :=
  (fun i => if i ∈ T then p.2 i else p.1 i, fun i => if i ∈ T then p.1 i else p.2 i)

theorem swap_swap (T : Finset (Fin m)) (p : (Fin m → α) × (Fin m → α)) :
    swap T (swap T p) = p := by
  obtain ⟨x, y⟩ := p
  simp only [swap, Prod.mk.injEq]
  constructor <;> funext i <;> by_cases h : i ∈ T <;> simp [h]

theorem weight_swap (r : α → ℝ) (T : Finset (Fin m)) (p : (Fin m → α) × (Fin m → α)) :
    iid r (swap T p).1 * iid r (swap T p).2 = iid r p.1 * iid r p.2 := by
  simp only [iid, swap, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- Swapping preserves the law of a double sample. -/
theorem sum_swap [Fintype α] (r : α → ℝ) (T : Finset (Fin m))
    (F : (Fin m → α) × (Fin m → α) → ℝ) :
    ∑ p, iid r p.1 * iid r p.2 * F (swap T p) = ∑ p, iid r p.1 * iid r p.2 * F p :=
  Fintype.sum_equiv ⟨swap T, swap T, swap_swap T, swap_swap T⟩ _ _ fun p => by
    simp only [Equiv.coe_fn_mk, weight_swap]

theorem sum_weight [Fintype α] {r : α → ℝ} (hr1 : ∑ a, r a = 1) :
    ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 = 1 := by
  simp only [Fintype.sum_prod_type, ← mul_sum, sum_iid hr1, mul_one]

/-- The swap patterns `T` that are consistent with the trace `S`: after swapping, the first half
avoids the set and the second half meets it at least `k` times. -/
def goodSet (k : ℕ) (S : Finset (Fin m ⊕ Fin m)) : Finset (Finset (Fin m)) :=
  univ.filter fun T => (∀ i, (if i ∈ T then Sum.inr i else Sum.inl i) ∉ S) ∧
    k ≤ #(univ.filter fun j => (if j ∈ T then Sum.inl j else Sum.inr j) ∈ S)

/-- **The swapping count**: at most `2^{m-k}` swap patterns are consistent with a trace. -/
theorem card_goodSet_mul_le (k : ℕ) (S : Finset (Fin m ⊕ Fin m)) :
    #(goodSet k S) * 2 ^ k ≤ 2 ^ m := by
  set D := univ.filter fun i : Fin m => (Sum.inl i ∈ S ↔ Sum.inr i ∉ S) with hD
  have hgood : ∀ T ∈ goodSet k S, (∀ i, (if i ∈ T then Sum.inr i else Sum.inl i) ∉ S) ∧
      k ≤ #(univ.filter fun j => (if j ∈ T then Sum.inl j else Sum.inr j) ∈ S) :=
    fun T hT => (mem_filter.1 hT).2
  have hdet : ∀ T ∈ goodSet k S, ∀ i ∈ D, (i ∈ T ↔ Sum.inl i ∈ S) := by
    intro T hT i hi
    have hx := (hgood T hT).1 i
    have hi' := (mem_filter.1 hi).2
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte] at hx
      exact ⟨fun _ => hi'.2 hx, fun _ => hiT⟩
    · simp only [hiT, ↓reduceIte] at hx
      exact ⟨fun h => absurd h hiT, fun h => absurd h hx⟩
  rcases (goodSet k S).eq_empty_or_nonempty with h0 | ⟨T₀, hT₀⟩
  · simp [h0]
  have hkD : k ≤ #D := by
    refine (hgood T₀ hT₀).2.trans (card_le_card fun j hj => ?_)
    have hj' := (mem_filter.1 hj).2
    have hx := (hgood T₀ hT₀).1 j
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_cases hjT : j ∈ T₀
    · simp only [hjT, ↓reduceIte] at hj' hx
      exact ⟨fun _ => hx, fun _ => hj'⟩
    · simp only [hjT, ↓reduceIte] at hj' hx
      exact ⟨fun h => absurd h hx, fun h => absurd hj' h⟩
  have hcard : #(goodSet k S) ≤ 2 ^ (m - #D) := by
    have h := card_le_card_of_injOn (fun T => T \ D) (t := (univ \ D).powerset)
      (fun T _ => mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) subset_rfl))
      (fun T₁ h₁ T₂ h₂ h12 => by
        ext i
        by_cases hi : i ∈ D
        · rw [hdet T₁ h₁ i hi, hdet T₂ h₂ i hi]
        · have := congrArg (i ∈ ·) h12
          simpa [hi] using this)
    rwa [card_powerset, card_univ_sdiff, Fintype.card_fin] at h
  have hDm : #D ≤ m := (card_le_univ D).trans_eq (Fintype.card_fin m)
  calc #(goodSet k S) * 2 ^ k ≤ 2 ^ (m - #D) * 2 ^ #D :=
        Nat.mul_le_mul hcard (Nat.pow_le_pow_right two_pos hkD)
    _ = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hDm]

variable [DecidableEq α]

/-- The double-sample event: some set of `𝒜` is missed by the first sample and hit at least `k`
times by the second. -/
def E2 (𝒜 : Finset (Finset α)) (k : ℕ) (p : (Fin m → α) × (Fin m → α)) : Prop :=
  ∃ A ∈ 𝒜, (∀ i, p.1 i ∉ A) ∧ k ≤ #(univ.filter fun j => p.2 j ∈ A)

instance (𝒜 : Finset (Finset α)) (k : ℕ) : DecidablePred (E2 (m := m) 𝒜 k) := fun _ => by
  unfold E2
  infer_instance

theorem filter_E2_swap_subset (𝒜 : Finset (Finset α)) (k : ℕ)
    (p : (Fin m → α) × (Fin m → α)) :
    univ.filter (fun T => E2 𝒜 k (swap T p)) ⊆
      (trace (Sum.elim p.1 p.2) 𝒜).biUnion (goodSet k) := by
  intro T hT
  obtain ⟨A, hA, h1, h2⟩ := (mem_filter.1 hT).2
  refine mem_biUnion.2 ⟨_, mem_image_of_mem _ hA, mem_filter.2 ⟨mem_univ _, fun i => ?_, ?_⟩⟩
  · by_cases hi : i ∈ T <;> simpa [swap, hi] using h1 i
  · refine h2.trans_eq (congrArg card (filter_congr fun j _ => ?_))
    by_cases hj : j ∈ T <;> simp [swap, hj]

theorem card_filter_E2_swap_le (𝒜 : Finset (Finset α)) {d : ℕ} (hd : 𝒜.vcDim ≤ d) (k : ℕ)
    (p : (Fin m → α) × (Fin m → α)) :
    #(univ.filter fun T => E2 𝒜 k (swap T p)) * 2 ^ k ≤
      (∑ i ∈ Iic d, (2 * m).choose i) * 2 ^ m := by
  calc #(univ.filter fun T => E2 𝒜 k (swap T p)) * 2 ^ k
      ≤ (∑ S ∈ trace (Sum.elim p.1 p.2) 𝒜, #(goodSet k S)) * 2 ^ k :=
        Nat.mul_le_mul_right _ ((card_le_card (filter_E2_swap_subset 𝒜 k p)).trans
          card_biUnion_le)
    _ ≤ ∑ _S ∈ trace (Sum.elim p.1 p.2) 𝒜, 2 ^ m := by
        rw [sum_mul]
        exact sum_le_sum fun S _ => card_goodSet_mul_le k S
    _ = #(trace (Sum.elim p.1 p.2) 𝒜) * 2 ^ m := by rw [sum_const, smul_eq_mul]
    _ ≤ (∑ i ∈ Iic d, (2 * m).choose i) * 2 ^ m := by
        refine Nat.mul_le_mul_right _ ((card_trace_le _ 𝒜 hd).trans_eq ?_)
        rw [Fintype.card_sum, Fintype.card_fin, two_mul]

/-- **The double-sample bound**: `Pr[E₂] ≤ Φ_d(2m) 2^{-k}`. -/
theorem sum_E2_le [Fintype α] {r : α → ℝ} (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1)
    (𝒜 : Finset (Finset α)) {d : ℕ} (hd : 𝒜.vcDim ≤ d) (k : ℕ) :
    ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * (if E2 𝒜 k p then 1 else 0) ≤
      (∑ i ∈ Iic d, (2 * m).choose i : ℕ) / (2 : ℝ) ^ k := by
  set Φ : ℝ := ((∑ i ∈ Iic d, (2 * m).choose i : ℕ) : ℝ)
  set L := ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * (if E2 𝒜 k p then 1 else 0)
  have hw : ∀ p : (Fin m → α) × (Fin m → α), 0 ≤ iid r p.1 * iid r p.2 :=
    fun p => mul_nonneg (iid_nonneg hr0 _) (iid_nonneg hr0 _)
  have hcount : ∀ p : (Fin m → α) × (Fin m → α),
      (#(univ.filter fun T => E2 𝒜 k (swap T p)) : ℝ) * 2 ^ k ≤ Φ * 2 ^ m := by
    intro p
    have h := card_filter_E2_swap_le 𝒜 hd k p
    simp only [Φ]
    exact_mod_cast h
  have key : (2 : ℝ) ^ m * (L * 2 ^ k) ≤ 2 ^ m * Φ := by
    calc (2 : ℝ) ^ m * (L * 2 ^ k) = (∑ _T : Finset (Fin m), L) * 2 ^ k := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ = (∑ T : Finset (Fin m), ∑ p : (Fin m → α) × (Fin m → α),
            iid r p.1 * iid r p.2 * (if E2 𝒜 k (swap T p) then 1 else 0)) * 2 ^ k := by
          congr 1
          exact sum_congr rfl fun T _ => (sum_swap r T _).symm
      _ = ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 *
            ((#(univ.filter fun T => E2 𝒜 k (swap T p)) : ℝ) * 2 ^ k) := by
          rw [sum_comm, sum_mul]
          refine sum_congr rfl fun p _ => ?_
          rw [← mul_sum, sum_boole]
          ring
      _ ≤ ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * (Φ * 2 ^ m) :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcount p) (hw p)
      _ = 2 ^ m * Φ := by rw [← sum_mul, sum_weight hr1]; ring
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left key (by positivity)

end Swap

section Chebyshev

variable [Fintype α] [DecidableEq α] {r : α → ℝ}

/-- A set of mass at least `ε` is hit at least `k ≤ ε m / 2` times by `m` samples with probability
at least `1/2`, once `ε m ≥ 8` (Chebyshev). -/
theorem half_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (A : Finset α) {ε : ℝ}
    (hA : ε ≤ ∑ a ∈ A, r a) {m k : ℕ} (hm : 8 ≤ ε * m) (hk : (k : ℝ) ≤ ε * m / 2) :
    1 / 2 ≤ ∑ y : Fin m → α, iid r y *
      (if k ≤ #(univ.filter fun j => y j ∈ A) then 1 else 0) := by
  set f : α → ℝ := fun a => if a ∈ A then 1 else 0
  set q := ∑ a ∈ A, r a
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hqm : 8 ≤ q * m := hm.trans (mul_le_mul_of_nonneg_right hA hm0)
  have hμ : ∑ a, r a * f a = q := by
    simp only [f, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have hvar : ∑ a, r a * (f a - q) ^ 2 ≤ q := by
    have h1 : ∀ a, r a * (f a - q) ^ 2 = r a * f a * (1 - 2 * q) + q ^ 2 * r a := by
      intro a
      by_cases ha : a ∈ A <;> simp only [f, ha, ↓reduceIte] <;> ring
    rw [sum_congr rfl fun a _ => h1 a, sum_add_distrib, ← sum_mul, ← mul_sum, hμ, hr1]
    have hq0 : 0 ≤ q := sum_nonneg fun a _ => hr0 a
    nlinarith
  have ht : 0 < (m : ℝ) * q / 2 := by nlinarith
  have hcheb := iid_chebyshev (M := Fin m) hr0 hr1 f ht
  rw [Fintype.card_fin, hμ] at hcheb
  have hbound : (m : ℝ) * (∑ a, r a * (f a - q) ^ 2) / (m * q / 2) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hvar hm0
    nlinarith
  have hpt : ∀ y : Fin m → α, iid r y * (1 - if ∑ j, f (y j) ≤ m * q - m * q / 2 then 1 else 0) ≤
      iid r y * (if k ≤ #(univ.filter fun j => y j ∈ A) then 1 else 0) := by
    intro y
    refine mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 y)
    have hsum : ∑ j, f (y j) = (#(univ.filter fun j => y j ∈ A) : ℝ) := by
      simp only [f]
      rw [sum_boole]
    split_ifs with h1 h2 h2 <;> try norm_num
    rw [hsum] at h1
    have : (#(univ.filter fun j => y j ∈ A) : ℝ) < k := by exact_mod_cast not_le.1 h2
    have : ε * m ≤ q * m := mul_le_mul_of_nonneg_right hA hm0
    linarith
  calc (1 : ℝ) / 2 ≤ 1 - (m : ℝ) * (∑ a, r a * (f a - q) ^ 2) / (m * q / 2) ^ 2 := by
        linarith
    _ ≤ ∑ y : Fin m → α, iid r y * (1 - if ∑ j, f (y j) ≤ m * q - m * q / 2 then 1 else 0) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, sum_iid hr1]
        linarith
    _ ≤ _ := sum_le_sum fun y _ => hpt y

end Chebyshev

section SymmDiff

variable [DecidableEq α]

/-- Symmetric differences with a fixed set do not increase the VC dimension. -/
theorem vcDim_image_symmDiff_le (𝒞 : Finset (Finset α)) (c : Finset α) :
    (𝒞.image fun h => symmDiff h c).vcDim ≤ 𝒞.vcDim := by
  refine Finset.sup_le fun S hS => Shatters.card_le_vcDim fun t ht => ?_
  have hsub : symmDiff t (S ∩ c) ⊆ S := by
    intro a ha
    simp only [mem_symmDiff, mem_inter] at ha
    rcases ha with ⟨ha, -⟩ | ⟨⟨ha, -⟩, -⟩
    · exact ht ha
    · exact ha
  obtain ⟨u, hu, hut⟩ := mem_shatterer.1 hS hsub
  obtain ⟨h, hh, rfl⟩ := mem_image.1 hu
  refine ⟨h, hh, ?_⟩
  ext a
  have h1 := congrArg (a ∈ ·) hut
  have h2 := @ht a
  simp only [mem_inter, mem_symmDiff, eq_iff_iff] at h1 ⊢
  tauto

end SymmDiff

section Main

variable [Fintype α] [DecidableEq α] {r : α → ℝ}

/-- **The ε-net theorem** (Haussler–Welzl): `m` independent samples from `r` miss some set of
`𝒜` of mass at least `ε` with probability at most `2 Φ_d(2m) 2^{-k}`, where `d` bounds the VC
dimension, `ε m ≥ 8` and `k ≤ ε m / 2`. -/
theorem epsNet (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (𝒜 : Finset (Finset α)) {d : ℕ}
    (hd : 𝒜.vcDim ≤ d) {ε : ℝ} {m k : ℕ} (hm : 8 ≤ ε * m) (hk : (k : ℝ) ≤ ε * m / 2) :
    ∑ x : Fin m → α, iid r x *
        (if ∃ A ∈ 𝒜, ε ≤ ∑ a ∈ A, r a ∧ ∀ i, x i ∉ A then 1 else 0) ≤
      2 * (∑ i ∈ Iic d, (2 * m).choose i : ℕ) / (2 : ℝ) ^ k := by
  have hpt : ∀ x : Fin m → α,
      (if ∃ A ∈ 𝒜, ε ≤ ∑ a ∈ A, r a ∧ ∀ i, x i ∉ A then (1 : ℝ) else 0) ≤
        2 * ∑ y : Fin m → α, iid r y * (if E2 𝒜 k (x, y) then 1 else 0) := by
    intro x
    split_ifs with hB
    · obtain ⟨A, hA, hμ, hx⟩ := hB
      have h := half_le hr0 hr1 A hμ hm hk
      have : ∑ y : Fin m → α, iid r y * (if k ≤ #(univ.filter fun j => y j ∈ A) then 1 else 0) ≤
          ∑ y : Fin m → α, iid r y * (if E2 𝒜 k (x, y) then 1 else 0) := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 y)
        split_ifs with h1 h2 <;> try norm_num
        exact h2 ⟨A, hA, hx, h1⟩
      linarith
    · exact mul_nonneg two_pos.le (sum_nonneg fun y _ =>
        mul_nonneg (iid_nonneg hr0 y) (by split_ifs <;> norm_num))
  calc ∑ x : Fin m → α, iid r x *
        (if ∃ A ∈ 𝒜, ε ≤ ∑ a ∈ A, r a ∧ ∀ i, x i ∉ A then 1 else 0)
      ≤ ∑ x : Fin m → α, iid r x *
          (2 * ∑ y : Fin m → α, iid r y * (if E2 𝒜 k (x, y) then 1 else 0)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (iid_nonneg hr0 x)
    _ = 2 * ∑ p : (Fin m → α) × (Fin m → α),
          iid r p.1 * iid r p.2 * (if E2 𝒜 k p then 1 else 0) := by
        simp only [Fintype.sum_prod_type, mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ 2 * ((∑ i ∈ Iic d, (2 * m).choose i : ℕ) / (2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (sum_E2_le hr0 hr1 𝒜 hd k) two_pos.le
    _ = _ := by ring

/-- **Small ε-nets exist**: if `2 Φ_d(2m) < 2^k` there are `m` points meeting every set of `𝒜`
of mass at least `ε`. -/
theorem exists_epsNet (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (𝒜 : Finset (Finset α))
    {d : ℕ} (hd : 𝒜.vcDim ≤ d) {ε : ℝ} {m k : ℕ} (hm : 8 ≤ ε * m) (hk : (k : ℝ) ≤ ε * m / 2)
    (hlt : 2 * ∑ i ∈ Iic d, (2 * m).choose i < 2 ^ k) :
    ∃ x : Fin m → α, ∀ A ∈ 𝒜, ε ≤ ∑ a ∈ A, r a → ∃ i, x i ∈ A := by
  by_contra hc
  push Not at hc
  have h := epsNet hr0 hr1 𝒜 hd hm hk
  simp only [hc, ↓reduceIte, mul_one, sum_iid hr1] at h
  rw [le_div_iff₀ (by positivity), one_mul] at h
  have : ((2 * ∑ i ∈ Iic d, (2 * m).choose i : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hlt
  push_cast at h this
  linarith

/-- **PAC learning** (Blumer–Ehrenfeucht–Haussler–Warmuth): for a concept class `𝒞` of VC
dimension at most `d` and a target `c`, with probability at least `1 - 2 Φ_d(2m) 2^{-k}` over `m`
samples, every hypothesis of `𝒞` that agrees with `c` on the sample has error less than `ε`. -/
theorem pac (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (𝒞 : Finset (Finset α)) (c : Finset α)
    {d : ℕ} (hd : 𝒞.vcDim ≤ d) {ε : ℝ} {m k : ℕ} (hm : 8 ≤ ε * m) (hk : (k : ℝ) ≤ ε * m / 2) :
    ∑ x : Fin m → α, iid r x *
        (if ∃ h ∈ 𝒞, ε ≤ ∑ a ∈ symmDiff h c, r a ∧ ∀ i, (x i ∈ h ↔ x i ∈ c) then 1 else 0) ≤
      2 * (∑ i ∈ Iic d, (2 * m).choose i : ℕ) / (2 : ℝ) ^ k := by
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 x))
    (epsNet hr0 hr1 (𝒞.image fun h => symmDiff h c) ((vcDim_image_symmDiff_le 𝒞 c).trans hd)
      hm hk)
  split_ifs with h1 h2 <;> try norm_num
  obtain ⟨h, hh, hε, hx⟩ := h1
  refine h2 ⟨symmDiff h c, mem_image_of_mem _ hh, hε, fun i hi => ?_⟩
  simp only [mem_symmDiff] at hi
  have := hx i
  tauto

end Main

end EpsilonNet
