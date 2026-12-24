/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.PolarBEC
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Polar codes achieve the capacity of the binary erasure channel

For every rate `R < 1 - ε` and every `η > 0` there is a length `2^n` and a set `A` of at least
`R 2^n` synthetic erasure channels whose erasure probabilities sum to at most `η`
(`PolarBEC.exists_good_set`). Freezing the other inputs gives a polar code of rate `R` whose
block error probability under successive cancellation decoding is at most `∑_{w ∈ A} Z w ≤ η`.

Polarization alone (`PolarBEC.eventually_card_good`) makes most good channels only `δ`-small,
which is far from enough for a union bound over `2^n` of them. The extra smallness comes from
**suction**: a `1`-step squares the erasure probability and a `0`-step at most doubles it, so
after a word `v` with `j` zeros and `k` ones a channel starting at `z ≤ c` ends at most at
`(2^j c)^{2^k}` (`PolarBEC.Z_le_pow`). The proof runs in two stages.

* **Stage A** (`PolarBEC.card_lt_Z_le`): after `2m` steps all but a fraction
  `ε / (1 - δ) + √2 ρ^m` (`ρ = √3 / 2`) of the channels have `Z ≤ ρ^{2m}`, by the contraction
  of `√(z (1 - z))` and Markov's inequality.
* **Stage B**: `n₁` further steps, fixed in advance, with at least five ones in all but a
  fraction `5 (n₁ + 1)^4 / 2^{n₁}` of the words (`PolarBEC.card_ones_le`). Once
  `2^{n₁} ρ^m ≤ 1`, such a continuation ends below `(ρ^m)^{32}`, and
  `2^{2m + n₁} ρ^{32 m} ≤ (8 ρ^{32})^m → 0`.

The channel at a concatenated index is the stage-B channel started at the stage-A one
(`PolarBEC.Z_add`).

## References

* E. Arıkan and E. Telatar, *On the rate of channel polarization*, ISIT 2009.
* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Ch. 12.
-/

open Finset Filter Topology

namespace PolarBEC

/-- The number of `1`-steps in a word. -/
def ones {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ i, if v i = true then 1 else 0

/-- The number of `0`-steps in a word. -/
def zeros {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ i, if v i = false then 1 else 0

theorem ones_succ {n : ℕ} (v : Fin (n + 1) → Bool) :
    ones v = (if v 0 = true then 1 else 0) + ones (Fin.tail v) := by
  simp only [ones, Fin.sum_univ_succ, Fin.tail]
  rfl

theorem zeros_succ {n : ℕ} (v : Fin (n + 1) → Bool) :
    zeros v = (if v 0 = false then 1 else 0) + zeros (Fin.tail v) := by
  simp only [zeros, Fin.sum_univ_succ, Fin.tail]
  rfl

theorem zeros_le {n : ℕ} (v : Fin n → Bool) : zeros v ≤ n := by
  calc zeros v ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = n := by simp

/-- **Suction.** A channel starting at `z₀ ≤ c` ends, after a word with `j` zeros and `k` ones,
at most at `(2^j c)^{2^k}`. -/
theorem Z_le_pow {z₀ c : ℝ} (h0 : 0 ≤ z₀) (hc : z₀ ≤ c) (h1 : z₀ ≤ 1) :
    ∀ n (v : Fin n → Bool), Z z₀ n v ≤ (2 ^ zeros v * c) ^ 2 ^ ones v
  | 0, v => by simp [Z, zeros, ones, hc]
  | n + 1, v => by
    have ih := Z_le_pow h0 hc h1 n (Fin.tail v)
    have hy := Z_mem h0 h1 n (Fin.tail v)
    have hc0 : 0 ≤ c := h0.trans hc
    have hB : 0 ≤ (2 ^ zeros (Fin.tail v) * c) ^ 2 ^ ones (Fin.tail v) := by positivity
    rw [zeros_succ, ones_succ]
    simp only [Z]
    cases hv : v 0
    · simp only [step, Bool.false_eq_true, ite_false, ite_true, zero_add]
      rw [add_comm 1, show (2 : ℝ) ^ (zeros (Fin.tail v) + 1) * c =
        2 * (2 ^ zeros (Fin.tail v) * c) by ring, mul_pow]
      have h2 : (2 : ℝ) ≤ 2 ^ 2 ^ ones (Fin.tail v) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ 2 ^ ones (Fin.tail v) :=
            pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
      nlinarith [hy.1]
    · simp only [step, Bool.true_eq_false, ite_false, ite_true, zero_add]
      rw [add_comm 1, show 2 ^ (ones (Fin.tail v) + 1) = 2 ^ ones (Fin.tail v) * 2 from
        pow_succ 2 _, pow_mul]
      exact pow_le_pow_left₀ hy.1 ih 2

/-- The last `n₁` steps of a word of length `n₀ + n₁`. -/
def first {n₀ n₁ : ℕ} (w : Fin (n₀ + n₁) → Bool) : Fin n₁ → Bool := fun i => w ⟨i, by omega⟩

/-- The first `n₀` steps of a word of length `n₀ + n₁`. -/
def last {n₀ n₁ : ℕ} (w : Fin (n₀ + n₁) → Bool) : Fin n₀ → Bool :=
  fun j => w ⟨n₁ + j, by omega⟩

/-- Concatenation, inverse to `first` and `last`. -/
def combine {n₀ n₁ : ℕ} (v : Fin n₁ → Bool) (u : Fin n₀ → Bool) : Fin (n₀ + n₁) → Bool :=
  fun k => if h : (k : ℕ) < n₁ then v ⟨k, h⟩ else u ⟨k - n₁, by omega⟩

theorem first_combine {n₀ n₁ : ℕ} (v : Fin n₁ → Bool) (u : Fin n₀ → Bool) :
    first (combine v u) = v := by
  funext i
  simp [first, combine, i.isLt]

theorem last_combine {n₀ n₁ : ℕ} (v : Fin n₁ → Bool) (u : Fin n₀ → Bool) :
    last (combine v u) = u := by
  funext j
  simp [last, combine]

/-- The channel at a concatenated index is the later channel started at the earlier one. -/
theorem Z_add (ε : ℝ) (n₀ : ℕ) : ∀ n₁ (w : Fin (n₀ + n₁) → Bool),
    Z ε (n₀ + n₁) w = Z (Z ε n₀ (last w)) n₁ (first w)
  | 0, w => by
    change Z ε n₀ w = Z ε n₀ (last w)
    congr 1
    funext j
    simp [last]
  | n₁ + 1, w => by
    change step (w 0) (Z ε (n₀ + n₁) (Fin.tail w)) =
      step (first w 0) (Z (Z ε n₀ (last w)) n₁ (Fin.tail (first w)))
    rw [Z_add ε n₀ n₁ (Fin.tail w)]
    have ha : w 0 = first w 0 := by simp [first]
    have hb : last (Fin.tail w) = last w := by
      funext j
      simp only [last, Fin.tail, Fin.succ_mk]
      congr 1
      ext
      simp only
      omega
    have hc : first (Fin.tail w) = Fin.tail (first w) := by
      funext i
      simp only [first, Fin.tail, Fin.succ_mk, Fin.val_succ]
    rw [ha, hb, hc]

/-- **Binomial tail.** At most `5 (n + 1)^4` words of length `n` have at most four ones. -/
theorem card_ones_le (n : ℕ) : #{v : Fin n → Bool | ones v ≤ 4} ≤ 5 * (n + 1) ^ 4 := by
  classical
  have hmaps : ∀ v ∈ ({v : Fin n → Bool | ones v ≤ 4} : Finset _),
      (univ.filter fun i => v i = true) ∈ (range 5).biUnion fun k => powersetCard k univ := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ones, Finset.sum_boole,
      Nat.cast_id] at hv
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨_, by omega, Finset.subset_univ _, rfl⟩
  have hinj : Set.InjOn (fun v : Fin n → Bool => univ.filter fun i => v i = true)
      ({v : Fin n → Bool | ones v ≤ 4} : Finset _) := by
    intro v _ v' _ h
    funext i
    have := congrArg (i ∈ ·) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    exact Bool.eq_iff_iff.2 this
  calc #{v : Fin n → Bool | ones v ≤ 4}
      ≤ #((range 5).biUnion fun k => powersetCard k (univ : Finset (Fin n))) :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ ≤ ∑ k ∈ range 5, #(powersetCard k (univ : Finset (Fin n))) := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ range 5, (n + 1) ^ 4 := Finset.sum_le_sum fun k hk => by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        simp only [Finset.mem_range] at hk
        calc n.choose k ≤ n ^ k := Nat.choose_le_pow n k
          _ ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 5 * (n + 1) ^ 4 := by simp

/-- **Stage A.** For `0 < τ ≤ δ ≤ 1/2`, at most `2^n ε / (1 - δ) + √3^n √2 / √τ` channels have
`Z > τ`. -/
theorem card_lt_Z_le {ε δ τ : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hτ : 0 < τ) (hτδ : τ ≤ δ)
    (hδ : δ ≤ 1 / 2) (n : ℕ) :
    (#{u : Fin n → Bool | τ < Z ε n u} : ℝ) ≤ 2 ^ n * ε / (1 - δ) + √3 ^ n * √2 / √τ := by
  have hsub : ({u : Fin n → Bool | τ < Z ε n u} : Finset _) ⊆
      ({u | τ < Z ε n u ∧ Z ε n u ≤ 1 - δ} : Finset _) ∪ ({u | 1 - δ < Z ε n u} : Finset _) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
    by_cases h : Z ε n u ≤ 1 - δ
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr (not_le.1 h)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos : 0 < √τ / √2 := by positivity
  have h1δ : 0 < 1 - δ := by linarith
  -- the middle range: `√(z (1 - z)) ≥ √τ / √2`
  have hmid : (#{u : Fin n → Bool | τ < Z ε n u ∧ Z ε n u ≤ 1 - δ} : ℝ) * (√τ / √2) ≤
      √3 ^ n := by
    rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_trans ?_ ((sum_sqrt_le h0 h1 n).trans ?_)
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine le_trans (Finset.sum_le_sum fun u hu => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => Real.sqrt_nonneg _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hz := Z_mem h0 h1 n u
      refine Real.sqrt_le_sqrt ?_
      by_cases hz2 : Z ε n u ≤ 1 / 2
      · linarith only [hu.1, mul_nonneg hz.1 (sub_nonneg.2 hz2)]
      · linarith only [hu.2, hτδ,
          mul_nonneg (sub_nonneg.2 (not_le.1 hz2).le) (sub_nonneg.2 hz.2)]
    · have : √(ε * (1 - ε)) ≤ 1 := Real.sqrt_le_one.2
        (by linarith only [h1, mul_le_mul_of_nonneg_left (sub_le_self 1 h0) h0])
      calc √3 ^ n * √(ε * (1 - ε)) ≤ √3 ^ n * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = √3 ^ n := mul_one _
  have hb := card_bad_le (δ := δ) h0 h1 n
  calc (#{u : Fin n → Bool | τ < Z ε n u} : ℝ)
      ≤ #{u : Fin n → Bool | τ < Z ε n u ∧ Z ε n u ≤ 1 - δ} +
          #{u : Fin n → Bool | 1 - δ < Z ε n u} := by exact_mod_cast hc
    _ ≤ √3 ^ n / (√τ / √2) + 2 ^ n * ε / (1 - δ) := by
        gcongr
        · rwa [le_div_iff₀ hpos]
        · rwa [le_div_iff₀ h1δ]
    _ = 2 ^ n * ε / (1 - δ) + √3 ^ n * √2 / √τ := by rw [add_comm, div_div_eq_mul_div]

theorem sqrt_three_div_two_lt_one : √3 / 2 < 1 := by
  have : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem sqrt_three_div_two_sq : (√3 / 2) ^ 2 = 3 / 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **Polar codes achieve the capacity of the binary erasure channel.** For every rate
`R < 1 - ε` and every `η > 0` there are `n` and a set `A` of at least `R 2^n` of the synthetic
channels whose erasure probabilities sum to at most `η`. -/
theorem exists_good_set {ε R η : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hR : R < 1 - ε) (hη : 0 < η) :
    ∃ n, ∃ A : Finset (Fin n → Bool), R * 2 ^ n ≤ #A ∧ ∑ w ∈ A, Z ε n w ≤ η := by
  by_cases hR0 : R ≤ 0
  · exact ⟨0, ∅, by simpa using hR0, by simpa using hη.le⟩
  push Not at hR0
  set g := 1 - ε - R with hg
  have hg0 : 0 < g := by linarith
  have hg1 : g ≤ 1 := by linarith
  set ρ : ℝ := √3 / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := sqrt_three_div_two_lt_one
  have hρ2 : ρ ^ 2 = 3 / 4 := sqrt_three_div_two_sq
  have hs3 : √3 = 2 * ρ := by rw [hρ]; ring
  set δ : ℝ := min (1 / 2) (g / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hg0 (by norm_num))
  have hδh : δ ≤ 1 / 2 := min_le_left _ _
  have hδg : δ ≤ g / 8 := min_le_right _ _
  have hεδ : ε / (1 - δ) ≤ ε + g / 4 := by
    rw [div_le_iff₀ (by linarith only [hδh])]
    linarith only [hg0, mul_le_mul_of_nonneg_left hδg h0, mul_le_mul_of_nonneg_left hδg hg0.le,
      mul_le_mul_of_nonneg_left h1 hg0.le, mul_le_mul_of_nonneg_left hg1 hg0.le]
  -- stage B: the length `n₁` of the suction stage
  obtain ⟨n₁, hn₁, hn₁1⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt 4
    (by norm_num : (1 : ℝ) < 2)).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < g / 320))
    |>.and (eventually_ge_atTop 1)).exists
  have h2n₁ : (0 : ℝ) < 2 ^ n₁ := by positivity
  have hVbad : (#{v : Fin n₁ → Bool | ones v ≤ 4} : ℝ) ≤ g / 4 * 2 ^ n₁ := by
    have hc : (#{v : Fin n₁ → Bool | ones v ≤ 4} : ℝ) ≤ 5 * ((n₁ : ℝ) + 1) ^ 4 := by
      exact_mod_cast card_ones_le n₁
    have hn : ((n₁ : ℝ) + 1) ^ 4 ≤ 16 * (n₁ : ℝ) ^ 4 := by
      have : (n₁ : ℝ) + 1 ≤ 2 * n₁ := by
        have : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁1
        linarith
      calc ((n₁ : ℝ) + 1) ^ 4 ≤ (2 * n₁) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * (n₁ : ℝ) ^ 4 := by ring
    rw [div_lt_iff₀ h2n₁] at hn₁
    linarith only [hc, hn, hn₁]
  set Vg : Finset (Fin n₁ → Bool) := {v | 5 ≤ ones v}
  have hVg : (1 - g / 4) * 2 ^ n₁ ≤ (#Vg : ℝ) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n₁ → Bool)))
      (fun v => ones v ≤ 4)
    have hnot : ({v | ¬ ones v ≤ 4} : Finset (Fin n₁ → Bool)) = Vg := by
      ext v; simp [Vg]; omega
    rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
    have : (#{v : Fin n₁ → Bool | ones v ≤ 4} : ℝ) + #Vg = 2 ^ n₁ := by exact_mod_cast hsplit
    linarith only [this, hVbad]
  -- stage A: the length `2 m` of the polarization stage
  have hpow : Tendsto (fun m : ℕ => ρ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have h8lt : 8 * ρ ^ 32 < 1 := by
    rw [show ρ ^ 32 = (ρ ^ 2) ^ 16 by ring, hρ2]; norm_num
  have h8 : Tendsto (fun m : ℕ => (8 * ρ ^ 32) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h8lt
  have ha := (hpow.const_mul √2).eventually
    (gt_mem_nhds (by linarith only [hg0] : (√2 * 0 : ℝ) < g / 4))
  have hb := (hpow.const_mul (2 ^ n₁)).eventually (gt_mem_nhds (by simp : (2 ^ n₁ * 0 : ℝ) < 1))
  have hd := h8.eventually (gt_mem_nhds hη)
  have he := hpow.eventually (gt_mem_nhds hδ0)
  obtain ⟨m, ham, hbm, hcm, hdm, hem⟩ :=
    (ha.and (hb.and ((eventually_ge_atTop n₁).and (hd.and he)))).exists
  have hρm0 : 0 < ρ ^ m := by positivity
  have hρm1 : ρ ^ m ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  set τ : ℝ := ρ ^ (2 * m)
  have hτ : τ = ρ ^ m * ρ ^ m := by simp only [τ, ← pow_add, two_mul]
  have hτ0 : 0 < τ := by positivity
  have hτδ : τ ≤ δ := by
    rw [hτ]; linarith only [hem, mul_le_mul_of_nonneg_left hρm1 hρm0.le]
  have hsqτ : √τ = ρ ^ m := by
    rw [hτ, ← sq, Real.sqrt_sq hρm0.le]
  set U : Finset (Fin (2 * m) → Bool) := {u | Z ε (2 * m) u ≤ τ}
  have hU : (R + g / 2) * 2 ^ (2 * m) ≤ (#U : ℝ) := by
    have hA := card_lt_Z_le h0 h1 hτ0 hτδ hδh (2 * m)
    rw [hsqτ, hs3, mul_pow, pow_mul ρ 2 m] at hA
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2 * m) → Bool))) (fun u => Z ε (2 * m) u ≤ τ)
    have hnot : ({u | ¬ Z ε (2 * m) u ≤ τ} : Finset (Fin (2 * m) → Bool)) =
        ({u | τ < Z ε (2 * m) u} : Finset _) := by
      ext u; simp
    rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
    have hs : (#U : ℝ) + #{u : Fin (2 * m) → Bool | τ < Z ε (2 * m) u} = 2 ^ (2 * m) := by
      exact_mod_cast hsplit
    have h22 : (0 : ℝ) < 2 ^ (2 * m) := by positivity
    have hterm : (2 : ℝ) ^ (2 * m) * (ρ ^ 2) ^ m * √2 / ρ ^ m = 2 ^ (2 * m) * (√2 * ρ ^ m) := by
      rw [← pow_mul, mul_comm 2 m, pow_mul]
      field_simp
      ring
    rw [hterm, mul_div_assoc] at hA
    have h1' := mul_le_mul_of_nonneg_left hεδ h22.le
    have h2' := mul_le_mul_of_nonneg_left ham.le h22.le
    have hg' : (2 : ℝ) ^ (2 * m) * g = 2 ^ (2 * m) * (1 - ε - R) := by rw [hg]
    linarith only [hA, hs, h1', h2', hg']
  -- the good set
  refine ⟨2 * m + n₁, (Vg ×ˢ U).image fun p => combine p.1 p.2, ?_, ?_⟩
  · have hinj : Set.InjOn (fun p : (Fin n₁ → Bool) × (Fin (2 * m) → Bool) => combine p.1 p.2)
        (Vg ×ˢ U : Finset _) := by
      rintro ⟨v, u⟩ _ ⟨v', u'⟩ _ h
      simp only at h
      have h1 := congrArg first h
      have h2 := congrArg last h
      rw [first_combine, first_combine] at h1
      rw [last_combine, last_combine] at h2
      rw [h1, h2]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.cast_mul, pow_add]
    have hR1 : R ≤ 1 := by linarith only [hR, h0]
    have hfac : R ≤ (1 - g / 4) * (R + g / 2) := by
      linarith only [hg0, mul_le_mul_of_nonneg_left hR1 hg0.le,
        mul_le_mul_of_nonneg_left hg1 hg0.le]
    calc R * (2 ^ (2 * m) * 2 ^ n₁) ≤ (1 - g / 4) * (R + g / 2) * (2 ^ (2 * m) * 2 ^ n₁) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ((1 - g / 4) * 2 ^ n₁) * ((R + g / 2) * 2 ^ (2 * m)) := by ring
      _ ≤ #Vg * #U := mul_le_mul hVg hU (mul_nonneg (by linarith only [hR0, hg0]) (by positivity))
          (Nat.cast_nonneg _)
  · have hinj : Set.InjOn (fun p : (Fin n₁ → Bool) × (Fin (2 * m) → Bool) => combine p.1 p.2)
        (Vg ×ˢ U : Finset _) := by
      rintro ⟨v, u⟩ _ ⟨v', u'⟩ _ h
      simp only at h
      have h1 := congrArg first h
      have h2 := congrArg last h
      rw [first_combine, first_combine] at h1
      rw [last_combine, last_combine] at h2
      rw [h1, h2]
    rw [Finset.sum_image hinj]
    set B : ℝ := 2 ^ n₁ * τ
    have hB0 : 0 ≤ B := by positivity
    have hBρ : B ≤ ρ ^ m := by
      simp only [B, hτ]
      linarith only [mul_le_mul_of_nonneg_right hbm.le hρm0.le]
    have hterm : ∀ p ∈ Vg ×ˢ U, Z ε (2 * m + n₁) (combine p.1 p.2) ≤ (ρ ^ m) ^ 32 := by
      rintro ⟨v, u⟩ hp
      simp only [Finset.mem_product, Vg, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only
      rw [Z_add, first_combine, last_combine]
      have hz := Z_mem h0 h1 (2 * m) u
      refine (Z_le_pow hz.1 hp.2 hz.2 n₁ v).trans ?_
      calc (2 ^ zeros v * τ) ^ 2 ^ ones v ≤ B ^ 2 ^ ones v :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (zeros_le v)) hτ0.le) _
        _ ≤ B ^ 32 := pow_le_pow_of_le_one hB0 (hBρ.trans hρm1)
            (by calc 32 = 2 ^ 5 := by norm_num
                  _ ≤ 2 ^ ones v := Nat.pow_le_pow_right (by norm_num) hp.1)
        _ ≤ (ρ ^ m) ^ 32 := pow_le_pow_left₀ hB0 hBρ 32
    calc ∑ p ∈ Vg ×ˢ U, Z ε (2 * m + n₁) (combine p.1 p.2)
        ≤ ∑ _p ∈ Vg ×ˢ U, (ρ ^ m) ^ 32 := Finset.sum_le_sum hterm
      _ = #(Vg ×ˢ U) * (ρ ^ m) ^ 32 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ (2 * m + n₁) * (ρ ^ m) ^ 32 := by
          gcongr
          calc (#(Vg ×ˢ U) : ℝ) ≤ #(univ : Finset ((Fin n₁ → Bool) × (Fin (2 * m) → Bool))) := by
                exact_mod_cast Finset.card_le_univ _
            _ = 2 ^ (2 * m + n₁) := by
                rw [Finset.card_univ]
                simp [Fintype.card_prod, pow_add, mul_comm]
      _ ≤ 2 ^ (3 * m) * (ρ ^ m) ^ 32 := by
          gcongr
          · norm_num
          · omega
      _ = (8 * ρ ^ 32) ^ m := by
          rw [mul_pow, ← pow_mul ρ m 32, ← pow_mul ρ 32 m, mul_comm m 32, pow_mul (2 : ℝ) 3 m]
          norm_num
      _ ≤ η := hdm.le

end PolarBEC
