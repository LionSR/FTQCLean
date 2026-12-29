/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SharpExponent
import FTQCLean.Stabilizer.QuantumTannerSingleShotStochastic

/-!
# Peierls counting with several physical fault locations per vertex

A vertex represents a small circuit gadget with up to `k` fault locations.
A decoding failure will give a connected set of `m` vertices containing at least
`ceil(max(d,m)/2)` actual faulty locations. Several faults can be at the same
vertex, so replacing the gadget by a single binary fault can lose distance.

Count connected vertex sets first. For fixed vertices the number of the required
sets of `f` actual faults is at most `choose(k*m,f) ≤ (2*e*k)^f`, since `m ≤ 2*f`.
Thus the rate condition costs a factor linear in `k`, even for arbitrary local
stochastic noise on the underlying locations. There is no sum over possible
measurement records or over the different operators at a faulty location.

Compare the one-location Peierls argument of Gottesman, arXiv:1310.2984v3,
Theorem 3, and its parity-sensitive summation in `FTQCLean.FT.SharpExponent`.
-/

open Finset

namespace BlockPeierls

variable {I Ω : Type*} [Fintype I] [DecidableEq Ω]

/-- Physical locations used by the gadgets in a set of vertices. -/
def footprint (B : I → Finset Ω) (C : Finset I) := C.biUnion B

omit [Fintype I] in
theorem card_footprint_le {B : I → Finset Ω} {k : ℕ} (hk : ∀ i, #(B i) ≤ k)
    (C : Finset I) : #(footprint B C) ≤ #C * k := by
  calc #(footprint B C)
      ≤ ∑ i ∈ C, #(B i) := card_biUnion_le
    _ ≤ ∑ _ ∈ C, k := sum_le_sum fun i _ => hk i
    _ = #C * k := by simp

/-- Event certificate, expressed using only the faulty locations. -/
def Witness (G : SimpleGraph I) (B : I → Finset Ω) (d : ℕ) (F : Finset Ω) : Prop :=
  ∃ C : Finset I, 1 ≤ #C ∧ G.IsConnectedFinset C ∧
    max d #C ≤ 2 * #(footprint B C ∩ F)

variable (G : SimpleGraph I) [DecidablePred G.IsConnectedFinset]

/-- For each possible connected set, retain just the minimum number of
physical faults needed to witness failure. -/
def bad (B : I → Finset Ω) (d : ℕ) : BadFamily Ω :=
  (G.connectedClustersGE 1).biUnion fun C =>
    (footprint B C).powersetCard ((max d #C + 1) / 2)

theorem witness_iff (B : I → Finset Ω) (d : ℕ) (F : Finset Ω) :
    Witness G B d F ↔ ¬ (bad G B d).Avoiding F := by
  rw [BadFamily.not_avoiding_iff]
  simp only [bad, mem_biUnion, SimpleGraph.mem_connectedClustersGE, mem_powersetCard]
  constructor
  · rintro ⟨C, hc, hconn, h⟩
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq
      (show (max d #C + 1) / 2 ≤ #(footprint B C ∩ F) by omega)
    exact ⟨S, ⟨C, ⟨hc, hconn⟩, hS.trans inter_subset_left, hcard⟩, hS.trans inter_subset_right⟩
  · rintro ⟨S, ⟨C, ⟨hc, hconn⟩, hB, he⟩, hF⟩
    have h := card_le_card (subset_inter hB hF)
    exact ⟨C, hc, hconn, by omega⟩

omit [Fintype I] in
/-- Cluster sizes below the distance can all be charged to size `d` with a
single geometric prefactor. This also applies to non-graph families. -/
private theorem count_max (𝒞 : Finset (Finset I)) (hpos : ∀ C ∈ 𝒞, 1 ≤ #C)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 1 < L)
    (hn : ∀ n, 1 ≤ n → (#(𝒞.filter fun C => #C = n) : ℝ) ≤ M / L * L ^ n)
    (d n : ℕ) (hdn : d ≤ n) :
    (#(𝒞.filter fun C => max d #C = n) : ℝ) ≤ M / (L - 1) * L ^ n := by
  classical
  have hL0 : 0 < L := by linarith
  obtain rfl | hlt := hdn.eq_or_lt
  · clear hdn
    simp only [max_eq_left_iff]
    induction d with
    | zero =>
      have he : (𝒞.filter fun C => #C ≤ 0) = ∅ := by
        ext C
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        exact fun hc => Nat.not_le.mpr (hpos C hc)
      rw [he, card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg hM (by linarith)) (by positivity)
    | succ d ih =>
      have hs : (𝒞.filter fun C => #C ≤ d + 1) ⊆
          (𝒞.filter fun C => #C ≤ d) ∪ (𝒞.filter fun C => #C = d + 1) := by
        intro C hc
        obtain ⟨hc, h⟩ := mem_filter.mp hc
        rcases h.eq_or_lt with he | hl
        · exact mem_union_right _ (mem_filter.mpr ⟨hc, he⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hc, Nat.le_of_lt_succ hl⟩)
      calc (#(𝒞.filter fun C => #C ≤ d + 1) : ℝ)
          ≤ (#(𝒞.filter fun C => #C ≤ d) : ℝ) + #(𝒞.filter fun C => #C = d + 1) := by
            exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
        _ ≤ M / (L - 1) * L ^ d + M / L * L ^ (d + 1) := add_le_add ih (hn _ (by omega))
        _ = M / (L - 1) * L ^ (d + 1) := by
            have hL1 : L - 1 ≠ 0 := by linarith
            field_simp
            ring
  · have hf : (𝒞.filter fun C => max d #C = n) = 𝒞.filter fun C => #C = n := by
      ext C
      simp only [mem_filter, and_congr_right_iff]
      intro
      omega
    rw [hf]
    refine (hn _ (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_left hM (by linarith) (by linarith)

/-- The bound `M/(L-1) * (L^d q^⌈d/2⌉ + L^(d+1) q^⌈(d+1)/2⌉)/(1-L² q)`.
Here `L = e Δ` measures connected-set growth and `q = 2 e k p` accounts for
the number of choices of physical fault locations inside each set. -/
noncomputable def bound (M L q : ℝ) (d : ℕ) : ℝ :=
  M / (L - 1) * ((L ^ d * q ^ ((d + 1) / 2) + L ^ (d + 1) * q ^ ((d + 2) / 2)) /
    (1 - L ^ 2 * q))

omit [Fintype I] in
/-- Summation of the two regimes `#C ≤ d` and `#C > d` with the odd/even
rounding retained. -/
private theorem sum_max (𝒞 : Finset (Finset I)) (hpos : ∀ C ∈ 𝒞, 1 ≤ #C)
    {M L q : ℝ} (hM : 0 ≤ M) (hL : 1 < L) (hq : 0 ≤ q) (hr : L ^ 2 * q < 1)
    (hn : ∀ n, 1 ≤ n → (#(𝒞.filter fun C => #C = n) : ℝ) ≤ M / L * L ^ n)
    (d : ℕ) :
    (∑ C ∈ 𝒞, q ^ ((max d #C + 1) / 2)) ≤ bound M L q d := by
  classical
  let size (C : Finset I) := max d #C
  let n := 𝒞.sup card + 1
  have hsub : 𝒞.image size ⊆ Ico d (d + 2 * n) := by
    intro j hj
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hj
    have := le_sup (f := card) hC
    unfold size n
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hL' : 0 < L - 1 := by linarith
  have hL0 : 0 < L := by linarith
  calc (∑ C ∈ 𝒞, q ^ ((max d #C + 1) / 2))
      = ∑ j ∈ 𝒞.image size, #(𝒞.filter fun C => size C = j) • (q ^ ((j + 1) / 2)) :=
        sum_comp (fun j => q ^ ((j + 1) / 2)) size
    _ ≤ ∑ j ∈ 𝒞.image size, M / (L - 1) * (L ^ j * q ^ ((j + 1) / 2)) := by
        refine sum_le_sum fun j hj => ?_
        rw [nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (count_max 𝒞 hpos hM hL hn d j (mem_Ico.mp (hsub hj)).1) (by positivity)
    _ ≤ ∑ j ∈ Ico d (d + 2 * n), M / (L - 1) * (L ^ j * q ^ ((j + 1) / 2)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← mul_sum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left
          (BadFamily.sum_pow_mul_pow_half_le d n hL0.le hq hr) (by positivity)

theorem one_lt_growth {Δ : ℕ} (hΔ : 1 ≤ Δ) : 1 < Real.exp 1 * (Δ : ℝ) := by
  have h : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le
    (le_mul_of_one_le_right (Real.exp_pos _).le h)

variable [DecidableRel G.Adj]

/-- **Block Peierls bound.** Local stochastic noise is imposed on the physical
locations. The graph degree is that of the gadgets and the multiplicity `k`
enters only once in the rate condition. -/
theorem enumerator_le {B : I → Finset Ω} {k Δ d : ℕ} {p : ℝ}
    (hk : ∀ i, #(B i) ≤ k) (hΔ : ∀ i, #(G.neighborFinset i) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : 1 ≤ d) (hp : 0 ≤ p)
    (hr : (Real.exp 1 * (Δ : ℝ)) ^ 2 * (2 * Real.exp 1 * k * p) < 1) :
    (bad G B d).enumerator (fun _ => p) ≤
      bound (Fintype.card I) (Real.exp 1 * Δ) (2 * Real.exp 1 * k * p) d := by
  let 𝒞 := G.connectedClustersGE 1
  let f (C : Finset I) := (max d #C + 1) / 2
  calc (bad G B d).enumerator (fun _ => p)
      ≤ ∑ C ∈ 𝒞, BadFamily.enumerator ((footprint B C).powersetCard (f C)) (fun _ => p) :=
        BadFamily.enumerator_biUnion_le 𝒞 (fun C => (footprint B C).powersetCard (f C))
          (fun _ => hp)
    _ ≤ ∑ C ∈ 𝒞, (2 * Real.exp 1 * k * p) ^ f C := by
        refine sum_le_sum fun C _ => ?_
        rw [BadFamily.enumerator, sum_congr rfl fun S hS => by
          rw [prod_const, (mem_powersetCard.mp hS).2], sum_const, card_powersetCard,
          nsmul_eq_mul]
        have hf : 0 < f C := by unfold f; omega
        have hB : (#(footprint B C) : ℝ) ≤ 2 * f C * k := by
          exact_mod_cast (card_footprint_le hk C).trans
            (Nat.mul_le_mul_right k (show #C ≤ 2 * f C by unfold f; omega))
        refine (choose_mul_pow_le_exp _ _ hf hp).trans (pow_le_pow_left₀ (by positivity) ?_ _)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < f C)]
        calc Real.exp 1 * #(footprint B C) * p
            ≤ Real.exp 1 * (2 * f C * k) * p := by gcongr
          _ = 2 * Real.exp 1 * k * p * f C := by ring
    _ ≤ _ := sum_max 𝒞 (fun _ h => (SimpleGraph.mem_connectedClustersGE.mp h).1)
        (by positivity) (one_lt_growth hΔ1) (by positivity) hr
        (fun _ h => G.card_connectedClustersGE_filter_card_le hΔ hΔ1 le_rfl h) d

/-- A convenient exponential form at fixed physical noise strength. -/
theorem bound_le_geometric {M L q : ℝ} {d : ℕ}
    (hM : 0 ≤ M) (hL : 1 < L) (hq : 0 ≤ q) (hr : L ^ 2 * q < 1) :
    bound M L q d ≤ M / (L - 1) * ((L * Real.sqrt q) ^ d / (1 - L * Real.sqrt q)) := by
  have hL0 : 0 < L := by linarith
  have hL' : 0 < L - 1 := by linarith
  have hq1 : q ≤ 1 := le_trans (le_mul_of_one_le_left hq (one_le_pow₀ hL.le)) hr.le
  have he : (L * Real.sqrt q) ^ 2 = L ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq]
  have h1 : L * Real.sqrt q < 1 := by nlinarith
  unfold bound
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs (n : ℕ) : L ^ n * q ^ ((n + 1) / 2) ≤ (L * Real.sqrt q) ^ n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (BadFamily.pow_half_le_sqrt_pow n hq hq1) (by positivity)
  refine (div_le_div_of_nonneg_right (add_le_add (hs d) (hs (d + 1)))
    (sub_pos.mpr hr).le).trans_eq ?_
  rw [← he, pow_succ _ d]
  rw [div_eq_div_iff (by nlinarith : 1 - (L * Real.sqrt q) ^ 2 ≠ 0)
    (sub_ne_zero.mpr h1.ne')]
  ring

end BlockPeierls
