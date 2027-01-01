/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterChannels

/-!
# Codes with local checks in a space of polynomial growth

* `growth_of_ball`: if every ball of radius `r` has at most `c (r + 1) ^ D` points, clusters can be
  counted, with explicit constants.
* `threshold c D`: the explicit threshold `exp (-(36 D + 73)) / (8 c)`.
* `traceDistance_corrected_le_of_ball`: **independent general channels below the threshold are
  corrected by a minimum-weight decoder**, for every stabilizer code with local checks. Theorem 19
  of Z. Han et al., arXiv:2609.20537, is stronger; see `ClusterChannels.lean`.
-/

open Finset Matrix ClusterBound ClusterCount ClusterDensity ClusterDecoding ClusterChannels

namespace ClusterGrowth

variable {V : Type} [Fintype V]

/-- The gap is at most an exponential of the root of the size. -/
theorem gap_add_one_le (s : ℕ) : (gap s : ℝ) + 1 ≤ Real.exp (9 * √s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [gap, radius]
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ht : 1 ≤ √(s : ℝ) := Real.one_le_sqrt.2 hs1
  have h1 : Nat.log 2 s + 1 ≤ s := Nat.succ_le_of_lt (Nat.log_lt_self 2 hs.ne')
  have h2 : gap s ≤ 15 * s ^ 3 := by
    unfold gap radius
    have := Nat.pow_le_pow_left h1 2
    calc 3 * (5 * (s * (Nat.log 2 s + 1) ^ 2)) ≤ 3 * (5 * (s * s ^ 2)) := by gcongr
      _ = _ := by ring
  have h3 : (gap s : ℝ) + 1 ≤ 16 * (s : ℝ) ^ 3 := by
    have h4 : (gap s : ℝ) ≤ 15 * (s : ℝ) ^ 3 := by exact_mod_cast h2
    have h5 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
    linarith
  have h6 : (s : ℝ) ^ 3 = √(s : ℝ) ^ 6 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  have h7 : √(s : ℝ) ≤ Real.exp √(s : ℝ) := by linarith [Real.add_one_le_exp √(s : ℝ)]
  have h8 : (16 : ℝ) ≤ Real.exp (3 * √(s : ℝ)) := by
    have h9 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    calc (16 : ℝ) ≤ (7 / 6) ^ 18 := by norm_num
      _ ≤ Real.exp (1 / 6) ^ 18 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  calc (gap s : ℝ) + 1 ≤ 16 * √(s : ℝ) ^ 6 := h6 ▸ h3
    _ ≤ Real.exp (3 * √(s : ℝ)) * Real.exp √(s : ℝ) ^ 6 := by gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

theorem sum_inv_sq_le (n : ℕ) : ∑ r ∈ range n, 1 / ((r : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases n with _ | n
  · simp
  · have h : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [sum_inv_sq_succ_le n]

/-- **Polynomial growth is enough to count clusters**, for every distance `g` of clusters that is at
most an exponential of the root of the size, for example a polynomial. -/
theorem growth_of_ball_of_le {δ : V → V → ℕ} (hδ : ∀ x y, δ x y = δ y x) {c D : ℕ}
    (hball : ∀ x r, #{y | δ x y ≤ r} ≤ c * (r + 1) ^ D) {g : ℕ → ℕ} (hmono : Monotone g) {a : ℕ}
    (hg : ∀ s, (g s : ℝ) + 1 ≤ Real.exp (a * √s)) :
    Growth δ g (fun x y => (((δ x y : ℝ) + 1) ^ (D + 2))⁻¹) (2 * c) (2 * a * (D + 2)) where
  symm := hδ
  mono := hmono
  weight_symm x y := by rw [hδ]
  nonneg x y := by positivity
  M_nonneg := by positivity
  sum_le x := by
    classical
    obtain ⟨n, hn⟩ : ∃ n, ∀ y, δ x y ∈ range n :=
      ⟨univ.sup (δ x) + 1, fun y => mem_range.2 (Nat.lt_succ_of_le (le_sup (mem_univ y)))⟩
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range n) (g := δ x) fun y _ => hn y]
    calc _ ≤ ∑ r ∈ range n, (c : ℝ) * ((1 : ℝ) / ((r : ℝ) + 1) ^ 2) := by
          refine sum_le_sum fun r _ => ?_
          have h1 : ∀ y ∈ univ.filter fun y => δ x y = r,
              (((δ x y : ℝ) + 1) ^ (D + 2))⁻¹ = (((r : ℝ) + 1) ^ (D + 2))⁻¹ := fun y hy => by
            rw [(mem_filter.1 hy).2]
          rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
          have h2 : (#(univ.filter fun y => δ x y = r) : ℝ) ≤ c * ((r : ℝ) + 1) ^ D := by
            have h3 : #(univ.filter fun y => δ x y = r) ≤ c * (r + 1) ^ D :=
              (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.le⟩).trans
                (hball x r)
            exact_mod_cast h3
          calc _ ≤ (c * ((r : ℝ) + 1) ^ D) * (((r : ℝ) + 1) ^ (D + 2))⁻¹ := by gcongr
            _ = _ := by
              have h4 : (r : ℝ) + 1 ≠ 0 := by positivity
              rw [pow_add]; field_simp
      _ = (c : ℝ) * ∑ r ∈ range n, (1 : ℝ) / ((r : ℝ) + 1) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ (c : ℝ) * 2 := by gcongr; exact sum_inv_sq_le n
      _ = _ := mul_comm _ _
  le_weight s x y h := by
    have h1 : (δ x y : ℝ) + 1 ≤ Real.exp (a * √s) :=
      le_trans (by have : (δ x y : ℝ) ≤ g s := by exact_mod_cast h
                   linarith) (hg s)
    have h2 : ((δ x y : ℝ) + 1) ^ (D + 2) ≤ Real.exp (2 * a * (D + 2) * √s / 2) := by
      refine (pow_le_pow_left₀ (by positivity) h1 _).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) h2

/-- The clusters of `ClusterDensity.lean` can be counted. -/
theorem growth_of_ball {δ : V → V → ℕ} (hδ : ∀ x y, δ x y = δ y x) {c D : ℕ}
    (hball : ∀ x r, #{y | δ x y ≤ r} ≤ c * (r + 1) ^ D) :
    Growth δ gap (fun x y => (((δ x y : ℝ) + 1) ^ (D + 2))⁻¹) (2 * c) (18 * (D + 2)) := by
  have h := growth_of_ball_of_le hδ hball gap_mono (a := 9) fun s => by
    exact_mod_cast gap_add_one_le s
  convert h using 1
  norm_num

/-- The threshold for balls of radius `r` with at most `c (r + 1) ^ D` points. -/
noncomputable def threshold (c D : ℕ) : ℝ := Real.exp (-(36 * D + 73)) / (8 * c)

theorem threshold_pos {c D : ℕ} (hc : 0 < c) : 0 < threshold c D := by
  unfold threshold; positivity

/-- **Independent general channels below an explicit threshold are corrected by a minimum-weight
decoder.** `S` is a stabilizer code on `n` qubits with any number of encoded qubits. For a distance
`δ` of the qubits, whose balls of radius `r` have at most `c (r + 1) ^ D` points, any two qubits of
a check are at distance at most `1`. The code has distance at least `5 m (log₂ m + 1)²`. If every
qubit has an arbitrary channel, whose distance to the identity is at most `p ≤ threshold c D`, the
checks are measured without errors and a correction of minimum weight is applied, the state has
trace distance at most `2 (exp (n (p / threshold c D) ^ (m + 1)) - 1)` to the encoded input, which
may be entangled with a reference system. -/
theorem traceDistance_corrected_le_of_ball {ι κ J A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype J] [Nonempty J] [Fintype A] [DecidableEq A]
    {S : StabCode ι} {M : κ → Pauli ι} (hM : S.IsGeneratedBy M) {δ : ι → ι → ℕ}
    (hδ : IsLocal δ M) {c D : ℕ} (hc : 0 < c) (hball : ∀ x r, #{y | δ x y ≤ r} ≤ c * (r + 1) ^ D)
    {m : ℕ} (hd : S.DistGE (radius m)) {C : (κ → F2) → Symp ι F2} (hC : IsMinWeight M C)
    {p : ℝ} (hpp : p ≤ threshold c D) {K : ι → J → Matrix F2 F2 ℂ} (hK : ∀ i, IsKrausFamily (K i))
    (hKp : ∀ i, distToId (K i) ≤ p) (hp : 0 ≤ p) {ψ : (ι → F2) × A → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ∀ a, (fun x => ψ (x, a)) ∈ S.codeSpace) :
    traceDistance (vecMulVec ψ (star ψ)) (corrected M C K ψ) ≤
      2 * (Real.exp (Fintype.card ι * (p / threshold c D) ^ (m + 1)) - 1) := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  refine traceDistance_corrected_le hM hδ hd hC (growth_of_ball hδ.symm hball) (by linarith)
    (threshold_pos hc) hpp (le_of_eq ?_) le_rfl hK hKp hψ1 hψ hp
  have h1 : Real.exp (-(36 * D + 73)) * Real.exp (1 + 2 * (18 * (D + 2))) = 1 := by
    rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
  have h2 : (8 * c : ℝ) ≠ 0 := by positivity
  have h3 : ∀ e x : ℝ, 4 * (2 * c) * (e / (8 * c) * x) = e * x := fun e x => by
    rw [show 4 * (2 * c) * (e / (8 * c) * x) = e * x * (8 * c / (8 * c)) by ring, div_self h2,
      mul_one]
  exact (h3 _ _).trans h1

end ClusterGrowth
