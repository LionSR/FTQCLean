/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Basic

/-!
# Quantum protocols that read a classical input through noisy gates

A protocol acts on a quantum register and wants to compute a function of a classical input
`x : ι → α`. It has access to `x` only through gates `G x`, each of which depends on the values
`x i` for `i` in a small set `I`. Everything else, quantum or classical, is free and noiseless, and
the protocol may be adaptive.

A gate is a *noisy read* with parameter `η` if `G x - η G y` is a positive map for all inputs `x`
and `y` (`IsNoisyRead`): with probability `η` the gate `G x` behaves like `G y`. This holds for a
gate followed by depolarizing noise (`FTQCLean.FT.Limits.Overhead.ScrambledGates`).

## The main inequality

Let `B c` be disjoint sets of inputs, and let `y c` be an input that differs from `x` in `B c` only.
A read of `k` inputs sees at most `k` of the sets, so with `ε = η / k` it can be written as
`G x = ε ∑ G (y c) + rest`, where the sum is over the sets it sees. After the whole computation the
state for `x` contains the state for `y c` with weight `ε ^ m`, where `m` is the number of reads
that see `B c`. If the function changes at every `y c`, these parts are nearly disjoint events for
the measurement, and `sum_val_le` bounds the sum of their weights. The proof is an induction on the
protocol for the quadratic function `price` of the weights.

This is the quantum and adaptive form of the argument for classical circuits of
R. Reischuk and B. Schmeltz (FOCS 1991) and of P. Gács and A. Gál (IEEE Trans. Inform. Theory 40,
1994). The consequences are in `FTQCLean.FT.Limits.Overhead.ReadLowerBound`.
-/

open Matrix Finset
open scoped ComplexOrder

namespace NoisyReads

/-- A quantum protocol on a register with basis `n` whose input is `x : ι → α`. -/
inductive Protocol (ι α n : Type*) where
  /-- Measure the effect `E`; accept if it occurs. -/
  | done (E : Matrix n n ℂ) : Protocol ι α n
  /-- Apply the instrument `Φ` and go on according to its outcome. -/
  | free {k : ℕ} (Φ : Fin k → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
      (next : Fin k → Protocol ι α n) : Protocol ι α n
  /-- Apply the gate `G x`, which depends on `x i` for `i ∈ I` only. -/
  | read (I : Finset ι) (G : (ι → α) → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
      (next : Protocol ι α n) : Protocol ι α n

variable {ι α n κ : Type*} [Fintype n] [DecidableEq ι]

/-- A noisy read of the inputs in `I`. -/
structure IsNoisyRead (η : ℝ) (I : Finset ι)
    (G : (ι → α) → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop where
  congr : ∀ x y, (∀ i ∈ I, x i = y i) → G x = G y
  pos : ∀ x, IsPositiveMap (G x)
  trace : ∀ x ρ, (G x ρ).trace = ρ.trace
  dominates : ∀ x y, IsPositiveMap (G x - (η : ℂ) • G y)

namespace Protocol

/-- The value of the protocol on the input `x` and the state `ρ`, for the payoff `E + z` at the end,
if the protocol is stopped with payoff `0` as soon as more than `m` reads have seen `B`. -/
noncomputable def val (z : ℝ) (x : ι → α) (B : Finset ι) :
    Protocol ι α n → ℕ → Matrix n n ℂ → ℝ
  | .done E, _, ρ => (E * ρ).trace.re + z * ρ.trace.re
  | .free Φ next, m, ρ => ∑ c, (next c).val z x B m (Φ c ρ)
  | .read I G next, m, ρ =>
      if Disjoint I B then next.val z x B m (G x ρ)
      else if m = 0 then 0 else next.val z x B (m - 1) (G x ρ)

/-- The probability of acceptance on the input `x`, from the state `ρ`. -/
noncomputable def accept (P : Protocol ι α n) (x : ι → α) (ρ : Matrix n n ℂ) : ℝ :=
  P.val 0 x ∅ 0 ρ

theorem val_add (z : ℝ) (x : ι → α) (B : Finset ι) (P : Protocol ι α n) (m : ℕ)
    (ρ σ : Matrix n n ℂ) : P.val z x B m (ρ + σ) = P.val z x B m ρ + P.val z x B m σ := by
  induction P generalizing m ρ σ with
  | done E => simp only [val, mul_add, trace_add, Complex.add_re]; ring
  | free Φ next ih => simp only [val, map_add, ih, sum_add_distrib]
  | read I G next ih =>
    simp only [val, map_add, ih]
    split_ifs <;> simp

theorem val_smul (z : ℝ) (x : ι → α) (B : Finset ι) (P : Protocol ι α n) (m : ℕ) (r : ℝ)
    (ρ : Matrix n n ℂ) : P.val z x B m ((r : ℂ) • ρ) = r * P.val z x B m ρ := by
  induction P generalizing m ρ with
  | done E =>
    simp only [val, mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
  | free Φ next ih => simp only [val, map_smul, ih, mul_sum]
  | read I G next ih =>
    simp only [val, map_smul, ih]
    split_ifs <;> simp

theorem val_sum (z : ℝ) (x : ι → α) (B : Finset ι) (P : Protocol ι α n) (m : ℕ)
    {ξ : Type*} (s : Finset ξ) (ρ : ξ → Matrix n n ℂ) :
    P.val z x B m (∑ c ∈ s, ρ c) = ∑ c ∈ s, P.val z x B m (ρ c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.val_smul z x B m 0 0
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, val_add, ih]

/-- The final effect lies between `0` and `1`, the free operations are instruments, and every gate
is a noisy read of at most `k` inputs with parameter `η`. -/
def IsValid [DecidableEq n] (η : ℝ) (k : ℕ) : Protocol ι α n → Prop
  | .done E => E.PosSemidef ∧ (1 - E).PosSemidef
  | .free Φ next => (∀ c, IsPositiveMap (Φ c)) ∧ (∀ ρ, ∑ c, (Φ c ρ).trace = ρ.trace) ∧
      ∀ c, (next c).IsValid η k
  | .read I G next => IsNoisyRead η I G ∧ #I ≤ k ∧ next.IsValid η k

end Protocol

/-- The price of the weights `u` with budgets `m`. -/
noncomputable def price [Fintype κ] (ε : ℝ) (u : κ → ℝ) (m : κ → ℕ) : ℝ :=
  ∑ c, u c ^ 2 * (ε⁻¹ ^ m c - 1) + (∑ c, u c) ^ 2

theorem card_filter_not_disjoint_le [Fintype κ] {B : κ → Finset ι}
    (hB : Pairwise fun c d => Disjoint (B c) (B d)) (I : Finset ι) :
    #(univ.filter fun c => ¬ Disjoint I (B c)) ≤ #I := by
  classical
  calc #(univ.filter fun c => ¬ Disjoint I (B c))
      = ∑ c ∈ univ.filter (fun c => ¬ Disjoint I (B c)), 1 := by simp
    _ ≤ ∑ c ∈ univ.filter (fun c => ¬ Disjoint I (B c)), #(I ∩ B c) := sum_le_sum fun c hc =>
        card_pos.2 (not_disjoint_iff_nonempty_inter.1 (mem_filter.1 hc).2)
    _ = #((univ.filter fun c => ¬ Disjoint I (B c)).biUnion fun c => I ∩ B c) :=
        (card_biUnion fun c _ d _ hcd =>
          (hB hcd).mono inter_subset_right inter_subset_right).symm
    _ ≤ #I := card_le_card (biUnion_subset.2 fun c _ => inter_subset_left)

section Core

variable [Fintype κ]

/-- The step of the induction for one read: `H` are the alternatives that the read can see. -/
theorem price_split [DecidableEq κ] {ε : ℝ} (hε : 0 < ε) (H : Finset κ) {u : κ → ℝ}
    (hu : ∀ c, 0 ≤ u c) (m : κ → ℕ) (hm : ∀ c ∈ H, m c ≠ 0) :
    (1 - ε * #H) * price ε (fun c => if c ∈ H then 0 else u c) m +
      ∑ d ∈ H, ε * price ε (fun c => if c ∈ H then (if c = d then ε⁻¹ * u d else 0) else u c)
        (fun c => if c = d then m c - 1 else m c) ≤ price ε u m := by
  set a := ∑ c ∈ univ.filter (· ∉ H), u c ^ 2 * (ε⁻¹ ^ m c - 1) with ha
  set b := ∑ c ∈ univ.filter (· ∉ H), u c with hb
  have hsplit : ∀ f : κ → ℝ, ∑ c, f c = ∑ c ∈ H, f c + ∑ c ∈ univ.filter (· ∉ H), f c := by
    intro f
    rw [← sum_filter_add_sum_filter_not univ (· ∈ H)]
    simp
  have h0 : price ε (fun c => if c ∈ H then 0 else u c) m = a + b ^ 2 := by
    unfold price
    rw [hsplit, hsplit fun c => if c ∈ H then 0 else u c]
    rw [sum_eq_zero (s := H) fun c hc => by simp [hc],
      sum_eq_zero (s := H) fun c hc => by simp [hc], zero_add, zero_add, ha, hb]
    congr 1
    · exact sum_congr rfl fun c hc => by simp [(mem_filter.1 hc).2]
    · congr 1
      exact sum_congr rfl fun c hc => by simp [(mem_filter.1 hc).2]
  have h1 : ∀ d ∈ H, price ε (fun c => if c ∈ H then (if c = d then ε⁻¹ * u d else 0) else u c)
      (fun c => if c = d then m c - 1 else m c) =
      a + (ε⁻¹ * u d) ^ 2 * (ε⁻¹ ^ (m d - 1) - 1) + (b + ε⁻¹ * u d) ^ 2 := by
    intro d hd
    unfold price
    rw [hsplit, hsplit fun c => if c ∈ H then (if c = d then ε⁻¹ * u d else 0) else u c]
    rw [sum_eq_single_of_mem d hd fun c hc hcd => by simp [hc, hcd],
      sum_eq_single_of_mem (s := H) d hd fun c hc hcd => by simp [hc, hcd]]
    have e1 : ∑ c ∈ univ.filter (· ∉ H), (if c ∈ H then (if c = d then ε⁻¹ * u d else 0)
        else u c) ^ 2 * (ε⁻¹ ^ (if c = d then m c - 1 else m c) - 1) = a := by
      refine sum_congr rfl fun c hc => ?_
      have hc' := (mem_filter.1 hc).2
      have hcd : c ≠ d := fun h => hc' (h ▸ hd)
      simp [hc', hcd]
    have e2 : ∑ c ∈ univ.filter (· ∉ H), (if c ∈ H then (if c = d then ε⁻¹ * u d else 0)
        else u c) = b :=
      sum_congr rfl fun c hc => by simp [(mem_filter.1 hc).2]
    rw [e1, e2]
    simp only [hd, ite_true]
    ring
  rw [h0, sum_congr rfl fun d hd => by rw [h1 d hd]]
  have h2 : ∀ d ∈ H, ε * (a + (ε⁻¹ * u d) ^ 2 * (ε⁻¹ ^ (m d - 1) - 1) + (b + ε⁻¹ * u d) ^ 2) =
      ε * (a + b ^ 2) + (u d ^ 2 * ε⁻¹ ^ m d + 2 * b * u d) := by
    intro d hd
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (hm d hd)
    rw [hj, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
    linear_combination (ε⁻¹ * u d ^ 2 * ε⁻¹ ^ j + 2 * b * u d) * mul_inv_cancel₀ hε.ne'
  rw [sum_congr rfl h2, sum_add_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum]
  have h3 : price ε u m = (∑ c ∈ H, u c ^ 2 * (ε⁻¹ ^ m c - 1) + a) + (∑ c ∈ H, u c + b) ^ 2 := by
    unfold price
    rw [hsplit, hsplit u]
  have h4 : ∑ c ∈ H, u c ^ 2 ≤ (∑ c ∈ H, u c) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun c _ => hu c
  rw [h3]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  nlinarith [h4]

theorem price_mono {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {u v : κ → ℝ} (hu : ∀ c, 0 ≤ u c)
    (huv : ∀ c, u c ≤ v c) (m : κ → ℕ) : price ε u m ≤ price ε v m := by
  unfold price
  refine add_le_add (sum_le_sum fun c _ => ?_)
    (pow_le_pow_left₀ (sum_nonneg fun c _ => hu c) (sum_le_sum fun c _ => huv c) 2)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu c) (huv c) 2)
    (sub_nonneg.2 (one_le_pow₀ (one_le_inv_iff₀.2 ⟨hε, hε1⟩)))

/-- **The main inequality.** -/
theorem sum_val_le [DecidableEq n] {η ε θ : ℝ} {k : ℕ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : k * ε ≤ η)
    (hθ : 0 < θ) {x : ι → α} {y : κ → ι → α} {B : κ → Finset ι}
    (hy : ∀ c, ∀ i ∉ B c, y c i = x i) (hB : Pairwise fun c d => Disjoint (B c) (B d))
    {P : Protocol ι α n} (hP : P.IsValid η k) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    {u : κ → ℝ} (hu : ∀ c, 0 ≤ u c) (m : κ → ℕ) :
    ∑ c, u c * P.val (2 * θ - 1 / 2) (y c) (B c) (m c) ρ ≤
      P.accept x ρ + (θ * price ε u m + (θ + 1 / (16 * θ) - 1 / 2)) * ρ.trace.re := by
  classical
  induction P generalizing ρ u m with
  | done E =>
    obtain ⟨h1, h2⟩ := hP
    have ht : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.1 hρ.trace_nonneg).1
    have he : 0 ≤ (E * ρ).trace.re :=
      (Complex.nonneg_iff.1 (Matrix.PosSemidef.trace_mul_nonneg h1 hρ)).1
    have he' : (E * ρ).trace.re ≤ ρ.trace.re := by
      have := (Complex.nonneg_iff.1 (Matrix.PosSemidef.trace_mul_nonneg h2 hρ)).1
      rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at this
      linarith
    simp only [Protocol.accept, Protocol.val, zero_mul, add_zero]
    rw [← sum_mul]
    have hp : (∑ c, u c) ^ 2 ≤ price ε u m := by
      unfold price
      refine le_add_of_nonneg_left (sum_nonneg fun c _ => mul_nonneg (sq_nonneg _) ?_)
      exact sub_nonneg.2 (one_le_pow₀ (one_le_inv_iff₀.2 ⟨hε, hε1⟩))
    set U := ∑ c, u c
    set e := (E * ρ).trace.re
    set t := ρ.trace.re
    have h3 : (U - 1) * (e - t / 2) ≤ (θ * (U - 1) ^ 2 + 1 / (16 * θ)) * t := by
      have h4 : |U - 1| / 2 ≤ θ * (U - 1) ^ 2 + 1 / (16 * θ) := by
        rw [← sq_abs (U - 1)]
        have : θ * |U - 1| ^ 2 + 1 / (16 * θ) - |U - 1| / 2 =
            (4 * θ * |U - 1| - 1) ^ 2 / (16 * θ) := by
          field_simp
          ring
        have h5 : 0 ≤ (4 * θ * |U - 1| - 1) ^ 2 / (16 * θ) := by positivity
        linarith
      calc (U - 1) * (e - t / 2) ≤ |U - 1| * |e - t / 2| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ |U - 1| * (t / 2) := by
            refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
        _ = |U - 1| / 2 * t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 ht
    have h6 : θ * U ^ 2 * t ≤ θ * price ε u m * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hθ.le) ht
    nlinarith [h3, h6]
  | @free j Φ next ih =>
    obtain ⟨h1, h2, h3⟩ := hP
    simp only [Protocol.accept, Protocol.val, mul_sum]
    rw [sum_comm]
    have h4 : ρ.trace.re = ∑ c, (Φ c ρ).trace.re := by rw [← h2 ρ, Complex.re_sum]
    rw [h4, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun c _ => ih c (h3 c) (h1 c ρ hρ) hu m
  | read I G next ih =>
    obtain ⟨hG, hI, hN⟩ := hP
    set z := 2 * θ - 1 / 2
    set H := univ.filter fun c => ¬ Disjoint I (B c) ∧ m c ≠ 0 with hH
    set u' : κ → ℝ := fun c => if ¬ Disjoint I (B c) ∧ m c = 0 then 0 else u c with hu'
    have hu'0 : ∀ c, 0 ≤ u' c := fun c => by
      simp only [hu']; split_ifs <;> [exact le_rfl; exact hu c]
    have hu'u : ∀ c, u' c ≤ u c := fun c => by
      simp only [hu']; split_ifs <;> [exact hu c; exact le_rfl]
    have hcard : (#H : ℝ) ≤ k := by
      refine Nat.cast_le.2 (((card_le_card ?_).trans (card_filter_not_disjoint_le hB I)).trans hI)
      exact fun c hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩
    have hHη : ε * #H ≤ η := by nlinarith
    -- the part of the state that no alternative explains
    set ρ₀ := G x ρ - ∑ d ∈ H, (ε : ℂ) • G (y d) ρ with hρ₀
    have hρ₀pos : ρ₀.PosSemidef := by
      by_cases hη0 : η = 0
      · have : H = ∅ := by
          rw [hη0] at hHη
          have : (#H : ℝ) ≤ 0 := by by_contra h; nlinarith [not_le.1 h]
          exact card_eq_zero.1 (by exact_mod_cast le_antisymm this (Nat.cast_nonneg _))
        rw [hρ₀, this, sum_empty, sub_zero]
        exact hG.pos x ρ hρ
      have hη' : 0 < η := lt_of_le_of_ne ((by positivity : (0 : ℝ) ≤ ε * #H).trans hHη)
        (Ne.symm hη0)
      have e : ρ₀ = ((1 - ε * #H / η : ℝ) : ℂ) • G x ρ +
          ∑ d ∈ H, ((ε / η : ℝ) : ℂ) • (G x - (η : ℂ) • G (y d)) ρ := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, sum_sub_distrib,
          smul_smul, sum_const, hρ₀]
        have h1 : ((ε / η : ℝ) : ℂ) * (η : ℂ) = ε := by
          rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hη0]
        rw [h1, ← add_sub_assoc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
        congr 1
        rw [show ((1 - ε * #H / η : ℝ) : ℂ) + (#H : ℂ) * ((ε / η : ℝ) : ℂ) = 1 by
          push_cast; ring, one_smul]
      rw [e]
      refine ((hG.pos x ρ hρ).smul ?_).add (posSemidef_sum _ fun d _ =>
        (hG.dominates x (y d) ρ hρ).smul ?_)
      · exact_mod_cast sub_nonneg.2 ((div_le_one hη').2 hHη)
      · exact_mod_cast (div_pos hε hη').le
    have hρd : ∀ d, ((ε : ℂ) • G (y d) ρ).PosSemidef := fun d =>
      (hG.pos (y d) ρ hρ).smul (by exact_mod_cast hε.le)
    have hsum : G x ρ = ρ₀ + ∑ d ∈ H, (ε : ℂ) • G (y d) ρ := by rw [hρ₀, sub_add_cancel]
    have htd : ∀ d, ((ε : ℂ) • G (y d) ρ).trace.re = ε * ρ.trace.re := fun d => by
      rw [trace_smul, hG.trace, smul_eq_mul, Complex.re_ofReal_mul]
    have ht₀ : ρ₀.trace.re = (1 - ε * #H) * ρ.trace.re := by
      have := congrArg (fun σ => σ.trace.re) hsum
      simp only [hG.trace, trace_add, trace_sum, Complex.add_re, Complex.re_sum, htd, sum_const,
        nsmul_eq_mul] at this
      linarith
    have ht : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.1 hρ.trace_nonneg).1
    -- the induction hypotheses
    have i0 := ih hN hρ₀pos (u := fun c => if c ∈ H then 0 else u' c)
      (fun c => by split_ifs <;> [exact le_rfl; exact hu'0 c]) m
    have i1 := fun d => (ih hN (hρd d)
      (u := fun c => if c ∈ H then (if c = d then ε⁻¹ * u' d else 0) else u' c)
      (fun c => by
        split_ifs <;> [exact mul_nonneg (inv_nonneg.2 hε.le) (hu'0 d); exact le_rfl; exact hu'0 c])
      (fun c => if c = d then m c - 1 else m c)).trans_eq (by rw [htd d])
    have hL : ∑ c, u c * (Protocol.read I G next).val z (y c) (B c) (m c) ρ =
        ∑ c, (if c ∈ H then 0 else u' c) * next.val z (y c) (B c) (m c) ρ₀ +
        ∑ d ∈ H, ∑ c, (if c ∈ H then (if c = d then ε⁻¹ * u' d else 0) else u' c) *
          next.val z (y c) (B c) (if c = d then m c - 1 else m c) ((ε : ℂ) • G (y d) ρ) := by
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c ∈ H
      · obtain ⟨h1, h2⟩ := (mem_filter.1 hc).2
        rw [sum_eq_single_of_mem c hc fun d _ hdc => by simp [hc, Ne.symm hdc]]
        simp only [hc, ite_true, zero_mul, zero_add, Protocol.val, h1, ite_false, h2,
          Protocol.val_smul, hu', and_false]
        field_simp
      · have h3 : ∀ d ∈ H, c ≠ d := fun d hd h => hc (h ▸ hd)
        rw [sum_congr rfl fun d hd => by rw [ite_eq_right hc, ite_eq_right (h3 d hd)]]
        rw [ite_eq_right hc, ← mul_sum, ← mul_add, ← Protocol.val_sum, ← Protocol.val_add, ← hsum]
        by_cases h1 : Disjoint I (B c)
        · have h4 : G (y c) = G x := hG.congr _ _ fun i hi =>
            hy c i (disjoint_left.1 h1 hi)
          simp [Protocol.val, h1, hu', h4]
        · have h2 : m c = 0 := by
            by_contra h2
            exact hc (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
          simp [Protocol.val, h1, hu', h2]
    have hA : (Protocol.read I G next).accept x ρ =
        next.accept x ρ₀ + ∑ d ∈ H, next.accept x ((ε : ℂ) • G (y d) ρ) := by
      unfold Protocol.accept
      rw [← Protocol.val_sum, ← Protocol.val_add, ← hsum]
      simp [Protocol.val]
    have hp := price_split hε H hu'0 m fun c hc => (mem_filter.1 hc).2.2
    have hp' := price_mono hε hε1 hu'0 hu'u m
    rw [hL, hA]
    refine (add_le_add i0 (sum_le_sum fun d _ => i1 d)).trans ?_
    rw [sum_add_distrib, ht₀]
    set K := θ + 1 / (16 * θ) - 1 / 2
    set p₀ := price ε (fun c => if c ∈ H then 0 else u' c) m
    have e1 : ∀ q : κ → ℝ, ∑ d ∈ H, (θ * q d + K) * (ε * ρ.trace.re) =
        (θ * ∑ d ∈ H, ε * q d + ε * #H * K) * ρ.trace.re := fun q => by
      rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
      ring
    rw [e1]
    have e2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hp.trans hp') hθ.le) ht
    nlinarith [e2]

end Core

end NoisyReads
