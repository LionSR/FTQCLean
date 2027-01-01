/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.RandomCodes

/-!
# Codes better than the Gilbert–Varshamov rate are not generic

Codes with parameters between the Gilbert–Varshamov bound and the Hamming bound may exist, but they
are not the generic case. This file proves the precise form, the converse of
`FTQCLean.Stabilizer.Bounds.RandomCodes`: if the rate is above the Gilbert–Varshamov rate by a
constant, the probability that a random code has distance more than `d` is exponentially small in
the length.

* **Random linear codes.** With `V = V_q(n, d)` the volume of the Hamming ball, a uniformly random
  `k × n` generator matrix generates an `[n, k, d + 1]` code with probability at most
  `(q - 1) q^n / ((q^k - 1) V)` (`LinearCode.card_generates_mul_le`). If
  `k log q + n H_q(d / n) ≥ n log q + n ε`, this is at most `2 (q - 1) (n + 1) e^{-ε n}`
  (`LinearCode.card_generates_div_le_exp`).
* **Random unstructured codes.** For `K` independent uniformly random words, the probability that
  they are pairwise at distance more than `d` is at most `q^n / ((K choose 2) V)`
  (`ClassicalCode.card_forall_dist_mul_le`). If `K V ≥ q^n x` with `K ≥ 2`, it is at most `2 / x`
  (`ClassicalCode.card_forall_dist_div_le`).

Both follow from a second-moment estimate for pairwise independent events
(`Finset.card_filter_forall_not_mul_le`). In the linear case the events for two messages are
independent when the messages are linearly independent.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 4.5.2, the remark on Figure 4.2.
-/

open Finset Module
open scoped Matrix

namespace Finset

/-- **Second-moment estimate.** Let the events `E c`, `c ∈ T`, on a finite set `Ω` each have
probability `p`, and suppose that `E c` and `E c'` are independent unless `R c c'` holds, which for
every `c` happens for at most `m` of the `c'`. Then the probability that no event occurs is at most
`m / (|T| p)`. Here `F` is any set of outcomes on which no event occurs. -/
theorem card_filter_forall_not_mul_le {Ω τ : Type*} [Fintype Ω] (T : Finset τ) (E : τ → Ω → Prop)
    [∀ c, DecidablePred (E c)] (R : τ → τ → Prop) [DecidableRel R] {p : ℝ} {m : ℕ} (hp : 0 ≤ p)
    (h1 : ∀ c ∈ T, (#{ω | E c ω} : ℝ) = p * Fintype.card Ω)
    (h2 : ∀ c ∈ T, ∀ c' ∈ T, ¬ R c c' →
      (#{ω | E c ω ∧ E c' ω} : ℝ) = p ^ 2 * Fintype.card Ω)
    (hR : ∀ c ∈ T, #{c' ∈ T | R c c'} ≤ m) (F : Finset Ω) (hF : ∀ ω ∈ F, ∀ c ∈ T, ¬ E c ω) :
    (#F : ℝ) * (#T * p) ≤ m * Fintype.card Ω := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  set μ : ℝ := #T * p with hμ
  have hμ0 : 0 ≤ μ := by positivity
  rcases hμ0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  set X : Ω → ℝ := fun ω => ∑ c ∈ T, if E c ω then 1 else 0 with hX
  have hsum1 : ∑ ω, X ω = μ * N := by
    rw [hX, sum_comm]
    calc ∑ c ∈ T, ∑ ω, (if E c ω then (1 : ℝ) else 0) = ∑ c ∈ T, p * N :=
          sum_congr rfl fun c hc => by rw [sum_boole, h1 c hc]
      _ = μ * N := by rw [sum_const, nsmul_eq_mul, hμ, mul_assoc]
  have hsum2 : ∑ ω, X ω ^ 2 ≤ m * μ * N + μ ^ 2 * N := by
    have hsq : ∀ ω, X ω ^ 2 = ∑ c ∈ T, ∑ c' ∈ T, if E c ω ∧ E c' ω then (1 : ℝ) else 0 := by
      intro ω
      rw [sq, hX, sum_mul_sum]
      refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
      rw [ite_and]
      split_ifs <;> simp
    calc ∑ ω, X ω ^ 2 = ∑ c ∈ T, ∑ c' ∈ T, (#{ω | E c ω ∧ E c' ω} : ℝ) := by
          simp_rw [hsq]
          rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun c' _ => sum_boole _ _
      _ ≤ ∑ c ∈ T, ∑ c' ∈ T, ((if R c c' then p * N else 0) + p ^ 2 * N) := by
          refine sum_le_sum fun c hc => sum_le_sum fun c' hc' => ?_
          split_ifs with h
          · have hle : (#{ω | E c ω ∧ E c' ω} : ℝ) ≤ #{ω | E c ω} := by
              refine Nat.cast_le.2 (card_le_card fun ω hω => ?_)
              rw [mem_filter] at hω ⊢
              exact ⟨hω.1, hω.2.1⟩
            rw [h1 c hc] at hle
            have : 0 ≤ p ^ 2 * N := by positivity
            linarith
          · rw [zero_add, h2 c hc c' hc' h]
      _ ≤ ∑ c ∈ T, (m * (p * N) + #T * (p ^ 2 * N)) := by
          refine sum_le_sum fun c hc => ?_
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
          have hm : (#{c' ∈ T | R c c'} : ℝ) ≤ m := by exact_mod_cast hR c hc
          have : 0 ≤ p * N := by positivity
          gcongr
      _ = m * μ * N + μ ^ 2 * N := by rw [sum_const, nsmul_eq_mul, hμ]; ring
  have hvar : ∑ ω, (X ω - μ) ^ 2 ≤ m * μ * N := by
    have : ∑ ω, (X ω - μ) ^ 2 = ∑ ω, X ω ^ 2 - 2 * μ * ∑ ω, X ω + μ ^ 2 * N := by
      rw [mul_sum, ← sum_sub_distrib, hN, ← nsmul_eq_mul', ← card_univ, ← sum_const,
        ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [this, hsum1]
    linarith
  have hzero : (#F : ℝ) * μ ^ 2 ≤ ∑ ω, (X ω - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun ω hω => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => sq_nonneg _)
    have h3 : X ω = 0 := sum_eq_zero fun c hc => ite_eq_right (hF ω hω c hc)
    rw [h3, zero_sub, neg_sq]
  refine le_of_mul_le_mul_right ?_ hpos
  calc (#F : ℝ) * μ * μ = #F * μ ^ 2 := by ring
    _ ≤ m * μ * N := hzero.trans hvar
    _ = m * N * μ := by ring

/-- The preimage of a set under a surjective homomorphism of finite groups has the same density as
the set. -/
theorem card_filter_comp_mul_card {A B : Type*} [AddGroup A] [Fintype A] [AddGroup B] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (P : B → Prop) [DecidablePred P] :
    #{a | P (f a)} * Fintype.card B = #{b | P b} * Fintype.card A := by
  classical
  have hfib : ∀ b, #{a | f a = b} = #{a | f a = 0} := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)
  have h1 : ∀ (Q : B → Prop) [DecidablePred Q],
      #{a | Q (f a)} = #{b | Q b} * #{a | f a = 0} := by
    intro Q _
    rw [card_eq_sum_card_fiberwise (f := f) (t := {b | Q b}) fun a ha => by simpa using ha,
      sum_const_nat]
    intro b hb
    rw [← hfib b, filter_filter]
    congr 1
    ext a
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp] at hb ⊢
    rintro rfl
    exact hb
  have h2 := h1 fun _ => True
  simp only [filter_true, card_univ] at h2
  rw [h1 P, h2]
  ring

end Finset

/-! ### Random linear codes -/

namespace LinearCode

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

omit [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι] in
/-- Two linearly independent messages have independent encodings: every pair of words occurs. -/
theorem exists_vecMul_eq_pair {k : ℕ} {c c' : Fin k → K} (h : LinearIndependent K ![c, c'])
    (x y : ι → K) : ∃ G : Matrix (Fin k) ι K, c ᵥ* G = x ∧ c' ᵥ* G = y := by
  have hs : Function.Surjective (Matrix.of ![c, c']).mulVec := LinearIndependent.mulVec_surjective h
  choose g hg using fun i => hs ![x i, y i]
  refine ⟨Matrix.of fun j i => g i j, funext fun i => ?_, funext fun i => ?_⟩
  · exact congrFun (hg i) 0
  · exact congrFun (hg i) 1

omit [Fintype K] [DecidableEq ι] in
/-- A generator matrix of an `[n, k, d + 1]` code encodes every nonzero message into a word of
weight more than `d`. -/
theorem Generates.lt_hammingNorm {k d : ℕ} {G : Matrix (Fin k) ι K} (h : Generates k d G)
    {c : Fin k → K} (hc : c ≠ 0) : d < hammingNorm (c ᵥ* G) := by
  have hli : LinearIndependent K G.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact h.1.symm
  have h0 : c ᵥ* G ≠ 0 := fun h0 => hc (by
    rw [Fintype.linearIndependent_iff] at hli
    rw [Matrix.vecMul_eq_sum] at h0
    exact funext (hli c h0))
  have h1 := h.2.trans (minDist_le_hammingNorm (ofGenerator G) (vecMul_mem_ofGenerator G c) h0)
  exact_mod_cast h1

open scoped Classical in
/-- **Random linear codes above the Gilbert–Varshamov rate**: the probability that a uniformly
random `k × n` generator matrix generates an `[n, k, d + 1]` code, times
`(q ^ k - 1) V_q(n, d) / q ^ n`, is at most `q - 1`. -/
theorem card_generates_mul_le (k d : ℕ) :
    (#{G : Matrix (Fin k) ι K | Generates k d G} : ℝ) *
        (((Fintype.card K ^ k - 1 : ℕ) : ℝ) *
          (hammingBallCard (Fintype.card K) (Fintype.card ι) d /
            (Fintype.card K : ℝ) ^ Fintype.card ι)) ≤
      ((Fintype.card K - 1 : ℕ) : ℝ) * Fintype.card (Matrix (Fin k) ι K) := by
  set q := Fintype.card K with hq
  set n := Fintype.card ι with hn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hT : #((univ : Finset (Fin k → K)).erase 0) = q ^ k - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin]
  have hball : #{x : ι → K | hammingNorm x ≤ d} = hammingBallCard q n d := by
    have h := card_hammingDist_le (0 : ι → K) d
    simpa only [hammingDist_zero_left] using h
  rw [← hT]
  refine card_filter_forall_not_mul_le (Ω := Matrix (Fin k) ι K) ((univ : Finset _).erase 0)
    (fun c G => hammingNorm (c ᵥ* G) ≤ d) (fun c c' => ∃ a : K, a • c = c')
    (p := hammingBallCard q n d / (q : ℝ) ^ n) (m := q - 1) (by positivity) ?_ ?_ ?_ _
    fun G hG c hc => not_le.2 (Generates.lt_hammingNorm (mem_filter.1 hG).2 (mem_erase.1 hc).1)
  · intro c hc
    have h := card_pow_mul_card_filter_hammingNorm_vecMul_le (ι := ι) (mem_erase.1 hc).1 d
    have h' : (q : ℝ) ^ n * #{G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d} =
        hammingBallCard q n d * Fintype.card (Matrix (Fin k) ι K) := by exact_mod_cast h
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← h', mul_comm]
  · intro c hc c' _ hR
    have hli : LinearIndependent K ![c, c'] :=
      (LinearIndependent.pair_iff' (mem_erase.1 hc).1).2 fun a ha => hR ⟨a, ha⟩
    let f : Matrix (Fin k) ι K →+ (ι → K) × (ι → K) :=
      AddMonoidHom.mk' (fun G => (c ᵥ* G, c' ᵥ* G)) fun G G' => by
        rw [Matrix.vecMul_add, Matrix.vecMul_add, Prod.mk_add_mk]
    have hf : Function.Surjective f := fun x => by
      obtain ⟨G, h1, h2⟩ := exists_vecMul_eq_pair hli x.1 x.2
      exact ⟨G, Prod.ext h1 h2⟩
    have h := card_filter_comp_mul_card f hf fun x => hammingNorm x.1 ≤ d ∧ hammingNorm x.2 ≤ d
    have hprod : #{x : (ι → K) × (ι → K) | hammingNorm x.1 ≤ d ∧ hammingNorm x.2 ≤ d} =
        hammingBallCard q n d ^ 2 := by
      rw [← univ_product_univ, filter_product (fun x => hammingNorm x ≤ d)
        (fun x => hammingNorm x ≤ d), card_product, hball, sq]
    rw [hprod, Fintype.card_prod, Fintype.card_fun, ← hq, ← hn] at h
    have h' : (#{G : Matrix (Fin k) ι K | hammingNorm (c ᵥ* G) ≤ d ∧ hammingNorm (c' ᵥ* G) ≤ d} :
        ℝ) * ((q : ℝ) ^ n * (q : ℝ) ^ n) =
        (hammingBallCard q n d : ℝ) ^ 2 * Fintype.card (Matrix (Fin k) ι K) := by exact_mod_cast h
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity), ← h', sq ((q : ℝ) ^ n)]
  · intro c hc
    have hsub : ({c' ∈ (univ : Finset (Fin k → K)).erase 0 | ∃ a : K, a • c = c'} : Finset _) ⊆
        ((univ : Finset K).erase 0).image (· • c) := by
      intro c' hc'
      obtain ⟨h1, a, ha⟩ := mem_filter.1 hc'
      refine mem_image.2 ⟨a, mem_erase.2 ⟨fun h0 => (mem_erase.1 h1).1 ?_, mem_univ _⟩, ha⟩
      rw [← ha, h0, zero_smul]
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_erase_of_mem (mem_univ _), card_univ]

open scoped Classical in
/-- **Entropy form.** If the rate is above the Gilbert–Varshamov rate by `ε / log q`, that is
`n log q + n ε ≤ k log q + n H_q(d / n)`, the probability that a uniformly random `k × n` generator
matrix generates an `[n, k, d + 1]` code is at most `2 (q - 1) (n + 1) e^{-ε n}`. -/
theorem card_generates_div_le_exp {k d : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hd : d ≤ Fintype.card ι)
    (h : Fintype.card ι * Real.log (Fintype.card K) + Fintype.card ι * ε ≤
      k * Real.log (Fintype.card K) +
        Fintype.card ι * Real.qaryEntropy (Fintype.card K) (d / Fintype.card ι)) :
    (#{G : Matrix (Fin k) ι K | Generates k d G} : ℝ) / Fintype.card (Matrix (Fin k) ι K) ≤
      2 * ((Fintype.card K : ℝ) - 1) * (Fintype.card ι + 1) *
        Real.exp (-(Fintype.card ι * ε)) := by
  have key := card_generates_mul_le (K := K) (ι := ι) k d
  set q := Fintype.card K with hq
  set n := Fintype.card ι with hn
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := by positivity
  have hN : (0 : ℝ) < Fintype.card (Matrix (Fin k) ι K) := by exact_mod_cast Fintype.card_pos
  have hV := exp_qaryEntropy_le_succ_mul_hammingBallCard hq2 hd
  have hqk : (q : ℝ) ^ k ≤ 2 * ((q ^ k - 1 : ℕ) : ℝ) := by
    have h1 : 2 ≤ q ^ k := hq2.trans (Nat.le_self_pow (by omega) q)
    have h2 : q ^ k ≤ 2 * (q ^ k - 1) := by omega
    exact_mod_cast h2
  have hlow : Real.exp (n * ε) ≤ 2 * (n + 1) * (((q ^ k - 1 : ℕ) : ℝ) *
      (hammingBallCard q n d / (q : ℝ) ^ n)) := by
    have h1 : Real.exp (n * ε) ≤
        (q : ℝ) ^ k * Real.exp (n * Real.qaryEntropy q (d / n)) / (q : ℝ) ^ n := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (n * ε) * (q : ℝ) ^ n = Real.exp (n * Real.log q + n * ε) := by
            rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity), mul_comm]
        _ ≤ Real.exp (k * Real.log q + n * Real.qaryEntropy q (d / n)) := Real.exp_le_exp.2 h
        _ = _ := by rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
    calc Real.exp (n * ε)
        ≤ (q : ℝ) ^ k * Real.exp (n * Real.qaryEntropy q (d / n)) / (q : ℝ) ^ n := h1
      _ ≤ (2 * ((q ^ k - 1 : ℕ) : ℝ)) * ((n + 1) * (hammingBallCard q n d : ℝ)) / (q : ℝ) ^ n := by
          gcongr
      _ = _ := by ring
  have hm : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hm] at key
  rw [div_le_iff₀ hN, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀ (Real.exp_pos _)]
  calc (#{G : Matrix (Fin k) ι K | Generates k d G} : ℝ) * Real.exp (n * ε)
      ≤ #{G : Matrix (Fin k) ι K | Generates k d G} * (2 * (n + 1) * (((q ^ k - 1 : ℕ) : ℝ) *
          (hammingBallCard q n d / (q : ℝ) ^ n))) := by gcongr
    _ = 2 * (n + 1) * (#{G : Matrix (Fin k) ι K | Generates k d G} * (((q ^ k - 1 : ℕ) : ℝ) *
          (hammingBallCard q n d / (q : ℝ) ^ n))) := by ring
    _ ≤ 2 * (n + 1) * (((q : ℝ) - 1) * Fintype.card (Matrix (Fin k) ι K)) := by gcongr
    _ = _ := by ring

end LinearCode

/-! ### Random unstructured codes -/

namespace ClassicalCode

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The differences of two different pairs of positions of a tuple take all pairs of values. -/
theorem exists_sub_eq_pair {A : Type*} [AddCommGroup A] {K : ℕ} {i j i' j' : Fin K} (hij : i < j)
    (hij' : i' < j') (hne : ¬ (i = i' ∧ j = j')) (x y : A) :
    ∃ w : Fin K → A, w i - w j = x ∧ w i' - w j' = y := by
  set w₀ : Fin K → A := Pi.single i' y with hw₀
  have h0 : w₀ i' - w₀ j' = y := by
    rw [hw₀, Pi.single_eq_same, Pi.single_eq_of_ne hij'.ne', sub_zero]
  by_cases hj : j ≠ i' ∧ j ≠ j'
  · refine ⟨Function.update w₀ j (w₀ i - x), ?_, ?_⟩
    · rw [Function.update_of_ne hij.ne, Function.update_self, sub_sub_cancel]
    · rw [Function.update_of_ne hj.1.symm, Function.update_of_ne hj.2.symm, h0]
  · have hi : i ≠ i' ∧ i ≠ j' := by
      constructor
      · rintro rfl
        exact hj ⟨hij.ne', fun h => hne ⟨rfl, h⟩⟩
      · rintro rfl
        exact hj ⟨(hij'.trans hij).ne', hij.ne'⟩
    refine ⟨Function.update w₀ i (w₀ j + x), ?_, ?_⟩
    · rw [Function.update_self, Function.update_of_ne hij.ne', add_sub_cancel_left]
    · rw [Function.update_of_ne hi.1.symm, Function.update_of_ne hi.2.symm, h0]

/-- **Random unstructured codes above the Gilbert–Varshamov rate**: the probability that `K`
independent uniformly random words are pairwise at distance more than `d`, times
`(K choose 2) V_q(n, d) / q ^ n`, is at most `1`. -/
theorem card_forall_dist_mul_le [Nonempty α] (K d : ℕ) :
    (#{w : Fin K → ι → α | ∀ i j, i ≠ j → d < hammingDist (w i) (w j)} : ℝ) *
        ((K.choose 2 : ℝ) * (hammingBallCard (Fintype.card α) (Fintype.card ι) d /
          (Fintype.card α : ℝ) ^ Fintype.card ι)) ≤ Fintype.card (Fin K → ι → α) := by
  classical
  set q := Fintype.card α with hq
  set n := Fintype.card ι with hn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  let : AddCommGroup α := (Fintype.equivFin α).addCommGroup
  have hball : #{x : ι → α | hammingNorm x ≤ d} = hammingBallCard q n d := by
    have h := card_hammingDist_le (0 : ι → α) d
    simpa only [hammingDist_zero_left] using h
  rw [← card_filter_fst_lt_snd, ← one_mul (Fintype.card (Fin K → ι → α) : ℝ), ← Nat.cast_one]
  refine card_filter_forall_not_mul_le (Ω := Fin K → ι → α)
    {p : Fin K × Fin K | p.1 < p.2} (fun p w => hammingDist (w p.1) (w p.2) ≤ d)
    (fun p p' => p = p') (p := hammingBallCard q n d / (q : ℝ) ^ n) (m := 1) (by positivity)
    ?_ ?_ ?_ _ fun w hw p hp => not_le.2 ((mem_filter.1 hw).2 _ _ (mem_filter.1 hp).2.ne)
  · intro p hp
    have h := card_pow_mul_card_filter_hammingDist_le (α := α) (ι := ι) (mem_filter.1 hp).2.ne d
    have h' : (q : ℝ) ^ n * #{w : Fin K → ι → α | hammingDist (w p.1) (w p.2) ≤ d} =
        hammingBallCard q n d * Fintype.card (Fin K → ι → α) := by exact_mod_cast h
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), ← h', mul_comm]
  · intro p hp p' hp' hne
    let f : (Fin K → ι → α) →+ (ι → α) × (ι → α) :=
      AddMonoidHom.mk' (fun w => (w p.1 - w p.2, w p'.1 - w p'.2)) fun w w' =>
        Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)
    have hf : Function.Surjective f := fun x => by
      obtain ⟨w, h1, h2⟩ := exists_sub_eq_pair (mem_filter.1 hp).2 (mem_filter.1 hp').2
        (fun h => hne (Prod.ext h.1 h.2)) x.1 x.2
      exact ⟨w, Prod.ext h1 h2⟩
    have h := card_filter_comp_mul_card f hf fun x => hammingNorm x.1 ≤ d ∧ hammingNorm x.2 ≤ d
    have hprod : #{x : (ι → α) × (ι → α) | hammingNorm x.1 ≤ d ∧ hammingNorm x.2 ≤ d} =
        hammingBallCard q n d ^ 2 := by
      rw [← univ_product_univ, filter_product (fun x => hammingNorm x ≤ d)
        (fun x => hammingNorm x ≤ d), card_product, hball, sq]
    have hE : ∀ w : Fin K → ι → α, (hammingNorm (f w).1 ≤ d ∧ hammingNorm (f w).2 ≤ d) =
        (hammingDist (w p.1) (w p.2) ≤ d ∧ hammingDist (w p'.1) (w p'.2) ≤ d) := fun w => by
      rw [hammingDist_comm (w p.1), hammingDist_comm (w p'.1), hammingDist_eq_hammingNorm,
        hammingDist_eq_hammingNorm, neg_add_eq_sub, neg_add_eq_sub]
      rfl
    simp only [hE] at h
    rw [hprod, Fintype.card_prod, Fintype.card_fun, ← hq, ← hn] at h
    have h' : (#{w : Fin K → ι → α | hammingDist (w p.1) (w p.2) ≤ d ∧
        hammingDist (w p'.1) (w p'.2) ≤ d} : ℝ) * ((q : ℝ) ^ n * (q : ℝ) ^ n) =
        (hammingBallCard q n d : ℝ) ^ 2 * Fintype.card (Fin K → ι → α) := by exact_mod_cast h
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity), ← h', sq ((q : ℝ) ^ n)]
  · intro p _
    refine card_le_one.2 fun a ha b hb => ?_
    rw [← (mem_filter.1 ha).2, ← (mem_filter.1 hb).2]

/-- If `K V_q(n, d)` exceeds `q ^ n` by a factor `x`, the probability that `K ≥ 2` independent
uniformly random words are pairwise at distance more than `d` is at most `2 / x`. For
`x = e^{ε n}` this is exponentially small. -/
theorem card_forall_dist_div_le [Nonempty α] {K d : ℕ} (hK : 2 ≤ K) {x : ℝ} (hx : 0 < x)
    (h : (Fintype.card α : ℝ) ^ Fintype.card ι * x ≤
      K * hammingBallCard (Fintype.card α) (Fintype.card ι) d) :
    (#{w : Fin K → ι → α | ∀ i j, i ≠ j → d < hammingDist (w i) (w j)} : ℝ) /
      Fintype.card (Fin K → ι → α) ≤ 2 / x := by
  have key := card_forall_dist_mul_le (α := α) (ι := ι) K d
  have hq0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card (Fin K → ι → α) := by exact_mod_cast Fintype.card_pos
  have hc : (K : ℝ) ≤ 2 * (K.choose 2 : ℝ) := by
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    rw [Nat.cast_choose_two]
    nlinarith
  have hlow : x ≤ 2 * ((K.choose 2 : ℝ) * (hammingBallCard (Fintype.card α) (Fintype.card ι) d /
      (Fintype.card α : ℝ) ^ Fintype.card ι)) := by
    rw [← mul_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm x]
    exact h.trans (by gcongr)
  rw [div_le_div_iff₀ hN hx]
  calc _ ≤ (#{w : Fin K → ι → α | ∀ i j, i ≠ j → d < hammingDist (w i) (w j)} : ℝ) *
        (2 * ((K.choose 2 : ℝ) * (hammingBallCard (Fintype.card α) (Fintype.card ι) d /
          (Fintype.card α : ℝ) ^ Fintype.card ι))) := by gcongr
    _ = 2 * (#{w : Fin K → ι → α | ∀ i j, i ≠ j → d < hammingDist (w i) (w j)} *
        ((K.choose 2 : ℝ) * (hammingBallCard (Fintype.card α) (Fintype.card ι) d /
          (Fintype.card α : ℝ) ^ Fintype.card ι))) := by ring
    _ ≤ _ := by gcongr

end ClassicalCode
