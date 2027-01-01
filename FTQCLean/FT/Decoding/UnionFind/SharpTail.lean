/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Tail
import FTQCLean.FT.Noise.TailBounds.EventProb
import FTQCLean.FT.Decoding.UnionFind.SharpWitness
import FTQCLean.FT.Decoding.UnionFind.TreeCount

/-!
# A usable threshold for the union-find decoder

The sharp witness (`SharpWitness.lean`) and the exact count of connected sets by a branching process
(`TreeCount.lean`) give a threshold for the union-find decoder that is many orders of magnitude
larger than those of `FTQCLean/FT/Decoding/UnionFind/Tail.lean`, and that takes different rates of
the edges into account.

Every edge `e` has a rate at most `y² Q e` with `0 ≤ y ≤ 1`, where `Q e` is the rate at the
threshold. Give the weight `a` to an edge that is no fault and `Q e / a²` to a fault. As there are
at most `2 s + 1` further edges for `s` faults, the product of the weights of a witness is at least
`a ∏ Q e`. If the weights `a + Q e / a²` satisfy the criterion of `sum_connected_mem_le` for some
`τ`, the failure probability is at most `C |E| y ^ (d - 1)`.

## Main statements

* `UnionFind.prob_le_of_sharp_witness`: the count of the witnesses.
* `UnionFind.prob_uf_fail_sharp_le`: the general bound.
* `UnionFind.prob_uf_fail_sharp_le_of_degree`: for one rate and at most `D` edges at every vertex
  that is not open, with the criterion `(1 + (a + Q / a²) τ) ^ (D - 1) ≤ τ`.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

omit [Fintype V] [DecidableEq V] in
/-- The edges of `T` that are no faults are neither erased nor errors. -/
theorem card_sdiff_faults_le {z : E → F2} {ε : Finset E} (T : Finset E) :
    #(T \ (T ∩ faults z ε)) ≤ #((T \ ε).filter (z · = 0)) := by
  refine card_le_card fun e he => ?_
  simp only [faults, mem_sdiff, mem_inter, mem_union, mem_filter, mem_univ, true_and,
    not_and, not_or, not_not] at he ⊢
  exact ⟨⟨he.1, (he.2 he.1).1⟩, (he.2 he.1).2⟩

open Classical in
omit [Fintype V] [DecidablePred O] in
/-- **The probability of a sharp witness.** Let the faults be local stochastic with rates
`q e ≤ y² Q e`, `0 ≤ y ≤ 1`. Let every fault set of the event `R` contain a set `A` with
`m ≤ 2 |A|` that lies in a connected set with at most `2 |A| + 1 + j` further edges. If the weights
`a + Q e / a²` with `0 < a ≤ 1` satisfy the criterion `hτ` for a function `τ ≥ 1`, the probability
of `R` is at most `y ^ m / a ^ (j + 1) · ∑ e, (a + Q e / a²) τ τ`, with the values of `τ` at the
ends of `e`. -/
theorem prob_le_of_sharp_witness {R : Finset E → Prop} {m j : ℕ}
    (hR : ∀ Φ, R Φ → ∃ T A, (edgeGraph ends O).IsConnectedFinset T ∧ A ⊆ T ∧ A ⊆ Φ ∧
      m ≤ 2 * #A ∧ #(T \ A) ≤ 2 * #A + 1 + j)
    {w : Finset E → ℝ} {q Q : E → ℝ} (h : IsLocalStochastic w q) {y a : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : ∀ e, 0 ≤ Q e) (hq : ∀ e, q e ≤ y ^ 2 * Q e) (ha0 : 0 < a) (ha1 : a ≤ 1)
    {τ : V → ℝ} (hτ1 : ∀ v, 1 ≤ τ v)
    (hτ : ∀ v, ¬ O v → ∀ e₀, Inc ends e₀ v →
      ∏ e with Inc ends e v ∧ e ≠ e₀, (1 + (a + Q e / a ^ 2) * τ (otherEnd ends e v)) ≤ τ v) :
    eventProb w R ≤
      y ^ m / a ^ (j + 1) * ∑ e, (a + Q e / a ^ 2) * (τ (ends e).1 * τ (ends e).2) := by
  set 𝒯 : Finset (Finset E) :=
    (univ : Finset E).powerset.filter fun T => (edgeGraph ends O).IsConnectedFinset T with h𝒯
  let 𝒲 : Finset (Σ _ : Finset E, Finset E) := (𝒯.sigma fun T => T.powerset).filter fun x =>
    m ≤ 2 * #x.2 ∧ #(x.1 \ x.2) ≤ 2 * #x.2 + 1 + j
  have hW0 : ∀ e, 0 ≤ a + Q e / a ^ 2 := fun e => add_nonneg ha0.le (div_nonneg (hQ e) (by
  positivity)) -- the union bound
  have h1 : eventProb w R ≤ ∑ x ∈ 𝒲, ∏ e ∈ x.2, q e := by
    unfold eventProb
    refine (h.sum_le_sum_of_exists_subset _ (𝒲.image fun x => x.2) ?_).trans
      (sum_image_le_sum_of_nonneg _ _ _ fun B => prod_nonneg fun l _ => h.rate_nonneg l)
    intro Φ hΦ
    obtain ⟨T, A, hconn, hAT, hAΦ, h2, h3⟩ := hR Φ hΦ
    exact ⟨A, mem_image.2 ⟨⟨T, A⟩, mem_filter.2 ⟨mem_sigma.2
      ⟨mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hconn⟩, mem_powerset.2 hAT⟩, h2, h3⟩, rfl⟩,
      hAΦ⟩
  -- one witness
  have h2 : ∀ x ∈ 𝒲, ∏ e ∈ x.2, q e ≤
      y ^ m / a ^ (j + 1) * ((∏ e ∈ x.2, Q e / a ^ 2) * ∏ e ∈ x.1 \ x.2, a) := by
    rintro ⟨T, A⟩ hx
    obtain ⟨-, h3, h4⟩ := mem_filter.1 hx
    simp only at h3 h4 ⊢
    have hQA : 0 ≤ ∏ e ∈ A, Q e := prod_nonneg fun e _ => hQ e
    calc ∏ e ∈ A, q e ≤ ∏ e ∈ A, y ^ 2 * Q e :=
          prod_le_prod₀ (fun e _ => h.rate_nonneg e) fun e _ => hq e
      _ = y ^ (2 * #A) * ∏ e ∈ A, Q e := by rw [prod_mul_distrib, prod_const, ← pow_mul]
      _ ≤ y ^ m * ∏ e ∈ A, Q e :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hy0 hy1 (by omega)) hQA
      _ = y ^ m / a ^ (j + 1) * ((∏ e ∈ A, Q e) / (a ^ 2) ^ #A * a ^ (2 * #A + 1 + j)) := by
          rw [show a ^ (2 * #A + 1 + j) = (a ^ 2) ^ #A * a ^ (j + 1) by
            rw [← pow_mul, ← pow_add]; congr 1; omega]
          field_simp
      _ ≤ y ^ m / a ^ (j + 1) * ((∏ e ∈ A, Q e) / (a ^ 2) ^ #A * a ^ #(T \ A)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one ha0.le ha1 h4) (by positivity)) (by positivity)
      _ = _ := by rw [prod_div_distrib, prod_const, prod_const]
  -- all witnesses
  have h3 : ∑ x ∈ 𝒲, (∏ e ∈ x.2, Q e / a ^ 2) * ∏ e ∈ x.1 \ x.2, a ≤
      ∑ T ∈ 𝒯, ∏ e ∈ T, (a + Q e / a ^ 2) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => mul_nonneg
      (prod_nonneg fun e _ => div_nonneg (hQ e) (by positivity))
      (prod_nonneg fun _ _ => ha0.le)).trans_eq ?_
    rw [sum_sigma]
    refine sum_congr rfl fun T _ => ?_
    simp only [add_comm a]
    exact (prod_add _ _ _).symm
  have h4 : ∑ T ∈ 𝒯, ∏ e ∈ T, (a + Q e / a ^ 2) ≤
      ∑ e, (a + Q e / a ^ 2) * (τ (ends e).1 * τ (ends e).2) := by
    have h5 : ∑ T ∈ 𝒯, ∏ e ∈ T, (a + Q e / a ^ 2) ≤
        ∑ T ∈ 𝒯, ∑ e₀, if e₀ ∈ T then ∏ e ∈ T, (a + Q e / a ^ 2) else 0 := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨e, he⟩ := (mem_filter.1 hT).2.nonempty
      have h0 : 0 ≤ ∏ e ∈ T, (a + Q e / a ^ 2) := prod_nonneg fun e _ => hW0 e
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun e₀ =>
        if e₀ ∈ T then ∏ e ∈ T, (a + Q e / a ^ 2) else 0) (fun e₀ _ => ?_) (mem_univ e))
      · exact (ite_eq_left he).symm
      · split_ifs
        · exact h0
        · exact le_rfl
    refine h5.trans ?_
    rw [sum_comm]
    refine sum_le_sum fun e₀ _ => ?_
    refine le_trans (le_of_eq ?_) (sum_connected_mem_le hW0 hτ1 hτ e₀)
    rw [← sum_filter, h𝒯, filter_filter]
  have hy : 0 ≤ y ^ m / a ^ (j + 1) := by positivity
  calc _ ≤ _ := h1
    _ ≤ _ := sum_le_sum h2
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) hy

/-- The witness of a failure, as a set of faults in a connected set. -/
theorem fails_sharp_witness {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S) (Φ : Finset E) (h : Fails ends O S Φ) :
    ∃ T A, (edgeGraph ends O).IsConnectedFinset T ∧ A ⊆ T ∧ A ⊆ Φ ∧ d - 1 ≤ 2 * #A ∧
      #(T \ A) ≤ 2 * #A + 1 + 0 := by
  obtain ⟨z, ε, hsub, F₀, σ', C₀, hF₀, hs₀, hrun, hfail⟩ := h
  obtain ⟨T, hconn, hdT, hT⟩ := exists_sharp_witness_of_fail hd hopen hF₀ hs₀ hrun hfail
  have h2 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_sdiff_faults_le (z := z) (ε := ε) T
  exact ⟨T, T ∩ faults z ε, hconn, inter_subset_left, inter_subset_right.trans hsub, by omega,
    by omega⟩

open Classical in
/-- **Exponential suppression with a usable threshold.** Let the faults (erasures and errors
together) be local stochastic with rates `q e ≤ y² Q e`, `0 ≤ y ≤ 1`. Let every relative cycle of
weight less than `d` be a stabilizer, and let there be no open vertices, or let every cycle that
avoids the open vertices be a stabilizer. If the weights `a + Q e / a²` with `0 < a ≤ 1` satisfy the
criterion `hτ` for a function `τ ≥ 1`, the union-find decoder fails with probability at most
`y ^ (d - 1) / a · ∑ e, (a + Q e / a²) τ τ`, with the values of `τ` at the ends of `e`. -/
theorem prob_uf_fail_sharp_le {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    {w : Finset E → ℝ} {q Q : E → ℝ} (h : IsLocalStochastic w q) {y a : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : ∀ e, 0 ≤ Q e) (hq : ∀ e, q e ≤ y ^ 2 * Q e) (ha0 : 0 < a) (ha1 : a ≤ 1)
    {τ : V → ℝ} (hτ1 : ∀ v, 1 ≤ τ v)
    (hτ : ∀ v, ¬ O v → ∀ e₀, Inc ends e₀ v →
      ∏ e with Inc ends e v ∧ e ≠ e₀, (1 + (a + Q e / a ^ 2) * τ (otherEnd ends e v)) ≤ τ v) :
    eventProb w (Fails ends O S) ≤
      y ^ (d - 1) / a * ∑ e, (a + Q e / a ^ 2) * (τ (ends e).1 * τ (ends e).2) := by
  have h := prob_le_of_sharp_witness (ends := ends) (O := O) (R := Fails ends O S) (m := d - 1)
    (j := 0) (fails_sharp_witness hd hopen) h hy0 hy1 hQ hq ha0 ha1 hτ1 hτ
  simpa using h

open Classical in
omit [Fintype V] [DecidablePred O] in
/-- **The probability of a sharp witness, for one rate** and at most `D ≥ 1` edges at every vertex
that is not open, with the criterion `(1 + (a + Q / a²) τ) ^ (D - 1) ≤ τ`. -/
theorem prob_le_of_sharp_witness_of_degree {R : Finset E → Prop} {m j D : ℕ}
    (hR : ∀ Φ, R Φ → ∃ T A, (edgeGraph ends O).IsConnectedFinset T ∧ A ⊆ T ∧ A ⊆ Φ ∧
      m ≤ 2 * #A ∧ #(T \ A) ≤ 2 * #A + 1 + j)
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p Q : ℝ} (h : IsLocalStochastic w (fun _ => p)) {y a τ : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : 0 ≤ Q) (hp : p ≤ y ^ 2 * Q) (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ1 : 1 ≤ τ)
    (hτ : (1 + (a + Q / a ^ 2) * τ) ^ (D - 1) ≤ τ) :
    eventProb w R ≤
      (Fintype.card E : ℝ) * ((a + Q / a ^ 2) * τ ^ 2 / a ^ (j + 1)) * y ^ m := by
  have h1 : 1 ≤ 1 + (a + Q / a ^ 2) * τ := le_add_of_nonneg_right (by positivity)
  refine (prob_le_of_sharp_witness hR h hy0 hy1 (fun _ => hQ) (fun _ => hp) ha0 ha1
    (τ := fun _ => τ) (fun _ => hτ1) fun v hv e₀ he₀ => ?_).trans_eq ?_
  · rw [prod_const]
    refine (pow_le_pow_right₀ h1 ?_).trans hτ
    have h2 : (univ.filter fun e => Inc ends e v ∧ e ≠ e₀) =
        (univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).erase e₀ := by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_erase, Inc, and_comm]
    have h3 : e₀ ∈ univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v :=
      mem_filter.2 ⟨mem_univ _, he₀⟩
    rw [h2, card_erase_of_mem h3]
    exact Nat.sub_le_sub_right (hD v hv) 1
  · rw [sum_const, card_univ, nsmul_eq_mul]
    ring

open Classical in
/-- **The case of one rate.** Let at most `D ≥ 1` edges end at every vertex that is not open, and
let the faults be local stochastic with rate `p ≤ y² Q`. If `(1 + (a + Q / a²) τ) ^ (D - 1) ≤ τ` for
some `0 < a ≤ 1 ≤ τ`, the union-find decoder fails with probability at most
`|E| · (a + Q / a²) τ² / a · y ^ (d - 1)`. -/
theorem prob_uf_fail_sharp_le_of_degree {S : Submodule F2 (E → F2)} {d D : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    (hD : ∀ v, ¬ O v → #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D)
    {w : Finset E → ℝ} {p Q : ℝ} (h : IsLocalStochastic w (fun _ => p)) {y a τ : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) (hQ : 0 ≤ Q) (hp : p ≤ y ^ 2 * Q) (ha0 : 0 < a) (ha1 : a ≤ 1) (hτ1 : 1 ≤ τ)
    (hτ : (1 + (a + Q / a ^ 2) * τ) ^ (D - 1) ≤ τ) :
    eventProb w (Fails ends O S) ≤
      (Fintype.card E : ℝ) * ((a + Q / a ^ 2) * τ ^ 2 / a) * y ^ (d - 1) := by
  have h := prob_le_of_sharp_witness_of_degree (ends := ends) (O := O) (R := Fails ends O S)
    (m := d - 1) (j := 0) (fails_sharp_witness hd hopen) hD h hy0 hy1 hQ hp ha0 ha1 hτ1 hτ
  simpa using h

end UnionFind
