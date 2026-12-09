/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Binary.F2

/-!
# The small-set-flip decoder

The small-set-flip decoder of Leverrier, Tillich and Zémor decodes one type of error of a CSS
code from its syndrome `s = H e`. It is given a finite family `𝓕` of candidate flips (for a
quantum expander code: every vector supported inside the support of one generator of the other
type). While some flip `F ∈ 𝓕` strictly decreases the syndrome weight, it applies one that
maximizes the ratio `(|s| - |s + H F|) / |F|`, and it stops when no flip decreases the syndrome
weight (Leverrier–Tillich–Zémor, arXiv:1504.00822, §3).

The analysis of the decoder (LTZ, Lemma 6 and its proof) needs only three properties, which are
the hypotheses of the generic theorem here:

* **robustness with ratio `1 / c`**: every error `ε` of weight at most `W` with a nonzero
  syndrome admits a nonzero flip `F ∈ 𝓕` with `|F| + c |H (ε + F)| ≤ c |H ε|` (LTZ, Lemma 5,
  with `c = 3`);
* **distance**: every error of weight at most `W` with zero syndrome is a stabilizer;
* the initial error satisfies `|e| + c |H e| ≤ W`.

The quantity `|ε| + c |H ε|` does not increase along a run of the decoder: the flip `F` it
applies has ratio at least `1 / c`, so `|ε + F| ≤ |ε| + |F| ≤ |ε| + c (|H ε| - |H (ε + F)|)`.
Hence every intermediate error has weight at most `W`, robustness applies to it, the decoder
never stops at a nonzero syndrome, and the final residual error, of weight at most `W` and with
zero syndrome, is a stabilizer.

Source: N. P. Breuckmann and J. N. Eberhardt, *Quantum low-density parity-check codes*, PRX
Quantum 2 (2021), arXiv:2103.06309v2, §4.1 (L504) and §6.3 (L776); A. Leverrier, J.-P. Tillich
and G. Zémor, *Quantum expander codes*, arXiv:1504.00822, §3 (the algorithm) and Lemma 6 (its
analysis).

## Main definitions

* `SmallSetFlip.decoder H 𝓕 s`: the small-set-flip decoder on the syndrome `s`.

## Main statements

* `SmallSetFlip.decoder_zero`: the decoder returns `0` on the zero syndrome.
* `SmallSetFlip.add_decoder_mem_of_robust`: the generic correctness theorem.
* `SmallSetFlip.add_decoder_mem_of_robust_of_colWeight`: the same with `|H e| ≤ Δ |e|` (column
  weights at most `Δ`), for errors with `(1 + c Δ) |e| ≤ W`.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- The flips of `𝓕` that strictly decrease the weight of the syndrome `s` (LTZ,
arXiv:1504.00822, §3, the first two conditions on `e₁`). -/
noncomputable def improving (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2) :
    Finset (ι → F2) :=
  𝓕.filter fun F ↦ hammingNorm (s + H *ᵥ F) < hammingNorm s

/-- The ratio `(|s| - |s + H F|) / |F|` that the decoder maximizes (LTZ, arXiv:1504.00822, §3,
the third condition on `e₁`). -/
noncomputable def ratio (H : Matrix ρ ι F2) (s : ρ → F2) (F : ι → F2) : ℚ :=
  ((hammingNorm s : ℚ) - hammingNorm (s + H *ᵥ F)) / hammingNorm F

/-- A flip of `improving H 𝓕 s` of maximal ratio, when one exists (LTZ, arXiv:1504.00822, §3). -/
noncomputable def best (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : (improving H 𝓕 s).Nonempty) : ι → F2 :=
  (exists_max_image (improving H 𝓕 s) (ratio H s) h).choose

theorem best_mem (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : (improving H 𝓕 s).Nonempty) : best H 𝓕 s h ∈ improving H 𝓕 s :=
  (exists_max_image (improving H 𝓕 s) (ratio H s) h).choose_spec.1

theorem ratio_le_best (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : (improving H 𝓕 s).Nonempty) {F : ι → F2} (hF : F ∈ improving H 𝓕 s) :
    ratio H s F ≤ ratio H s (best H 𝓕 s h) :=
  (exists_max_image (improving H 𝓕 s) (ratio H s) h).choose_spec.2 F hF

theorem hammingNorm_add_best_lt (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : (improving H 𝓕 s).Nonempty) :
    hammingNorm (s + H *ᵥ best H 𝓕 s h) < hammingNorm s :=
  (mem_filter.1 (best_mem H 𝓕 s h)).2

/-- **The small-set-flip decoder** (LTZ, arXiv:1504.00822, §3; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §6.3, L776). On the syndrome `s`, if some flip of `𝓕` strictly decreases
the syndrome weight, apply one of maximal ratio `(|s| - |s + H F|) / |F|` and continue on the new
syndrome `s + H F`; otherwise stop. The output is the sum of the applied flips. (When the decoder
stops at a nonzero syndrome, LTZ report a failure; here the accumulated flips are returned, and
the correctness theorem shows that this does not happen for small errors.) -/
noncomputable def decoder (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2) : ι → F2 :=
  if h : (improving H 𝓕 s).Nonempty then
    best H 𝓕 s h + decoder H 𝓕 (s + H *ᵥ best H 𝓕 s h)
  else 0
termination_by hammingNorm s
decreasing_by exact hammingNorm_add_best_lt H 𝓕 s h

theorem decoder_of_nonempty (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : (improving H 𝓕 s).Nonempty) :
    decoder H 𝓕 s = best H 𝓕 s h + decoder H 𝓕 (s + H *ᵥ best H 𝓕 s h) := by
  rw [decoder, dite_eq_left_of_eq_true (eq_true h)]

/-- The decoder returns `0` on the zero syndrome: no flip decreases a weight that is already
zero (LTZ, arXiv:1504.00822, §3). -/
theorem decoder_zero (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) : decoder H 𝓕 0 = 0 := by
  have h : ¬ (improving H 𝓕 0).Nonempty := by
    rintro ⟨F, hF⟩
    have := (mem_filter.1 hF).2
    simp at this
  rw [decoder, dite_eq_right_of_eq_false (eq_false h)]

/-- The flip chosen by the decoder has ratio at least `1 / c` as soon as some improving flip
`F₀` does: `|F| + c |s + H F| ≤ c |s|` (LTZ, arXiv:1504.00822, proof of Lemma 6). -/
theorem best_le_of_le (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : (improving H 𝓕 s).Nonempty) {c : ℕ} {F₀ : ι → F2} (hF₀ : F₀ ∈ 𝓕) (hF₀0 : F₀ ≠ 0)
    (hF₀c : hammingNorm F₀ + c * hammingNorm (s + H *ᵥ F₀) ≤ c * hammingNorm s) :
    hammingNorm (best H 𝓕 s h) + c * hammingNorm (s + H *ᵥ best H 𝓕 s h) ≤
      c * hammingNorm s := by
  set F := best H 𝓕 s h
  have hpos0 : 0 < hammingNorm F₀ := hammingNorm_pos_iff.2 hF₀0
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [zero_mul, zero_mul] at hF₀c; omega
    · exact hc
  have hlt0 : hammingNorm (s + H *ᵥ F₀) < hammingNorm s := by
    by_contra hn
    replace hn := not_lt.1 hn
    have := Nat.mul_le_mul_left c hn
    omega
  have hF₀mem : F₀ ∈ improving H 𝓕 s := mem_filter.2 ⟨hF₀, hlt0⟩
  have hle := ratio_le_best H 𝓕 s h hF₀mem
  have hlt : hammingNorm (s + H *ᵥ F) < hammingNorm s := hammingNorm_add_best_lt H 𝓕 s h
  have hF0 : F ≠ 0 := by
    intro hF
    rw [hF, mulVec_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hpos : (0 : ℚ) < hammingNorm F := by exact_mod_cast hammingNorm_pos_iff.2 hF0
  have hpos0' : (0 : ℚ) < hammingNorm F₀ := by exact_mod_cast hpos0
  have hF₀c' : (hammingNorm F₀ : ℚ) + c * hammingNorm (s + H *ᵥ F₀) ≤ c * hammingNorm s := by
    exact_mod_cast hF₀c
  have key : (1 : ℚ) / c ≤ ratio H s F := by
    refine le_trans ?_ hle
    rw [ratio, div_le_div_iff₀ (by exact_mod_cast hc) hpos0']
    linarith
  rw [ratio, div_le_div_iff₀ (by exact_mod_cast hc) hpos] at key
  have : (hammingNorm F : ℚ) + c * hammingNorm (s + H *ᵥ F) ≤ c * hammingNorm s := by linarith
  exact_mod_cast this

/-- **Correctness of the small-set-flip decoder** (LTZ, arXiv:1504.00822, Lemma 6, in generic
form; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L504). Let `S` be a set of stabilizers and
`c, W ∈ ℕ`. Assume

* (robustness) every `ε` with `|ε| ≤ W` and `H ε ≠ 0` has a nonzero flip `F ∈ 𝓕` with
  `|F| + c |H (ε + F)| ≤ c |H ε|`;
* (distance) every `ε` with `|ε| ≤ W` and `H ε = 0` lies in `S`.

Then for every error `e` with `|e| + c |H e| ≤ W`, the decoder clears the syndrome and its output
differs from `e` by an element of `S`. -/
theorem add_decoder_mem_of_robust (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Set (ι → F2)) {c W : ℕ}
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (e : ι → F2) (he : hammingNorm e + c * hammingNorm (H *ᵥ e) ≤ W) :
    H *ᵥ (e + decoder H 𝓕 (H *ᵥ e)) = 0 ∧ e + decoder H 𝓕 (H *ᵥ e) ∈ S := by
  induction hn : hammingNorm (H *ᵥ e) using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases h0 : H *ᵥ e = 0
    · rw [h0, decoder_zero, add_zero]
      exact ⟨h0, hdist e (by omega) h0⟩
    obtain ⟨F₀, hF₀, hF₀0, hF₀c⟩ := hrob e (by omega) h0
    rw [mulVec_add] at hF₀c
    have hlt0 : hammingNorm (H *ᵥ e + H *ᵥ F₀) < hammingNorm (H *ᵥ e) := by
      have hpos := hammingNorm_pos_iff.2 hF₀0
      by_contra hn'
      replace hn' := not_lt.1 hn'
      have := Nat.mul_le_mul_left c hn'
      omega
    have hne : (improving H 𝓕 (H *ᵥ e)).Nonempty := ⟨F₀, mem_filter.2 ⟨hF₀, hlt0⟩⟩
    set F := best H 𝓕 (H *ᵥ e) hne with hFdef
    have hbest := best_le_of_le H 𝓕 (H *ᵥ e) hne hF₀ hF₀0 hF₀c
    rw [← hFdef] at hbest
    have hlt : hammingNorm (H *ᵥ (e + F)) < n := by
      rw [mulVec_add, ← hn]
      exact hammingNorm_add_best_lt H 𝓕 (H *ᵥ e) hne
    have hle' : hammingNorm (e + F) + c * hammingNorm (H *ᵥ (e + F)) ≤ W := by
      have htri : hammingNorm (e + F) ≤ hammingNorm e + hammingNorm F := hammingNorm_add_le e F
      rw [mulVec_add]
      omega
    obtain ⟨h1, h2⟩ := ih _ hlt (e + F) hle' rfl
    have hs : H *ᵥ e + H *ᵥ F = H *ᵥ (e + F) := (mulVec_add H e F).symm
    rw [decoder_of_nonempty H 𝓕 (H *ᵥ e) hne, ← hFdef, ← add_assoc, hs]
    exact ⟨h1, h2⟩

/-- If every column of `H` has weight at most `Δ`, then `|H e| ≤ Δ |e|`: the support of `H e`
lies in the union of the supports of the columns at the support of `e` (LTZ, arXiv:1504.00822,
proof of Lemma 6, "the syndrome has weight at most `Δ_B |e|`"). -/
theorem hammingNorm_mulVec_le [DecidableEq ρ] (H : Matrix ρ ι F2) {Δ : ℕ}
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ) (e : ι → F2) :
    hammingNorm (H *ᵥ e) ≤ Δ * hammingNorm e := by
  classical
  have hsub : (univ.filter fun i ↦ (H *ᵥ e) i ≠ 0) ⊆
      (univ.filter fun q ↦ e q ≠ 0).biUnion fun q ↦ univ.filter fun i ↦ H i q ≠ 0 := by
    intro i hi
    have hi' : ∑ q, H i q * e q ≠ 0 := by
      simpa [mulVec, dotProduct] using (mem_filter.1 hi).2
    obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hi'
    exact mem_biUnion.2 ⟨q, by simpa using right_ne_zero_of_mul hq,
      by simpa using left_ne_zero_of_mul hq⟩
  calc hammingNorm (H *ᵥ e) = (univ.filter fun i ↦ (H *ᵥ e) i ≠ 0).card := rfl
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ q ∈ univ.filter (fun q ↦ e q ≠ 0), (univ.filter fun i ↦ H i q ≠ 0).card :=
        card_biUnion_le
    _ ≤ ∑ _q ∈ univ.filter (fun q ↦ e q ≠ 0), Δ := sum_le_sum fun q _ ↦ hcol q
    _ = Δ * hammingNorm e := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

/-- **Correctness of the small-set-flip decoder for errors of small weight** (LTZ,
arXiv:1504.00822, Lemma 6: errors of weight less than `w₀ = W / (c (1 + Δ_B))`). If every column
of `H` has weight at most `Δ`, robustness and distance hold up to weight `W`, and
`(1 + c Δ) |e| ≤ W`, then the decoder corrects `e` modulo `S`. -/
theorem add_decoder_mem_of_robust_of_colWeight [DecidableEq ρ] (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Set (ι → F2)) {c W Δ : ℕ}
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (e : ι → F2) (he : (1 + c * Δ) * hammingNorm e ≤ W) :
    H *ᵥ (e + decoder H 𝓕 (H *ᵥ e)) = 0 ∧ e + decoder H 𝓕 (H *ᵥ e) ∈ S := by
  refine add_decoder_mem_of_robust H 𝓕 S hrob hdist e ?_
  have := hammingNorm_mulVec_le H hcol e
  have := Nat.mul_le_mul_left c this
  nlinarith

end SmallSetFlip
