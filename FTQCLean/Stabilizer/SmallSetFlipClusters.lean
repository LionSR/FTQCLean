/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipNoisy
import FTQCLean.FT.Counting.LabelComponents

/-!
# The small-set-flip decoder on errors made of small clusters

The adversarial analysis of the small-set-flip decoder (`SmallSetFlip.add_decoder_mem_of_robust`)
corrects every error of small total weight. Against random noise of a constant rate the total
weight is linear in the length, and Fawzi, Grospellier and Leverrier replace the total weight by
the size of the clusters of the error: the decoder succeeds as long as every connected set of
qubits on which the error has density at least `α` is below the adversarial radius
(FGL, arXiv:1808.03821, §4, the notion of an `α`-subset of Kovalev and Pryadko). This file proves
that statement for the generic decoder of `FTQCLean.Stabilizer.SmallSetFlip`.

**Setting.** `H` is a check matrix with columns of weight at most `Δ`, `𝓕` a finite family of
flips of weight at most `M`, `G` a graph on the qubits in which two qubits are adjacent when they
share a check or lie in the support of one flip. A fault set `Φ` is *`d`-sparse at density
`1/k`* if no connected set `C` of at least `d` qubits has `|C| ≤ k |C ∩ Φ|`.

**The argument** (FGL, §4, the execution support). Let `U` be the union of `Φ` and the supports
of the flips the decoder applies on the syndrome of an error supported in `Φ`, and let `K` be a
connected component of `U`. Every flip meets one component only, and the syndrome on the checks
next to `K` changes only by the flips inside `K`; each of these lowers the syndrome weight by at
least one and has weight at most `M`. So the flips inside `K` have total weight at most `M` times
the initial syndrome weight next to `K`, which is at most `Δ |K ∩ Φ|`. Hence
`|K| ≤ (1 + M Δ) |K ∩ Φ|`, and `|K| < d` by sparsity. The residual error restricted to `K` has
weight below `d`; if the final syndrome were nonzero, robustness applied to the restriction to a
component carrying it would give an improving flip for the whole syndrome (the other components
contribute nothing next to `K`), so the decoder would not have stopped. With zero syndrome, every
restriction has zero syndrome and weight below `d`, so it is a stabilizer, and so is their sum.

The decoder is `SmallSetFlip.decoder` (any flip of maximal ratio among the improving ones); only
the facts that every applied flip is improving and that the decoder stops with no improving flip
are used, so the statement holds for every choice among the improving flips.

Source: O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance
with quantum expander codes*, arXiv:1808.03821, §4; N. P. Breuckmann and J. N. Eberhardt,
*Quantum low-density parity-check codes*, arXiv:2103.06309v2, §4.1 (L504) and §5 (L724).

## Main definitions

* `SmallSetFlip.run`: the list of flips the decoder applies.
* `SmallSetFlip.restrict`: the restriction of a vector to a set of coordinates.

## Main statements

* `SmallSetFlip.decoder_eq_sum_run`: the decoder outputs the sum of its flips.
* `SmallSetFlip.flipWeightIn_run_le`: the flips inside a separated set `K` have total weight at
  most `M` times the syndrome weight next to `K`.
* `SmallSetFlip.add_decoder_mem_of_sparse`: **the decoder corrects every error supported in a
  sparse fault set.**
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-! ### The run of the decoder -/

/-- **The flips applied by the small-set-flip decoder** on the syndrome `s`, in order (LTZ,
arXiv:1504.00822, §3; FGL, arXiv:1808.03821, §4, the execution of Algorithm 2). -/
noncomputable def run (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2) : List (ι → F2) :=
  if h : (improving H 𝓕 s).Nonempty then
    best H 𝓕 s h :: run H 𝓕 (s + H *ᵥ best H 𝓕 s h)
  else []
termination_by hammingNorm s
decreasing_by exact hammingNorm_add_best_lt H 𝓕 s h

/-- One step of the run: the decoder applies a flip of maximal ratio (LTZ, arXiv:1504.00822,
§3). -/
theorem run_of_nonempty (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : (improving H 𝓕 s).Nonempty) :
    run H 𝓕 s = best H 𝓕 s h :: run H 𝓕 (s + H *ᵥ best H 𝓕 s h) := by
  rw [run, dite_eq_left_of_eq_true (eq_true h)]

/-- The run stops when no flip improves the syndrome (LTZ, arXiv:1504.00822, §3). -/
theorem run_of_not (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2)
    (h : ¬ (improving H 𝓕 s).Nonempty) : run H 𝓕 s = [] := by
  rw [run, dite_eq_right_of_eq_false (eq_false h)]

/-- The decoder outputs the sum of the flips it applies (LTZ, arXiv:1504.00822, §3). -/
theorem decoder_eq_sum_run (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2) :
    decoder H 𝓕 s = (run H 𝓕 s).sum := by
  induction hn : hammingNorm s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h : (improving H 𝓕 s).Nonempty
    · have hlt := hammingNorm_add_best_lt H 𝓕 s h
      rw [hn] at hlt
      rw [decoder_of_nonempty H 𝓕 s h, run_of_nonempty H 𝓕 s h, List.sum_cons, ih _ hlt _ rfl]
    · rw [decoder, dite_eq_right_of_eq_false (eq_false h), run_of_not H 𝓕 s h, List.sum_nil]

/-- Every flip applied by the decoder is a nonzero member of `𝓕` (LTZ, arXiv:1504.00822, §3:
the applied flip strictly decreases the syndrome weight). -/
theorem mem_and_ne_zero_of_mem_run (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (s : ρ → F2) :
    ∀ F ∈ run H 𝓕 s, F ∈ 𝓕 ∧ F ≠ 0 := by
  induction hn : hammingNorm s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h : (improving H 𝓕 s).Nonempty
    · have hlt := hammingNorm_add_best_lt H 𝓕 s h
      rw [hn] at hlt
      rw [run_of_nonempty H 𝓕 s h]
      intro F hF
      rcases List.mem_cons.1 hF with rfl | hF
      · refine ⟨(mem_filter.1 (best_mem H 𝓕 s h)).1, fun h0 ↦ ?_⟩
        have := hammingNorm_add_best_lt H 𝓕 s h
        rw [h0, mulVec_zero, add_zero] at this
        exact lt_irrefl _ this
      · exact ih _ hlt _ rfl F hF
    · rw [run_of_not H 𝓕 s h]
      simp

/-! ### Weights next to a set of qubits -/

omit [Fintype ι] [Fintype ρ] in
/-- A check acts on a qubit of `K` exactly when its restriction to `K` is nonzero. -/
theorem filter_nonempty_iff (H : Matrix ρ ι F2) (K : Finset ι) (i : ρ) :
    (K.filter fun q ↦ H i q ≠ 0).Nonempty ↔ ∃ q ∈ K, H i q ≠ 0 := by
  simp [Finset.Nonempty]

/-- The weight of the syndrome `x` on the checks that act on a qubit of `K` (FGL,
arXiv:1808.03821, §4: the part of the syndrome seen by a cluster). -/
def nearWt (H : Matrix ρ ι F2) (K : Finset ι) (x : ρ → F2) : ℕ :=
  (univ.filter fun i ↦ x i ≠ 0 ∧ (K.filter fun q ↦ H i q ≠ 0).Nonempty).card

/-- The weight of the syndrome `x` on the checks that act on no qubit of `K`. -/
def farWt (H : Matrix ρ ι F2) (K : Finset ι) (x : ρ → F2) : ℕ :=
  (univ.filter fun i ↦ x i ≠ 0 ∧ ¬ (K.filter fun q ↦ H i q ≠ 0).Nonempty).card

omit [Fintype ι] in
/-- The syndrome weight splits into the weights next to `K` and away from `K` (FGL,
arXiv:1808.03821, §4). -/
theorem hammingNorm_eq_nearWt_add_farWt (H : Matrix ρ ι F2) (K : Finset ι) (x : ρ → F2) :
    hammingNorm x = nearWt H K x + farWt H K x := by
  rw [nearWt, farWt, ← filter_filter, ← filter_filter]
  exact (card_filter_add_card_filter_not _).symm

omit [Fintype ι] in
/-- A syndrome change `y` that vanishes next to `K` does not change the weight next to `K`. -/
theorem nearWt_add_of_near_eq_zero (H : Matrix ρ ι F2) (K : Finset ι) (x y : ρ → F2)
    (hy : ∀ i, (∃ q ∈ K, H i q ≠ 0) → y i = 0) : nearWt H K (x + y) = nearWt H K x := by
  unfold nearWt
  congr 1
  refine filter_congr fun i _ ↦ ?_
  rw [filter_nonempty_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Pi.add_apply, hy i h2, add_zero] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [Pi.add_apply, hy i h2, add_zero]
    exact ⟨h1, h2⟩

omit [Fintype ι] in
/-- A syndrome change `y` that vanishes away from `K` does not change the weight away from
`K`. -/
theorem farWt_add_of_far_eq_zero (H : Matrix ρ ι F2) (K : Finset ι) (x y : ρ → F2)
    (hy : ∀ i, y i ≠ 0 → ∃ q ∈ K, H i q ≠ 0) : farWt H K (x + y) = farWt H K x := by
  unfold farWt
  congr 1
  refine filter_congr fun i _ ↦ ?_
  rw [filter_nonempty_iff]
  have h0 : ¬ (∃ q ∈ K, H i q ≠ 0) → y i = 0 := fun h ↦ by
    by_contra hy'
    exact h (hy i hy')
  constructor
  · rintro ⟨h1, h2⟩
    rw [Pi.add_apply, h0 h2, add_zero] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [Pi.add_apply, h0 h2, add_zero]
    exact ⟨h1, h2⟩

omit [Fintype ρ] in
/-- The syndrome of a vector supported in `K` vanishes away from `K`. -/
theorem near_of_mulVec_ne_zero (H : Matrix ρ ι F2) {K : Finset ι} {F : ι → F2}
    (hF : ∀ q, F q ≠ 0 → q ∈ K) (i : ρ) (hi : (H *ᵥ F) i ≠ 0) : ∃ q ∈ K, H i q ≠ 0 := by
  have hi' : ∑ q, H i q * F q ≠ 0 := by simpa [mulVec, dotProduct] using hi
  obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hi'
  exact ⟨q, hF q (right_ne_zero_of_mul hq), left_ne_zero_of_mul hq⟩

variable [DecidableEq ι]

/-- The total weight of the flips of the list `l` supported in `K`. -/
def flipWeightIn (K : Finset ι) (l : List (ι → F2)) : ℕ :=
  (l.map fun F ↦ if ∀ q, F q ≠ 0 → q ∈ K then hammingNorm F else 0).sum

/-- **Accounting of the flips inside a separated set** (FGL, arXiv:1808.03821, §4). Suppose
every flip applied by the decoder on `s` is either supported in `K` or has syndrome vanishing on
the checks next to `K`, and every flip of `𝓕` has weight at most `M`. Then the flips supported in
`K` have total weight at most `M` times the weight of `s` next to `K`: each of them lowers that
weight by at least one, and the others leave it unchanged. -/
theorem flipWeightIn_run_le (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) {M : ℕ}
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M) (K : Finset ι) (s : ρ → F2)
    (hsep : ∀ F ∈ run H 𝓕 s, (∀ q, F q ≠ 0 → q ∈ K) ∨
      ∀ i, (∃ q ∈ K, H i q ≠ 0) → (H *ᵥ F) i = 0) :
    flipWeightIn K (run H 𝓕 s) ≤ M * nearWt H K s := by
  induction hn : hammingNorm s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h : (improving H 𝓕 s).Nonempty
    · have hlt := hammingNorm_add_best_lt H 𝓕 s h
      rw [hn] at hlt
      rw [run_of_nonempty H 𝓕 s h] at hsep ⊢
      have ih' := ih _ hlt _ (fun F' hF' ↦ hsep F' (List.mem_cons_of_mem _ hF')) rfl
      have hFM : hammingNorm (best H 𝓕 s h) ≤ M := hM _ (mem_filter.1 (best_mem H 𝓕 s h)).1
      have hlt' := hammingNorm_add_best_lt H 𝓕 s h
      generalize best H 𝓕 s h = F at hlt' hFM hsep ih' ⊢
      unfold flipWeightIn at ih' ⊢
      rw [List.map_cons, List.sum_cons]
      by_cases hK : ∀ q, F q ≠ 0 → q ∈ K
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hK)]
        have hfar' := farWt_add_of_far_eq_zero H K s (H *ᵥ F)
          (near_of_mulVec_ne_zero H hK)
        have e1 := hammingNorm_eq_nearWt_add_farWt H K s
        have e2 := hammingNorm_eq_nearWt_add_farWt H K (s + H *ᵥ F)
        have hnear : nearWt H K (s + H *ᵥ F) + 1 ≤ nearWt H K s := by omega
        have := Nat.mul_le_mul_left M hnear
        rw [mul_add, mul_one] at this
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hK), zero_add]
        have hfar := (hsep F List.mem_cons_self).resolve_left hK
        rwa [nearWt_add_of_near_eq_zero H K s _ hfar] at ih'
    · rw [run_of_not H 𝓕 s h]
      simp [flipWeightIn]

omit [DecidableEq ι] in
/-- The qubits covered by the flips of `l` that satisfy `P` number at most the total weight of
these flips. -/
theorem card_filter_exists_le (l : List (ι → F2)) (P : (ι → F2) → Prop) [DecidablePred P] :
    (univ.filter fun q ↦ ∃ F ∈ l, P F ∧ F q ≠ 0).card ≤
      (l.map fun F ↦ if P F then hammingNorm F else 0).sum := by
  classical
  induction l with
  | nil => simp
  | cons F l ih =>
    rw [List.map_cons, List.sum_cons]
    have hsub : (univ.filter fun q ↦ ∃ F' ∈ F :: l, P F' ∧ F' q ≠ 0) ⊆
        (univ.filter fun q ↦ P F ∧ F q ≠ 0) ∪ univ.filter fun q ↦ ∃ F' ∈ l, P F' ∧ F' q ≠ 0 := by
      intro q hq
      obtain ⟨F', hF', hP, hq'⟩ := (mem_filter.1 hq).2
      rcases List.mem_cons.1 hF' with rfl | hF'
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hP, hq'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, F', hF', hP, hq'⟩)
    have h1 : (univ.filter fun q ↦ P F ∧ F q ≠ 0).card ≤ if P F then hammingNorm F else 0 := by
      by_cases hP : P F
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hP)]
        exact card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2.2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
        simp [hP]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 ih))

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate where the sum of a list of vectors is nonzero is in the support of one of
them. -/
theorem exists_mem_of_sum_apply_ne_zero (l : List (ι → F2)) (q : ι) (h : l.sum q ≠ 0) :
    ∃ F ∈ l, F q ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons F l ih =>
    rw [List.sum_cons, Pi.add_apply] at h
    by_cases hF : F q = 0
    · rw [hF, zero_add] at h
      obtain ⟨F', hF', h'⟩ := ih h
      exact ⟨F', List.mem_cons_of_mem _ hF', h'⟩
    · exact ⟨F, List.mem_cons_self, hF⟩

/-- The restriction of `x` to the coordinates in `K`. -/
def restrict (K : Finset ι) (x : ι → F2) : ι → F2 := fun q ↦ if q ∈ K then x q else 0

/-- A restriction to `K` has weight at most `|K|`. -/
theorem hammingNorm_restrict_le_card (K : Finset ι) (x : ι → F2) :
    hammingNorm (restrict K x) ≤ K.card := by
  refine card_le_card fun q hq ↦ ?_
  have := (mem_filter.1 hq).2
  simp only [restrict] at this
  by_contra hqK
  exact this (ite_eq_right_of_eq_false _ _ (eq_false hqK))

/-- If an improving flip for `a` is added to a syndrome `a + b` with `b` vanishing on the
support of `a`, it improves `a + b` at least as much (FGL, arXiv:1808.03821, §4: the other
clusters do not obstruct a flip that improves one cluster). -/
theorem hammingNorm_add_add_le {κ : Type*} [Fintype κ] (a b f : κ → F2)
    (hab : ∀ i, a i ≠ 0 → b i = 0) :
    hammingNorm (a + b + f) + hammingNorm a ≤ hammingNorm (a + f) + hammingNorm (a + b) := by
  have key : ∀ x y z : F2, (x ≠ 0 → y = 0) →
      (if x + y + z ≠ 0 then 1 else 0) + (if x ≠ 0 then 1 else 0) ≤
        (if x + z ≠ 0 then 1 else 0) + (if x + y ≠ 0 then 1 else 0) := by decide
  simp only [hammingNorm, card_filter, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ key (a i) (b i) (f i) (hab i)

/-! ### The decoder on sparse fault sets -/

/-- **The small-set-flip decoder corrects every error supported in a sparse fault set** (FGL,
arXiv:1808.03821, §4, the deterministic part of the proof of Theorem 2; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.1, L504 and §5, L724). Let `S` be a space of stabilizers, `G` a graph on
the qubits in which qubits sharing a check of `H` or lying in one flip of `𝓕` are adjacent, every
flip of weight at most `M`, every column of `H` of weight at most `Δ`. Assume

* (robustness) every `ε` with `|ε| ≤ W` and `H ε ≠ 0` has a nonzero flip `F ∈ 𝓕` with
  `|F| + c |H (ε + F)| ≤ c |H ε|`;
* (distance) every `ε` with `|ε| ≤ W` and `H ε = 0` lies in `S`;
* `d ≤ W + 1`, and no connected set `C` of at least `d` qubits has
  `|C| ≤ (1 + M Δ) |C ∩ Φ|`.

Then every error `e` supported in `Φ` is corrected: the decoder clears the syndrome and its output
differs from `e` by an element of `S`. -/
theorem add_decoder_mem_of_sparse (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2))
    (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) {c W M Δ d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hdW : d ≤ W + 1) (Φ : Finset ι)
    (hΦ : ¬ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ (1 + M * Δ) * (C ∩ Φ).card)
    (e : ι → F2) (he : ∀ q, e q ≠ 0 → q ∈ Φ) :
    H *ᵥ (e + decoder H 𝓕 (H *ᵥ e)) = 0 ∧ e + decoder H 𝓕 (H *ᵥ e) ∈ S := by
  set l := run H 𝓕 (H *ᵥ e) with hl
  have hlmem := mem_and_ne_zero_of_mem_run H 𝓕 (H *ᵥ e)
  rw [← hl] at hlmem
  rw [decoder_eq_sum_run, ← hl]
  set r := e + l.sum with hr
  set U : Finset ι := Φ ∪ univ.filter fun q ↦ ∃ F ∈ l, F q ≠ 0 with hU
  have hFU : ∀ F ∈ l, ∀ q, F q ≠ 0 → q ∈ U := fun F hF q hq ↦
    mem_union_right _ (mem_filter.2 ⟨mem_univ _, F, hF, hq⟩)
  have hrU : ∀ q, r q ≠ 0 → q ∈ U := by
    intro q hq
    by_cases heq : e q = 0
    · rw [hr, Pi.add_apply, heq, zero_add] at hq
      obtain ⟨F, hF, hFq⟩ := exists_mem_of_sum_apply_ne_zero l q hq
      exact hFU F hF q hFq
    · exact mem_union_left _ (he q heq)
  -- closure of a component under sharing a check
  have hclos : ∀ {q₀ q q' : ι} (i : ρ), q ∈ G.compIn U q₀ → q' ∈ U → H i q ≠ 0 →
      H i q' ≠ 0 → q' ∈ G.compIn U q₀ := by
    intro q₀ q q' i hq hq' hi hi'
    by_cases hqq : q = q'
    · exact hqq ▸ hq
    · exact SimpleGraph.compIn_isolated hq hq' (hcheck i q q' hqq hi hi')
  -- the syndrome next to a component sees only the component
  have hloc : ∀ {q₀ : ι} (x : ι → F2), (∀ q, x q ≠ 0 → q ∈ U) → ∀ (i : ρ) (q : ι),
      q ∈ G.compIn U q₀ → H i q ≠ 0 →
      (H *ᵥ x) i = (H *ᵥ restrict (G.compIn U q₀) x) i := by
    intro q₀ x hx i q hq hi
    simp only [mulVec, dotProduct, restrict]
    refine sum_congr rfl fun q' _ ↦ ?_
    by_cases hq' : q' ∈ G.compIn U q₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq')]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq'), mul_zero]
      by_contra h
      exact hq' (hclos i hq (hx q' (right_ne_zero_of_mul h)) hi (left_ne_zero_of_mul h))
  -- every component is small
  have hsmall : ∀ q₀ ∈ U, (G.compIn U q₀).card < d := by
    intro q₀ hq₀
    set K := G.compIn U q₀ with hK
    have hKU : K ⊆ U := SimpleGraph.compIn_subset G U q₀
    -- a flip meeting `K` lies in `K`
    have hin : ∀ F ∈ l, ∀ q ∈ K, F q ≠ 0 → ∀ q', F q' ≠ 0 → q' ∈ K := by
      intro F hF q hq hFq q' hFq'
      by_cases hqq : q = q'
      · exact hqq ▸ hq
      · exact SimpleGraph.compIn_isolated hq (hFU F hF q' hFq')
          (hflip F (hlmem F hF).1 q q' hqq hFq hFq')
    have hsep : ∀ F ∈ l, (∀ q, F q ≠ 0 → q ∈ K) ∨
        ∀ i, (∃ q ∈ K, H i q ≠ 0) → (H *ᵥ F) i = 0 := by
      intro F hF
      by_cases hm : ∃ q ∈ K, F q ≠ 0
      · obtain ⟨q, hq, hFq⟩ := hm
        exact Or.inl (hin F hF q hq hFq)
      · refine Or.inr fun i ⟨q, hq, hi⟩ ↦ ?_
        simp only [mulVec, dotProduct]
        refine sum_eq_zero fun q' _ ↦ ?_
        by_contra h
        exact hm ⟨q', hclos i hq (hFU F hF q' (right_ne_zero_of_mul h)) hi
          (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩
    have hacc := flipWeightIn_run_le H 𝓕 hM K (H *ᵥ e) (by rw [← hl]; exact hsep)
    rw [← hl] at hacc
    -- the initial syndrome next to `K`
    have hnear : nearWt H K (H *ᵥ e) ≤ Δ * (K ∩ Φ).card := by
      have hsub : (univ.filter fun i ↦ (H *ᵥ e) i ≠ 0 ∧
          (K.filter fun q ↦ H i q ≠ 0).Nonempty) ⊆
          univ.filter fun i ↦ (H *ᵥ restrict K e) i ≠ 0 := by
        intro i hi
        obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
        obtain ⟨q, hq, hiq⟩ := (filter_nonempty_iff H K i).1 h2
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rwa [← hloc e (fun q hq ↦ mem_union_left _ (he q hq)) i q hq hiq]
      have h2 := hammingNorm_mulVec_le H hcol (restrict K e)
      have h3 : hammingNorm (restrict K e) ≤ (K ∩ Φ).card := by
        refine card_le_card fun q hq ↦ ?_
        have := (mem_filter.1 hq).2
        simp only [restrict] at this
        by_cases hqK : q ∈ K
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hqK)] at this
          exact mem_inter.2 ⟨hqK, he q this⟩
        · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hqK)) this
      exact (card_le_card hsub).trans (h2.trans (Nat.mul_le_mul_left Δ h3))
    -- the size of `K`
    have hcard : K.card ≤ (K ∩ Φ).card + flipWeightIn K l := by
      have hsub : K ⊆ (K ∩ Φ) ∪
          univ.filter fun q ↦ ∃ F ∈ l, (∀ q', F q' ≠ 0 → q' ∈ K) ∧ F q ≠ 0 := by
        intro q hq
        rcases mem_union.1 (hKU hq) with hΦ' | hq'
        · exact mem_union_left _ (mem_inter.2 ⟨hq, hΦ'⟩)
        · obtain ⟨F, hF, hFq⟩ := (mem_filter.1 hq').2
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, F, hF, hin F hF q hq hFq, hFq⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_filter_exists_le l _) _))
    have hconn : G.IsConnectedFinset K := SimpleGraph.isConnectedFinset_compIn hq₀
    by_contra hge
    refine hΦ ⟨K, not_lt.1 hge, hconn, ?_⟩
    have := Nat.mul_le_mul_left M hnear
    calc K.card ≤ (K ∩ Φ).card + M * (Δ * (K ∩ Φ).card) := by omega
      _ = (1 + M * Δ) * (K ∩ Φ).card := by ring
  -- the final syndrome is zero
  have hstop := le_hammingNorm_add_decoder H 𝓕 (H *ᵥ e)
  rw [decoder_eq_sum_run, ← hl, ← mulVec_add, ← hr] at hstop
  have hzero : H *ᵥ r = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hi' : ∑ q, H i q * r q ≠ 0 := by simpa [mulVec, dotProduct] using hi
    obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hi'
    have hqU := hrU q (right_ne_zero_of_mul hq)
    set K := G.compIn U q with hK
    have hqK : q ∈ K := SimpleGraph.self_mem_compIn hqU
    set rK := restrict K r
    have hiK : (H *ᵥ rK) i ≠ 0 := by
      rw [← hloc r hrU i q hqK (left_ne_zero_of_mul hq)]
      exact hi
    have hrK0 : H *ᵥ rK ≠ 0 := fun h ↦ hiK (by rw [h, Pi.zero_apply])
    have hwK : hammingNorm rK ≤ W := by
      have h1 : hammingNorm rK ≤ K.card := hammingNorm_restrict_le_card K r
      have h2 : K.card < d := hsmall q hqU
      omega
    obtain ⟨F, hF, hF0, hFc⟩ := hrob rK hwK hrK0
    have hpos := hammingNorm_pos_iff.2 hF0
    have hltK : hammingNorm (H *ᵥ rK + H *ᵥ F) < hammingNorm (H *ᵥ rK) := by
      rw [← mulVec_add]
      by_contra hn'
      replace hn' := not_lt.1 hn'
      have := Nat.mul_le_mul_left c hn'
      omega
    have hab : ∀ j, (H *ᵥ rK) j ≠ 0 → (H *ᵥ r - H *ᵥ rK) j = 0 := by
      intro j hj
      obtain ⟨q', hq'K, hjq'⟩ := near_of_mulVec_ne_zero H (K := K)
        (fun q' hq' ↦ by
          by_contra hn
          exact hq' (ite_eq_right_of_eq_false _ _ (eq_false hn))) j hj
      rw [Pi.sub_apply, hloc r hrU j q' hq'K hjq', sub_self]
    have key := hammingNorm_add_add_le (H *ᵥ rK) (H *ᵥ r - H *ᵥ rK) (H *ᵥ F) hab
    rw [add_sub_cancel] at key
    have := hstop F hF
    omega
  refine ⟨hzero, ?_⟩
  -- the residual is the sum of its restrictions to the components, each a stabilizer
  have hcomp : ∀ K ∈ U.image (G.compIn U), restrict K r ∈ S := by
    intro K hK
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hK
    refine hdist _ ?_ ?_
    · have h1 := hammingNorm_restrict_le_card (G.compIn U q₀) r
      have h2 := hsmall q₀ hq₀
      omega
    · funext i
      by_contra hne
      obtain ⟨q, hqK, hiq⟩ := near_of_mulVec_ne_zero H (K := G.compIn U q₀)
        (fun q' hq' ↦ by
          by_contra hn
          exact hq' (ite_eq_right_of_eq_false _ _ (eq_false hn))) i hne
      rw [← hloc r hrU i q hqK hiq, hzero] at hne
      exact hne rfl
  have hsum : r = ∑ K ∈ U.image (G.compIn U), restrict K r := by
    funext q
    rw [Finset.sum_apply]
    by_cases hqU : q ∈ U
    · rw [sum_eq_single (G.compIn U q)]
      · simp only [restrict]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (SimpleGraph.self_mem_compIn hqU))]
      · intro K hK hne
        obtain ⟨q₀, -, rfl⟩ := mem_image.1 hK
        simp only [restrict]
        refine ite_eq_right_of_eq_false _ _ (eq_false fun hq ↦ hne ?_)
        exact (SimpleGraph.compIn_eq_of_mem hq).symm
      · intro h
        exact absurd (mem_image_of_mem _ hqU) h
    · have hr0 : r q = 0 := by
        by_contra h
        exact hqU (hrU q h)
      rw [hr0]
      refine (sum_eq_zero fun K _ ↦ ?_).symm
      simp only [restrict, hr0, ite_self]
  rw [hsum]
  exact Submodule.sum_mem S hcomp

end SmallSetFlip
