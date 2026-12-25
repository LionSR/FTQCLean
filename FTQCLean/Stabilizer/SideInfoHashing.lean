/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.DegenerateHashing

/-!
# Hashing with side information, and the achievability of the DiVincenzo–Shor–Smolin rate

DiVincenzo, Shor and Smolin showed that degenerate codes beat the hashing bound: concatenate an
inner repetition code of `m` qubits with an outer random stabilizer code. Each inner block turns
`m` uses of the channel into one logical qubit with a Pauli error class `L`, and the inner
syndrome `S` of the block is known to the receiver. The outer code then faces a Pauli channel
with *side information*: the pairs `(S_i, L_i)` of the `n` blocks are independent with a joint
distribution `q`, the receiver learns `S = (S_i)` and the outer syndrome of `L = (L_i)`, and has
to find the class of `L` modulo the outer stabilizer. This file proves the hashing bound with
side information (`sideInfo_hashing_bound`): random outer stabilizer codes achieve every rate

  `R < 1 - H(L | S) / log 2`,

where `H(L | S) = H(S, L) - H(S)` is the conditional entropy (natural units,
`condEntropy`). Applied to the three-qubit repetition code under depolarizing noise
(`FTQCLean.Stabilizer.DegenerateHashing`), this is the achievability of the DSS rate
`(1 - H₂(L | S))/3` per physical qubit (`dss_rate_achievable`), which is positive at `p = 0.19`
where the hashing rate is negative (`dss_beats_hashing`).

The proof is the random-coding argument of `FTQCLean.Stabilizer.HashingBound` with a typical set
for every value of the side information:

* **Conditional typical sets** (`typicalFiber q δ s`): the errors `v` such that the pair
  `(s, v)` has all letters of positive probability and conditional surprisal
  `-log P(v | s) ≤ n (H(L|S) + δ)`. Each has at most `e^{n (H(L|S) + δ)}` elements
  (`card_typicalFiber_le`), and together they carry probability at least `1 - Var / (n δ²)`
  (`sum_sum_typicalFiber_ge`, Chebyshev's inequality for the conditional surprisal of the iid
  pairs).
* **Random codes** (`exists_numLogical_eq_sum_sum_confusable_le`): averaging over all `[[n, k]]`
  codes, some code has few confusable pairs in every fiber simultaneously:
  `∑_s ∑_{e ∈ T_s} P(s, e) #{f ∈ T_s confusable with e} ≤ max_s |T_s| 2^k / 2^n`.
* **Decoding** (`sideDecoder`): given the side information `s`, return an element of the fiber
  `T_s` with the observed syndrome. It fails with probability at most
  `Var / (n δ²) + e^{n (H + δ)} 2^k / 2^n` (`exists_sideInfo_succProb_ge`).

**Physical model** (`physSuccProb`). For the repetition code the success probability is computed
over the independent depolarizing errors of the `3n` physical qubits: the decoder sees the inner
syndromes `repSyndrome` of all blocks and the outer syndrome of the logical classes `repLogical`,
and succeeds if its estimate equals the logical class up to an outer stabilizer. By the
push-forward identity `physSuccProb_eq` this is the success probability of the side-information
channel with `q = repJoint p`.

**Scope.** The outer syndrome of the logical classes is the syndrome of the outer stabilizers
lifted to the physical qubits through the logical operators `X̄ = XXX`, `Z̄ = Z₁` of the inner
code. That this measurement is a stabilizer measurement of the concatenated `[[3n, k]]` code (so
that the decoder is a decoder of a single stabilizer code) is proved in
`FTQCLean.Quantum.Channel.DSSCapacity` (`exists_physSuccProb_le_succProb_catHat`), which also
turns the rate into the capacity bound `dssRate_le_quantumCapacity_depolarizingChannel`.

Sources: D. P. DiVincenzo, P. W. Shor, J. A. Smolin, *Quantum-channel capacity of very noisy
channels*, Phys. Rev. A 57 (1998) 830; G. Smith, J. A. Smolin, *Degenerate quantum codes for Pauli
channels*, Phys. Rev. Lett. 98 (2007) 030501 (the rate `(1 - H(L | S))/m` as hashing with side
information); C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, W. K. Wootters, *Mixed-state
entanglement and quantum error correction*, Phys. Rev. A 54 (1996) 3824; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Chapter 19.

## Main definitions

* `sideMarginal q`, `condEntropy q`, `condSurprisal q`, `condSurprisalVar q`.
* `sideProb q s v`: the probability of side information `s` and error `v` on `n` positions.
* `condTypical q δ`, `typicalFiber q δ s`: conditional typical sets.
* `sideDecoder σ q δ`, `sideSuccProb S σ q D`: decoding with side information.
* `physSuccProb p S σ D`: the success probability over physical depolarizing errors for the
  concatenation with the three-qubit repetition code.

## Main statements

* `condEntropy_nonneg`, `sum_mul_condSurprisal`.
* `card_typicalFiber_le`, `sum_sum_typicalFiber_ge`: the fibers are small and likely.
* `exists_numLogical_eq_sum_sum_confusable_le`: random codes, uniformly over the fibers.
* `exists_sideInfo_succProb_ge`: the finite-length estimate.
* `sideInfo_hashing_bound`: **the hashing bound with side information**, `R < 1 - H₂(L | S)`.
* `physSuccProb_eq`: the physical model is the side-information channel `repJoint p`.
* `dss_achievable`, `dss_rate_achievable`: **the DSS rate is achievable**.
* `dss_beats_hashing`: a positive rate is achieved at `p = 0.19`, where hashing gives none.
-/

open Finset

namespace StabCode

open CosetDecoding IIDProb

/-! ### Conditional entropy -/

section CondEntropy

variable {Λ : Type}

/-- The marginal distribution `q_S(s) = ∑_a q(s, a)` of the side information. -/
noncomputable def sideMarginal (q : Λ × (F2 × F2) → ℝ) (s : Λ) : ℝ :=
  ∑ a, q (s, a)

/-- The **conditional entropy** `H(L | S) = H(S, L) - H(S)` of the Pauli error given the side
information, in natural units. -/
noncomputable def condEntropy [Fintype Λ] (q : Λ × (F2 × F2) → ℝ) : ℝ :=
  DiscreteEntropy.H q - DiscreteEntropy.H (sideMarginal q)

/-- The conditional surprisal `-log q(s, a) + log q_S(s) = -log P(a | s)`. -/
noncomputable def condSurprisal (q : Λ × (F2 × F2) → ℝ) (x : Λ × (F2 × F2)) : ℝ :=
  -Real.log (q x) + Real.log (sideMarginal q x.1)

/-- The variance of the conditional surprisal. -/
noncomputable def condSurprisalVar [Fintype Λ] (q : Λ × (F2 × F2) → ℝ) : ℝ :=
  ∑ x, q x * (condSurprisal q x - condEntropy q) ^ 2

/-- The conditional entropy is the mean of the conditional surprisal. -/
theorem sum_mul_condSurprisal [Fintype Λ] (q : Λ × (F2 × F2) → ℝ) :
    ∑ x, q x * condSurprisal q x = condEntropy q := by
  simp only [condSurprisal, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ x, q x * Real.log (q x) = -DiscreteEntropy.H q := by
    simp only [DiscreteEntropy.H, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
  have h2 : ∑ x, q x * Real.log (sideMarginal q x.1) = -DiscreteEntropy.H (sideMarginal q) := by
    rw [Fintype.sum_prod_type]
    simp only [DiscreteEntropy.H, Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul]
    rfl
  rw [h1, h2, condEntropy]
  ring

theorem sideMarginal_nonneg {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x) (s : Λ) :
    0 ≤ sideMarginal q s :=
  Finset.sum_nonneg fun a _ ↦ hq (s, a)

theorem le_sideMarginal {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x) (x : Λ × (F2 × F2)) :
    q x ≤ sideMarginal q x.1 :=
  Finset.single_le_sum (f := fun a ↦ q (x.1, a)) (fun _ _ ↦ hq _) (Finset.mem_univ x.2)

/-- The conditional surprisal of a letter of positive probability is nonnegative. -/
theorem condSurprisal_nonneg {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x)
    {x : Λ × (F2 × F2)} (hx : 0 < q x) : 0 ≤ condSurprisal q x := by
  have := Real.log_le_log hx (le_sideMarginal hq x)
  rw [condSurprisal]
  linarith

/-- `H(L | S) ≥ 0`. -/
theorem condEntropy_nonneg [Fintype Λ] {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x) :
    0 ≤ condEntropy q := by
  rw [← sum_mul_condSurprisal]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rcases (hq x).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · exact mul_nonneg h.le (condSurprisal_nonneg hq h)

theorem condSurprisalVar_nonneg [Fintype Λ] {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x) :
    0 ≤ condSurprisalVar q :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hq x) (sq_nonneg _)

end CondEntropy

/-! ### Conditional typical sets -/

section Typical

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι]

/-- The pairs of side information and Pauli error, as a string of letters. -/
def pairUp (s : ι → Λ) (v : Symp ι F2) : ι → Λ × (F2 × F2) :=
  fun i ↦ (s i, sympEquivPi v i)

/-- `(s, v) ↦ pairUp s v` is a bijection. -/
def pairEquiv : (ι → Λ) × Symp ι F2 ≃ (ι → Λ × (F2 × F2)) :=
  (Equiv.prodCongr (Equiv.refl _) sympEquivPi).trans (Equiv.arrowProdEquivProdArrow ι _ _).symm

omit [Fintype ι] [DecidableEq ι] in
theorem pairEquiv_apply (s : ι → Λ) (v : Symp ι F2) : pairEquiv (s, v) = pairUp s v :=
  rfl

/-- The joint probability of the side information `s` and the error `v`. -/
noncomputable def sideProb (q : Λ × (F2 × F2) → ℝ) (s : ι → Λ) (v : Symp ι F2) : ℝ :=
  ∏ i, q (pairUp s v i)

omit [DecidableEq ι] in
theorem sideProb_nonneg {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x) (s : ι → Λ)
    (v : Symp ι F2) : 0 ≤ sideProb q s v :=
  Finset.prod_nonneg fun _ _ ↦ hq _

/-- The total probability of all errors with side information `s` is `∏ q_S(s_i)`. -/
theorem sum_sideProb (q : Λ × (F2 × F2) → ℝ) (s : ι → Λ) :
    ∑ v, sideProb q s v = ∏ i, sideMarginal q (s i) := by
  rw [← sympEquivPi.symm.sum_comp]
  simp only [sideProb, pairUp, Equiv.apply_symm_apply, sideMarginal]
  exact (Fintype.prod_sum fun i a ↦ q (s i, a)).symm

/-- The joint distribution is a probability distribution. -/
theorem sum_sum_sideProb [Fintype Λ] {q : Λ × (F2 × F2) → ℝ}
    (hq1 : ∑ x, q x = 1) :
    ∑ s, ∑ v, sideProb (ι := ι) q s v = 1 := by
  simp only [sum_sideProb]
  rw [← Fintype.prod_sum]
  simp only [sideMarginal]
  rw [← Fintype.sum_prod_type', hq1, Finset.prod_const_one]

/-- The conditionally typical strings: all letters have positive probability and the conditional
surprisal is at most `n (H(L | S) + δ)`. -/
noncomputable def condTypical [Fintype Λ] (q : Λ × (F2 × F2) → ℝ) (δ : ℝ) :
    Finset (ι → Λ × (F2 × F2)) :=
  univ.filter fun x ↦ (∀ i, 0 < q (x i)) ∧
    ∑ i, condSurprisal q (x i) ≤ Fintype.card ι * (condEntropy q + δ)

/-- The fiber of the conditional typical set over the side information `s`. -/
noncomputable def typicalFiber [Fintype Λ] [DecidableEq Λ] (q : Λ × (F2 × F2) → ℝ) (δ : ℝ)
    (s : ι → Λ) :
    Finset (Symp ι F2) :=
  univ.filter fun v ↦ pairUp s v ∈ condTypical q δ

/-- **Each fiber has at most `e^{n (H(L|S) + δ)}` elements**: each of its errors has conditional
probability `P(v | s) ≥ e^{-n (H(L|S) + δ)}`. -/
theorem card_typicalFiber_le [Fintype Λ] [DecidableEq Λ] {q : Λ × (F2 × F2) → ℝ}
    (hq : ∀ x, 0 ≤ q x) (δ : ℝ)
    (s : ι → Λ) :
    (#(typicalFiber q δ s) : ℝ) ≤ Real.exp (Fintype.card ι * (condEntropy q + δ)) := by
  set c := Fintype.card ι * (condEntropy q + δ)
  rcases (typicalFiber q δ s).eq_empty_or_nonempty with h | ⟨v₀, hv₀⟩
  · rw [h, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  have hv₀' := (Finset.mem_filter.1 hv₀).2
  simp only [condTypical, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀'
  have hS : ∀ i, 0 < sideMarginal q (s i) := fun i ↦
    lt_of_lt_of_le (hv₀'.1 i) (le_sideMarginal hq (pairUp s v₀ i))
  set Z := ∏ i, sideMarginal q (s i)
  have hZ : 0 < Z := Finset.prod_pos fun i _ ↦ hS i
  -- each element of the fiber has probability at least `e^{-c} Z`
  have hlow : ∀ v ∈ typicalFiber q δ s, Real.exp (-c) * Z ≤ sideProb q s v := by
    intro v hv
    have hv' := (Finset.mem_filter.1 hv).2
    simp only [condTypical, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    obtain ⟨hpos, hsum⟩ := hv'
    have hP : 0 < sideProb q s v := Finset.prod_pos fun i _ ↦ hpos i
    have hlog : Real.log (sideProb q s v) - Real.log Z = -∑ i, condSurprisal q (pairUp s v i) := by
      rw [sideProb, Real.log_prod (fun i _ ↦ (hpos i).ne'),
        Real.log_prod (fun i _ ↦ (hS i).ne')]
      simp only [condSurprisal, pairUp, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    have h1 : -c ≤ Real.log (sideProb q s v) - Real.log Z := by rw [hlog]; linarith
    have h2 : Real.exp (-c) ≤ sideProb q s v / Z := by
      rw [← Real.log_div hP.ne' hZ.ne'] at h1
      calc Real.exp (-c) ≤ Real.exp (Real.log (sideProb q s v / Z)) := Real.exp_le_exp.2 h1
        _ = sideProb q s v / Z := Real.exp_log (div_pos hP hZ)
    rwa [le_div_iff₀ hZ] at h2
  have hsum : (#(typicalFiber q δ s) : ℝ) * (Real.exp (-c) * Z) ≤ Z := by
    calc (#(typicalFiber q δ s) : ℝ) * (Real.exp (-c) * Z)
        = ∑ _v ∈ typicalFiber q δ s, Real.exp (-c) * Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ typicalFiber q δ s, sideProb q s v := Finset.sum_le_sum hlow
      _ ≤ ∑ v, sideProb q s v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
            sideProb_nonneg hq s v
      _ = Z := sum_sideProb q s
  have hE : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : (#(typicalFiber q δ s) : ℝ) * Real.exp (-c) ≤ 1 := by
    have h4 : (#(typicalFiber q δ s) : ℝ) * Real.exp (-c) * Z ≤ 1 * Z := by
      rw [mul_assoc, one_mul]
      exact hsum
    exact le_of_mul_le_mul_right h4 hZ
  nlinarith [Real.exp_pos (-c), Real.exp_pos c]

/-- **The fibers carry almost all the probability**:
`∑_s ∑_{v ∈ T_s} P(s, v) ≥ 1 - Var / (n δ²)`. -/
theorem sum_sum_typicalFiber_ge [Fintype Λ] [DecidableEq Λ] {q : Λ × (F2 × F2) → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) {δ : ℝ} (hδ : 0 < δ) (hn : 0 < Fintype.card ι) :
    1 - condSurprisalVar q / (Fintype.card ι * δ ^ 2) ≤
      ∑ s : ι → Λ, ∑ v ∈ typicalFiber q δ s, sideProb q s v := by
  classical
  have hn' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
  have ht : 0 < (Fintype.card ι : ℝ) * δ := mul_pos hn' hδ
  -- the fibers are the typical set, transported along `pairEquiv`
  have hfib : ∑ s : ι → Λ, ∑ v ∈ typicalFiber q δ s, sideProb q s v =
      ∑ x ∈ condTypical (ι := ι) q δ, ∏ i, q (x i) := by
    have e1 : ∀ s, ∑ v ∈ typicalFiber q δ s, sideProb q s v = ∑ v,
        if pairEquiv (s, v) ∈ condTypical (ι := ι) q δ then ∏ i, q (pairEquiv (s, v) i)
        else 0 := fun s ↦ by
      rw [typicalFiber, Finset.sum_filter]
      rfl
    simp_rw [e1]
    rw [← Fintype.sum_prod_type' (f := fun s v ↦ if pairEquiv (s, v) ∈ condTypical (ι := ι) q δ
      then ∏ i, q (pairEquiv (s, v) i) else 0),
      Equiv.sum_comp pairEquiv (fun x ↦ if x ∈ condTypical (ι := ι) q δ then ∏ i, q (x i)
        else 0), Finset.sum_ite_mem, Finset.univ_inter]
  rw [hfib]
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (· ∈ condTypical (ι := ι) q δ)
    (fun x : ι → Λ × (F2 × F2) ↦ ∏ i, q (x i))
  rw [sum_prod, hq1, one_pow, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsplit
  set g : Λ × (F2 × F2) → ℝ := fun x ↦ condSurprisal q x - condEntropy q
  have hg : ∑ x, q x * g x = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, sum_mul_condSurprisal, ← Finset.sum_mul, hq1,
      one_mul, sub_self]
  have hcomp : ∑ x ∈ univ.filter (fun x ↦ x ∉ condTypical (ι := ι) q δ), ∏ i, q (x i) ≤
      condSurprisalVar q / (Fintype.card ι * δ ^ 2) :=
    calc ∑ x ∈ univ.filter (fun x ↦ x ∉ condTypical (ι := ι) q δ), ∏ i, q (x i)
        = ∑ x ∈ (univ.filter (fun x ↦ x ∉ condTypical (ι := ι) q δ)).filter
            (fun x ↦ ∏ i, q (x i) ≠ 0), ∏ i, q (x i) := (Finset.sum_filter_ne_zero _).symm
      _ ≤ ∑ x ∈ univ.filter (fun x : ι → Λ × (F2 × F2) ↦
            Fintype.card ι * δ ≤ |∑ i, g (x i)|), ∏ i, q (x i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦
            Finset.prod_nonneg fun i _ ↦ hq _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨hx1, hx2⟩ := hx
          have hpos : ∀ i, 0 < q (x i) := fun i ↦
            lt_of_le_of_ne (hq _) (Ne.symm (Finset.prod_ne_zero_iff.1 hx2 i (Finset.mem_univ i)))
          simp only [condTypical, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_le] at hx1
          have h1 := hx1 hpos
          have h2 : ∑ i, g (x i) = ∑ i, condSurprisal q (x i) - Fintype.card ι * condEntropy q := by
            simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          refine le_trans ?_ (le_abs_self _)
          rw [h2]
          linarith
      _ ≤ Fintype.card ι * (∑ x, q x * g x ^ 2) / (Fintype.card ι * δ) ^ 2 :=
          sum_filter_le_abs_sum_le q g hq hq1 hg ht
      _ = condSurprisalVar q / (Fintype.card ι * δ ^ 2) := by
          have : ∑ x, q x * g x ^ 2 = condSurprisalVar q := rfl
          rw [this]
          field_simp
  linarith

end Typical

/-! ### Random codes against a family of typical sets -/

section RandomCodes

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Random stabilizer codes against a family of sets.** For weights `p s v ≥ 0` of total mass
at most one, sets `T s` of at most `B` errors each and `k ≤ n`, some `[[n, k]]` stabilizer code
has `∑_s ∑_{e ∈ T s} p s e · #{f ∈ T s : f - e ∈ N̂(S) \ Ŝ} ≤ B 2^k / 2^n`. The proof averages
over all `[[n, k]]` codes, as for one set (`exists_numLogical_eq_sum_confusable_le`). -/
theorem exists_numLogical_eq_sum_sum_confusable_le {κ : Type} [Fintype κ] {k : ℕ}
    (hk : k ≤ Fintype.card ι) {p : κ → Symp ι F2 → ℝ} (hp : ∀ s v, 0 ≤ p s v)
    (hp1 : ∑ s, ∑ v, p s v ≤ 1) (T : κ → Finset (Symp ι F2)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s, (#(T s) : ℝ) ≤ B) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ s, ∑ e ∈ T s, p s e *
        (confusableCount S.hat.toAddSubgroup (Symp.dual S.hat).toAddSubgroup (T s) e : ℝ) ≤
        B * 2 ^ k / 2 ^ Fintype.card ι := by
  classical
  let : Fintype (StabCode ι) := Fintype.ofFinite _
  set n := Fintype.card ι
  set 𝒞 : Finset (StabCode ι) := univ.filter fun S ↦ S.numLogical = k with h𝒞def
  have h𝒞 : #𝒞 = Nat.card {S : StabCode ι // S.numLogical = k} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set P : Symp ι F2 → Symp ι F2 → StabCode ι → Prop := fun e f S ↦
    f - e ∈ (Symp.dual S.hat).toAddSubgroup ∧ f - e ∉ S.hat.toAddSubgroup with hPdef
  have hpair : ∀ e f : Symp ι F2, (#(𝒞.filter (P e f)) : ℝ) * 2 ^ n ≤ #𝒞 * 2 ^ k := by
    intro e f
    by_cases hfe : f - e = 0
    · have : 𝒞.filter (P e f) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun S _ h ↦ h.2 ?_
        rw [hfe]
        exact zero_mem _
      rw [this, card_empty, Nat.cast_zero, zero_mul]
      positivity
    · have h := card_logical_mul_le hk hfe
      have hc : #(𝒞.filter (P e f)) = Nat.card {S : StabCode ι //
          S.numLogical = k ∧ f - e ∈ Symp.dual S.hat ∧ f - e ∉ S.hat} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h𝒞def, Finset.filter_filter]
        rfl
      rw [hc, h𝒞]
      exact h
  have hsum : ∀ s e, (∑ S ∈ 𝒞, (confusableCount S.hat.toAddSubgroup
      (Symp.dual S.hat).toAddSubgroup (T s) e : ℝ)) ≤ B * #𝒞 * 2 ^ k / 2 ^ n := by
    intro s e
    have : ∑ S ∈ 𝒞, (confusableCount S.hat.toAddSubgroup (Symp.dual S.hat).toAddSubgroup
        (T s) e : ℝ) = ∑ f ∈ T s, (#(𝒞.filter (P e f)) : ℝ) := by
      simp only [confusableCount, Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [this, le_div_iff₀ (by positivity), Finset.sum_mul]
    calc ∑ f ∈ T s, (#(𝒞.filter (P e f)) : ℝ) * 2 ^ n ≤ ∑ _f ∈ T s, (#𝒞 : ℝ) * 2 ^ k :=
          Finset.sum_le_sum fun f _ ↦ hpair e f
      _ = #(T s) * (#𝒞 * 2 ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * (#𝒞 * 2 ^ k) := by gcongr; exact hB s
      _ = B * #𝒞 * 2 ^ k := by ring
  have hne : 𝒞.Nonempty := by
    rw [← Finset.card_pos, h𝒞]
    exact Nat.pos_of_ne_zero (card_numLogical_ne_zero hk)
  have htot : ∑ S ∈ 𝒞, ∑ s, ∑ e ∈ T s, p s e * (confusableCount S.hat.toAddSubgroup
      (Symp.dual S.hat).toAddSubgroup (T s) e : ℝ) ≤ ∑ _S ∈ 𝒞, (B * 2 ^ k / 2 ^ n : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    calc ∑ s, ∑ S ∈ 𝒞, ∑ e ∈ T s, p s e * (confusableCount S.hat.toAddSubgroup
          (Symp.dual S.hat).toAddSubgroup (T s) e : ℝ)
        = ∑ s, ∑ e ∈ T s, p s e * ∑ S ∈ 𝒞, (confusableCount S.hat.toAddSubgroup
          (Symp.dual S.hat).toAddSubgroup (T s) e : ℝ) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ s, ∑ e ∈ T s, p s e * (B * #𝒞 * 2 ^ k / 2 ^ n) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left (hsum s e) (hp s e)
      _ ≤ ∑ s, ∑ e, p s e * (B * #𝒞 * 2 ^ k / 2 ^ n) :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun e _ _ ↦ mul_nonneg (hp s e) (by positivity)
      _ = (∑ s, ∑ e, p s e) * (B * #𝒞 * 2 ^ k / 2 ^ n) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul]
      _ ≤ 1 * (B * #𝒞 * 2 ^ k / 2 ^ n) := mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ = #𝒞 * (B * 2 ^ k / 2 ^ n) := by ring
  obtain ⟨S, hS𝒞, hS⟩ := Finset.exists_le_of_sum_le hne htot
  exact ⟨S, (Finset.mem_filter.1 hS𝒞).2, hS⟩

end RandomCodes

/-! ### Decoding with side information -/

section Decoding

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- The probability that the decoder `D`, which sees the side information `s` and the syndrome
`σ v` of the error `v`, returns the error up to a stabilizer. -/
noncomputable def sideSuccProb {Syn : Type} (S : StabCode ι) (σ : Symp ι F2 → Syn)
    (q : Λ × (F2 × F2) → ℝ) (D : (ι → Λ) → Syn → Symp ι F2) : ℝ :=
  ∑ s, succProb S.hat.toAddSubgroup σ (sideProb q s) (D s)

/-- The side-information decoder: given `s`, an element of the fiber `T_s` with the observed
syndrome. -/
noncomputable def sideDecoder {Syn : Type} (σ : Symp ι F2 → Syn) (q : Λ × (F2 × F2) → ℝ)
    (δ : ℝ) (s : ι → Λ) : Syn → Symp ι F2 :=
  typicalDecoder σ (typicalFiber q δ s)

/-- **Finite-length hashing estimate with side information.** For the independent pairs of side
information and Pauli error with joint distribution `q` on `n ≥ 1` positions, every `k ≤ n` and
`δ > 0`, some `[[n, k]]` stabilizer code with the side-information decoder fails with probability
at most `Var / (n δ²) + e^{n (H(L|S) + δ)} 2^k / 2^n`. -/
theorem exists_sideInfo_succProb_ge {k : ℕ} (hk : k ≤ Fintype.card ι) (hn : 0 < Fintype.card ι)
    {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∀ {Syn : Type} (σ : Symp ι F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
          1 - condSurprisalVar q / (Fintype.card ι * δ ^ 2) -
              Real.exp (Fintype.card ι * (condEntropy q + δ)) * 2 ^ k / 2 ^ Fintype.card ι ≤
            sideSuccProb S σ q (sideDecoder σ q δ) := by
  obtain ⟨S, hSk, hS⟩ := exists_numLogical_eq_sum_sum_confusable_le hk
    (p := fun s v ↦ sideProb q s v) (fun s v ↦ sideProb_nonneg hq s v)
    (sum_sum_sideProb hq1).le (typicalFiber q δ) (Real.exp_pos _).le
    (card_typicalFiber_le hq δ)
  refine ⟨S, hSk, fun σ hσ ↦ ?_⟩
  have hdec : ∀ s, ∑ e ∈ typicalFiber q δ s, sideProb q s e -
      ∑ e ∈ typicalFiber q δ s, sideProb q s e * confusableCount S.hat.toAddSubgroup
        (Symp.dual S.hat).toAddSubgroup (typicalFiber q δ s) e ≤
      succProb S.hat.toAddSubgroup σ (sideProb q s) (sideDecoder σ q δ s) := fun s ↦
    sum_sub_le_succProb_typicalDecoder hσ (sideProb_nonneg hq s) _
  have h1 := Finset.sum_le_sum fun s (_ : s ∈ univ) ↦ hdec s
  rw [Finset.sum_sub_distrib] at h1
  have h2 := sum_sum_typicalFiber_ge hq hq1 hδ hn
  unfold sideSuccProb
  linarith

omit [DecidableEq Λ] in
/-- **The hashing bound with side information** (DiVincenzo–Shor–Smolin; Smith–Smolin): if
`0 ≤ R` and `R log 2 + H(L | S) < log 2`, then for every `ε > 0` and all large `n` there is an
`[[n, k]]` stabilizer code with `k ≥ R n` whose side-information decoder succeeds with
probability at least `1 - ε`, for every syndrome map whose fibres are the cosets of `N̂(S)`. -/
theorem sideInfo_hashing_bound {q : Λ × (F2 × F2) → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R * Real.log 2 + condEntropy q < Real.log 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n), R * n ≤ S.numLogical ∧
      ∀ {Syn : Type} (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
          ∃ D : (Fin n → Λ) → Syn → Symp (Fin n) F2, 1 - ε ≤ sideSuccProb S σ q D := by
  classical
  set H := condEntropy q with hHdef
  set c := Real.log 2 - H - R * Real.log 2 with hc
  have hc0 : 0 < c := by linarith
  set δ := c / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set V := condSurprisalVar q
  have hV : 0 ≤ V := condSurprisalVar_nonneg hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH : 0 ≤ H := condEntropy_nonneg hq
  have hR1 : R ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨⌈8 / (c * ε) + 2 * V / (ε * δ ^ 2)⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn1 : 0 < n := by omega
  have hnR : 8 / (c * ε) + 2 * V / (ε * δ ^ 2) < n :=
    Nat.lt_of_ceil_lt (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hRn : 0 ≤ R * n := mul_nonneg hR0 hnpos.le
  set k := ⌈R * n⌉₊ with hkdef
  have hkn : k ≤ n := Nat.ceil_le.2 (by nlinarith)
  obtain ⟨S, hSk, hS⟩ := exists_sideInfo_succProb_ge (ι := Fin n) (k := k)
    (by simpa using hkn) (by simpa using hn1) hq hq1 hδ
  refine ⟨S, ?_, fun σ hσ ↦ ⟨sideDecoder σ q δ, le_trans ?_ (hS σ hσ)⟩⟩
  · rw [hSk]
    exact Nat.le_ceil _
  simp only [Fintype.card_fin]
  have h1 : V / (n * δ ^ 2) ≤ ε / 2 := by
    have h8 : 0 ≤ 8 / (c * ε) := by positivity
    have hn' : 2 * V / (ε * δ ^ 2) < n := by linarith
    rw [div_lt_iff₀ (by positivity)] at hn'
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : Real.exp (n * (H + δ)) * 2 ^ k / 2 ^ n ≤ ε / 2 := by
    have hk1 : (k : ℝ) ≤ R * n + 1 := (Nat.ceil_lt_add_one hRn).le
    have e1 : Real.exp (n * (H + δ)) * 2 ^ k / 2 ^ n ≤ 2 * Real.exp (-(n * c / 2)) := by
      rw [two_pow_eq_exp, two_pow_eq_exp, mul_div_assoc, ← Real.exp_sub, ← Real.exp_add]
      calc Real.exp (n * (H + δ) + (k * Real.log 2 - n * Real.log 2))
          ≤ Real.exp (n * (H + δ) + ((R * n + 1) * Real.log 2 - n * Real.log 2)) := by
            gcongr
        _ = 2 * Real.exp (-(n * c / 2)) := by
            rw [show n * (H + δ) + ((R * n + 1) * Real.log 2 - n * Real.log 2) =
              Real.log 2 + -(n * c / 2) by rw [hδdef, hc]; ring, Real.exp_add,
              Real.exp_log two_pos]
    have e2 : 2 * Real.exp (-(n * c / 2)) ≤ 4 / (n * c) := by
      have hx : 0 < (n : ℝ) * c / 2 := by positivity
      have hexp : (n : ℝ) * c / 2 + 1 ≤ Real.exp (n * c / 2) := Real.add_one_le_exp _
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith
    have e3 : 4 / (n * c) ≤ ε / 2 := by
      have hn' : 8 / (c * ε) < n := by
        have : 0 ≤ 2 * V / (ε * δ ^ 2) := by positivity
        linarith
      rw [div_lt_iff₀ (by positivity)] at hn'
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  linarith

end Decoding

/-! ### The concatenation with the three-qubit repetition code -/

section DSS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The inner syndromes of the `n` blocks of a physical error. -/
def blockSyndromes (E : ι → Err3) : ι → F2 × F2 :=
  fun i ↦ repSyndrome (E i)

/-- The logical classes of the `n` blocks of a physical error, as an outer Pauli class. -/
def blockLogical (E : ι → Err3) : Symp ι F2 :=
  sympEquivPi.symm fun i ↦ repLogical (E i)

open Classical in
/-- **The success probability over physical errors**: independent depolarizing errors on the
`3n` qubits of `n` blocks of the repetition code; the decoder sees the inner syndromes of all
blocks and the outer syndrome of the logical classes, and succeeds if its estimate equals the
logical class of the error up to an outer stabilizer. -/
noncomputable def physSuccProb {Syn : Type} (p : ℝ) (S : StabCode ι) (σ : Symp ι F2 → Syn)
    (D : (ι → F2 × F2) → Syn → Symp ι F2) : ℝ :=
  ∑ E : ι → Err3, (∏ i, errProb3 p (E i)) *
    if blockLogical E - D (blockSyndromes E) (σ (blockLogical E)) ∈ S.hat.toAddSubgroup
      then 1 else 0

/-- **Push-forward of independent letters**: for `g : A → B`, summing a function of `g ∘ E`
against the product weights `∏ f (E i)` is summing it against the products of the push-forward
weights. -/
theorem sum_prod_comp_eq {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → ℝ)
    (g : A → B) (F : (ι → B) → ℝ) :
    ∑ E : ι → A, (∏ i, f (E i)) * F (fun i ↦ g (E i)) =
      ∑ y : ι → B, (∏ i, ∑ a, if g a = y i then f a else 0) * F y := by
  simp_rw [Fintype.prod_sum]
  have : ∀ E : ι → A, (∏ i, f (E i)) * F (fun i ↦ g (E i)) =
      ∑ y : ι → B, (∏ i, if g (E i) = y i then f (E i) else 0) * F y := by
    intro E
    rw [Finset.sum_eq_single (fun i ↦ g (E i))]
    · simp
    · intro y _ hy
      obtain ⟨i, hi⟩ : ∃ i, g (E i) ≠ y i := by
        by_contra h
        push Not at h
        exact hy (funext h).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  rw [Finset.sum_congr rfl fun E _ ↦ this E, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_mul]

theorem repJoint_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : (F2 × F2) × (F2 × F2)) :
    0 ≤ repJoint p x :=
  Finset.sum_nonneg fun e _ ↦ by
    split_ifs
    · exact mul_nonneg (mul_nonneg (depolarizingDist_nonneg hp0 hp1 _)
        (depolarizingDist_nonneg hp0 hp1 _)) (depolarizingDist_nonneg hp0 hp1 _)
    · exact le_rfl

theorem sum_repJoint (p : ℝ) : ∑ x, repJoint p x = 1 := by
  simp only [repJoint]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [errProb3, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.sum_prod_type, sum_depolarizingDist]
  simp

/-- **The physical model is the side-information channel `repJoint p`**: the success
probability over the physical depolarizing errors of the `3n` qubits equals the success
probability of the outer code on the pairs (inner syndrome, logical class), which are
independent with joint distribution `repJoint p`. -/
theorem physSuccProb_eq {Syn : Type} (p : ℝ) (S : StabCode ι) (σ : Symp ι F2 → Syn)
    (D : (ι → F2 × F2) → Syn → Symp ι F2) :
    physSuccProb p S σ D = sideSuccProb S σ (repJoint p) D := by
  classical
  set F : (ι → (F2 × F2) × (F2 × F2)) → ℝ := fun y ↦
    if sympEquivPi.symm (fun i ↦ (y i).2) - D (fun i ↦ (y i).1)
        (σ (sympEquivPi.symm fun i ↦ (y i).2)) ∈ S.hat.toAddSubgroup then 1 else 0
  have h1 : physSuccProb p S σ D = ∑ E : ι → Err3, (∏ i, errProb3 p (E i)) *
      F (fun i ↦ (repSyndrome (E i), repLogical (E i))) := rfl
  rw [h1, sum_prod_comp_eq (errProb3 p) (fun e ↦ (repSyndrome e, repLogical e)) F]
  have h2 : ∀ y : ι → (F2 × F2) × (F2 × F2),
      (∏ i, ∑ a, if (repSyndrome a, repLogical a) = y i then errProb3 p a else 0) =
        ∏ i, repJoint p (y i) := fun y ↦ rfl
  rw [Finset.sum_congr rfl fun y _ ↦ by rw [h2 y]]
  rw [sideSuccProb, ← (pairEquiv (ι := ι) (Λ := F2 × F2)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [succProb, sideProb, F, pairEquiv_apply, pairUp, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

/-- `H(L | S)` of the repetition code is the conditional entropy of `repJoint p`. -/
theorem condEntropy_repJoint (p : ℝ) : condEntropy (repJoint p) = repCondEntropy p :=
  rfl

-- Elaborating arithmetic on `repCondEntropy p` (e.g. in `linarith`) otherwise unfolds the finite
-- sums defining the entropy and exceeds the recursion limit.
attribute [local irreducible] repCondEntropy

/-- **Achievability for the DSS concatenation** (DiVincenzo–Shor–Smolin 1998): if `0 ≤ R` and
`R log 2 + H(L | S) < log 2`, then for every `ε > 0` and all large `n` there are an outer
`[[n, k]]` stabilizer code with `k ≥ R n` and a decoder using the inner syndromes that recovers
the logical class of independent depolarizing errors on the `3n` physical qubits with
probability at least `1 - ε`. -/
theorem dss_achievable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + repCondEntropy p < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n), R * n ≤ S.numLogical ∧
      ∀ {Syn : Type} (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
          ∃ D : (Fin n → F2 × F2) → Syn → Symp (Fin n) F2, 1 - ε ≤ physSuccProb p S σ D := by
  obtain ⟨N, hN⟩ := sideInfo_hashing_bound (repJoint_nonneg hp0 hp1) (sum_repJoint p) hR0
    (by rwa [condEntropy_repJoint]) hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨S, hS, hdec⟩ := hN n hn
  refine ⟨S, hS, fun σ hσ ↦ ?_⟩
  obtain ⟨D, hD⟩ := hdec σ hσ
  exact ⟨D, by rwa [physSuccProb_eq]⟩

/-- **The DSS rate is achievable**: every rate `r < dssRate p = (1 - H₂(L | S))/3` qubits per
physical qubit is achieved by the concatenation of the three-qubit repetition code with outer
stabilizer codes: for every `ε > 0` and all large `n`, `k ≥ r · 3n` logical qubits on `3n`
physical qubits, with success probability at least `1 - ε`. -/
theorem dss_rate_achievable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < dssRate p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n), r * (3 * n) ≤ S.numLogical ∧
      ∀ {Syn : Type} (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
          ∃ D : (Fin n → F2 × F2) → Syn → Symp (Fin n) F2, 1 - ε ≤ physSuccProb p S σ D := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR : 3 * r * Real.log 2 + repCondEntropy p < Real.log 2 := by
    rw [dssRate] at hr
    have h3 : 3 * r < 1 - repCondEntropy p / Real.log 2 := by linarith
    have h4 : 3 * r * Real.log 2 < (1 - repCondEntropy p / Real.log 2) * Real.log 2 :=
      mul_lt_mul_of_pos_right h3 hlog2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hlog2.ne'] at h4
    linarith
  obtain ⟨N, hN⟩ := dss_achievable hp0 hp1 (by positivity) hR hε
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨S, hS, hdec⟩ := hN n hn
  exact ⟨S, by linarith, hdec⟩

/-- **Degenerate codes beat the hashing bound, with achievability** (DiVincenzo–Shor–Smolin): at
`p = 0.19` no nonnegative rate satisfies the hypothesis of the hashing bound, but the
concatenated codes achieve a positive rate `r > 0`. -/
theorem dss_beats_hashing :
    (∀ R : ℝ, 0 ≤ R →
      ¬ R * Real.log 2 + DiscreteEntropy.H (depolarizingDist (19 / 100)) < Real.log 2) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ S : StabCode (Fin n),
      r * (3 * n) ≤ S.numLogical ∧
      ∀ {Syn : Type} (σ : Symp (Fin n) F2 → Syn),
        (∀ u v, σ u = σ v ↔ u - v ∈ (Symp.dual S.hat).toAddSubgroup) →
          ∃ D : (Fin n → F2 × F2) → Syn → Symp (Fin n) F2,
            1 - ε ≤ physSuccProb (19 / 100) S σ D := by
  refine ⟨fun R hR h ↦ ?_, ?_⟩
  · have := not_hashing_hypothesis hR
    rw [entropy_depolarizingDist] at h
    exact this (by linarith)
  · have hpos := hashingRate_neg_lt_dssRate.2
    refine ⟨dssRate (19 / 100) / 2, by linarith, fun ε hε ↦ ?_⟩
    exact dss_rate_achievable (by norm_num) (by norm_num) (by linarith) (by linarith) hε

end DSS

end StabCode
