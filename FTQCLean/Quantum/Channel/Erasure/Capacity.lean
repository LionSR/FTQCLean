/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Achievability
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasureMoment
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# Achievability for the quantum erasure channel: `Q(E_p) ≥ 1 - 2p`

Bennett, DiVincenzo and Smolin (1997) showed that the quantum capacity of the qubit erasure
channel `E_p` is `max(0, 1 - 2p)`. This file proves the achievability half with random
stabilizer codes (Gottesman, Chapter 19):

* **Erasures and logical operators.** A stabilizer code corrects the erasure of a set `T` of
  sites as soon as no nontrivial logical operator (no class of `N̂(S) \ Ŝ`) is supported on `T`
  (`StabCode.detects_supportedOperators_codeSpace`, from Theorem 3.4 and the fact that the Pauli
  matrices supported on `T` span the operators supported on `T`).
* **Counting codes.** Exactly `4^{|T|}` classes are supported on `T`
  (`StabCode.card_filter_support_subset`), and each nonzero class is a nontrivial logical
  operator of at most the fraction `2^k / 2^n` of the `[[n, k]]` codes
  (`StabCode.card_logical_mul_le`, from eq. (7.3)). Averaging over the codes, some `[[n, k]]`
  code fails on a random erasure pattern with probability at most `P(|E| > t) + 4^t 2^k / 2^n`
  (`StabCode.exists_numLogical_eq_sum_erasureWeight_le`).
* **Concentration.** The number of erased sites is at least `(p + δ) n` with probability at most
  `p (1 - p) / (n δ²)` (Chebyshev, `sum_erasureWeight_filter_le`).
* **Capacity.** With the flag decoder of `FTQCLean.Quantum.Channel.Erasure.Achievability` a
  stabilizer code that corrects the erasure pattern gives entanglement fidelity one on that
  pattern (`exists_capacityCode_erasureChannel_fidelity_ge`). Choosing `t ≈ (p + δ) n` and
  `k ≈ n - 2t - δ n` gives the rate `1 - 2p` (`isAchievableQRate_erasureChannel`), so
  `Q(E_p) ≥ 1 - 2p` (`one_sub_two_mul_le_quantumCapacity_erasureChannel`). Together with
  `quantumCapacity_erasureChannel_eq_zero` (no-cloning, `p ≥ 1/2`) this is the lower bound
  `Q(E_p) ≥ max(0, 1 - 2p)`.

Sources: C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, *Capacities of quantum erasure
channels*, Phys. Rev. Lett. 78 (1997) 3217; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Theorem 3.4, eq. (7.3) and Chapter 19; M. M. Wilde, *Quantum
Information Theory*, 2nd ed., Section 24.7 (the erasure channel).

## Main statements

* `StabCode.detects_supportedOperators_codeSpace`: no logical operator on `T` ⇒ the erasure
  of `T` is correctable.
* `StabCode.exists_numLogical_eq_sum_erasureWeight_le`: random stabilizer codes against random
  erasures.
* `Capacity.sum_erasureWeight_filter_le`: Chebyshev's inequality for the number of erasures.
* `Capacity.exists_capacityCode_erasureChannel_fidelity_ge`: the finite-length estimate.
* `Capacity.isAchievableQRate_erasureChannel`: the rate `1 - 2p` is achievable.
* `Capacity.one_sub_two_mul_le_quantumCapacity_erasureChannel`: `1 - 2p ≤ Q(E_p)`.
-/

open Matrix Finset

namespace StabCode

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A stabilizer code corrects the erasure of the sites of `T`** (it detects every operator
supported on `T`) as soon as no nontrivial logical operator is supported on `T`: every class
of `N̂(S)` supported on `T` lies in `Ŝ` (Gottesman, Theorem 3.4 and Corollary 2.5). -/
theorem detects_supportedOperators_codeSpace {S : StabCode ι} {T : Finset ι}
    (h : ∀ v : Symp ι F2, Symp.support v ⊆ T → v ∈ Symp.dual S.hat → v ∈ S.hat) :
    QCode.Detects S.codeSpace (supportedOperators (fun _ : ι ↦ F2) T) := by
  have hspan := GenPauli.span_toMatrix_support_subset Pauli.phaseChar
    Pauli.isPrimitive_phaseChar_toPhase T
  have hset : (supportedOperators (fun _ : ι ↦ F2) T : Set (Matrix (ι → F2) (ι → F2) ℂ)) =
      (Submodule.span ℂ (Pauli.toMatrix '' {P : Pauli ι | P.support ⊆ T}) : Set _) := by
    rw [hspan]
    rfl
  rw [hset, QCode.detects_span_iff, detects_codeSpace_iff]
  intro P hP hN
  exact h _ hP (mem_normalizer_iff_toSymp.1 hN)

/-- At most `4^{|T|}` symplectic vectors are supported on `T`. -/
theorem card_filter_support_subset_le (T : Finset ι) :
    #(univ.filter fun v : Symp ι F2 ↦ Symp.support v ⊆ T) ≤ 4 ^ #T :=
  (card_filter_support_subset T).le

open scoped Classical in
/-- **Layer-sensitive random coding bound with the exact first moment.**
Refinement of the counting argument in Gottesman, eq. (7.3). Keep the
logical moment separately on each erasure layer below the cutoff. -/
theorem exists_numLogical_eq_sum_erasureWeight_moment_le {k : ℕ} (hk : k ≤ Fintype.card ι) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ T ∈ univ.filter (fun T : Finset ι ↦ ∃ v : Symp ι F2, Symp.support v ⊆ T ∧
          v ∈ Symp.dual S.hat ∧ v ∉ S.hat), Capacity.erasureWeight p T ≤
        ∑ T ∈ univ.filter (fun T : Finset ι ↦ t < #T), Capacity.erasureWeight p T +
          ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T),
            Capacity.erasureWeight p T * erasureMoment (Fintype.card ι) k T.card := by
  let w := Capacity.erasureWeight (ι := ι) p
  have hw : ∀ T, 0 ≤ w T := Capacity.erasureWeight_nonneg hp hp1
  let u (T : Finset ι) := if t < #T then 0 else w T
  have hu : ∀ T, 0 ≤ u T := fun T => ite_nonneg le_rfl (hw T)
  obtain ⟨S, hS, h⟩ := exists_logical_moment_le hk id hu
  refine ⟨S, hS, ?_⟩
  have hB : ∑ T, u T * erasureMoment (Fintype.card ι) k T.card =
      ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T),
        Capacity.erasureWeight p T * erasureMoment (Fintype.card ι) k T.card := by
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : t < #T <;> simp [u, w, ht]
  rw [sum_filter, sum_filter]
  refine le_trans ?_ (add_le_add (le_refl _) (h.trans_eq hB))
  rw [← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  have h₀ := hw T
  dsimp only [id, u, w] at h₀ ⊢
  split_ifs with hbad ht ht'
  · simp
  · obtain ⟨v, hv, hvN, hvS⟩ := hbad
    have hg : 1 ≤ S.logicalCount T := Nat.pos_of_ne_zero fun h0 =>
      hvS ((correctsErasure_iff_symp.1 ((S.logicalCount_eq_zero_iff T).1 h0))
        ⟨hvN, Symp.mem_supported_iff.2 (coe_subset.2 hv)⟩)
    rw [zero_add]
    refine le_mul_of_one_le_right h₀ ?_
    have : (2 : ℝ) ^ 1 ≤ 2 ^ S.logicalCount T := pow_le_pow_right₀ (by norm_num) hg
    linarith
  · simpa using h₀
  · exact add_nonneg le_rfl (mul_nonneg h₀ (sub_nonneg.2 (one_le_pow₀ (by norm_num))))

open scoped Classical in
/-- **Layer-sensitive random coding bound.** Refinement of the counting
argument from Gottesman, eq. (7.3). Each layer below the cutoff is charged
for its own supported classes. -/
theorem exists_numLogical_eq_sum_erasureWeight_weighted_le {k : ℕ} (hk : k ≤ Fintype.card ι) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ T ∈ univ.filter (fun T : Finset ι ↦ ∃ v : Symp ι F2, Symp.support v ⊆ T ∧
          v ∈ Symp.dual S.hat ∧ v ∉ S.hat), Capacity.erasureWeight p T ≤
        ∑ T ∈ univ.filter (fun T : Finset ι ↦ t < #T), Capacity.erasureWeight p T +
          ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T),
            (4 ^ #T * 2 ^ k / 2 ^ Fintype.card ι) * Capacity.erasureWeight p T := by
  obtain ⟨S, hS, h⟩ := exists_numLogical_eq_sum_erasureWeight_moment_le hk hp hp1 t
  refine ⟨S, hS, h.trans (add_le_add le_rfl (sum_le_sum fun T _ => ?_))⟩
  rw [mul_comm (Capacity.erasureWeight p T)]
  exact mul_le_mul_of_nonneg_right (erasureMoment_le hk _) (Capacity.erasureWeight_nonneg hp hp1 T)

theorem sum_erasureWeight_small_le (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T),
      (4 ^ #T * 2 ^ k / 2 ^ Fintype.card ι) * Capacity.erasureWeight p T ≤
      4 ^ t * 2 ^ k / 2 ^ Fintype.card ι := by
  have hsumw : ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T), Capacity.erasureWeight p T ≤ 1 := by
    rw [← Capacity.sum_erasureWeight (ι := ι) p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun T _ _ ↦ Capacity.erasureWeight_nonneg hp hp1 T
  refine le_trans ?_ (mul_le_of_le_one_right (by positivity) hsumw)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right ?_
    (Capacity.erasureWeight_nonneg hp hp1 T)
  have := not_lt.1 (Finset.mem_filter.1 hT).2
  gcongr
  norm_num

open scoped Classical in
/-- **Random stabilizer codes against random erasures** (Bennett–DiVincenzo–Smolin 1997, with
the counting of Gottesman, eq. (7.3)). For every `k ≤ n` and every threshold `t`, some
`[[n, k]]` stabilizer code has a nontrivial logical operator supported on the erased set only
with probability at most `P(|E| > t) + 4^t 2^k / 2^n`, when each site is erased independently
with probability `p`.

The proof averages over all `[[n, k]]` codes: a set `T` of at most `t` sites supports at most
`4^t` classes, each a nontrivial logical operator for at most the fraction `2^k / 2^n` of the
codes. Apply `StabCode.exists_logical_moment_le` with zero weight on the large sets. -/
theorem exists_numLogical_eq_sum_erasureWeight_le {k : ℕ} (hk : k ≤ Fintype.card ι) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ T ∈ univ.filter (fun T : Finset ι ↦ ∃ v : Symp ι F2, Symp.support v ⊆ T ∧
          v ∈ Symp.dual S.hat ∧ v ∉ S.hat), Capacity.erasureWeight p T ≤
        ∑ T ∈ univ.filter (fun T : Finset ι ↦ t < #T), Capacity.erasureWeight p T +
          4 ^ t * 2 ^ k / 2 ^ Fintype.card ι := by
  obtain ⟨S, hS, h⟩ := exists_numLogical_eq_sum_erasureWeight_weighted_le hk hp hp1 t
  exact ⟨S, hS, h.trans (add_le_add_right (sum_erasureWeight_small_le k hp hp1 t) _)⟩

end StabCode

namespace Capacity

/-! ### Concentration of the number of erasures -/

section Concentration

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The subsets of `ι` as Boolean strings. -/
def boolFunEquivFinset (ι : Type) [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun b := univ.filter fun i ↦ b i = true
  invFun T i := decide (i ∈ T)
  left_inv b := by
    funext i
    simp
  right_inv T := by
    ext i
    simp

/-- **Chebyshev's inequality for the number of erasures.** When each of `n` sites is erased
independently with probability `p`, at least `(p + δ) n` sites are erased with probability at
most `p (1 - p) / (n δ²)`. -/
theorem sum_erasureWeight_filter_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) :
    ∑ T ∈ univ.filter (fun T : Finset ι ↦ (p + δ) * Fintype.card ι ≤ #T), erasureWeight p T ≤
      p * (1 - p) / (Fintype.card ι * δ ^ 2) := by
  set n := Fintype.card ι
  set q : Bool → ℝ := fun b ↦ if b then p else 1 - p with hqdef
  set g : Bool → ℝ := fun b ↦ (if b then 1 else 0) - p with hgdef
  have hq : ∀ b, 0 ≤ q b := fun b ↦ by cases b <;> simp [hqdef] <;> linarith
  have hq1 : ∑ b, q b = 1 := by simp [hqdef]
  have hg : ∑ b, q b * g b = 0 := by simp [hqdef, hgdef]; ring
  have hg2 : ∑ b, q b * g b ^ 2 = p * (1 - p) := by
    simp [hqdef, hgdef]; ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcheb := IIDProb.sum_filter_le_abs_sum_le (ι := ι) q g hq hq1 hg
    (t := δ * n) (by positivity)
  rw [hg2] at hcheb
  set e := boolFunEquivFinset ι
  have hcard : ∀ b : ι → Bool, ((#(e b) : ℕ) : ℝ) = ∑ i, (if b i then 1 else 0) := by
    intro b
    change ((#(univ.filter fun i ↦ b i = true) : ℕ) : ℝ) = _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases b i <;> simp
  have hw : ∀ b : ι → Bool, erasureWeight p (e b) = ∏ i, q (b i) := by
    intro b
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (if i ∈ univ.filter (fun i ↦ b i = true) then p else 1 - p) = q (b i)
    cases h : b i <;> simp [hqdef, h]
  have hsum : ∑ T ∈ univ.filter (fun T : Finset ι ↦ (p + δ) * n ≤ #T), erasureWeight p T =
      ∑ b ∈ univ.filter (fun b : ι → Bool ↦ (p + δ) * n ≤ #(e b)), ∏ i, q (b i) := by
    refine (Finset.sum_equiv e (fun b ↦ ?_) (fun b _ ↦ (hw b).symm)).symm
    simp
  rw [hsum]
  calc ∑ b ∈ univ.filter (fun b : ι → Bool ↦ (p + δ) * n ≤ #(e b)), ∏ i, q (b i)
      ≤ ∑ b ∈ univ.filter (fun b : ι → Bool ↦ δ * n ≤ |∑ i, g (b i)|), ∏ i, q (b i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ ?_)
          fun b _ _ ↦ Finset.prod_nonneg fun i _ ↦ hq _
        rw [Finset.mem_filter] at hb ⊢
        refine ⟨Finset.mem_univ _, le_trans ?_ (le_abs_self _)⟩
        have : ∑ i, g (b i) = (#(e b) : ℝ) - n * p := by
          rw [hcard]
          simp only [hgdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, n]
        rw [this]
        linarith [hb.2]
    _ ≤ n * (p * (1 - p)) / (δ * n) ^ 2 := hcheb
    _ = p * (1 - p) / (n * δ ^ 2) := by
        field_simp

end Concentration

/-! ### Achievability -/

section Achievability

open scoped Classical in
/-- **Weighted finite-length achievability.** The small-set error term keeps
the individual weights of all erasure layers. -/
theorem exists_capacityCode_erasureChannel_weighted {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {n k : ℕ} (hk : k ≤ n) (t : ℕ) :
    ∃ C : CapacityCode (erasureChannel F2 p) n (2 ^ k),
      1 - (∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ t < #T), erasureWeight p T +
        ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ ¬ t < #T),
          (4 ^ #T * 2 ^ k / 2 ^ n) * erasureWeight p T) ≤ C.fidelity := by
  obtain ⟨S, hSk, hS⟩ := StabCode.exists_numLogical_eq_sum_erasureWeight_weighted_le (ι := Fin n)
    (k := k) (by rwa [Fintype.card_fin]) hp hp1 t
  rw [Fintype.card_fin] at hS
  have hM : Module.finrank ℂ S.codeSpace = 2 ^ k := by rw [S.finrank_codeSpace, hSk]
  obtain ⟨U⟩ := QCode.nonempty_encoder S.codeSpace
  rw [hM] at U
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  obtain ⟨C, hC⟩ := exists_capacityCode_erasureChannel hp hp1 U
  refine ⟨C, le_trans ?_ hC⟩
  set bad : Finset (Fin n) → Prop := fun T ↦ ∃ v : Symp (Fin n) F2, Symp.support v ⊆ T ∧
    v ∈ Symp.dual S.hat ∧ v ∉ S.hat
  have hgood : ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ ¬ bad T), erasureWeight p T ≤
      ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦
        QCode.Detects S.codeSpace (supportedOperators (fun _ : Fin n ↦ F2) T)),
        erasureWeight p T := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT ↦ ?_)
      fun T _ _ ↦ erasureWeight_nonneg hp hp1 T
    rw [Finset.mem_filter] at hT ⊢
    refine ⟨Finset.mem_univ _, StabCode.detects_supportedOperators_codeSpace fun v hvT hvd ↦ ?_⟩
    by_contra hvh
    exact hT.2 ⟨v, hvT, hvd, hvh⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not univ bad (erasureWeight p)
  rw [sum_erasureWeight] at hsplit
  linarith

open scoped Classical in
/-- **Random stabilizer codes on the erasure channel, at finite length.** For every `k ≤ n` and
every threshold `t` there is a code for `n` uses of the qubit erasure channel `E_p` of dimension
`2^k` whose entanglement fidelity is at least `1 - P(|E| > t) - 4^t 2^k / 2^n`, where `E` is the
random erased set. The code is a stabilizer code with no nontrivial logical operator supported on
most erasure patterns, with the flag decoder. -/
theorem exists_capacityCode_erasureChannel_fidelity_ge {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {n k : ℕ} (hk : k ≤ n) (t : ℕ) :
    ∃ C : CapacityCode (erasureChannel F2 p) n (2 ^ k),
      1 - (∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ t < #T), erasureWeight p T +
        4 ^ t * 2 ^ k / 2 ^ n) ≤ C.fidelity := by
  obtain ⟨C, hC⟩ := exists_capacityCode_erasureChannel_weighted hp hp1 hk t
  have h := StabCode.sum_erasureWeight_small_le (ι := Fin n) k hp hp1 t
  rw [Fintype.card_fin] at h
  exact ⟨C, (sub_le_sub_left (add_le_add_right h _) _).trans hC⟩

/-- **Achievability for the erasure channel** (Bennett–DiVincenzo–Smolin 1997): the rate
`1 - 2p` is achievable on the qubit erasure channel `E_p`, with random stabilizer codes and the
flag decoder. With `t ≈ (p + δ) n` erasures tolerated and `k = n - 2t - δn` logical qubits, the
failure probability is at most `p (1 - p) / (n δ²) + 2^{-δ n}` (Chebyshev for the number of
erasures, and the counting of codes). -/
theorem isAchievableQRate_erasureChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsAchievableQRate (erasureChannel F2 p) (1 - 2 * p) := by
  intro ε hε
  set δ := ε / 4 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (12 / ε + (1 / (4 * δ ^ 2) + 1 / δ) / ε)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hA : 0 < 12 / ε + (1 / (4 * δ ^ 2) + 1 / δ) / ε := by positivity
  have hnR : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn12 : 12 / ε < n := by
    have : 0 < (1 / (4 * δ ^ 2) + 1 / δ) / ε := by positivity
    linarith
  have hn3 : 3 ≤ δ * n := by
    rw [div_lt_iff₀ hε] at hn12
    rw [hδdef]
    linarith
  have hnfail : (1 / (4 * δ ^ 2) + 1 / δ) / ε < n := by
    have : 0 < 12 / ε := by positivity
    linarith
  set t := ⌈(p + δ) * n⌉₊ with htdef
  set m := ⌈δ * n⌉₊ with hmdef
  have ht1 : (p + δ) * n ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < (p + δ) * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : δ * n ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < δ * n + 1 := Nat.ceil_lt_add_one (by positivity)
  by_cases hB : 2 * t + m < n
  · set k := n - (2 * t + m) with hkdef
    have hkR : (k : ℝ) = n - 2 * t - m := by
      rw [hkdef, Nat.cast_sub hB.le]
      push_cast
      ring
    refine ⟨2 ^ k, ?_, ?_⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, le_div_iff₀ hnpos, hkR]
      nlinarith
    · obtain ⟨C, hC⟩ := exists_capacityCode_erasureChannel_fidelity_ge hp hp1 (k := k)
        (Nat.sub_le _ _) t
      refine ⟨C, le_trans ?_ hC⟩
      -- the probability of more than `t` erasures
      have hP : ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ t < #T), erasureWeight p T ≤
          1 / (4 * n * δ ^ 2) := by
        calc ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦ t < #T), erasureWeight p T
            ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin n) ↦
                (p + δ) * Fintype.card (Fin n) ≤ #T), erasureWeight p T := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT ↦ ?_)
                fun T _ _ ↦ erasureWeight_nonneg hp hp1 T
              rw [Finset.mem_filter] at hT ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [Fintype.card_fin]
              have : (t : ℝ) < #T := by exact_mod_cast hT.2
              linarith
          _ ≤ p * (1 - p) / (Fintype.card (Fin n) * δ ^ 2) :=
              sum_erasureWeight_filter_le hp hp1 hδ (by simpa using hnpos)
          _ ≤ 1 / (4 * n * δ ^ 2) := by
              rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
              have h14 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
              calc p * (1 - p) * (4 * n * δ ^ 2) = p * (1 - p) * 4 * (n * δ ^ 2) := by ring
                _ ≤ 1 / 4 * 4 * (n * δ ^ 2) := by gcongr
                _ = 1 * (n * δ ^ 2) := by ring
      -- the fraction of bad codes
      have hc : (4 : ℝ) ^ t * 2 ^ k / 2 ^ n = 1 / 2 ^ m := by
        have hn' : n = 2 * t + k + m := by omega
        rw [hn', show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, pow_add (2 : ℝ) _ m]
        field_simp
      have hm : (1 : ℝ) / 2 ^ m ≤ 1 / (δ * n) := by
        have : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hfin : 1 / (4 * n * δ ^ 2) + 1 / (δ * n) ≤ ε := by
        rw [div_lt_iff₀ hε] at hnfail
        have e1 : 1 / (4 * n * δ ^ 2) = 1 / (4 * δ ^ 2) / n := by field_simp
        have e2 : 1 / (δ * n) = 1 / δ / n := by field_simp
        rw [e1, e2, ← add_div, div_le_iff₀ hnpos]
        linarith
      rw [hc]
      linarith
  · refine ⟨1, ?_, ⟨prepareFin (fun _ ↦ 0), discardFin _, isTP_prepareFin _,
      isTP_discardFin _⟩, ?_⟩
    · rw [Nat.cast_one, Real.logb_one, zero_div]
      have : (n : ℝ) ≤ 2 * t + m := by exact_mod_cast not_lt.1 hB
      nlinarith
    · rw [CapacityCode.fidelity_eq_one_of_one _ (isTP_erasureChannel F2 hp hp1)]
      linarith

/-- **The quantum capacity of the erasure channel is at least `1 - 2p`**
(Bennett–DiVincenzo–Smolin 1997). -/
theorem one_sub_two_mul_le_quantumCapacity_erasureChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - 2 * p ≤ quantumCapacity (erasureChannel F2 p) :=
  le_csSup (bddAbove_achievable (isTP_erasureChannel F2 hp hp1))
    (isAchievableQRate_erasureChannel hp hp1)

end Achievability

end Capacity
