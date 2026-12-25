/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErasureAchievability
import FTQCLean.Stabilizer.HashingBound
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
* **Counting codes.** At most `4^{|T|}` classes are supported on `T`
  (`StabCode.card_filter_support_subset_le`), and each nonzero class is a nontrivial logical
  operator of at most the fraction `2^k / 2^n` of the `[[n, k]]` codes
  (`StabCode.card_logical_mul_le`, from eq. (7.3)). Averaging over the codes, some `[[n, k]]`
  code fails on a random erasure pattern with probability at most `P(|E| > t) + 4^t 2^k / 2^n`
  (`StabCode.exists_numLogical_eq_sum_erasureWeight_le`).
* **Concentration.** The number of erased sites is at least `(p + δ) n` with probability at most
  `p (1 - p) / (n δ²)` (Chebyshev, `sum_erasureWeight_filter_le`).
* **Capacity.** With the flag decoder of `FTQCLean.Quantum.Channel.ErasureAchievability` a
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
    QCode.Detects S.codeSpace (ManyBody.supportedOperators (fun _ : ι ↦ F2) T) := by
  have hspan := GenPauli.span_toMatrix_support_subset Pauli.phaseChar
    Pauli.isPrimitive_phaseChar_toPhase T
  have hset : (ManyBody.supportedOperators (fun _ : ι ↦ F2) T : Set (Matrix (ι → F2) (ι → F2) ℂ)) =
      (Submodule.span ℂ (Pauli.toMatrix '' {P : Pauli ι | P.support ⊆ T}) : Set _) := by
    rw [hspan]
    rfl
  rw [hset, QCode.detects_span_iff, detects_codeSpace_iff]
  intro P hP hN
  exact h _ hP (mem_normalizer_iff_toSymp.1 hN)

/-- At most `4^{|T|}` symplectic vectors are supported on `T`. -/
theorem card_filter_support_subset_le (T : Finset ι) :
    #(univ.filter fun v : Symp ι F2 ↦ Symp.support v ⊆ T) ≤ 4 ^ #T := by
  have h : #(univ.filter fun v : Symp ι F2 ↦ Symp.support v ⊆ T) ≤
      Fintype.card (T ⊕ T → F2) := by
    refine Finset.card_le_card_of_injOn (fun v j ↦ v (Sum.map Subtype.val Subtype.val j))
      (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro v hv w hw hvw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
    funext j
    rcases j with i | i
    · by_cases hi : i ∈ T
      · exact congrFun hvw (Sum.inl ⟨i, hi⟩)
      · rw [(Symp.notMem_support.1 fun h ↦ hi (hv h)).1,
          (Symp.notMem_support.1 fun h ↦ hi (hw h)).1]
    · by_cases hi : i ∈ T
      · exact congrFun hvw (Sum.inr ⟨i, hi⟩)
      · rw [(Symp.notMem_support.1 fun h ↦ hi (hv h)).2,
          (Symp.notMem_support.1 fun h ↦ hi (hw h)).2]
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_coe, ZMod.card, ← two_mul, pow_mul]
  norm_num

open scoped Classical in
/-- **Random stabilizer codes against random erasures** (Bennett–DiVincenzo–Smolin 1997, with
the counting of Gottesman, eq. (7.3)). For every `k ≤ n` and every threshold `t`, some
`[[n, k]]` stabilizer code has a nontrivial logical operator supported on the erased set only
with probability at most `P(|E| > t) + 4^t 2^k / 2^n`, when each site is erased independently
with probability `p`.

The proof averages over all `[[n, k]]` codes: a set `T` of at most `t` sites supports at most
`4^t` classes, each a nontrivial logical operator for at most the fraction `2^k / 2^n` of the
codes (`StabCode.card_logical_mul_le`). -/
theorem exists_numLogical_eq_sum_erasureWeight_le {k : ℕ} (hk : k ≤ Fintype.card ι) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ T ∈ univ.filter (fun T : Finset ι ↦ ∃ v : Symp ι F2, Symp.support v ⊆ T ∧
          v ∈ Symp.dual S.hat ∧ v ∉ S.hat), Capacity.erasureWeight p T ≤
        ∑ T ∈ univ.filter (fun T : Finset ι ↦ t < #T), Capacity.erasureWeight p T +
          4 ^ t * 2 ^ k / 2 ^ Fintype.card ι := by
  let : Fintype (StabCode ι) := Fintype.ofFinite _
  set n := Fintype.card ι
  set 𝒞 : Finset (StabCode ι) := univ.filter fun S ↦ S.numLogical = k with h𝒞
  set w : Finset ι → ℝ := Capacity.erasureWeight p
  have hw0 : ∀ T, 0 ≤ w T := Capacity.erasureWeight_nonneg hp hp1
  set L : Symp ι F2 → Finset (StabCode ι) := fun v ↦
    𝒞.filter fun S ↦ v ∈ Symp.dual S.hat ∧ v ∉ S.hat with hL
  -- a fixed class is a nontrivial logical operator of few codes
  have hv : ∀ v, (#(L v) : ℝ) ≤ #𝒞 * (2 ^ k / 2 ^ n) := by
    intro v
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    by_cases h0 : v = 0
    · rw [show L v = ∅ from Finset.filter_eq_empty_iff.2 fun S _ h ↦ h.2 (h0 ▸ zero_mem _),
        Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
    · have := card_logical_mul_le hk h0
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, hL, h𝒞, Finset.filter_filter]
        using this
  -- the union bound for one code, over the classes supported on the small sets
  have hS : ∀ S ∈ 𝒞, ∑ T ∈ univ.filter (fun T : Finset ι ↦ ∃ v : Symp ι F2,
      Symp.support v ⊆ T ∧ v ∈ Symp.dual S.hat ∧ v ∉ S.hat), w T ≤
      ∑ T ∈ univ.filter (fun T : Finset ι ↦ t < #T), w T +
        ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T),
          ∑ v ∈ univ.filter (fun v : Symp ι F2 ↦ Symp.support v ⊆ T),
            if S ∈ L v then w T else 0 := by
    intro S hS
    rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not univ fun T : Finset ι ↦ t < #T]
    refine add_le_add (Finset.sum_le_sum fun T _ ↦ ?_) (Finset.sum_le_sum fun T _ ↦ ?_)
    · split_ifs
      exacts [le_rfl, hw0 T]
    · have h0 : ∀ v ∈ univ.filter (fun v : Symp ι F2 ↦ Symp.support v ⊆ T),
          0 ≤ if S ∈ L v then w T else 0 := fun v _ ↦ ite_nonneg (hw0 T) le_rfl
      split_ifs with h
      · obtain ⟨v, hvT, hvS⟩ := h
        refine le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_filter.2 ⟨mem_univ v, hvT⟩))
        rw [ite_eq_left (Finset.mem_filter.2 ⟨hS, hvS⟩)]
      · exact Finset.sum_nonneg h0
  -- averaging over the codes
  have hne : 𝒞.Nonempty := by
    rw [← Finset.card_pos, h𝒞, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.pos_of_ne_zero (card_numLogical_ne_zero hk)
  have hsumw : ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T), w T ≤ 1 := by
    rw [← Capacity.sum_erasureWeight (ι := ι) p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ ↦ hw0 T
  obtain ⟨S, hS𝒞, h⟩ := Finset.exists_le_of_sum_le hne
    (g := fun _ ↦ ∑ T ∈ univ.filter (fun T : Finset ι ↦ t < #T), w T + 4 ^ t * 2 ^ k / 2 ^ n)
    ((Finset.sum_le_sum hS).trans (by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := 𝒞) (t := univ.filter fun T : Finset ι ↦ ¬ t < #T)]
      refine add_le_add_right ?_ _
      calc _ = ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T),
              ∑ v ∈ univ.filter (fun v : Symp ι F2 ↦ Symp.support v ⊆ T), #(L v) * w T := by
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
        _ ≤ ∑ T ∈ univ.filter (fun T : Finset ι ↦ ¬ t < #T),
              #𝒞 * (4 ^ t * 2 ^ k / 2 ^ n) * w T := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            have hV : (#(univ.filter fun v : Symp ι F2 ↦ Symp.support v ⊆ T) : ℝ) ≤ 4 ^ t := by
              exact_mod_cast (card_filter_support_subset_le T).trans
                (Nat.pow_le_pow_right (by norm_num) (not_lt.1 (Finset.mem_filter.1 hT).2))
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (hw0 T)
            calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ hv v
              _ ≤ 4 ^ t * (#𝒞 * (2 ^ k / 2 ^ n) : ℝ) := by rw [nsmul_eq_mul]; gcongr
              _ = _ := by ring
        _ ≤ _ := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_of_le_one_right (by positivity) hsumw))
  exact ⟨S, (Finset.mem_filter.1 hS𝒞).2, h⟩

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
  obtain ⟨S, hSk, hS⟩ := StabCode.exists_numLogical_eq_sum_erasureWeight_le (ι := Fin n)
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
        QCode.Detects S.codeSpace (ManyBody.supportedOperators (fun _ : Fin n ↦ F2) T)),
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
