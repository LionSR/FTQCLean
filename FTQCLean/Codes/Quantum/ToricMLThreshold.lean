/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricNishimori
import FTQCLean.Codes.Quantum.ToricDual
import FTQCLean.Stabilizer.CSSCleaning

/-!
# An upper bound `1/4` on the maximum-likelihood threshold of the toric code

**Theorem** (`Toric.succProb_le_three_quarters`). On the `L × L` torus, `L ≥ 2`, with independent
phase flips of probability `p ∈ [1/4, 3/4]`, every decoder, maximum likelihood included and
whatever its dependence on `p` and `L`, fails with probability at least `1/4`: the error and its
correction lie in different classes of `C_Z` with probability at least `1/4`, which for a decoder
returning corrections of the right syndrome is the event of `Toric.one_sub_succProb_eq`, a wrong
homology class. `Toric.one_fourth_le_wrong_class` states it as a bound on the mean ratio of the
partition functions of the wrong homology classes. Hence the maximum-likelihood threshold of the
toric code under independent phase (or bit) flips is at most `1/4`.

The proof is finite and uses no percolation theory.

1. **Erasure genie** (`CosetDecoding.succProb_quarter_le`). Flips of probability `1/4` are an
   erasure of each qubit with probability `1/2` followed by a uniformly random flip of each erased
   qubit (`CosetDecoding.flipProb_quarter`). If the erased set `E` supports a nontrivial logical
   operator `ℓ`, then `e ↦ e + ℓ` exchanges successes with failures at equal weight, so any
   decoder succeeds with conditional probability at most `1/2`
   (`CosetDecoding.two_mul_sum_succ_le`).
2. **Self-duality** (`Toric.card_supportsLogical`). By cleaning (`CSSCode.zCount_add_xCount_compl`),
   if `E` supports no nontrivial `Z`-type logical operator then its complement supports a nontrivial
   `X`-type one, and the half-cell translation `Toric.dualChain` turns it into a `Z`-type one. So
   `E ↦ dual(Eᶜ)` injects the bad erasure sets into the good ones: at least half of the `2^n` sets
   support a nontrivial logical operator.
3. **Degradation** (`CosetDecoding.succProb_le_of_quarter`). Flips of probability
   `p ∈ [1/4, 3/4]` are the sum of independent flips of probabilities `1/4` and `2p - 1/2`; for a
   fixed second summand the decoder shifted by it is a decoder of the first.

Comparison. The toric code corrects erasures up to the bond-percolation threshold `1/2`
(T. M. Stace, S. D. Barrett and A. C. Doherty, Phys. Rev. Lett. 102, 200501 (2009)), and flips of
probability `p` are a degraded erasure of probability `2p`; with Kesten's theorem this gives
`p_c ≤ 1/4` asymptotically. What is proved here is the bound at every finite `L`, for every decoder.
Quantum-capacity (no-cloning) bounds do not apply: the phase-flip channel is degradable with
positive capacity `1 - h(p)` for every `p ≠ 1/2`, so the bound is specific to the code. The
numerical threshold is `p_c ≈ 0.109` (the Nishimori point of the random-bond Ising model).

Not proved: any bound below `1/4`, and the limit `P_fail → 1/2` for `p > 1/4`.
-/

open Finset

namespace CosetDecoding

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent flips of probability `p` on the bits `ι`. -/
noncomputable def flipProb (p : ℝ) (e : ι → F2) : ℝ :=
  ∏ i, if e i = 1 then p else 1 - p

private theorem univ_F2 : (univ : Finset F2) = {0, 1} := by decide

theorem sum_flipProb (p : ℝ) : ∑ e : ι → F2, flipProb p e = 1 := by
  unfold flipProb
  rw [← Fintype.prod_sum (fun _ (x : F2) => if x = 1 then p else 1 - p)]
  refine prod_eq_one fun _ _ => ?_
  rw [univ_F2, sum_pair (by decide)]
  simp [show (0 : F2) ≠ 1 from by decide]

omit [DecidableEq ι] in
theorem flipProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : ι → F2) : 0 ≤ flipProb p e :=
  prod_nonneg fun i _ => by split_ifs <;> linarith

/-- The weight of the erased set `E` together with the error `e`: each qubit is erased with
probability `1/2`, an erased qubit is flipped with probability `1/2`, the others are not. -/
noncomputable def eraseWeight (E : Finset ι) (e : ι → F2) : ℝ :=
  ∏ i, if i ∈ E then 1 / 4 else if e i = 0 then 1 / 2 else 0

theorem eraseWeight_nonneg (E : Finset ι) (e : ι → F2) : 0 ≤ eraseWeight E e :=
  prod_nonneg fun i _ => by split_ifs <;> norm_num

/-- **Flips of probability `1/4` are a randomly filled erasure of probability `1/2`.** -/
theorem flipProb_quarter (e : ι → F2) : flipProb (1 / 4) e = ∑ E : Finset ι, eraseWeight E e := by
  have h : ∀ i, (if e i = 1 then (1 / 4 : ℝ) else 1 - 1 / 4) =
      1 / 4 + (if e i = 0 then 1 / 2 else 0) := by
    intro i
    rcases F2.eq_zero_or_eq_one (e i) with h | h <;>
      norm_num [h, show (0 : F2) ≠ 1 from by decide]
  rw [flipProb, prod_congr rfl fun i _ => h i, prod_add, powerset_univ]
  refine sum_congr rfl fun E _ => ?_
  rw [eraseWeight, ← prod_mul_prod_compl E, ← compl_eq_univ_sdiff]
  congr 1 <;> refine prod_congr rfl fun i hi => ?_
  · simp [hi]
  · simp [mem_compl.1 hi]

theorem sum_eraseWeight (E : Finset ι) :
    ∑ e : ι → F2, eraseWeight E e = (1 / 2) ^ Fintype.card ι := by
  unfold eraseWeight
  rw [← Fintype.prod_sum (fun i (x : F2) => if i ∈ E then (1 / 4 : ℝ) else
    if x = 0 then 1 / 2 else 0), ← card_univ, ← prod_const]
  refine prod_congr rfl fun i _ => ?_
  rw [univ_F2, sum_pair (by decide)]
  by_cases hi : i ∈ E <;> norm_num [hi, show (1 : F2) ≠ 0 from by decide]

theorem eraseWeight_add {E : Finset ι} {l : ι → F2} (hl : ∀ i ∉ E, l i = 0) (e : ι → F2) :
    eraseWeight E (e + l) = eraseWeight E e := by
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ E
  · simp [hi]
  · simp [hi, hl i hi]

variable {Syn : Type*}

/-- The erased set `E` supports a nontrivial logical operator: an element of `N` outside `S`
supported on `E`. -/
def SupportsLogical (S N : AddSubgroup (ι → F2)) (E : Finset ι) : Prop :=
  ∃ l ∈ N, l ∉ S ∧ ∀ i ∉ E, l i = 0

open Classical in
/-- **The erasure genie.** If the erased set supports a nontrivial logical operator, a decoder
succeeds on at most half of the weight of the erasure. -/
theorem two_mul_sum_succ_le {S N : AddSubgroup (ι → F2)} {σ : (ι → F2) → Syn}
    (hσ : ∀ e, ∀ l ∈ N, σ (e + l) = σ e) (Q : Syn → ι → F2) {E : Finset ι}
    (hE : SupportsLogical S N E) :
    2 * ∑ e, (if e - Q (σ e) ∈ S then eraseWeight E e else 0) ≤ (1 / 2) ^ Fintype.card ι := by
  classical
  obtain ⟨l, hlN, hlS, hlE⟩ := hE
  set f : (ι → F2) → ℝ := fun e => if e - Q (σ e) ∈ S then eraseWeight E e else 0
  have key : ∀ e, f e + f (e + l) ≤ eraseWeight E e := by
    intro e
    simp only [f, hσ e l hlN, eraseWeight_add hlE]
    by_cases h1 : e - Q (σ e) ∈ S
    · have h2 : e + l - Q (σ e) ∉ S := fun h2 => hlS (by
        have := S.sub_mem h2 h1
        convert this using 1
        abel)
      simp [h1, h2]
    · simp only [h1, ite_false, zero_add]
      split_ifs <;> [exact le_rfl; exact eraseWeight_nonneg E e]
  calc 2 * ∑ e, f e = ∑ e, f e + ∑ e, f (e + l) := by
        rw [two_mul]
        congr 1
        exact (Equiv.sum_comp (Equiv.addRight l) f).symm
    _ = ∑ e, (f e + f (e + l)) := sum_add_distrib.symm
    _ ≤ ∑ e, eraseWeight E e := sum_le_sum fun e _ => key e
    _ = _ := sum_eraseWeight E

open Classical in
/-- **Decoding at flip probability `1/4`.** The success probability of every decoder is at most
`1 - 2^{-(n+1)} · #{E : E supports a nontrivial logical operator}`. -/
theorem succProb_quarter_le {S N : AddSubgroup (ι → F2)} {σ : (ι → F2) → Syn}
    (hσ : ∀ e, ∀ l ∈ N, σ (e + l) = σ e) (Q : Syn → ι → F2) [DecidablePred (SupportsLogical S N)] :
    succProb S σ (flipProb (1 / 4)) Q ≤
      1 - (1 / 2) ^ (Fintype.card ι + 1) * #(univ.filter (SupportsLogical S N)) := by
  classical
  set n := Fintype.card ι
  have hE : ∀ E : Finset ι, ∑ e, (if e - Q (σ e) ∈ S then eraseWeight E e else 0) ≤
      (1 / 2) ^ n - if SupportsLogical S N E then (1 / 2) ^ (n + 1) else 0 := by
    intro E
    by_cases h : SupportsLogical S N E
    · have := two_mul_sum_succ_le hσ Q h
      simp only [h, ↓reduceIte, pow_succ]
      linarith
    · simp only [h, ↓reduceIte, sub_zero]
      rw [← sum_eraseWeight E]
      refine sum_le_sum fun e _ => ?_
      split_ifs <;> [exact le_rfl; exact eraseWeight_nonneg E e]
  calc succProb S σ (flipProb (1 / 4)) Q
      = ∑ E : Finset ι, ∑ e, (if e - Q (σ e) ∈ S then eraseWeight E e else 0) := by
        rw [succProb, sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [flipProb_quarter]
        split_ifs <;> simp
    _ ≤ ∑ E : Finset ι, ((1 / 2) ^ n - if SupportsLogical S N E then (1 / 2) ^ (n + 1) else 0) :=
        sum_le_sum fun E _ => hE E
    _ = _ := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul,
          ← sum_filter, sum_const, nsmul_eq_mul]
        push_cast
        rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_comm]

/-- Flips of probability `p` are the sum of independent flips of probabilities `1/4` and
`2p - 1/2`. -/
theorem flipProb_eq_sum (p : ℝ) (e : ι → F2) :
    flipProb p e = ∑ e₂, flipProb (2 * p - 1 / 2) e₂ * flipProb (1 / 4) (e + e₂) := by
  unfold flipProb
  simp_rw [← prod_mul_distrib, Pi.add_apply]
  rw [← Fintype.prod_sum (fun i (y : F2) => (if y = 1 then 2 * p - 1 / 2 else 1 - (2 * p - 1 / 2)) *
    (if e i + y = 1 then (1 / 4 : ℝ) else 1 - 1 / 4))]
  refine prod_congr rfl fun i _ => ?_
  rw [univ_F2, sum_pair (by decide)]
  rcases F2.eq_zero_or_eq_one (e i) with h | h <;>
    simp [h, show (0 : F2) ≠ 1 from by decide, show (1 : F2) + 1 = 0 from by decide] <;> ring

/-- **Degradation.** If every decoder succeeds with probability at most `c` at flip probability
`1/4`, then every decoder succeeds with probability at most `c` at every flip probability
`p ∈ [1/4, 3/4]`. -/
theorem succProb_le_of_quarter [AddCommGroup Syn] {S : AddSubgroup (ι → F2)}
    (σ : (ι → F2) →+ Syn) {c : ℝ} (hc : ∀ Q, succProb S σ (flipProb (1 / 4)) Q ≤ c) {p : ℝ}
    (hp0 : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4) (Q : Syn → ι → F2) :
    succProb S σ (flipProb p) Q ≤ c := by
  classical
  have hr0 : 0 ≤ 2 * p - 1 / 2 := by linarith
  have hr1 : 2 * p - 1 / 2 ≤ 1 := by linarith
  -- For a fixed second summand `e₂`, the shifted decoder.
  have hshift : ∀ e₂ : ι → F2,
      (∑ e, if e - Q (σ e) ∈ S then flipProb (1 / 4) (e + e₂) else 0) =
        succProb S σ (flipProb (1 / 4)) (fun s => Q (s + σ e₂) - e₂) := by
    intro e₂
    rw [succProb, ← Equiv.sum_comp (Equiv.addRight e₂)]
    refine sum_congr rfl fun e₁ _ => ?_
    have hee : e₁ + e₂ + e₂ = e₁ := by
      funext i
      simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [Equiv.coe_addRight, hee, map_add, sub_sub_eq_add_sub]
  calc succProb S σ (flipProb p) Q
      = ∑ e₂, flipProb (2 * p - 1 / 2) e₂ *
          ∑ e, if e - Q (σ e) ∈ S then flipProb (1 / 4) (e + e₂) else 0 := by
        rw [succProb]
        simp_rw [flipProb_eq_sum p, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ e₂, flipProb (2 * p - 1 / 2) e₂ * c := by
        refine sum_le_sum fun e₂ _ => mul_le_mul_of_nonneg_left ?_ (flipProb_nonneg hr0 hr1 e₂)
        rw [hshift]
        exact hc _
    _ = c := by rw [← sum_mul, sum_flipProb, one_mul]

end CosetDecoding

namespace Toric

variable {L : ℕ}

open CosetDecoding

/-- The half-cell translation `Toric.dualChain` is the relabelling of the qubits by `dualPerm`. -/
def dualPerm (L : ℕ) : Edge L ≃ Edge L := hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)

theorem dualChain_apply (e : Edge L → F2) (q : Edge L) : dualChain e q = e (dualPerm L q) := rfl

theorem dualPerm_dualPerm (q : Edge L) : dualPerm L (dualPerm L q) = q := by
  rcases q with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

theorem dotProduct_dualChain (x y : Edge L → F2) : x ⬝ᵥ dualChain y = dualChain x ⬝ᵥ y := by
  unfold dotProduct
  rw [← Equiv.sum_comp (dualPerm L)]
  refine sum_congr rfl fun q _ => ?_
  rw [dualChain_apply, dualChain_apply, dualPerm_dualPerm]

/-- Self-duality carries the `X`-type logical operators to the `Z`-type ones. -/
theorem dualChain_mem_dual_xStabilizers (hL : 2 ≤ L) {x : Edge L → F2}
    (hx : x ∈ (toricCode L hL).C_Z.dual) : dualChain x ∈ (toricCode L hL).C_X.dual := by
  rw [LinearCode.mem_dual] at hx ⊢
  intro c hc
  rw [dotProduct_dualChain]
  exact hx _ ((mem_xStabilizers_iff_dual hL c).1 hc)

noncomputable instance (hL : 2 ≤ L) :
    DecidablePred (SupportsLogical (toricCode L hL).C_Z.toAddSubgroup
      (toricCode L hL).C_X.dual.toAddSubgroup) := Classical.decPred _

/-- **Self-duality counting.** At least half of the sets of qubits support a nontrivial
`Z`-type logical operator of the toric code. -/
theorem card_supportsLogical (hL : 2 ≤ L) :
    2 ^ Fintype.card (Edge L) ≤
      2 * #(univ.filter (SupportsLogical (toricCode L hL).C_Z.toAddSubgroup
        (toricCode L hL).C_X.dual.toAddSubgroup)) := by
  classical
  set C := toricCode L hL
  set good := univ.filter (SupportsLogical C.C_Z.toAddSubgroup C.C_X.dual.toAddSubgroup)
  have hk : C.toStabCode.numLogical = 2 := numLogical_toricCode L hL
  -- `A` supports a nontrivial `Z`-type logical operator iff `zCount A ≠ 0`.
  have hgood : ∀ A : Finset (Edge L), A ∈ good ↔ C.zCount A ≠ 0 := by
    intro A
    rw [mem_filter, Ne, C.zCount_eq_zero_iff, not_le_iff_exists_mem_notMem]
    simp only [mem_univ, true_and, SupportsLogical, Submodule.mem_toAddSubgroup,
      Submodule.mem_inf, LinearCode.mem_supp, Finset.mem_coe]
    constructor
    · rintro ⟨l, hlN, hlS, hlA⟩; exact ⟨l, ⟨hlN, hlA⟩, hlS⟩
    · rintro ⟨l, ⟨hlN, hlA⟩, hlS⟩; exact ⟨l, hlN, hlS, hlA⟩
  -- The map `A ↦ dual(Aᶜ)`.
  let Φ : Finset (Edge L) → Finset (Edge L) := fun A => univ.filter fun q => dualPerm L q ∉ A
  have hΦinj : Function.Injective Φ := by
    intro A B h
    ext q
    have := congrArg (fun F => dualPerm L q ∈ F) h
    simp only [Φ, mem_filter, mem_univ, true_and, dualPerm_dualPerm] at this
    tauto
  have hΦ : ∀ A ∉ good, Φ A ∈ good := by
    intro A hA
    have h0 : C.zCount A = 0 := by
      by_contra h; exact hA ((hgood A).2 h)
    have hx : C.xCount Aᶜ ≠ 0 := by
      rw [C.xCount_compl_of_zCount_eq_zero h0, hk]; norm_num
    rw [Ne, C.xCount_eq_zero_iff, not_le_iff_exists_mem_notMem] at hx
    obtain ⟨x, ⟨hxd, hxA⟩, hxC⟩ := hx
    rw [mem_filter]
    refine ⟨mem_univ _, dualChain x, dualChain_mem_dual_xStabilizers hL hxd,
      fun h => hxC ((mem_xStabilizers_iff_dual hL x).2 h), fun q hq => ?_⟩
    rw [dualChain_apply]
    refine (LinearCode.mem_supp.1 hxA) _ ?_
    simp only [Φ, mem_filter, mem_univ, true_and, not_not] at hq
    simpa using hq
  -- Hence `#bad ≤ #good`.
  have hbad : #goodᶜ ≤ #good :=
    card_le_card_of_injOn Φ (fun A hA => hΦ A (mem_compl.1 hA)) hΦinj.injOn
  rw [card_compl, Fintype.card_finset] at hbad
  have hle : #good ≤ 2 ^ Fintype.card (Edge L) := by
    rw [← Fintype.card_finset]; exact card_le_univ good
  have hn : Fintype.card (Fin L × Fin L ⊕ Fin L × Fin L) = Fintype.card (Edge L) := rfl
  rw [hn] at hbad
  omega

/-- **The maximum-likelihood threshold of the toric code is at most `1/4`.** On the `L × L`
torus, `L ≥ 2`, with independent phase flips of probability `1/4 ≤ p ≤ 3/4`, every decoder `Q`
succeeds with probability at most `3/4`: the error and the correction lie in the same class of
`C_Z` with probability at most `3/4`. -/
theorem succProb_le_three_quarters (hL : 2 ≤ L) {p : ℝ} (hp0 : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4)
    (Q : (Site L → F2) → Edge L → F2) :
    succProb (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p) Q ≤ 3 / 4 := by
  classical
  set S := (toricCode L hL).C_Z.toAddSubgroup
  set N := (toricCode L hL).C_X.dual.toAddSubgroup
  have hσ : ∀ e, ∀ l ∈ N, boundary (e + l) = boundary e := by
    intro e l hl
    rw [map_add, (mem_dual_xStabilizers_iff hL l).1 hl, add_zero]
  have hquarter : ∀ Q', succProb S boundary.toAddMonoidHom (flipProb (1 / 4)) Q' ≤ 3 / 4 := by
    intro Q'
    refine (succProb_quarter_le (N := N) hσ Q').trans ?_
    have hc := card_supportsLogical hL
    have hcard : ((2 : ℝ) ^ Fintype.card (Edge L)) ≤
        2 * #(univ.filter (SupportsLogical S N)) := by
      exact_mod_cast hc
    have h2 : (1 / 2 : ℝ) ^ (Fintype.card (Edge L) + 1) * 2 ^ Fintype.card (Edge L) = 1 / 2 := by
      rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]
      norm_num
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ (Fintype.card (Edge L) + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcard hpos]
  exact succProb_le_of_quarter boundary.toAddMonoidHom hquarter hp0 hp1 Q

/-- **The failure probability is at least `1/4`** for `1/4 ≤ p ≤ 3/4`, for every decoder. -/
theorem one_fourth_le_one_sub_succProb (hL : 2 ≤ L) {p : ℝ} (hp0 : 1 / 4 ≤ p) (hp1 : p ≤ 3 / 4)
    (Q : (Site L → F2) → Edge L → F2) :
    1 / 4 ≤ 1 - succProb (toricCode L hL).C_Z.toAddSubgroup boundary (errorProb p) Q := by
  have := succProb_le_three_quarters hL hp0 hp1 Q
  linarith

/-- The same bound in the form of `Toric.one_sub_succProb_eq`: for `1/4 ≤ p ≤ 3/4` and every
decoder returning corrections of the right syndrome, the mean weight of the three wrong homology
classes, a ratio of random-bond Ising partition functions on the Nishimori line, is at least
`1/4`. -/
theorem one_fourth_le_wrong_class (hL : 2 ≤ L) (base : Site L) {p : ℝ} (hp0 : 1 / 4 ≤ p)
    (hp1 : p ≤ 3 / 4) {Q : (Site L → F2) → Edge L → F2} (hQ : IsValidDecoder Q) :
    1 / 4 ≤ ∑ e, errorProb p e *
      ((∑ w ∈ univ.erase 0, rbimPartition (nishimoriBeta p) (Q (boundary e) + loops base w)) /
        ∑ w, rbimPartition (nishimoriBeta p) (Q (boundary e) + loops base w)) := by
  rw [← one_sub_succProb_eq hL base (by linarith) (by linarith) hQ]
  exact one_fourth_le_one_sub_succProb hL hp0 hp1 Q

end Toric
