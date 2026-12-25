/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.RainsSmall

/-!
# Degenerate distance-5 stabilizer codes on at most 59 qubits

Nemec and Tansuwannont (*A Hamming-Like Bound for Degenerate Stabilizer Codes*, arXiv:2306.00048)
prove a bound stronger than the quantum Hamming bound for degenerate stabilizer codes, at large
length:

> **Corollary 1.** There exists an N (t) ∈ N such that for all n ≥ N (t), any degenerate
> [[n, k, 2t + 1]] stabilizer code satisfies the following inequality:
> k ≤ n − 1 − log2 ( ∑_{i=0}^{t} 3^i (n − 2t choose i) ).   (18)

Their Table I gives `N(2) = 60`. In their conclusion they ask: "It would be interesting to see if
the approach used by Li and Xing could lead to smaller values of N (t) that could be used to prove
Corollary 1 holds for all n for values of t > 1."

This file proves eq. (18) at `t = 2` for every `n ≤ 59`
(`StabCode.degenerate_hamming_two_of_card_le_59`). In the form
`2 ^ (k + 1) * ∑_{i ≤ 2} 3 ^ i * (n - 4 choose i) ≤ 2 ^ n` it is equivalent to eq. (18). Here
"degenerate" is `IsDegenerateFor S 2`: some nonidentity element of `S` has weight at most `4`. This
is the source's definition ("its stabilizer group S contains a non-identity element of weight less
than d") at `d = 5`. The distance is `DistGE 5`, at least `5`.

**What is in Lean and what is not.** Lean proves the range `n ≤ 59`. The range `n ≥ 60` is Nemec
and Tansuwannont's paper proof and is not formalized here. Together they give Corollary 1 at
`t = 2` for every `n`.

**Proof.**
* `n ≤ 10`: no `[[n, k ≥ 1, 5]]` stabilizer code exists (`StabCode.rains_odd`), and `k = 0` is
  arithmetic.
* `11 ≤ n ≤ 59`: let `k₀(n)` be the least `k` violating eq. (18). A degenerate code with
  `k ≥ k₀` gives a degenerate code with `k = k₀` and the same distance, by moving logical
  operators into the stabilizer (`StabCode.exists_numLogical_eq_of_le`). That code is excluded by
  the shadow linear program with the degeneracy constraint `A₁ + ⋯ + A₄ ≥ 1`
  (`StabCode.not_distGE_of_shadowLP_degenerate`), with an exact integer certificate for each `n`
  (`StabCode.DegenerateHammingTwo.cert`). The certificates were found by a floating-point linear
  program and are checked here by `rfl`. The Krawtchouk polynomials are evaluated with binomial
  coefficients through descending factorials (`StabCode.DegenerateHammingTwo.krawFast_eq`), which
  the kernel computes quickly.

For `n = 26, 27, 35–39, 47–58` the certificates use the degeneracy constraint. At these lengths the
plain shadow linear program has a feasible point (numerically), so it cannot exclude `k₀` and the
constraint is needed. For the other `n` the plain program suffices.
-/

open Finset

namespace StabCode

variable {ι : Type} [Fintype ι]

/-! ### The shadow linear program with a degeneracy constraint -/

/-- **Shadow linear programming obstruction for degenerate codes.** If a dual certificate
`(wB, wS)` has `wB j ≤ 0` for `d ≤ j ≤ n`, `0 ≤ wS j`, `0 ≤ w_i` for `0 < i ≤ n` and
`0 < w_0 + w_i` for `0 < i < d`, where `w = shadowLPWeight n r wB wS`, then no stabilizer with
some element of weight `j`, `0 < j < d`, has distance at least `d`. Compared with
`StabCode.not_distGE_of_shadowLP`, the condition `0 < w_0` is weakened by the degeneracy. -/
theorem not_distGE_of_shadowLP_degenerate (S : StabCode ι) {d : ℕ} (wB wS : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j ≤ 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ shadowLPWeight (Fintype.card ι) S.rank wB wS i)
    (h0 : ∀ i, 0 < i → i < d → 0 < shadowLPWeight (Fintype.card ι) S.rank wB wS 0 +
      shadowLPWeight (Fintype.card ι) S.rank wB wS i)
    (hdeg : ∃ j, 0 < j ∧ j < d ∧ 0 < S.weightCount j) :
    ¬ S.DistGE d := by
  intro hd
  set n := Fintype.card ι
  set w := shadowLPWeight n S.rank wB wS
  have hle : ∑ i ∈ range (n + 1), (S.weightCount i : ℤ) * w i ≤ 0 := by
    rw [sum_weightCount_mul_shadowLPWeight]
    have hB_le : ∑ j ∈ range (n + 1),
        wB j * ((2 ^ S.rank : ℤ) * ((S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ))) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      · by_cases hjd : j < d
        · rw [(distGE_iff_dualWeightCount_eq.1 hd) j hjpos hjd]
          simp
        · have hdiff : (0 : ℤ) ≤ (S.dualWeightCount j : ℤ) - (S.weightCount j : ℤ) :=
            sub_nonneg.2 (Int.ofNat_le.2 (S.weightCount_le_dualWeightCount j))
          exact mul_nonpos_of_nonpos_of_nonneg (hwB j hj (Nat.le_of_not_lt hjd))
            (mul_nonneg (by positivity) hdiff)
    have hS_ge : 0 ≤ ∑ j ∈ range (n + 1),
        wS j * ((2 ^ S.rank : ℤ) * (S.shadowCount j : ℤ)) :=
      sum_nonneg fun j hj =>
        mul_nonneg (hwS j hj) (mul_nonneg (by positivity) (S.shadowCount_nonneg j))
    linarith
  obtain ⟨j, hj0, hjd, hAj⟩ := hdeg
  have hjn : j ≤ n := by
    by_contra h
    have := S.weightCount_eq_zero_of_card_lt (j := j) (by omega)
    omega
  have hwj : 0 ≤ w j := hpos j (mem_range.2 (by omega)) hj0
  have hsub : ({0, j} : Finset ℕ) ⊆ range (n + 1) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp
    · rw [mem_singleton.1 hx]; exact mem_range.2 (by omega)
  have hge : ∑ i ∈ ({0, j} : Finset ℕ), (S.weightCount i : ℤ) * w i ≤
      ∑ i ∈ range (n + 1), (S.weightCount i : ℤ) * w i := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun i hi hni => ?_
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hni
      · exact h
    exact mul_nonneg (Int.natCast_nonneg _) (hpos i hi hi0)
  rw [sum_pair (by omega), weightCount_zero, Nat.cast_one, one_mul] at hge
  have hA : (1 : ℤ) ≤ S.weightCount j := by exact_mod_cast hAj
  have := h0 j hj0 hjd
  nlinarith

/-! ### Moving logical operators into the stabilizer -/

/-- **Subcode containing the stabilizer.** An `[[n, k, d]]` code with `k ≥ 1` gives an
`[[n, k - 1, d]]` code whose stabilizer contains the original one (the proof of
`StabCode.exists_subcode`, with the containment recorded). -/
theorem exists_subcode_hat_le (S : StabCode ι) (hk : 1 ≤ S.numLogical) {d : ℕ}
    (hS : S.DistGE d) :
    ∃ T : StabCode ι, T.numLogical + 1 = S.numLogical ∧ T.DistGE d ∧ S.hat ≤ T.hat := by
  have hdim := Symp.finrank_add_finrank_dual S.hat
  have hr := S.rank_add_numLogical
  rw [rank] at hr
  have hlt : S.hat < Symp.dual S.hat := by
    refine lt_of_le_of_ne (Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat) fun h => ?_
    rw [← h] at hdim
    omega
  obtain ⟨L, hL, hLS⟩ := exists_mem_notMem_of_lt hlt
  set V := S.hat ⊔ Submodule.span F2 {L}
  have hVdual : Symp.dual V ≤ Symp.dual S.hat := Symp.dual_le_dual le_sup_left
  have hV : Symp.IsIsotropic V := by
    rw [Symp.isIsotropic_iff_le_dual]
    refine sup_le ?_ ?_
    · intro w hw
      have hw' := Symp.mem_dual.1 (Symp.isIsotropic_iff_le_dual.1 S.isIsotropic_hat hw)
      rw [Symp.mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, hw' a ha, map_smul, LinearMap.smul_apply,
        Symp.form_eq_zero_comm.1 (Symp.mem_dual.1 hL w hw), smul_zero, add_zero]
    · rw [Submodule.span_singleton_le_iff_mem, Symp.mem_dual]
      intro v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [map_add, LinearMap.add_apply, Symp.mem_dual.1 hL a ha, map_smul,
        LinearMap.smul_apply, Symp.form_self, smul_zero, add_zero]
  refine ⟨ofHat V hV, ?_, ?_, by rw [hat_ofHat]; exact le_sup_left⟩
  · have h1 := numLogical_ofHat V hV
    have h2 : Module.finrank F2 V = Module.finrank F2 S.hat + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq S.hat (Submodule.span F2 {L})
      have hinf : S.hat ⊓ Submodule.span F2 {L} = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx, hxL⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxL
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((S.hat.smul_mem_iff hc).1 hx) hLS
      have hL0 : L ≠ 0 := fun h => hLS (h ▸ S.hat.zero_mem)
      rw [hinf, finrank_bot, finrank_span_singleton hL0] at this
      omega
    omega
  · rw [distGE_iff_symp] at *
    rw [hat_ofHat]
    intro v hv hw
    exact le_sup_left (a := S.hat) (hS v (hVdual hv) hw)

/-- Degeneracy passes to a larger stabilizer. -/
theorem IsDegenerateFor.mono {S T : StabCode ι} {t : ℕ} (h : S.hat ≤ T.hat)
    (hS : S.IsDegenerateFor t) : T.IsDegenerateFor t := by
  obtain ⟨j, hj0, hjt, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hS
  obtain ⟨v, hv, hw⟩ := weightCount_pos_iff.1 hpos
  exact isDegenerateFor_iff_exists_weightCount_pos.2 ⟨j, hj0, hjt,
    weightCount_pos_iff.2 ⟨v, h hv, hw⟩⟩

/-- A degenerate `[[n, k, d]]` code gives a degenerate `[[n, k', d]]` code for every `k' ≤ k`. -/
theorem exists_numLogical_eq_of_le (S : StabCode ι) {d t k : ℕ} (hd : S.DistGE d)
    (hdeg : S.IsDegenerateFor t) (hk : k ≤ S.numLogical) :
    ∃ T : StabCode ι, T.numLogical = k ∧ T.DistGE d ∧ T.IsDegenerateFor t := by
  obtain ⟨m, hm⟩ : ∃ m, S.numLogical = k + m := ⟨S.numLogical - k, by omega⟩
  induction m generalizing S with
  | zero => exact ⟨S, by omega, hd, hdeg⟩
  | succ m ih =>
    obtain ⟨T, hT, hTd, hle⟩ := exists_subcode_hat_le S (by omega) hd
    exact ih T hTd (hdeg.mono hle) (by omega) (by omega)

namespace DegenerateHammingTwo

/-! ### Fast evaluation of the certificates -/

/-- Binomial coefficients through descending factorials. -/
def chooseFast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The Krawtchouk polynomial with `chooseFast`. -/
def krawFast (c n j z : ℕ) : ℤ :=
  ∑ m ∈ range (j + 1),
    (-1) ^ m * (c : ℤ) ^ (j - m) * (chooseFast z m : ℤ) * (chooseFast (n - z) (j - m) : ℤ)

theorem krawFast_eq (c n j z : ℕ) : krawFast c n j z = krawtchouk c n j z := by
  simp only [krawFast, krawtchouk, chooseFast_eq]

/-- A function `ℕ → ℤ` given by a list of (index, value) pairs. -/
def ofList (l : List (ℕ × ℤ)) (j : ℕ) : ℤ := (l.map fun p => if p.1 = j then p.2 else 0).sum

theorem ofList_cons (p : ℕ × ℤ) (l : List (ℕ × ℤ)) (j : ℕ) :
    ofList (p :: l) j = (if p.1 = j then p.2 else 0) + ofList l j := by
  simp [ofList]

theorem sum_ofList_mul (l : List (ℕ × ℤ)) (g : ℕ → ℤ) {n : ℕ} (h : ∀ p ∈ l, p.1 ≤ n) :
    ∑ j ∈ range (n + 1), ofList l j * g j = (l.map fun p => p.2 * g p.1).sum := by
  induction l with
  | nil => simp [ofList]
  | cons p l ih =>
    simp only [ofList_cons, add_mul, sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq _ p.1]
    split_ifs with hm
    · rfl
    · exact absurd (mem_range.2 (by have := h p (List.mem_cons_self ..); omega)) hm

theorem ofList_nonpos (l : List (ℕ × ℤ)) (j : ℕ) (h : ∀ p ∈ l, p.1 = j → p.2 ≤ 0) :
    ofList l j ≤ 0 := by
  induction l with
  | nil => simp [ofList]
  | cons p l ih =>
    rw [ofList_cons]
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    split_ifs with hp
    · linarith [h p (List.mem_cons_self ..) hp]
    · linarith

theorem ofList_nonneg (l : List (ℕ × ℤ)) (j : ℕ) (h : ∀ p ∈ l, 0 ≤ p.2) : 0 ≤ ofList l j := by
  induction l with
  | nil => simp [ofList]
  | cons p l ih =>
    rw [ofList_cons]
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    split_ifs
    · linarith [h p (List.mem_cons_self ..)]
    · linarith

/-- `shadowLPWeight` for sparse certificates, with `krawFast`. -/
def wFast (n r : ℕ) (cB cS : List (ℕ × ℤ)) (i : ℕ) : ℤ :=
  (cB.map fun p => p.2 * (krawFast 3 n p.1 i - if i = p.1 then (2 ^ r : ℤ) else 0)).sum -
    (cS.map fun p => p.2 * ((-1 : ℤ) ^ i * krawFast 3 n p.1 i)).sum

theorem shadowLPWeight_ofList {n r : ℕ} {cB cS : List (ℕ × ℤ)} (hB : ∀ p ∈ cB, p.1 ≤ n)
    (hS : ∀ p ∈ cS, p.1 ≤ n) (i : ℕ) :
    shadowLPWeight n r (ofList cB) (ofList cS) i = wFast n r cB cS i := by
  rw [shadowLPWeight, sum_sub_distrib,
    sum_ofList_mul cB (fun j => krawtchouk 3 n j i - if i = j then (2 ^ r : ℤ) else 0) hB,
    sum_ofList_mul cS (fun j => (-1 : ℤ) ^ i * krawtchouk 3 n j i) hS, wFast]
  simp only [krawFast_eq]

/-- A certificate: the least violating `k₀` and the sparse dual vectors. -/
structure Cert where
  k0 : ℕ
  cB : List (ℕ × ℤ)
  cS : List (ℕ × ℤ)

/-- The volume `∑_{i ≤ 2} 3 ^ i * (n - 4 choose i)` of eq. (18) at `t = 2`. -/
def vol (n : ℕ) : ℕ := ∑ i ∈ range 3, 3 ^ i * (n - 4).choose i

/-- The checks of a certificate at length `n`, as a Boolean. -/
def certOK (n : ℕ) (c : Cert) : Bool :=
  c.cB.all (fun p => decide (p.1 ≤ n) && (decide (p.1 < 5) || decide (p.2 ≤ 0))) &&
  c.cS.all (fun p => decide (p.1 ≤ n) && decide (0 ≤ p.2)) &&
  (List.range n).all (fun i => decide (0 ≤ wFast n (n - c.k0) c.cB c.cS (i + 1))) &&
  (List.range 4).all (fun i =>
    decide (0 < wFast n (n - c.k0) c.cB c.cS 0 + wFast n (n - c.k0) c.cB c.cS (i + 1))) &&
  decide (2 ^ c.k0 * vol n ≤ 2 ^ n) && decide (c.k0 ≤ n)

/-- The certificates, found by a floating-point linear program and checked by `certOK_cert`. -/
def cert : ℕ → Cert
@@DATA@@
  | _ => ⟨0, [], []⟩

theorem certOK_cert {n : ℕ} (h1 : @@LO@@ ≤ n) (h2 : n ≤ @@HI@@) : certOK n (cert n) = true := by
  interval_cases n <;> rfl

theorem not_distGE_five_of_certOK (S : StabCode ι) {c : Cert}
    (hc : certOK (Fintype.card ι) c = true) (hk : S.numLogical = c.k0)
    (hdeg : S.IsDegenerateFor 2) : ¬ S.DistGE 5 := by
  set n := Fintype.card ι
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hB, hS⟩, hpos⟩, h0⟩, -⟩, -⟩ := hc
  have hr : S.rank = n - c.k0 := by have := S.rank_add_numLogical; omega
  have hBn : ∀ p ∈ c.cB, p.1 ≤ n := fun p hp => (hB p hp).1
  have hSn : ∀ p ∈ c.cS, p.1 ≤ n := fun p hp => (hS p hp).1
  refine not_distGE_of_shadowLP_degenerate S (ofList c.cB) (ofList c.cS) ?_ ?_ ?_ ?_ ?_
  · intro j _ hj
    refine ofList_nonpos _ _ fun p hp hpj => ?_
    rcases (hB p hp).2 with h | h
    · omega
    · exact h
  · exact fun j _ => ofList_nonneg _ _ fun p hp => (hS p hp).2
  · intro i hi hi0
    rw [hr, shadowLPWeight_ofList hBn hSn]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact hpos m (by have := mem_range.1 hi; omega)
  · intro i hi0 hi5
    rw [hr, shadowLPWeight_ofList hBn hSn, shadowLPWeight_ofList hBn hSn]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact h0 m (by omega)
  · obtain ⟨j, hj0, hj4, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hdeg
    exact ⟨j, hj0, by omega, hpos⟩

theorem pow_mul_vol_le {n : ℕ} {c : Cert} (hc : certOK n c = true) :
    2 ^ c.k0 * vol n ≤ 2 ^ n := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

end DegenerateHammingTwo

open DegenerateHammingTwo in
/-- **Nemec–Tansuwannont, Corollary 1 (arXiv:2306.00048), at `t = 2`, for `n ≤ 59`.** A
stabilizer code on `n ≤ 59` qubits with distance at least `5` that has a nonidentity element of
weight at most `4` satisfies `2 ^ (k + 1) * ∑_{i ≤ 2} 3 ^ i * (n - 4 choose i) ≤ 2 ^ n`, that is
`k ≤ n - 1 - log₂ ∑_{i ≤ 2} 3 ^ i (n - 4 choose i)`, their eq. (18). The source proves it for
`n ≥ 60`; that part is not formalized. -/
theorem degenerate_hamming_two_of_card_le_59 (S : StabCode ι) (hn : Fintype.card ι ≤ 59)
    (hd : S.DistGE 5) (hdeg : S.IsDegenerateFor 2) :
    2 ^ (S.numLogical + 1) * ∑ i ∈ range 3, 3 ^ i * (Fintype.card ι - 4).choose i ≤
      2 ^ Fintype.card ι := by
  change 2 ^ (S.numLogical + 1) * vol (Fintype.card ι) ≤ 2 ^ Fintype.card ι
  by_cases hsmall : Fintype.card ι ≤ 10
  · have hk : S.numLogical = 0 := by
      by_contra hk
      have := rains_odd 2 (by norm_num) (by norm_num) S (by omega) hd
      omega
    have hn1 : 1 ≤ Fintype.card ι := by
      obtain ⟨j, hj0, -, hpos⟩ := isDegenerateFor_iff_exists_weightCount_pos.1 hdeg
      by_contra h
      have := S.weightCount_eq_zero_of_card_lt (j := j) (by omega)
      omega
    rw [hk]
    generalize Fintype.card ι = n at hsmall hn1
    interval_cases n <;> decide
  · by_contra hlt
    have hc := certOK_cert (n := Fintype.card ι) (by omega) hn
    have hk0 : (cert (Fintype.card ι)).k0 ≤ S.numLogical := by
      by_contra h
      have h1 : 2 ^ (S.numLogical + 1) ≤ 2 ^ (cert (Fintype.card ι)).k0 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := pow_mul_vol_le hc
      exact hlt (le_trans (Nat.mul_le_mul_right _ h1) h2)
    obtain ⟨T, hT, hTd, hTdeg⟩ := exists_numLogical_eq_of_le S hd hdeg hk0
    exact not_distGE_five_of_certOK T hc hT hTdeg hTd

end StabCode
