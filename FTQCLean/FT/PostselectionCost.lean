/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Postselection on a code with bounded checks costs a power of the target error

Magic state cultivation discards every run in which a check fails. We bound from below the cost of
reaching an output error `ε` in this way at a fixed physical error rate `p`.

**Model.** The last step of the protocol holds the output in a code on `n` qubits, each of which
suffers an `X` error independently with probability `p`, and then measures the `Z` checks, given by
their supports `F`, and keeps the run only if all are satisfied. Every check has at most `w`
qubits, every qubit is in at least one and at most `Δ` checks. Some error pattern `L` that satisfies
all checks gives a wrong output (an `X` logical operator). All the earlier steps are taken to be
perfect, and the checks to be measured without error.

**Result.** The probability of acceptance is at most `(1 - p)^{n / (w² Δ)}`
(`PostselectionCost.accept_le`). The error of an accepted output is at least `p^n`
(`PostselectionCost.pow_le_error`). Hence the expected number of attempts for one output is at least
`(1 / ε)^c` with `c = p / (w² Δ log (1 / p))` (`PostselectionCost.attempts_ge`). At fixed `p` this
is a power of `1 / ε`, whatever the size and the distance of the code, while distillation needs a
number of noisy inputs that is polynomial in `log (1 / ε)` (S. Bravyi and A. Kitaev,
arXiv:quant-ph/0403025; not used here). The exponent `c` is small, of order `p / log (1 / p)`, so
the bound does not contradict that cultivation is cheap at the error rates in use.

The bound is elementary. It is not claimed to be tight, and it says nothing about protocols that
correct errors or that change `p`. No matching protocol is constructed.

## Main statements

* `PostselectionCost.accept_le`, `PostselectionCost.pow_le_error`, `PostselectionCost.attempts_ge`.
-/

open Finset

namespace PostselectionCost

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability that the set of qubits with an error is `e`. -/
noncomputable def weight (p : ℝ) (e : Finset ι) : ℝ := p ^ e.card * (1 - p) ^ eᶜ.card

/-- All checks are satisfied by the errors `e`. -/
def Accepted (F : Finset (Finset ι)) (e : Finset ι) : Prop := ∀ f ∈ F, Even (e ∩ f).card

instance (F : Finset (Finset ι)) : DecidablePred (Accepted F) := fun _ =>
  inferInstanceAs (Decidable (∀ _ ∈ F, _))

/-- The probability of acceptance. -/
noncomputable def accept (p : ℝ) (F : Finset (Finset ι)) : ℝ :=
  ∑ e ∈ univ.filter (Accepted F), weight p e

/-- The error of the output of an accepted run, if the patterns in `bad` give a wrong output. -/
noncomputable def error (p : ℝ) (F : Finset (Finset ι)) (bad : Finset ι → Prop)
    [DecidablePred bad] : ℝ :=
  (∑ e ∈ univ.filter (fun e => Accepted F e ∧ bad e), weight p e) / accept p F

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Finset ι) : 0 ≤ weight p e :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)

/-- The expectation of `(-1)^{|e ∩ S|}`. -/
theorem sum_weight_sign (p : ℝ) (S : Finset ι) :
    ∑ e : Finset ι, weight p e * (-1) ^ (e ∩ S).card = (1 - 2 * p) ^ S.card := by
  have h := Finset.prod_add (fun i => p * if i ∈ S then (-1 : ℝ) else 1) (fun _ => 1 - p)
    (univ : Finset ι)
  rw [Finset.powerset_univ] at h
  have h1 : ∏ i : ι, ((p * if i ∈ S then (-1 : ℝ) else 1) + (1 - p)) = (1 - 2 * p) ^ S.card := by
    rw [← Finset.prod_const, ← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]; ring
    · intro i _ hi
      rw [ite_eq_right hi]; ring
  rw [← h1, h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, weight,
    Finset.compl_eq_univ_sdiff]
  ring

theorem sum_weight (p : ℝ) : ∑ e : Finset ι, weight p e = 1 := by
  simpa using sum_weight_sign (ι := ι) p ∅

theorem accept_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset (Finset ι)) :
    accept p F ≤ 1 := by
  rw [← sum_weight (ι := ι) p]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ =>
    weight_nonneg hp hp1 e

/-- Disjoint checks are independent. -/
theorem accept_le_of_disjoint {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) {F D : Finset (Finset ι)}
    (hD : D ⊆ F) (hdis : (D : Set (Finset ι)).PairwiseDisjoint id) (hne : ∀ f ∈ D, f.Nonempty) :
    accept p F ≤ (1 - p) ^ D.card := by
  have hcard : ∀ T ⊆ D, ∀ e : Finset ι,
      ∏ f ∈ T, (-1 : ℝ) ^ (e ∩ f).card = (-1) ^ (e ∩ T.biUnion id).card := by
    intro T hT e
    rw [Finset.prod_pow_eq_pow_sum, Finset.inter_biUnion, Finset.card_biUnion]
    · rfl
    · intro f hf g hg hfg
      exact (hdis (hT hf) (hT hg) hfg).mono Finset.inter_subset_right Finset.inter_subset_right
  have h1 : accept p F ≤
      ∑ e : Finset ι, weight p e * ∏ f ∈ D, ((-1) ^ (e ∩ f).card / 2 + 1 / 2) := by
    rw [accept, Finset.sum_filter]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro f hf
      rw [(h f (hD hf)).neg_one_pow]
      norm_num
    · refine mul_nonneg (weight_nonneg hp (by linarith) e) (Finset.prod_nonneg fun f _ => ?_)
      rcases neg_one_pow_eq_or ℝ (e ∩ f).card with h | h <;> rw [h] <;> norm_num
  refine h1.trans ?_
  have h2 : ∑ e : Finset ι, weight p e * ∏ f ∈ D, ((-1) ^ (e ∩ f).card / 2 + 1 / 2) =
      ∏ f ∈ D, ((1 - 2 * p) ^ f.card / 2 + 1 / 2) := by
    simp only [Finset.prod_add, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTD := Finset.mem_powerset.1 hT
    have h3 : ∀ e : Finset ι, weight p e * ((∏ f ∈ T, (-1 : ℝ) ^ (e ∩ f).card / 2) *
        ∏ f ∈ D \ T, (1 / 2 : ℝ)) = (weight p e * (-1) ^ (e ∩ T.biUnion id).card) *
          ((∏ _f ∈ T, (1 / 2 : ℝ)) * ∏ f ∈ D \ T, (1 / 2 : ℝ)) := by
      intro e
      rw [← hcard T hTD e]
      simp only [div_eq_mul_one_div ((-1 : ℝ) ^ _), Finset.prod_mul_distrib]
      ring
    simp only [h3]
    rw [← Finset.sum_mul, sum_weight_sign, Finset.card_biUnion fun f hf g hg hfg =>
      hdis (hTD hf) (hTD hg) hfg, ← Finset.prod_pow_eq_pow_sum]
    simp only [id, div_eq_mul_one_div ((1 - 2 * p) ^ _), Finset.prod_mul_distrib]
    ring
  rw [h2, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun f _ => ?_) fun f hf => ?_
  · have : 0 ≤ (1 - 2 * p) ^ f.card := pow_nonneg (by linarith) _
    linarith
  · have h4 : (1 - 2 * p) ^ f.card ≤ 1 - 2 * p :=
      pow_le_of_le_one (by linarith) (by linarith) (Finset.card_pos.2 (hne f hf)).ne'
    linarith

/-- Among checks of at most `w` qubits, with every qubit in at least one and at most `Δ` checks,
there are `m` disjoint ones with `n ≤ w² Δ m`. -/
theorem exists_disjoint (F : Finset (Finset ι)) {w Δ : ℕ} (hw : ∀ f ∈ F, f.card ≤ w)
    (hΔ : ∀ q, (F.filter (q ∈ ·)).card ≤ Δ) (hcov : ∀ q, ∃ f ∈ F, q ∈ f) :
    ∃ D ⊆ F, (D : Set (Finset ι)).PairwiseDisjoint id ∧ (∀ f ∈ D, f.Nonempty) ∧
      Fintype.card ι ≤ w ^ 2 * Δ * D.card := by
  classical
  let 𝒟 : Finset (Finset (Finset ι)) := F.powerset.filter fun D =>
    (D : Set (Finset ι)).PairwiseDisjoint id ∧ ∀ f ∈ D, f.Nonempty
  obtain ⟨D, hD, hmax⟩ := 𝒟.exists_max_image Finset.card ⟨∅, by simp [𝒟]⟩
  obtain ⟨hDF, hdis, hne⟩ := Finset.mem_filter.1 hD
  rw [Finset.mem_powerset] at hDF
  refine ⟨D, hDF, hdis, hne, ?_⟩
  -- every check meets the union of the chosen ones
  have hmeet : ∀ f ∈ F, f.Nonempty → ∃ u ∈ D.biUnion id, u ∈ f := by
    intro f hf hfne
    by_contra hcon
    push Not at hcon
    have hfD : f ∉ D := fun h => by
      obtain ⟨u, hu⟩ := hfne
      exact hcon u (Finset.mem_biUnion.2 ⟨f, h, hu⟩) hu
    have hins : insert f D ∈ 𝒟 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hf hDF), ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hdis.insert fun g hg _ => Finset.disjoint_left.2 fun u hu hu' => ?_
        exact hcon u (Finset.mem_biUnion.2 ⟨g, hg, hu'⟩) hu
      · exact fun g hg => (Finset.mem_insert.1 hg).elim (fun h => h ▸ hfne) (hne g)
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hfD] at this
    omega
  have hsub : (univ : Finset ι) ⊆
      (D.biUnion id).biUnion fun u => (F.filter (u ∈ ·)).biUnion id := by
    intro q _
    obtain ⟨f, hf, hq⟩ := hcov q
    obtain ⟨u, hu, huf⟩ := hmeet f hf ⟨q, hq⟩
    exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_biUnion.2
      ⟨f, Finset.mem_filter.2 ⟨hf, huf⟩, hq⟩⟩
  have h1 : ∀ u, ((F.filter (u ∈ ·)).biUnion id).card ≤ Δ * w := fun u =>
    (Finset.card_biUnion_le_card_mul _ _ w fun f hf => hw f (Finset.mem_filter.1 hf).1).trans
      (Nat.mul_le_mul_right _ (hΔ u))
  have h2 : (D.biUnion id).card ≤ D.card * w :=
    Finset.card_biUnion_le_card_mul _ _ w fun f hf => hw f (hDF hf)
  calc Fintype.card ι ≤ _ := Finset.card_le_card hsub
    _ ≤ (D.biUnion id).card * (Δ * w) := Finset.card_biUnion_le_card_mul _ _ _ fun u _ => h1 u
    _ ≤ D.card * w * (Δ * w) := Nat.mul_le_mul_right _ h2
    _ = w ^ 2 * Δ * D.card := by ring

/-- **The probability of acceptance is exponentially small in the number of qubits**:
`P(accept) ≤ (1 - p)^m` with `m ≥ n / (w² Δ)`. -/
theorem accept_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (F : Finset (Finset ι)) {w Δ : ℕ}
    (hw : ∀ f ∈ F, f.card ≤ w) (hΔ : ∀ q, (F.filter (q ∈ ·)).card ≤ Δ)
    (hcov : ∀ q, ∃ f ∈ F, q ∈ f) :
    ∃ m : ℕ, Fintype.card ι ≤ w ^ 2 * Δ * m ∧ accept p F ≤ (1 - p) ^ m := by
  obtain ⟨D, hDF, hdis, hne, hcard⟩ := exists_disjoint F hw hΔ hcov
  exact ⟨D.card, hcard, accept_le_of_disjoint hp hp1 hDF hdis hne⟩

theorem accept_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (F : Finset (Finset ι)) :
    0 < accept p F := by
  refine Finset.sum_pos' (fun e _ => weight_nonneg hp.le hp1.le e)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun f _ => by simp⟩, ?_⟩
  exact mul_pos (pow_pos hp _) (pow_pos (by linarith) _)

/-- **The error of an accepted output is at least `p^n`**, if some undetected pattern is wrong. -/
theorem pow_le_error {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 2) (F : Finset (Finset ι))
    (bad : Finset ι → Prop) [DecidablePred bad] {L : Finset ι} (hL : Accepted F L) (hbad : bad L) :
    p ^ Fintype.card ι ≤ error p F bad := by
  have h1 : p ^ Fintype.card ι ≤ weight p L := by
    rw [weight, ← Finset.card_add_card_compl L, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (by linarith) _) (pow_nonneg hp.le _)
  have h2 : weight p L ≤ ∑ e ∈ univ.filter (fun e => Accepted F e ∧ bad e), weight p e :=
    Finset.single_le_sum (f := weight p) (fun e _ => weight_nonneg hp.le (by linarith) e)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, hbad⟩)
  rw [error, le_div_iff₀ (accept_pos hp (by linarith) F)]
  have h3 := accept_le_one hp.le (by linarith) F
  have h4 : 0 ≤ p ^ Fintype.card ι := pow_nonneg hp.le _
  nlinarith

/-- **Postselection alone costs a power of `1 / ε`.** The expected number `1 / P(accept)` of
attempts for one accepted output is at least `(1 / ε)^{p / (w² Δ log (1 / p))}`, where `ε` is the
error of the accepted output. The bound holds for every code of the model, of any size. -/
theorem attempts_ge {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 2) (F : Finset (Finset ι)) {w Δ : ℕ}
    (hw : ∀ f ∈ F, f.card ≤ w) (hΔ : ∀ q, (F.filter (q ∈ ·)).card ≤ Δ)
    (hcov : ∀ q, ∃ f ∈ F, q ∈ f) (hwΔ : 0 < w ^ 2 * Δ) (bad : Finset ι → Prop) [DecidablePred bad]
    {L : Finset ι} (hL : Accepted F L) (hbad : bad L) :
    (1 / error p F bad) ^ (p / ((w ^ 2 * Δ : ℕ) * Real.log (1 / p))) ≤ 1 / accept p F := by
  obtain ⟨m, hm, hacc⟩ := accept_le hp.le hp1 F hw hΔ hcov
  have herr := pow_le_error hp hp1 F bad hL hbad
  have hA := accept_pos hp (by linarith) F
  have hlog : 0 < Real.log (1 / p) := Real.log_pos (by rw [lt_div_iff₀ hp]; linarith)
  have hK : (0 : ℝ) < (w ^ 2 * Δ : ℕ) := by exact_mod_cast hwΔ
  set c : ℝ := p / ((w ^ 2 * Δ : ℕ) * Real.log (1 / p)) with hc
  have hc0 : 0 ≤ c := div_nonneg hp.le (mul_pos hK hlog).le
  have hpn : 0 < p ^ Fintype.card ι := pow_pos hp _
  have h1 : (1 / error p F bad) ^ c ≤ (1 / p ^ Fintype.card ι) ^ c :=
    Real.rpow_le_rpow (one_div_nonneg.2 (hpn.le.trans herr))
      (one_div_le_one_div_of_le hpn herr) hc0
  have h2 : (1 / p ^ Fintype.card ι) ^ c = Real.exp (p * Fintype.card ι / (w ^ 2 * Δ : ℕ)) := by
    rw [Real.rpow_def_of_pos (by positivity), ← one_div_pow, Real.log_pow, hc]
    congr 1
    field_simp
  have h3 : p * Fintype.card ι / (w ^ 2 * Δ : ℕ) ≤ p * m := by
    rw [div_le_iff₀ hK]
    have : (Fintype.card ι : ℝ) ≤ (w ^ 2 * Δ : ℕ) * m := by exact_mod_cast hm
    nlinarith
  have h4 : (1 - p) ^ m ≤ Real.exp (-(p * m)) := by
    calc (1 - p) ^ m ≤ Real.exp (-p) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (-(p * m)) := by rw [← Real.exp_natCast_mul]; ring_nf
  rw [h2] at h1
  refine h1.trans ((Real.exp_le_exp.2 h3).trans ?_)
  rw [le_div_iff₀ hA]
  calc Real.exp (p * m) * accept p F ≤ Real.exp (p * m) * Real.exp (-(p * m)) :=
        mul_le_mul_of_nonneg_left (hacc.trans h4) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

end PostselectionCost
