/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.PowerLawThreshold

/-!
# Correlated noise with `k`-qubit terms: Preskill's sufficient condition, and a sharper one

J. Preskill, *Sufficient condition on noise correlations for scalable quantum computing*,
Quantum Inf. Comput. 13, 181–194 (2013), `arXiv:1207.6131`, extends the Aharonov–Kitaev–Preskill
threshold (`FTQCLean.FT.Assumptions.PowerLawThreshold`) from system–bath terms coupling two
qubits to terms coupling any number `k` of qubits. In his notation the noise Hamiltonian is
`H_SB = ∑_k (1/k!) ∑_{i₁…i_k} H^{(k)}_{i₁…i_k}`, and
`η̃^{(k)}₁ = max_{i₁} ∑_{i₂…i_k} ‖H^{(k)}_{i₁…i_k}‖ t₀` (eq. (4)), with `t₀` the duration of a
location. Each `k`-qubit term through a qubit occurs `(k - 1)!` times in the ordered sum, so the
total strength of the unordered `k`-qubit terms through one qubit during one location is
`η̃^{(k)}₁ / (k - 1)!`. A location acts on at most `m` qubits.

## The model

As in `PowerLawThreshold`, the evolution is an ordered product `M` of interaction factors `X j`
(contractions), and the event `j` makes the locations `supp j` faulty. Event `j` comes from a
term with `κ j` qubits, so `#supp j ≤ κ j`. The hypothesis `hη` states Preskill's eq. (4) per
location: the insertions `X j - 1` of the events with `k = i + 1` qubits touching a location `l`
have total norm at most `m η_i / i!`, where `η_i` plays the role of `η̃^{(i+1)}₁`. The passage
from a continuous Hamiltonian to the fine steps (Preskill, eqs. (18)–(21)) is not formalized, as
in `PowerLawThreshold`.

## Main results

* `norm_coverSum_le_weighted`, `isLocallyBounded_coverWeight_weighted`: **a weighted covering
  bound**. If every location `l` satisfies
  `∑_{j ∋ l} ‖X j - 1‖ · max(ε⁻¹, ε^{-#supp j}) ≤ 1`, the fault-path operators are locally
  bounded with rate `ε`. Events covering several locations are paid for at once.
* `kbody_isLocallyBounded`: the rate `ε` is valid whenever
  `∑_k (m η_{k-1} / (k-1)!) (ε⁻¹ + ε^{-k}) ≤ 1`.
* `preskill_theorem1`: **Preskill's Theorem 1**, with his hypothesis and conclusion. If
  `η̃^{(k)}₁ ≤ f_k α^k` for all `k`, then the rate is `ε = 2 m α exp(∑_k g_k / (2 k!))`, where
  `g_k = ∑_l (k-1)! f_{k+l} (2α)^l / (k+l-1)!` (eqs. (5)–(7)).
* `kbody_rate_two_m_alpha`: **strengthening (a)** of Preskill's Corollary 1, rate `2 m α`
  (Preskill: `≈ 4.72 m α`).
* `kbody_tower`, `kbody_tower_factorial`, `kbody_threshold`: the threshold in the tower form of
  `PowerLawThreshold.akp_tower`, with the rates `2 m α` and `4 m α`.
* `kbody_rate_four_m_alpha`: **strengthening (b)** of Preskill's Corollary 2, rate `4 m α` for
  `η̃^{(k)}₁ ≤ k! α^k`. Preskill's Corollary 2 needs `f_k ≤ k!/k^p` with `p > 1`; here `p = 0`.

Sums over `k` are truncated at the maximal term size `K` (finitely many qubits). This only
removes nonnegative terms from Preskill's sums, so it makes his conclusion stronger.
-/

open Finset

namespace KBodyThreshold

open PowerLawThreshold

/-- The weight of an event covering `s` locations: `max (ε⁻¹) (ε⁻¹ ^ s)`. -/
noncomputable def wt (ε : ℝ) (s : ℕ) : ℝ := max ε⁻¹ (ε⁻¹ ^ s)

theorem wt_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℕ) : 0 ≤ wt ε s :=
  le_max_of_le_left (inv_nonneg.mpr hε.le)

/-- Removing `a` locations, `1 ≤ a ≤ s`, gains at least the factor `ε ^ a` paid by the weight. -/
theorem one_le_wt_mul_pow {ε : ℝ} (hε : 0 < ε) {a s : ℕ} (ha : 1 ≤ a) (has : a ≤ s) :
    1 ≤ wt ε s * ε ^ a := by
  have hinv : ε⁻¹ ^ a * ε ^ a = 1 := by rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
  rcases le_total ε 1 with h | h
  · have hle : ε⁻¹ ^ a ≤ ε⁻¹ ^ s := pow_le_pow_right₀ (one_le_inv₀ hε |>.mpr h) has
    calc (1 : ℝ) = ε⁻¹ ^ a * ε ^ a := hinv.symm
      _ ≤ wt ε s * ε ^ a :=
        mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) (pow_nonneg hε.le a)
  · calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ wt ε s * ε ^ a := by
        refine mul_le_mul (le_max_left _ _) ?_ hε.le (wt_nonneg hε s)
        calc ε = ε ^ 1 := (pow_one ε).symm
          _ ≤ ε ^ a := pow_le_pow_right₀ h ha

section Cover

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {J Loc : Type*} [Fintype J]
  [LinearOrder J] [DecidableEq Loc]

/-- **The weighted covering bound.** Let the evolution `M` be contractive in each factor, every
factor `X j` a contraction, and `ε > 0` such that at every location `l` the insertions of the
events touching `l`, weighted by `wt ε (#supp j)`, have total at most `1`. Then the sum over the
detailed fault paths containing `P`, avoiding `Q` and covering `S` has norm at most
`(∏ j ∈ P, ‖X j - 1‖) * ε ^ #(S \ cover P)`. This refines `norm_coverSum_le`, which charges every
event as if it covered the maximal number of locations. -/
theorem norm_coverSum_le_weighted [NormOneClass A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (supp : J → Finset Loc) (X : J → A)
    (hX : ∀ j, ‖X j‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ l, ∑ j with l ∈ supp j, ‖X j - 1‖ * wt ε #(supp j) ≤ 1) (S : Finset Loc) :
    ∀ n (P Q : Finset J), Disjoint P Q → #(S \ eventFaultPath supp P) = n →
        ‖coverSum M supp (fun j => X j - 1) P Q S‖ ≤ (∏ j ∈ P, ‖X j - 1‖) * ε ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P Q hPQ hn
  have hprod0 : 0 ≤ ∏ j ∈ P, ‖X j - 1‖ := prod_nonneg fun j _ => norm_nonneg _
  by_cases h0 : n = 0
  · subst h0
    have hS : S ⊆ eventFaultPath supp P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
    rw [coverSum_of_subset M supp _ hPQ hS, pow_zero, mul_one]
    refine (hM _).trans ?_
    calc ∏ j, ‖(if j ∈ P then X j - 1 else if j ∈ Q then 1 else X j - 1 + 1)‖
        ≤ ∏ j, (if j ∈ P then ‖X j - 1‖ else 1) := by
          refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
          split_ifs
          · exact le_rfl
          · rw [norm_one]
          · rw [sub_add_cancel]
            exact hX j
      _ = ∏ j ∈ P, ‖X j - 1‖ := by rw [prod_ite_mem, univ_inter]
  · obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < #(S \ eventFaultPath supp P))
    rw [mem_sdiff] at hl
    rw [coverSum_split M supp _ P Q S hl.1]
    set C := coverers supp Q l
    have hCP : ∀ j ∈ C, j ∉ P := fun j hj hjP =>
      hl.2 (mem_eventFaultPath.mpr ⟨j, hjP, (mem_filter.mp hj).2.1⟩)
    -- for a first covering event `j`, the new number of uncovered locations
    have hterm : ∀ j ∈ C,
        ‖coverSum M supp (fun j => X j - 1) (insert j P) (Q ∪ C.filter (· < j)) S‖ ≤
          ‖X j - 1‖ * wt ε #(supp j) * ((∏ i ∈ P, ‖X i - 1‖) * ε ^ n) := by
      intro j hj
      set n' := #(S \ eventFaultPath supp (insert j P))
      have hlt : n' < n := by
        rw [← hn]
        refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl ?_, fun h => ?_⟩
        · rw [eventFaultPath_insert]
          exact subset_union_right
        · have hlmem : l ∈ S \ eventFaultPath supp P := mem_sdiff.mpr hl
          have := mem_sdiff.mp (h hlmem)
          refine this.2 ?_
          rw [eventFaultPath_insert]
          exact mem_union_left _ (mem_filter.mp hj).2.1
      have hcard : n ≤ n' + #(supp j) := by
        rw [← hn]
        calc #(S \ eventFaultPath supp P)
            ≤ #((S \ eventFaultPath supp (insert j P)) ∪ supp j) := by
              refine card_le_card fun i hi => ?_
              rw [mem_sdiff] at hi
              by_cases hij : i ∈ supp j
              · exact mem_union_right _ hij
              · refine mem_union_left _ (mem_sdiff.mpr ⟨hi.1, fun h => ?_⟩)
                rw [eventFaultPath_insert] at h
                rcases mem_union.mp h with h | h
                · exact hij h
                · exact hi.2 h
          _ ≤ n' + #(supp j) := card_union_le _ _
      have hdisj : Disjoint (insert j P) (Q ∪ C.filter (· < j)) := by
        rw [disjoint_insert_left, disjoint_union_right]
        refine ⟨fun h => ?_, ⟨hPQ, disjoint_left.mpr fun i hiP hi =>
          hCP i (mem_filter.mp hi).1 hiP⟩⟩
        rcases mem_union.mp h with h | h
        · exact (mem_filter.mp hj).2.2 h
        · exact lt_irrefl j (mem_filter.mp h).2
      have h := ih n' hlt (insert j P) _ hdisj rfl
      rw [prod_insert (hCP j hj)] at h
      -- `ε ^ n' ≤ wt ε #(supp j) * ε ^ n`
      have hpow : ε ^ n' ≤ wt ε #(supp j) * ε ^ n := by
        have hw := one_le_wt_mul_pow hε (a := n - n') (s := #(supp j)) (by omega) (by omega)
        calc ε ^ n' = ε ^ n' * 1 := (mul_one _).symm
          _ ≤ ε ^ n' * (wt ε #(supp j) * ε ^ (n - n')) :=
            mul_le_mul_of_nonneg_left hw (pow_nonneg hε.le _)
          _ = wt ε #(supp j) * ε ^ n := by
            rw [mul_left_comm, ← pow_add, show n' + (n - n') = n by omega]
      calc _ ≤ ‖X j - 1‖ * (∏ i ∈ P, ‖X i - 1‖) * ε ^ n' := h
        _ ≤ ‖X j - 1‖ * (∏ i ∈ P, ‖X i - 1‖) * (wt ε #(supp j) * ε ^ n) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) hprod0)
        _ = _ := by ring
    have hsumC : ∑ j ∈ C, ‖X j - 1‖ * wt ε #(supp j) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hj).2.1⟩) fun j _ _ => mul_nonneg (norm_nonneg _)
          (wt_nonneg hε _)).trans (hR l)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ C, ‖coverSum M supp (fun j => X j - 1) (insert j P) (Q ∪ C.filter (· < j)) S‖
        ≤ ∑ j ∈ C, ‖X j - 1‖ * wt ε #(supp j) * ((∏ i ∈ P, ‖X i - 1‖) * ε ^ n) :=
          sum_le_sum hterm
      _ = (∑ j ∈ C, ‖X j - 1‖ * wt ε #(supp j)) * ((∏ i ∈ P, ‖X i - 1‖) * ε ^ n) := by
          rw [← sum_mul]
      _ ≤ 1 * ((∏ i ∈ P, ‖X i - 1‖) * ε ^ n) :=
          mul_le_mul_of_nonneg_right hsumC (mul_nonneg hprod0 (pow_nonneg hε.le n))
      _ = _ := one_mul _

/-- **Weighted covering gives locally bounded fault-path operators with rate `ε`.** -/
theorem isLocallyBounded_coverWeight_weighted [Fintype Loc] [NormOneClass A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hR : ∀ l, ∑ j with l ∈ supp j, ‖X j - 1‖ * wt ε #(supp j) ≤ 1) :
    IsLocallyBounded (coverWeight M supp X) fun _ => ε := by
  intro S
  rw [sum_superset_coverWeight, prod_const]
  have h := norm_coverSum_le_weighted M hM supp X hX hε hR S #S ∅ ∅ (disjoint_empty_left _)
    (by simp [eventFaultPath])
  rwa [prod_empty, one_mul] at h

/-- **Terms with `k` qubits**, with a bound `W k` on the weight of an event of `k` qubits. If
every event comes from a term with `κ j ∈ [1, K]` qubits, so that it touches `#supp j ≤ κ j`
locations, and the insertions of the events with `i + 1` qubits touching any location have total
norm at most `m η_i / i!`, then the fault-path operators are locally bounded with every rate
`ε > 0` such that `∑_{i<K} (m η_i / i!) W (i+1) ≤ 1`. -/
theorem kbody_isLocallyBounded_gen [Fintype Loc] [NormOneClass A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1) (κ : J → ℕ) {K : ℕ}
    (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K) (hsupp : ∀ j, #(supp j) ≤ κ j) (m : ℝ) (η : ℕ → ℝ)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε) (W : ℕ → ℝ) (hW0 : ∀ k, 0 ≤ W k)
    (hW : ∀ s k, 1 ≤ s → s ≤ k → wt ε s ≤ W k)
    (hsum : ∑ i ∈ range K, m * η i / i.factorial * W (i + 1) ≤ 1) :
    IsLocallyBounded (coverWeight M supp X) fun _ => ε := by
  classical
  refine isLocallyBounded_coverWeight_weighted M hM supp X hX hε fun l => ?_
  calc ∑ j with l ∈ supp j, ‖X j - 1‖ * wt ε #(supp j)
      ≤ ∑ j with l ∈ supp j, ‖X j - 1‖ * W (κ j) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hW _ _
          (card_pos.mpr ⟨l, (mem_filter.mp hj).2⟩) (hsupp j)) (norm_nonneg _)
    _ = ∑ i ∈ range K, ∑ j ∈ (univ.filter fun j => l ∈ supp j).filter (fun j => κ j - 1 = i),
          ‖X j - 1‖ * W (κ j) :=
        (sum_fiberwise_of_maps_to (g := fun j => κ j - 1) (fun j _ => by
          have := hκ j; simp only [mem_range]; omega) _).symm
    _ ≤ ∑ i ∈ range K, m * η i / i.factorial * W (i + 1) := by
        refine sum_le_sum fun i hi => ?_
        have hset : (univ.filter fun j => l ∈ supp j).filter (fun j => κ j - 1 = i) =
            univ.filter fun j => l ∈ supp j ∧ κ j = i + 1 := by
          ext j
          have := hκ j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hset]
        calc ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ * W (κ j)
            = (∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖) * W (i + 1) := by
              rw [sum_mul]
              refine sum_congr rfl fun j hj => ?_
              rw [(mem_filter.mp hj).2.2]
          _ ≤ m * η i / i.factorial * W (i + 1) :=
              mul_le_mul_of_nonneg_right (hη l i (mem_range.mp hi)) (hW0 _)
    _ ≤ 1 := hsum

/-- **Terms with `k` qubits, any `ε > 0`:** the rate `ε` is valid whenever
`∑_{i<K} (m η_i / i!) (ε⁻¹ + ε^{-(i+1)}) ≤ 1`. -/
theorem kbody_isLocallyBounded [Fintype Loc] [NormOneClass A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1) (κ : J → ℕ) {K : ℕ}
    (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K) (hsupp : ∀ j, #(supp j) ≤ κ j) (m : ℝ) (η : ℕ → ℝ)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ i ∈ range K, m * η i / i.factorial * (ε⁻¹ + ε⁻¹ ^ (i + 1)) ≤ 1) :
    IsLocallyBounded (coverWeight M supp X) fun _ => ε := by
  have hi0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  refine kbody_isLocallyBounded_gen M hM supp X hX κ hκ hsupp m η hη hε
    (fun k => ε⁻¹ + ε⁻¹ ^ k) (fun k => add_nonneg hi0 (pow_nonneg hi0 k)) ?_ hsum
  intro s k h1 hsk
  refine max_le (le_add_of_nonneg_right (pow_nonneg hi0 _)) ?_
  rcases le_total ε 1 with h | h
  · exact (pow_le_pow_right₀ ((one_le_inv₀ hε).mpr h) hsk).trans (le_add_of_nonneg_left hi0)
  · refine le_add_of_le_of_nonneg ?_ (pow_nonneg hi0 _)
    calc ε⁻¹ ^ s ≤ ε⁻¹ ^ 1 := pow_le_pow_of_le_one hi0 (inv_le_one_of_one_le₀ h) h1
      _ = ε⁻¹ := pow_one _

/-- **Terms with `k` qubits, `ε ≤ 1`:** the rate `ε` is valid whenever
`∑_{i<K} (m η_i / i!) ε^{-(i+1)} ≤ 1`. -/
theorem kbody_isLocallyBounded_of_le_one [Fintype Loc] [NormOneClass A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1) (κ : J → ℕ) {K : ℕ}
    (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K) (hsupp : ∀ j, #(supp j) ≤ κ j) (m : ℝ) (η : ℕ → ℝ)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsum : ∑ i ∈ range K, m * η i / i.factorial * ε⁻¹ ^ (i + 1) ≤ 1) :
    IsLocallyBounded (coverWeight M supp X) fun _ => ε := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  refine kbody_isLocallyBounded_gen M hM supp X hX κ hκ hsupp m η hη hε
    (fun k => ε⁻¹ ^ k) (fun k => pow_nonneg (by linarith) k) ?_ hsum
  intro s k hs hsk
  refine max_le ?_ (pow_le_pow_right₀ h1 hsk)
  calc ε⁻¹ = ε⁻¹ ^ 1 := (pow_one _).symm
    _ ≤ ε⁻¹ ^ k := pow_le_pow_right₀ h1 (by omega)

end Cover

/-! ### Preskill's constants -/

/-- Preskill's `g_k` (eq. (7)) for `k = i + 1`, truncated at `K`:
`∑_l (k-1)! f_{k+l} (2α)^l / (k+l-1)!`, with `f` indexed by `k - 1`. -/
noncomputable def preskillG (α : ℝ) (f : ℕ → ℝ) (K i : ℕ) : ℝ :=
  ∑ l ∈ range (K - i), i.factorial * f (i + l) * (2 * α) ^ l / (i + l).factorial

/-- Preskill's bound on the noise strength (eq. (6)): `2 m α exp(∑_k g_k / (2 k!))`. -/
noncomputable def preskillEps (m α : ℝ) (f : ℕ → ℝ) (K : ℕ) : ℝ :=
  2 * m * α * Real.exp (∑ i ∈ range K, preskillG α f K i / (2 * (i + 1).factorial))

theorem f_le_preskillG {α : ℝ} (hα : 0 < α) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) {K i : ℕ}
    (hi : i < K) : f i ≤ preskillG α f K i := by
  unfold preskillG
  have h0 : (0 : ℕ) ∈ range (K - i) := mem_range.mpr (by omega)
  refine le_trans (le_of_eq ?_) (single_le_sum (fun l _ => div_nonneg (mul_nonneg (mul_nonneg
    (by positivity) (hf _)) (pow_nonneg (by linarith) _)) (by positivity)) h0)
  have : (i.factorial : ℝ) ≠ 0 := by positivity
  simp [this]

/-- `x ≤ exp (x / 2)`, from `exp y ≥ (1 + y/2)^2 ≥ 2 y`. -/
theorem le_exp_half (x : ℝ) : x ≤ Real.exp (x / 2) := by
  have h := Real.add_one_le_exp (x / 4)
  have he : Real.exp (x / 2) = Real.exp (x / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rcases le_or_gt (x / 4 + 1) 0 with h' | h'
  · nlinarith [Real.exp_pos (x / 2)]
  · rw [he]; nlinarith [sq_nonneg (x / 4 - 1)]

/-- The real inequality behind `preskill_theorem1`. -/
theorem preskill_sum_le {m α : ℝ} (hm : 1 ≤ m) (hα : 0 < α) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (K : ℕ) :
    ∑ i ∈ range K, m * (f i * α ^ (i + 1)) / i.factorial *
      ((preskillEps m α f K)⁻¹ + (preskillEps m α f K)⁻¹ ^ (i + 1)) ≤ 1 := by
  set G := ∑ i ∈ range K, preskillG α f K i / (2 * (i + 1).factorial)
  set E := Real.exp G
  have hG0 : 0 ≤ G := sum_nonneg fun i _ => div_nonneg
    (sum_nonneg fun l _ => by have := hf (i + l); positivity) (by positivity)
  have hE1 : 1 ≤ E := Real.one_le_exp hG0
  have hE0 : 0 < E := Real.exp_pos G
  have hεdef : preskillEps m α f K = 2 * m * α * E := rfl
  set g0 := ∑ l ∈ range K, f l * (2 * α) ^ l / l.factorial
  set B := ∑ i ∈ range K, f i / (2 * (i + 1).factorial)
  have hg0 : g0 / 2 ≤ G := by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · simp [g0, hK, hG0]
    · refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i =>
        preskillG α f K i / (2 * (i + 1).factorial)) (fun i _ => div_nonneg
          (sum_nonneg fun l _ => by have := hf (i + l); positivity) (by positivity))
          (mem_range.mpr hK))
      simp [preskillG, g0, Nat.factorial, mul_comm]
  have hB : B ≤ G := sum_le_sum fun i hi =>
    div_le_div_of_nonneg_right (f_le_preskillG hα hf (mem_range.mp hi)) (by positivity)
  -- each term splits into a part bounded by `g0` and a part bounded by `B`
  have hterm : ∀ i ∈ range K, m * (f i * α ^ (i + 1)) / i.factorial *
      ((2 * m * α * E)⁻¹ + (2 * m * α * E)⁻¹ ^ (i + 1)) ≤
        (f i * (2 * α) ^ i / i.factorial) / (2 * E) + f i / (2 * (i + 1).factorial) / E := by
    intro i _
    have hfi := hf i
    have hfac : (0 : ℝ) < i.factorial := by positivity
    have h1 : m * (f i * α ^ (i + 1)) / i.factorial * (2 * m * α * E)⁻¹ ≤
        (f i * (2 * α) ^ i / i.factorial) / (2 * E) := by
      have hαi : α ^ i ≤ (2 * α) ^ i := pow_le_pow_left₀ hα.le (by linarith) i
      have e1 : m * (f i * α ^ (i + 1)) / i.factorial * (2 * m * α * E)⁻¹ =
          (f i * α ^ i / i.factorial) / (2 * E) := by
        rw [pow_succ]; field_simp
      rw [e1]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hαi hfi) hfac.le) (by positivity)
    have h2 : m * (f i * α ^ (i + 1)) / i.factorial * (2 * m * α * E)⁻¹ ^ (i + 1) ≤
        f i / (2 * (i + 1).factorial) / E := by
      have hpow : (2 * ((i : ℝ) + 1)) * m * E ≤ (2 * m * E) ^ (i + 1) := by
        have h2i : ((i : ℝ) + 1) ≤ 2 ^ i := by
          have := Nat.lt_two_pow_self (n := i); exact_mod_cast this
        have hqi : (2 : ℝ) ^ i ≤ (2 * m * E) ^ i :=
          pow_le_pow_left₀ (by norm_num) (by nlinarith) i
        rw [pow_succ]
        have hmE : 0 < 2 * m * E := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (h2i.trans hqi) hmE.le]
      have e2 : m * (f i * α ^ (i + 1)) / i.factorial * (2 * m * α * E)⁻¹ ^ (i + 1) =
          f i * m / (i.factorial * (2 * m * E) ^ (i + 1)) := by
        rw [inv_pow, show (2 * m * α * E) ^ (i + 1) = (2 * m * E) ^ (i + 1) * α ^ (i + 1) by
          rw [← mul_pow]; ring_nf]
        field_simp
      have e3 : f i / (2 * ((i + 1).factorial : ℝ)) / E =
          f i / (i.factorial * (2 * ((i : ℝ) + 1) * E)) := by
        rw [Nat.factorial_succ]; push_cast; field_simp
      rw [e2, e3, div_le_div_iff₀ (by positivity) (by positivity)]
      have hP : 0 < (2 * m * E) ^ (i + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ f i * (i.factorial : ℝ)),
        mul_nonneg hfi hfac.le]
    rw [mul_add]
    exact add_le_add h1 h2
  have hx0 : 0 ≤ g0 / 2 + B := add_nonneg (div_nonneg (sum_nonneg fun l _ => div_nonneg
    (mul_nonneg (hf l) (pow_nonneg (by linarith) _)) (by positivity)) (by norm_num))
    (sum_nonneg fun i _ => div_nonneg (hf i) (by positivity))
  rw [hεdef]
  calc _ ≤ ∑ i ∈ range K, ((f i * (2 * α) ^ i / i.factorial) / (2 * E) +
          f i / (2 * (i + 1).factorial) / E) := sum_le_sum hterm
    _ = (g0 / 2 + B) / E := by
        simp only [g0, B, sum_add_distrib, ← sum_div]
        field_simp
    _ ≤ (g0 / 2 + B) / Real.exp ((g0 / 2 + B) / 2) := by
        refine div_le_div_of_nonneg_left hx0 (Real.exp_pos _) ?_
        exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ 1 := by
        rw [div_le_one (Real.exp_pos _)]
        exact le_exp_half _

section Theorem

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] {J Loc : Type*}
  [Fintype J] [LinearOrder J] [DecidableEq Loc] [Fintype Loc]

/-- **Preskill's Theorem 1** (arXiv:1207.6131, Section 2, eqs. (4)–(7)). Locations act on at most
`m ≥ 1` qubits, and the `k`-qubit noise strengths satisfy `η̃^{(k)}₁ ≤ f_k α^k` for all `k`
(here `η_i ≤ f_i α^{i+1}` with `i = k - 1`, `f_i ≥ 0`, `α > 0`). Then the fault-path operators are
locally bounded with Preskill's rate `ε = 2 m α exp(∑_k g_k / (2 k!))`. The model and the
reading of eq. (4) per location are described in the module docstring. The proof goes through
the weighted covering bound, which gives the stronger `kbody_rate_two_m_alpha` and
`kbody_rate_four_m_alpha`. -/
theorem preskill_theorem1 (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1)
    (κ : J → ℕ) {K : ℕ} (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K) (hsupp : ∀ j, #(supp j) ≤ κ j)
    {m : ℝ} (hm : 1 ≤ m) (η : ℕ → ℝ)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hηf : ∀ i, η i ≤ f i * α ^ (i + 1)) :
    IsLocallyBounded (coverWeight M supp X) fun _ => preskillEps m α f K := by
  have hε : 0 < preskillEps m α f K := by
    unfold preskillEps; have := Real.exp_pos (∑ i ∈ range K, preskillG α f K i /
      (2 * (i + 1).factorial)); positivity
  refine kbody_isLocallyBounded M hM supp X hX κ hκ hsupp m η hη hε ?_
  refine le_trans (sum_le_sum fun i _ => ?_) (preskill_sum_le hm hα hf K)
  have hw : 0 ≤ (preskillEps m α f K)⁻¹ + (preskillEps m α f K)⁻¹ ^ (i + 1) :=
    add_nonneg (inv_nonneg.mpr hε.le) (pow_nonneg (inv_nonneg.mpr hε.le) _)
  refine mul_le_mul_of_nonneg_right ?_ hw
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hηf i) (by linarith))
    (by positivity)

/-- `∑_{i<K} y^(i+1) ≤ 2 y` for `0 ≤ y ≤ 1/2`. -/
theorem sum_pow_succ_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (K : ℕ) :
    ∑ i ∈ range K, y ^ (i + 1) ≤ 2 * y := by
  induction K with
  | zero => simp; linarith
  | succ K ih =>
    -- `∑_{i<K+1} y^(i+1) = y (1 + ∑_{i<K} y^(i+1))`
    have h : ∑ i ∈ range (K + 1), y ^ (i + 1) = y * (1 + ∑ i ∈ range K, y ^ (i + 1)) := by
      rw [sum_range_succ', mul_add, mul_sum]
      simp only [pow_succ, zero_add, pow_zero, one_mul]
      ring_nf
    rw [h]
    nlinarith

/-- **Strengthening (a) of Preskill's Corollary 1.** If `η̃^{(k)}₁ ≤ α^k` for all `k`
(`f_k = 1`) and `2 m α ≤ 1`, the fault-path operators are locally bounded with rate `2 m α`,
for every maximal term size `K`. Preskill's Corollary 1 gives `≈ 4.72 m α` (eq. (9)).
Not found in the sources checked. -/
theorem kbody_rate_two_m_alpha (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1)
    (κ : J → ℕ) {K : ℕ} (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K) (hsupp : ∀ j, #(supp j) ≤ κ j)
    {m : ℝ} (hm : 1 ≤ m) (η : ℕ → ℝ) (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ α ^ (i + 1)) (hmα : 2 * m * α ≤ 1) :
    IsLocallyBounded (coverWeight M supp X) fun _ => 2 * m * α := by
  have hε : 0 < 2 * m * α := by positivity
  refine kbody_isLocallyBounded_of_le_one M hM supp X hX κ hκ hsupp m η hη hε hmα ?_
  -- each term is at most `m (1/(2m))^(i+1)`
  have hterm : ∀ i ∈ range K, m * η i / i.factorial * (2 * m * α)⁻¹ ^ (i + 1) ≤
      m * (1 / (2 * m)) ^ (i + 1) := by
    intro i _
    have hfac : (1 : ℝ) ≤ i.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos i)
    have hx : (2 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1) = (1 / (2 * m)) ^ (i + 1) := by
      rw [← mul_pow]; congr 1; field_simp
    have hpos : 0 ≤ (2 * m * α)⁻¹ ^ (i + 1) := pow_nonneg (by positivity) _
    calc m * η i / i.factorial * (2 * m * α)⁻¹ ^ (i + 1)
        ≤ m * η i * (2 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (div_le_self (mul_nonneg (by linarith) (hη0 i)) hfac) hpos
      _ ≤ m * α ^ (i + 1) * (2 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hηα i) (by linarith)) hpos
      _ = m * (1 / (2 * m)) ^ (i + 1) := by rw [← hx]; ring
  calc _ ≤ ∑ i ∈ range K, m * (1 / (2 * m)) ^ (i + 1) := sum_le_sum hterm
    _ = m * ∑ i ∈ range K, (1 / (2 * m)) ^ (i + 1) := by rw [mul_sum]
    _ ≤ m * (2 * (1 / (2 * m))) :=
        mul_le_mul_of_nonneg_left (sum_pow_succ_le (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) K) (by linarith)
    _ = 1 := by field_simp

/-- **Strengthening (b) of Preskill's Corollary 2.** If `η̃^{(k)}₁ ≤ k! α^k` for all `k` and
`4 m α ≤ 1`, the fault-path operators are locally bounded with rate `4 m α`, for every maximal
term size `K`. This is `f_k = k! / k^p` with `p = 0`; Preskill's Corollary 2 (eqs. (12)–(15))
needs `p > 1`, and with `p = 0` his bound grows with `K`. Not found in the sources checked. -/
theorem kbody_rate_four_m_alpha (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (supp : J → Finset Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1)
    (κ : J → ℕ) {K : ℕ} (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K) (hsupp : ∀ j, #(supp j) ≤ κ j)
    {m : ℝ} (hm : 1 ≤ m) (η : ℕ → ℝ)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ (i + 1).factorial * α ^ (i + 1))
    (hmα : 4 * m * α ≤ 1) :
    IsLocallyBounded (coverWeight M supp X) fun _ => 4 * m * α := by
  have hε : 0 < 4 * m * α := by positivity
  refine kbody_isLocallyBounded_of_le_one M hM supp X hX κ hκ hsupp m η hη hε hmα ?_
  have hterm : ∀ i ∈ range K, m * η i / i.factorial * (4 * m * α)⁻¹ ^ (i + 1) ≤
      m * (1 / (2 * m)) ^ (i + 1) := by
    intro i _
    have hfac : (0 : ℝ) < i.factorial := by positivity
    have hpos : 0 ≤ (4 * m * α)⁻¹ ^ (i + 1) := pow_nonneg (by positivity) _
    have h2 : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := i + 1)).le
    have hx : (4 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1) = (1 / (2 * m)) ^ (i + 1) / 2 ^ (i + 1) := by
      rw [← mul_pow, ← div_pow]; congr 1; field_simp; ring
    calc m * η i / i.factorial * (4 * m * α)⁻¹ ^ (i + 1)
        ≤ m * ((i + 1).factorial * α ^ (i + 1)) / i.factorial * (4 * m * α)⁻¹ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hηα i) (by linarith)) hfac.le) hpos
      _ = m * ((i : ℝ) + 1) * ((4 * m * α)⁻¹ ^ (i + 1) * α ^ (i + 1)) := by
          rw [Nat.factorial_succ]; push_cast; field_simp
      _ = m * (((i : ℝ) + 1) / 2 ^ (i + 1)) * (1 / (2 * m)) ^ (i + 1) := by rw [hx]; ring
      _ ≤ m * 1 * (1 / (2 * m)) ^ (i + 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
            (by positivity)
          rw [div_le_one (by positivity)]; exact h2
      _ = m * (1 / (2 * m)) ^ (i + 1) := by ring
  calc _ ≤ ∑ i ∈ range K, m * (1 / (2 * m)) ^ (i + 1) := sum_le_sum hterm
    _ = m * ∑ i ∈ range K, (1 / (2 * m)) ^ (i + 1) := by rw [mul_sum]
    _ ≤ m * (2 * (1 / (2 * m))) :=
        mul_le_mul_of_nonneg_left (sum_pow_succ_le (by positivity)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) K) (by linarith)
    _ = 1 := by field_simp

end Theorem

/-! ### The threshold in tower form -/

section Tower

open NonMarkovianLevel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
  {J : Type*} [Fintype J] [LinearOrder J]
  {Loc : ℕ → Type*} [∀ k, Fintype (Loc k)] [∀ k, DecidableEq (Loc k)]

/-- **The `k`-body threshold in tower form**, for the rate of strengthening (a). Let the physical
level `L` of a tower of level reductions be a `k`-body model with `η̃^{(k)}₁ ≤ α^k`, and let every
level reduce a locally bounded rate `q ≤ 2 m α` to `c q ^ (t + 1)` (Lemma 15.7 of Gottesman's
book, a hypothesis as in `PowerLawThreshold.akp_tower`). If `2 m α ≤ thresholdRate c t`, the
fault-path operators of the simulated circuit are locally bounded with the rate
`towerRate c t (2 m α) L`, and the bad part of its evolution has norm at most
`(1 + towerRate c t (2 m α) L) ^ #locations - 1`. -/
theorem kbody_tower {c : ℝ} {t : ℕ} (hc : 0 < c) (ht : t ≠ 0) (W : ∀ k, Finset (Loc k) → A)
    (L : ℕ) (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (supp : J → Finset (Loc L)) (X : J → A)
    (hX : ∀ j, ‖X j‖ ≤ 1) (κ : J → ℕ) {K : ℕ} (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K)
    (hsupp : ∀ j, #(supp j) ≤ κ j) {m : ℝ} (hm : 1 ≤ m) (η : ℕ → ℝ) (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ α ^ (i + 1)) (hmα : 2 * m * α ≤ 1)
    (hWL : W L = coverWeight M supp X) (hth : 2 * m * α ≤ thresholdRate c t)
    (hstep : ∀ k < L, ∀ q, 0 ≤ q → q ≤ 2 * m * α →
      IsLocallyBounded (W (k + 1)) (fun _ => q) → IsLocallyBounded (W k) fun _ => c * q ^ (t + 1)) :
    IsLocallyBounded (W 0) (fun _ => towerRate c t (2 * m * α) L) ∧
      ‖∑ Ω with Ω.Nonempty, W 0 Ω‖ ≤
        (1 + towerRate c t (2 * m * α) L) ^ Fintype.card (Loc 0) - 1 := by
  have hq : 0 ≤ 2 * m * α := by positivity
  have hL : IsLocallyBounded (W L) fun _ => 2 * m * α := by
    rw [hWL]
    exact kbody_rate_two_m_alpha M hM supp X hX κ hκ hsupp hm η hη0 hη hα hηα hmα
  exact ⟨isLocallyBounded_tower (E := fun _ => A) hc ht hq hth W L hL hstep,
    norm_bad_le_tower (E := fun _ => A) hc ht hq hth W L hL hstep⟩

/-- The same for strengthening (b): `η̃^{(k)}₁ ≤ k! α^k` and the rate `4 m α`. -/
theorem kbody_tower_factorial {c : ℝ} {t : ℕ} (hc : 0 < c) (ht : t ≠ 0)
    (W : ∀ k, Finset (Loc k) → A) (L : ℕ) (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (supp : J → Finset (Loc L)) (X : J → A)
    (hX : ∀ j, ‖X j‖ ≤ 1) (κ : J → ℕ) {K : ℕ} (hκ : ∀ j, 1 ≤ κ j ∧ κ j ≤ K)
    (hsupp : ∀ j, #(supp j) ≤ κ j) {m : ℝ} (hm : 1 ≤ m) (η : ℕ → ℝ)
    (hη : ∀ l, ∀ i < K,
      ∑ j with l ∈ supp j ∧ κ j = i + 1, ‖X j - 1‖ ≤ m * η i / i.factorial)
    {α : ℝ} (hα : 0 < α) (hηα : ∀ i, η i ≤ (i + 1).factorial * α ^ (i + 1))
    (hmα : 4 * m * α ≤ 1) (hWL : W L = coverWeight M supp X)
    (hth : 4 * m * α ≤ thresholdRate c t)
    (hstep : ∀ k < L, ∀ q, 0 ≤ q → q ≤ 4 * m * α →
      IsLocallyBounded (W (k + 1)) (fun _ => q) → IsLocallyBounded (W k) fun _ => c * q ^ (t + 1)) :
    IsLocallyBounded (W 0) (fun _ => towerRate c t (4 * m * α) L) ∧
      ‖∑ Ω with Ω.Nonempty, W 0 Ω‖ ≤
        (1 + towerRate c t (4 * m * α) L) ^ Fintype.card (Loc 0) - 1 := by
  have hq : 0 ≤ 4 * m * α := by positivity
  have hL : IsLocallyBounded (W L) fun _ => 4 * m * α := by
    rw [hWL]
    exact kbody_rate_four_m_alpha M hM supp X hX κ hκ hsupp hm η hη hα hηα hmα
  exact ⟨isLocallyBounded_tower (E := fun _ => A) hc ht hq hth W L hL hstep,
    norm_bad_le_tower (E := fun _ => A) hc ht hq hth W L hL hstep⟩

/-- **The `k`-body threshold.** If `2 m α < thresholdRate c t` (strengthening (a)), or
`4 m α < thresholdRate c t` (strengthening (b)), then for every number `n` of locations and
every `ε > 0`, all sufficiently high levels of the tower have a bad part below `ε`. Stated for a
rate `q₀` equal to either. -/
theorem kbody_threshold {c : ℝ} (hc : 0 < c) {t : ℕ} (ht : t ≠ 0) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < thresholdRate c t) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, (1 + towerRate c t q₀ L) ^ n - 1 < ε :=
  exists_level_tower_lt hc ht hq₀ hlt n hε

end Tower

end KBodyThreshold
