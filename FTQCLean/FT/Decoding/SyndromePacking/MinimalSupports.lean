/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls
import FTQCLean.Stabilizer.Expander.SmallSetFlip.LocalStochasticSet
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Packing minimal supports of a syndrome

For a binary matrix, a partial error pattern with the wrong syndrome
must acquire at least one new site in any violated check. If the site
prices in such a check sum to at most one, the products of prices of all
minimal completions sum to at most the price of the partial pattern.
The estimate also holds with sites prescribed inside the final support.

Application to Xu et al., arXiv:2510.06159, Supplementary Information,
Section S1 C, Lemma 17, Eqs. (26) and (30). The bound here uses row
sparsity alone. The exact extremum allows correlated faults.
The branching step is related to the irreducible-operator enumeration
of Dumer, Kovalev and Pryadko, arXiv:1412.6172, Eqs. (11)–(12).
Here the target syndrome and the prescribed support are arbitrary.
-/

open Finset Matrix SmallSetFlip

namespace SyndromePacking

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Finset V → Prop}
  {T E : Finset V} {p : V → ℝ}

open scoped Classical in
/-- Inclusion-minimal extensions of `T` satisfying `P`. -/
noncomputable def completions (P : Finset V → Prop) (T : Finset V) : Finset (Finset V) :=
  univ.filter fun D => T ⊆ D ∧ P D ∧ ∀ F, T ⊆ F → F ⊆ D → P F → F = D

theorem mem_completions :
    E ∈ completions P T ↔ T ⊆ E ∧ P E ∧ ∀ F, T ⊆ F → F ⊆ E → P F → F = E := by
  simp only [completions, mem_filter, mem_univ, true_and]

theorem exists_completion (ht : T ⊆ E) (he : P E) :
    ∃ D ∈ completions P T, D ⊆ E := by
  classical
  let U := E.powerset.filter fun F => T ⊆ F ∧ P F
  obtain ⟨D, hd, hm⟩ := exists_min_image U card
    ⟨E, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, ht, he⟩⟩
  obtain ⟨hs, ht', hp⟩ := mem_filter.mp hd
  have hD := mem_powerset.mp hs
  refine ⟨D, mem_completions.mpr ⟨ht', hp, fun F hF hF' hf => ?_⟩, hD⟩
  exact eq_of_subset_of_card_le hF' (hm F (mem_filter.mpr
    ⟨mem_powerset.mpr (hF'.trans hD), hF, hf⟩))

theorem completion_mono {R : Finset V} (hd : E ∈ completions P T)
    (ht : T ⊆ R) (he : R ⊆ E) : E ∈ completions P R := by
  obtain ⟨-, hp, hm⟩ := mem_completions.mp hd
  exact mem_completions.mpr ⟨he, hp, fun F hF => hm F (ht.trans hF)⟩

theorem completions_eq (ht : P T) : completions P T = {T} := by
  ext D
  rw [mem_completions, mem_singleton]
  exact ⟨fun h => (h.2.2 T Subset.rfl h.1 ht).symm, by
    rintro rfl; exact ⟨Subset.rfl, ht, fun _ h₁ h₂ _ => Subset.antisymm h₂ h₁⟩⟩

/-- At any unfinished pattern extending `T`, there is a set of still absent
sites, of total price at most one, that every solution must hit. -/
def Branches (P : Finset V → Prop) (p : V → ℝ) (T : Finset V) : Prop :=
  ∀ F, T ⊆ F → ¬P F → ∃ L : Finset V, Disjoint L F ∧ ∑ i ∈ L, p i ≤ 1 ∧
    ∀ D, F ⊆ D → P D → ∃ i ∈ L, i ∈ D

/-- Weighted branching bound. The sets can have different cardinalities,
overlap, and admit multiple possible orders of discovery. -/
theorem Branches.bound {T : Finset V} (h : Branches P p T) (hp : ∀ i, 0 ≤ p i) :
    ∑ D ∈ completions P T, ∏ i ∈ D, p i ≤ ∏ i ∈ T, p i := by
  classical
  by_cases ht : P T
  · rw [completions_eq ht, sum_singleton]
  obtain ⟨L, hd, hl, hit⟩ := h T Subset.rfl ht
  let C := fun i => completions P (insert i T)
  let W := fun D : Finset V => ∏ i ∈ D, p i
  have hn (D) : 0 ≤ W D := prod_nonneg fun i _ => hp i
  have hs : completions P T ⊆ L.biUnion C := by
    intro D hD
    obtain ⟨ht, hP, -⟩ := mem_completions.mp hD
    obtain ⟨i, hi, hi'⟩ := hit D ht hP
    exact mem_biUnion.mpr ⟨i, hi, completion_mono hD (subset_insert _ _) (insert_subset hi' ht)⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun D _ _ => hn D)).trans
    ((sum_biUnion_le_sum_of_nonneg _ C W hn).trans ?_)
  calc
    _ ≤ ∑ i ∈ L, p i * W T := by
      refine sum_le_sum fun i hi => ?_
      have hnot : i ∉ T := disjoint_left.mp hd hi
      have h' : Branches P p (insert i T) :=
        fun F hF => h F ((subset_insert _ _).trans hF)
      have hrec := Branches.bound h' hp
      rw [prod_insert hnot] at hrec
      exact hrec
    _ = (∑ i ∈ L, p i) * W T := by rw [← sum_mul]
    _ ≤ _ := mul_le_of_le_one_left (hn T) hl
termination_by Fintype.card V - #T
decreasing_by
  have hle := card_le_univ (insert i T)
  rw [card_insert_of_notMem hnot] at hle ⊢
  omega

/-- All completions containing a prescribed support have bounded total mass.
This gives the whole collection of local stochastic inequalities at once. -/
theorem Branches.tails (h : Branches P p T) (hp : ∀ i, 0 ≤ p i) {R : Finset V} (ht : T ⊆ R) :
    ∑ D ∈ completions P T with R ⊆ D, ∏ i ∈ D, p i ≤ ∏ i ∈ R, p i := by
  have h' : Branches P p R := fun F hF => h F (ht.trans hF)
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun i _ => hp i)).trans
    (h'.bound hp)
  exact fun _ hD => completion_mono (mem_filter.mp hD).1 ht (mem_filter.mp hD).2

variable {ρ : Finset V → ℝ} {θ : ℝ}

/-- The generating polynomial of the inclusion-minimal solutions. -/
noncomputable def capacity (P : Finset V → Prop) (p : V → ℝ) : ℝ :=
  ∑ D ∈ completions P ∅, ∏ i ∈ D, p i

theorem capacity_nonneg (P : Finset V → Prop) (hp : ∀ i, 0 ≤ p i) : 0 ≤ capacity P p :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hp i

theorem prob_le_capacity (P : Finset V → Prop) [DecidablePred P] (hρ : IsLocalStochastic ρ p) :
    ∑ D with P D, ρ D ≤ capacity P p :=
  hρ.sum_le_sum_of_exists_subset P _ fun _ h => exists_completion (empty_subset _) h

/-- Assign each minimal pattern the same fraction `θ` of its local
stochastic budget. Put the unspent probability on the empty pattern. -/
noncomputable def pack (P : Finset V → Prop) (p : V → ℝ) (θ : ℝ) (D : Finset V) : ℝ :=
  (if D ∈ completions P ∅ then θ * ∏ i ∈ D, p i else 0) +
    if D = ∅ then 1 - θ * capacity P p else 0

theorem sum_pack (P : Finset V → Prop) (p : V → ℝ) (θ : ℝ)
    (Q : Finset V → Prop) [DecidablePred Q] :
    ∑ D with Q D, pack P p θ D =
      θ * (∑ D ∈ completions P ∅ with Q D, ∏ i ∈ D, p i) +
        if Q ∅ then 1 - θ * capacity P p else 0 := by
  simp only [pack, sum_add_distrib]
  congr 1
  · rw [← sum_filter, filter_mem_eq_inter, filter_inter, univ_inter, mul_sum]
  · simp only [sum_ite_eq', mem_filter, mem_univ, true_and]

theorem Branches.pack_ls (h : Branches P p ∅) (hp : ∀ i, 0 ≤ p i) (hθ : 0 ≤ θ) (ht : θ ≤ 1) :
    IsLocalStochastic (pack P p θ) p := by
  have hcap : capacity P p ≤ 1 := by simpa only [capacity, prod_empty] using h.bound hp
  have hle : θ * capacity P p ≤ 1 := by
    exact (mul_le_of_le_one_left (capacity_nonneg P hp) ht).trans hcap
  have hsum : ∑ D, pack P p θ D = 1 := by
    simpa [capacity, sub_add_cancel] using sum_pack P p θ (fun _ => True)
  refine ⟨fun D => ?_, hsum, fun R => ?_⟩
  · refine add_nonneg (ite_nonneg ?_ le_rfl) (ite_nonneg (sub_nonneg.mpr hle) le_rfl)
    exact mul_nonneg hθ (prod_nonneg fun i _ => hp i)
  · rcases R.eq_empty_or_nonempty with rfl | hR
    · simpa using hsum.le
    rw [sum_pack, ite_eq_right (fun h => hR.ne_empty (subset_empty.mp h)), add_zero]
    exact (mul_le_of_le_one_left
      (sum_nonneg fun _ _ => prod_nonneg fun i _ => hp i) ht).trans (h.tails hp (empty_subset R))

theorem sum_pack_self [DecidablePred P] (h : ¬P ∅) (p : V → ℝ) (θ : ℝ) :
    ∑ D with P D, pack P p θ D = θ * capacity P p := by
  rw [sum_pack, ite_eq_right h, add_zero,
    filter_true_of_mem (fun _ h => (mem_completions.mp h).2.1)]
  rfl

/-- The worst event probability is attained, even if minimal solutions
overlap. This is equality for the entire joint family of support constraints. -/
theorem Branches.optimal [DecidablePred P] (h : Branches P p ∅) (hp : ∀ i, 0 ≤ p i) :
    IsGreatest {b : ℝ | ∃ ρ, IsLocalStochastic ρ p ∧ (∑ D with P D, ρ D) = b}
      (capacity P p) := by
  refine ⟨⟨pack P p 1, h.pack_ls hp zero_le_one le_rfl, ?_⟩, ?_⟩
  · by_cases h₀ : P ∅
    · rw [sum_pack, filter_true_of_mem (fun _ h => (mem_completions.mp h).2.1)]
      simp [h₀, capacity, completions_eq h₀]
    · rw [sum_pack_self h₀, one_mul]
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact prob_le_capacity P hρ

/-- Every mass from zero to capacity occurs if the empty set is not a
solution. Apart from the empty set the law uses only minimal solutions. -/
theorem Branches.attain [DecidablePred P] (h : Branches P p ∅) (hp : ∀ i, 0 ≤ p i)
    (h₀ : ¬P ∅) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ capacity P p) :
    ∃ ρ, IsLocalStochastic ρ p ∧ (∑ D with P D, ρ D) = b ∧
      ∀ E, ρ E ≠ 0 → E = ∅ ∨ E ∈ completions P ∅ := by
  obtain ⟨t, ht, ht', he⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * capacity P p = b := by
    rcases (hb.trans hb').eq_or_lt with hz | hz
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨b / capacity P p, div_nonneg hb hz.le, (div_le_one hz).mpr hb',
        div_mul_cancel₀ _ hz.ne'⟩
  refine ⟨_, h.pack_ls hp ht ht', (sum_pack_self h₀ p t).trans he, fun E hE => ?_⟩
  by_contra! hn
  exact hE (by simp [pack, hn.1, hn.2])

variable {X : Type*} {H : Matrix X V F2} {s : X → F2} {u : ℝ} {a d : ℕ}

/-- The syndrome fiber, viewed as a family of fault sets. -/
def fiber (H : Matrix X V F2) (s : X → F2) (E : Finset V) : Prop := H *ᵥ F2.indicator E = s

instance [Fintype X] (H : Matrix X V F2) (s : X → F2) : DecidablePred (fiber H s) :=
  fun E => inferInstanceAs (Decidable (H *ᵥ F2.indicator E = s))

theorem row_sum (H : Matrix X V F2) (E : Finset V) (x : X) :
    (H *ᵥ F2.indicator E) x = ∑ v ∈ E, H x v := by
  simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Any check whose value is still wrong supplies an admissible branch.
Only the unselected entries of the check count towards its price. -/
theorem branches_of_row (h : ∀ F : Finset V, T ⊆ F → ∀ x,
    (H *ᵥ F2.indicator F) x ≠ s x → ∑ i ∈ F2.support (H.row x) \ F, p i ≤ 1) :
    Branches (fiber H s) p T := by
  intro F ht hf
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  refine ⟨_, disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2), h F ht x hx, ?_⟩
  intro D hd hD
  by_contra hn
  apply hx
  rw [← show H *ᵥ F2.indicator D = s from hD, row_sum, row_sum]
  refine sum_subset hd fun i hi hi' => ?_
  by_contra hh
  exact hn ⟨i, mem_sdiff.mpr ⟨F2.mem_support.mpr hh, hi'⟩, hi⟩

theorem branches (s : X → F2) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ x, ∑ i ∈ F2.support (H.row x), p i ≤ 1) (T : Finset V) :
    Branches (fiber H s) p T :=
  branches_of_row fun _ _ x _ =>
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => hp i)).trans (h x)

theorem branches_uniform (s : X → F2) (h : H.RowWeightLe a) (hu : 0 ≤ u)
    (ha : a * u ≤ 1) (T : Finset V) : Branches (fiber H s) (fun _ => u) T := by
  refine branches s (fun _ => hu) (fun x => ?_) T
  rw [sum_const, nsmul_eq_mul, F2.card_support]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h x)) hu).trans ha

/-- In a homogeneous system a violated check already contains at least
one selected site. This saves one branch, even deep in the search. -/
theorem kernel_branches (h : H.RowWeightLe (a + 1)) (hu : 0 ≤ u)
    (ha : a * u ≤ 1) (T : Finset V) : Branches (fiber H 0) (fun _ => u) T := by
  refine branches_of_row fun F _ x hx => ?_
  rw [row_sum, Pi.zero_apply] at hx
  obtain ⟨i, hi, hi'⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hm : i ∈ F2.support (H.row x) := F2.mem_support.mpr hi'
  have hs : F2.support (H.row x) \ F ⊂ F2.support (H.row x) :=
    ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hm)).2 hi⟩
  have hc : #(F2.support (H.row x) \ F) ≤ a :=
    Nat.le_of_lt_succ ((card_lt_card hs).trans_le ((F2.card_support _).le.trans (h x)))
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hu).trans ha

/-- **Exact worst-case probability of a binary syndrome.** At arbitrary
nonnegative site rates with sum at most one on every check, the union
bound over inclusion-minimal supports is attained. -/
theorem fiber_optimal [Fintype X] (s : X → F2) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ x, ∑ i ∈ F2.support (H.row x), p i ≤ 1) :
    IsGreatest {b : ℝ | ∃ ρ, IsLocalStochastic ρ p ∧ (∑ D with fiber H s D, ρ D) = b}
      (capacity (fiber H s) p) :=
  (branches s hp h _).optimal hp

/-- A minimum size or a truncation gives an exponential tail. This applies
also to prescribed sites, which retain their full price. -/
theorem Branches.tail_le {𝒟 : Finset (Finset V)} {t : ℝ}
    (h : Branches P (fun _ => u) T) (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 𝒟 ⊆ completions P T) (hd : ∀ D ∈ 𝒟, d ≤ #D) :
    ∑ D ∈ 𝒟, (t * u) ^ #D ≤ t ^ d * u ^ #T := by
  have hsum : ∑ D ∈ 𝒟, u ^ #D ≤ u ^ #T := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg hu _)).trans ?_
    simpa only [prod_const] using h.bound (fun _ => hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (pow_nonneg ht _))
  rw [mul_sum]
  refine sum_le_sum fun D hD => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' (hd D hD)) (pow_nonneg hu _)

/-- The weight enumerator of minimal solutions at rate `u ≤ 1 / a`, for
row weight at most `a`. The minimum size bound can be local to a syndrome. -/
theorem capacity_le (h : H.RowWeightLe a) (ha : 0 < a) (hu : 0 ≤ u)
    (hsmall : a * u ≤ 1) (hd : ∀ e : V → F2, H *ᵥ e = s → d ≤ hammingNorm e) :
    capacity (fiber H s) (fun _ => u) ≤ (a * u) ^ d := by
  have hapos : 0 < (a : ℝ) := by positivity
  have hbranch := branches_uniform s h (inv_nonneg.mpr hapos.le)
    (mul_inv_cancel₀ hapos.ne').le ∅
  have hc : ∀ D ∈ completions (fiber H s) ∅, d ≤ #D := by
    intro D hD
    simpa only [F2.hammingNorm_indicator] using hd _ (mem_completions.mp hD).2.1
  have he : a * u * (a : ℝ)⁻¹ = u := by field_simp
  simpa only [capacity, prod_const, he, card_empty, pow_zero, mul_one] using
    hbranch.tail_le (by positivity) (by positivity) hsmall Subset.rfl hc

theorem class_le_capacity {Ω : Type*} [Fintype Ω] [Fintype X] {w : Ω → ℝ}
    {f : Ω → V → F2} (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hf : IsLocalStochasticSet w (fun ω => F2.support (f ω)) u)
    (H : Matrix X V F2) (s : X → F2) :
    ∑ ω with H *ᵥ f ω = s, w ω ≤ capacity (fiber H s) (fun _ => u) := by
  have hr := hf.isLocalStochastic hw hw'
  have hb := prob_le_capacity (fiber H s) hr
  rw [← sum_filter_eq_sum_fiber w (fun ω => F2.support (f ω)) (fiber H s)] at hb
  simp only [fiber, F2.indicator_support] at hb
  exact hb

/-- **Probability of one error class.** A finite, row-only version of
Xu et al., arXiv:2510.06159, Lemma 17, Eqs. (26) and (30). A weight-`a`
row bound suffices for the base `a u`. No column bound or unspecified
prefactor is needed. The statement allows any sampling space. -/
theorem equivalent_class_le {Ω : Type*} [Fintype Ω] [Fintype X] {w : Ω → ℝ}
    {f : Ω → V → F2} (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hf : IsLocalStochasticSet w (fun ω => F2.support (f ω)) u)
    (h : H.RowWeightLe a) (ha : 0 < a) (hu : 0 ≤ u) (hs : a * u ≤ 1)
    (hd : ∀ e : V → F2, H *ᵥ e = s → d ≤ hammingNorm e) :
    ∑ ω with H *ᵥ f ω = s, w ω ≤ (a * u) ^ d := by
  exact (class_le_capacity hw hw' hf H s).trans (capacity_le h ha hu hs hd)

end SyndromePacking
