/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.ResidualPacking

/-!
# A row-weight bound on logical failure

A binary matroid circuit is a minimal nonempty kernel support. Every
kernel word is a disjoint union of circuits. A nonzero observable output
therefore has a circuit witness, and in each circuit any of its sites can
be used as the root of the extension bound. This is the binary case
of the irreducible-operator method of Dumer, Kovalev and Pryadko,
arXiv:1412.6172, Lemma 4 and Eqs. (8)–(12). The estimate here packs
all lengths at once and permits arbitrary local stochastic correlations.

A fractional cover of the relevant circuits can substantially reduce the
prefactor. In particular, a single bit of the residual can have a distance
bound independent of the total size of the system.
-/

open Finset Matrix

namespace SyndromePacking

variable {V X : Type*} [Fintype V] [DecidableEq V] {H : Matrix X V F2}
  {C D T : Finset V} {d a : ℕ} {u : ℝ}

omit [Fintype V] in
theorem indicator_sdiff (h : C ⊆ D) :
    F2.indicator (D \ C) = F2.indicator D + F2.indicator C := by
  funext i
  by_cases hi : i ∈ C
  · simp [hi, h hi, CharTwo.add_self_eq_zero]
  · simp [hi]

theorem fiber_sdiff (hc : fiber H 0 C) (hd : fiber H 0 D) (h : C ⊆ D) :
    fiber H 0 (D \ C) := by
  unfold fiber at *
  rw [indicator_sdiff h, mulVec_add, hd, hc, zero_add]

/-- Circuits of the binary column matroid. -/
def Circuit (H : Matrix X V F2) (C : Finset V) : Prop :=
  C.Nonempty ∧ fiber H 0 C ∧ ∀ D, D.Nonempty → D ⊆ C → fiber H 0 D → D = C

open scoped Classical in
/-- All circuits of size at least `d`. -/
noncomputable def large (H : Matrix X V F2) (d : ℕ) : Finset (Finset V) :=
  univ.filter fun C => Circuit H C ∧ d ≤ #C

theorem mem_large : C ∈ large H d ↔ Circuit H C ∧ d ≤ #C := by
  simp [large]

theorem Circuit.completion (h : Circuit H C) {i : V} (hi : i ∈ C) :
    C ∈ completions (fiber H 0) {i} :=
  mem_completions.mpr ⟨singleton_subset_iff.mpr hi, h.2.1,
    fun D hD => h.2.2 D ⟨i, singleton_subset_iff.mp hD⟩⟩

/-- Any chosen site of a kernel support lies in some contained circuit.
Minimality among subsets containing that site suffices, by subtraction. -/
theorem circuit_through (h : fiber H 0 D) {i : V} (hi : i ∈ D) :
    ∃ C ⊆ D, Circuit H C ∧ i ∈ C := by
  obtain ⟨C, hm, hc⟩ := exists_completion (singleton_subset_iff.mpr hi) h
  obtain ⟨hi', hC, hmin⟩ := mem_completions.mp hm
  have hmem := singleton_subset_iff.mp hi'
  refine ⟨C, hc, ⟨⟨i, hmem⟩, hC, fun E he hs hE => ?_⟩, hmem⟩
  by_cases hiE : i ∈ E
  · exact hmin E (singleton_subset_iff.mpr hiE) hs hE
  have hf := hmin (C \ E) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hmem, hiE⟩)) sdiff_subset
    (fiber_sdiff hE hC hs)
  exact ((sdiff_ssubset hs he).ne hf).elim

/-- Induction by peeling off disjoint circuits of a given word. Binary
form of Dumer, Kovalev and Pryadko, arXiv:1412.6172, Lemma 4. -/
theorem circuit_induction {P : Finset V → Prop} (h : fiber H 0 D) (h₀ : P ∅)
    (step : ∀ E ⊆ D, fiber H 0 E → ∀ C ⊆ E, Circuit H C → P (E \ C) → P E) :
    P D := by
  suffices ∀ E, E ⊆ D → fiber H 0 E → P E from this _ Subset.rfl h
  intro E hs hE
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact h₀
    obtain ⟨C, hc, hC, -⟩ := circuit_through hE hi
    exact step E hs hE C hc hC
      (ih _ (sdiff_ssubset hc hC.1) (sdiff_subset.trans hs) (fiber_sdiff hC.2.1 hE hc))

theorem circuit_of_nonzero {Z : Type*} {L : Matrix Z V F2} (h : fiber H 0 D)
    (hne : L *ᵥ F2.indicator D ≠ 0) :
    ∃ C ⊆ D, Circuit H C ∧ L *ᵥ F2.indicator C ≠ 0 := by
  by_contra! hn
  apply hne
  refine circuit_induction (P := fun E => L *ᵥ F2.indicator E = 0) h ?_ ?_
  · rw [show F2.indicator (∅ : Finset V) = 0 by ext; simp, mulVec_zero]
  intro E hs _ C hc hC ih
  rwa [indicator_sdiff hc, mulVec_add, hn C (hc.trans hs) hC, add_zero] at ih

/-- The sum for any family of circuits of size at least `d` passing
through one site is bounded by `(a u)^d / a`. -/
theorem rooted_sum_le {𝒟 : Finset (Finset V)} (hH : H.RowWeightLe (a + 1)) (ha : 0 < a)
    (hu : 0 ≤ u) (hs : a * u ≤ 1) (hD : 𝒟 ⊆ large H d) (i : V) :
    ∑ C ∈ 𝒟 with i ∈ C, u ^ #C ≤ (a * u) ^ d / a := by
  have hr : 0 < (a : ℝ) := by positivity
  have hk := kernel_branches hH (inv_nonneg.mpr hr.le) (mul_inv_cancel₀ hr.ne').le {i}
  have hsub : (𝒟.filter (i ∈ ·)) ⊆ completions (fiber H 0) {i} := by
    intro C hC
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hC
    exact (mem_large.mp (hD h₁)).1.completion h₂
  have he : a * u * (a : ℝ)⁻¹ = u := by field_simp
  simpa only [he, card_singleton, pow_one, div_eq_mul_inv] using
    hk.tail_le (by positivity) (by positivity) hs hsub
      (fun _ hC => (mem_large.mp (hD (mem_filter.mp hC).1)).2)

/-- A fractional cover of the relevant circuits. The root can be charged
at different sites, depending on the application. -/
theorem circuit_sum_le {𝒟 : Finset (Finset V)} (hH : H.RowWeightLe (a + 1)) (ha : 0 < a)
    (hu : 0 ≤ u) (hs : a * u ≤ 1) (hD : 𝒟 ⊆ large H d)
    {g : V → ℝ} (hg : ∀ i, 0 ≤ g i) (hcov : ∀ C ∈ 𝒟, 1 ≤ ∑ i ∈ C, g i) :
    ∑ C ∈ 𝒟, u ^ #C ≤ (∑ i, g i) * ((a * u) ^ d / a) := by
  calc
    _ ≤ ∑ C ∈ 𝒟, (∑ i ∈ C, g i) * u ^ #C :=
      sum_le_sum fun C hC => le_mul_of_one_le_left (pow_nonneg hu _) (hcov C hC)
    _ = ∑ i, g i * ∑ C ∈ 𝒟 with i ∈ C, u ^ #C := by
      simp only [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm (s := univ)]
      simp only [sum_ite_mem, univ_inter, sum_mul]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (rooted_sum_le hH ha hu hs hD i) (hg i)

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {R : Ω → Finset V}

/-- Probability of containing a circuit of size at least `d` through
a prescribed site. This has no block-size prefactor. -/
theorem KernelLaw.rooted (h : KernelLaw H w R (fun _ => u)) (hH : H.RowWeightLe (a + 1))
    (ha : 0 < a) (hu : 0 ≤ u) (hs : a * u ≤ 1) (i : V) (E : Finset Ω)
    (he : ∀ ω ∈ E, ∃ C ∈ large H d, i ∈ C ∧ C ⊆ R ω) :
    ∑ ω ∈ E, w ω ≤ (a * u) ^ d / a := by
  have hsub : ∀ ω ∈ E, ∃ C ∈ (large H d).filter (i ∈ ·), C ⊆ R ω := by
    intro ω hω
    obtain ⟨C, hc, hi, hC⟩ := he ω hω
    exact ⟨C, mem_filter.mpr ⟨hc, hi⟩, hC⟩
  have hb := h.cover E _ id (fun _ hc => (mem_large.mp (mem_filter.mp hc).1).1.2.1) hsub
  simp only [id_eq, prod_const] at hb
  exact hb.trans (rooted_sum_le hH ha hu hs Subset.rfl i)

/-- Probability of a large circuit anywhere in a system. We can charge
each circuit to at least `d` roots, saving a factor `d`. -/
theorem KernelLaw.anywhere (h : KernelLaw H w R (fun _ => u)) (hH : H.RowWeightLe (a + 1))
    (ha : 0 < a) (hu : 0 ≤ u) (hs : a * u ≤ 1) (hd : 0 < d) (E : Finset Ω)
    (he : ∀ ω ∈ E, ∃ C ∈ large H d, C ⊆ R ω) :
    ∑ ω ∈ E, w ω ≤ Fintype.card V / (a * (d : ℝ)) * (a * u) ^ d := by
  have hb := h.cover E _ id (fun _ hc => (mem_large.mp hc).1.2.1) he
  simp only [id_eq, prod_const] at hb
  refine hb.trans ((circuit_sum_le hH ha hu hs Subset.rfl
    (g := fun _ => (d : ℝ)⁻¹) (fun _ => by positivity) ?_).trans_eq ?_)
  · intro C hC
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (Nat.cast_le.mpr (mem_large.mp hC).2)
  · rw [sum_const, nsmul_eq_mul, card_univ, div_eq_mul_inv, div_eq_mul_inv,
      _root_.mul_inv_rev]
    ring

variable {Z : Type*} [Fintype X] [Fintype Z] {P : DistProblem X Z V} {dec : Decoder P}
  {ρ : Finset V → ℝ} {p : ℝ}

/-- A logical observable restricted to a small set can cost far less
than a union over the whole system. The fractional cover is only needed
on circuits changing the observable. -/
theorem KernelLaw.logical (h : KernelLaw P.H w R (fun _ => u)) (hH : P.H.RowWeightLe (a + 1))
    (ha : 0 < a) (hu : 0 ≤ u) (hs : a * u ≤ 1) (hd : P.DistGE d)
    {g : V → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hcov : ∀ C, Circuit P.H C → P.L *ᵥ F2.indicator C ≠ 0 → 1 ≤ ∑ i ∈ C, g i) :
    ∑ ω with P.L *ᵥ F2.indicator (R ω) ≠ 0, w ω ≤ (∑ i, g i) * ((a * u) ^ d / a) := by
  let 𝒟 := (large P.H d).filter fun C => P.L *ᵥ F2.indicator C ≠ 0
  have hc (C) (hC : C ∈ 𝒟) := (mem_large.mp (mem_filter.mp hC).1).1
  have he (ω) (hn : P.L *ᵥ F2.indicator (R ω) ≠ 0) : ∃ C ∈ 𝒟, C ⊆ R ω := by
    obtain ⟨C, hs, hC, hc⟩ := circuit_of_nonzero (h.closed ω) hn
    have hle := hd _ ⟨hC.2.1, hc⟩
    rw [F2.hammingNorm_indicator] at hle
    exact ⟨C, mem_filter.mpr ⟨mem_large.mpr ⟨hC, hle⟩, hc⟩, hs⟩
  have hb := h.cover (univ.filter fun ω => P.L *ᵥ F2.indicator (R ω) ≠ 0) 𝒟 id
    (fun C hC => (hc C hC).2.1) (fun ω hω => he ω (mem_filter.mp hω).2)
  simp only [id_eq, prod_const] at hb
  exact hb.trans (circuit_sum_le hH ha hu hs (filter_subset _ _) hg
    fun C hC => hcov C (hc C hC) (mem_filter.mp hC).2)

/-- **Logical failure under minimum-weight decoding, with only a bound
on row width.** The base of the distance power is
`2 (row width - 1) √(p(1-p))`. The number of observables, the rank and
the column width need no bounds. Compare Dumer, Kovalev and Pryadko,
arXiv:1412.6172, Theorem 2 and Eq. (5), one CSS sector without erasures.
Here errors can obey any local stochastic law. -/
theorem minWeight_logical (hd : dec.IsMinWeight) (hρ : IsLocalStochastic ρ fun _ => p)
    (hH : P.H.RowWeightLe (a + 1)) (ha : 0 < a) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hs : a * (2 * Real.sqrt (p * (1 - p))) ≤ 1) (hdist : P.DistGE d) (hpos : 0 < d) :
    ∑ F with P.L *ᵥ dec.residualOfSet F ≠ 0, ρ F ≤
      Fintype.card V / (a * (d : ℝ)) * (a * (2 * Real.sqrt (p * (1 - p)))) ^ d := by
  have h := minWeight_law hd hρ hp hp'
  refine h.anywhere hH ha (by positivity) hs hpos _ fun F hF => ?_
  have hh : P.L *ᵥ F2.indicator (residual dec F) ≠ 0 := by
    rw [residual, F2.indicator_support]
    exact (mem_filter.mp hF).2
  obtain ⟨C, hc, hC, hn⟩ := circuit_of_nonzero (h.closed F) hh
  have hle := hdist _ ⟨hC.2.1, hn⟩
  rw [F2.hammingNorm_indicator] at hle
  exact ⟨C, mem_large.mpr ⟨hC, hle⟩, hc⟩

/-- **Protection of one coordinate.** If every kernel word containing
`i` has weight at least `d`, then its residual marginal decays in `d`
independently of the total number of coordinates. -/
theorem minWeight_site (hd : dec.IsMinWeight) (hρ : IsLocalStochastic ρ fun _ => p)
    (hH : P.H.RowWeightLe (a + 1)) (ha : 0 < a) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hs : a * (2 * Real.sqrt (p * (1 - p))) ≤ 1)
    (i : V) (hdist : ∀ C, fiber P.H 0 C → i ∈ C → d ≤ #C) :
    ∑ F with i ∈ residual dec F, ρ F ≤ (a * (2 * Real.sqrt (p * (1 - p)))) ^ d / a := by
  have h := minWeight_law hd hρ hp hp'
  refine h.rooted hH ha (by positivity) hs i _ fun F hF => ?_
  obtain ⟨C, hc, hC, hi⟩ := circuit_through (h.closed F) (mem_filter.mp hF).2
  exact ⟨C, mem_large.mpr ⟨hC, hdist C hC.2.1 hi⟩, hi, hc⟩

end SyndromePacking
