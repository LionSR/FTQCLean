/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer.LocationClusters
import FTQCLean.FT.Noise.Location.IndependentChannels

/-!
# A pair of Pauli paths for local channels

We expand the density matrix with a label for each side of each location, retaining the
measurement outcome. Conditioning on an *exact pattern* of identity and nonidentity labels
on a set of locations amounts to a local block selection in the Gram matrices. The other
locations are undisturbed, and an arbitrary selection of outcomes is subnormalized.
Hence the norm of the entire sum is bounded by one factor of the local amplitude for every
nonidentity label on **either** side. This statement does not assume a Pauli channel.

The only circuit property needed is normalization when some locations are replaced by
definite Pauli operators. The labels at a location need not be qubit labels or commute.
-/

open Finset Matrix LocationChannels
open scoped ComplexOrder

namespace SyndromeTransfer

variable {Loc Lab J R N V : Type} [Fintype J]

/-- The Euclidean norm of one column of the Kraus coefficients. -/
noncomputable def amplitude (a : J → Lab → ℂ) (y : Lab) : ℝ := Real.sqrt (∑ j, ‖a j y‖ ^ 2)

theorem amplitude_nonneg (a : J → Lab → ℂ) (y : Lab) : 0 ≤ amplitude a y :=
  Real.sqrt_nonneg _

theorem norm_gram_le (a : J → Lab → ℂ) (q : Lab × Lab) :
    ‖gram a a q‖ ≤ amplitude a q.1 * amplitude a q.2 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

variable [Fintype Lab] [DecidableEq Lab] [Zero Lab]

/-- A basis-dependent local strength. The identity column costs at most one, while the
sum of the norms of all other columns costs at most `η`. -/
structure Small (a : J → Lab → ℂ) (η : ℝ) : Prop where
  identity : amplitude a 0 ≤ 1
  error : ∑ y ∈ univ.erase 0, amplitude a y ≤ η

variable {η : ℝ} {a : J → Lab → ℂ}

theorem Small.sum_mask (ha : Small a η) (b : Prop) [Decidable b] :
    ∑ y, (if y ≠ 0 ↔ b then amplitude a y else 0) ≤ if b then η else 1 := by
  by_cases hb : b
  · simp only [hb, iff_true, ite_true, ← sum_filter, filter_ne']
    exact ha.error
  · simpa [hb] using ha.identity

/-- Select one of the four blocks of the local Gram matrix. -/
def block (a : J → Lab → ℂ) (b c : Prop) [Decidable b] [Decidable c] (q : Lab × Lab) : ℂ :=
  if (q.1 ≠ 0 ↔ b) ∧ (q.2 ≠ 0 ↔ c) then gram a a q else 0

theorem Small.sum_norm_block_le (ha : Small a η) (b c : Prop) [Decidable b] [Decidable c] :
    ∑ q, ‖block a b c q‖ ≤ (if b then η else 1) * (if c then η else 1) := by
  have hpos (d : Prop) [Decidable d] : 0 ≤
      ∑ y, (if y ≠ 0 ↔ d then amplitude a y else 0) :=
    sum_nonneg fun _ _ => ite_nonneg (amplitude_nonneg _ _) le_rfl
  refine le_trans ?_ (mul_le_mul (ha.sum_mask b) (ha.sum_mask c) (hpos c)
    ((hpos b).trans (ha.sum_mask b)))
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y' _ => ?_
  by_cases hy : y ≠ 0 ↔ b <;> by_cases hy' : y' ≠ 0 ↔ c <;>
    simp only [block, hy, hy', and_self, and_false, false_and, ite_true, ite_false, norm_zero,
      mul_zero, zero_mul, le_refl]
  exact norm_gram_le a (y, y')

variable [Fintype Loc] [DecidableEq Loc] [Fintype N] [Fintype R]
  {x : (Loc → Lab) → R → N → ℂ} {H : Matrix N N ℂ} {A : Loc → J → Lab → ℂ}

/-- The squared-norm law of the outcomes, summed over Kraus indices. -/
noncomputable def readout (x : (Loc → Lab) → R → N → ℂ) (A : Loc → J → Lab → ℂ)
    (s : R) : ℝ :=
  ∑ j : Loc → J, (star (out x (fun l => A l (j l)) s) ⬝ᵥ out x (fun l => A l (j l)) s).re

omit [Zero Lab] [DecidableEq Lab] [Fintype R] in
theorem readout_nonneg (x : (Loc → Lab) → R → N → ℂ) (A : Loc → J → Lab → ℂ)
    (s : R) : 0 ≤ readout x A s := by
  exact sum_nonneg fun _ _ => (Complex.nonneg_iff.1 (star_dotProduct_self_nonneg _)).1

omit [Zero Lab] [DecidableEq Lab] in
theorem sum_readout (h : Normalized x A) : ∑ s, readout x A s = 1 := by
  unfold readout
  rw [sum_comm]
  simpa only [Complex.re_sum, Complex.one_re] using congrArg Complex.re h

/-- Keep a chosen set of outcomes, setting the remaining vectors to zero. -/
def select (x : (Loc → Lab) → R → N → ℂ) (B : R → Prop) [DecidablePred B]
    (u : Loc → Lab) (s : R) : N → ℂ := if B s then x u s else 0

omit [Zero Lab] [DecidableEq Lab] [Fintype N] [Fintype R] in
theorem out_select (x : (Loc → Lab) → R → N → ℂ) (B : R → Prop) [DecidablePred B]
    (v : Loc → Lab → ℂ) (s : R) :
    out (select x B) v s = if B s then out x v s else 0 := by
  by_cases hs : B s <;> simp [out, select, hs]

omit [Zero Lab] [DecidableEq Lab] in
theorem subnormalized_select (h : Normalized x A) (B : R → Prop) [DecidablePred B] :
    Subnormalized (select x B) A := by
  unfold Subnormalized
  simp only [Complex.re_sum, out_select]
  rw [sum_comm, ← sum_readout h]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : B s
  · simp only [hs, ite_true]; exact le_rfl
  · simp only [hs, ite_false, star_zero, zero_dotProduct, Complex.zero_re, sum_const_zero]
    exact readout_nonneg _ _ _

/-- A ket label assignment, a bra label assignment, and a common outcome. -/
abbrev PairPath (Loc Lab R : Type) := (Loc → Lab) × (Loc → Lab) × R

/-- A path's contribution to an expectation. The sum over Kraus indices is in `gram`. -/
def weight (x : (Loc → Lab) → R → N → ℂ) (H : Matrix N N ℂ) (A : Loc → J → Lab → ℂ)
    (ω : PairPath Loc Lab R) : ℂ :=
  (∏ l, gram (A l) (A l) (ω.1 l, ω.2.1 l)) *
    (star (x ω.2.1 ω.2.2) ⬝ᵥ H *ᵥ x ω.1 ω.2.2)

omit [Zero Lab] [DecidableEq Lab] in
theorem sum_weight (x : (Loc → Lab) → R → N → ℂ) (H : Matrix N N ℂ)
    (A : Loc → J → Lab → ℂ) :
    ∑ ω, weight x H A ω = form x H (fun l => gram (A l) (A l)) := by
  simp only [PairPath, Fintype.sum_prod_type, weight, form, mul_sum]

omit [Zero Lab] [DecidableEq Lab] in
theorem sum_weight_select (x : (Loc → Lab) → R → N → ℂ) (H : Matrix N N ℂ)
    (A : Loc → J → Lab → ℂ) (B : R → Prop) [DecidablePred B] :
    ∑ ω with B ω.2.2, weight x H A ω = form (select x B) H (fun l => gram (A l) (A l)) := by
  rw [← sum_weight, sum_filter]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hs : B ω.2.2 <;> simp [weight, select, hs]

omit [Zero Lab] [DecidableEq Lab] in
theorem sum_readout_filter [DecidableEq N] (x : (Loc → Lab) → R → N → ℂ)
    (A : Loc → J → Lab → ℂ) (B : R → Prop) [DecidablePred B] :
    ∑ s with B s, readout x A s = (∑ ω with B ω.2.2, weight x 1 A ω).re := by
  rw [sum_weight_select, form_gram, sum_comm (s := univ) (t := univ)]
  simp only [Complex.re_sum, out_select, one_mulVec, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : B s <;> simp [hs, readout]

/-- The positions of nonidentity labels. -/
def faults (u : Loc → Lab) : Finset Loc := univ.filter fun l => u l ≠ 0

/-- Label positions on the two sides are distinguished, even at the same location. -/
def pairs (near : V → Finset Loc) (C : R → Finset V) :
    Paths (PairPath Loc Lab R) (Loc ⊕ Loc) V where
  touch v := (near v).disjSum (near v)
  faults ω := (faults ω.1).disjSum (faults ω.2.1)
  report ω := C ω.2.2

variable {near : V → Finset Loc} {C : R → Finset V}
  {S : Finset Loc} {T : Finset (Loc ⊕ Loc)}

omit [Fintype R] [Fintype Lab] in
theorem seen_pairs (U : Finset V) :
    (pairs (Lab := Lab) near C).seen U =
      (U.biUnion near).disjSum (U.biUnion near) := by
  ext (l | l) <;> simp [Paths.seen, pairs]

omit [Fintype R] [Fintype Lab] in
theorem pattern_iff (ht : T ⊆ S.disjSum S) (ω : PairPath Loc Lab R) :
    (pairs near C).faults ω ∩ S.disjSum S = T ↔
      ∀ l ∈ S, (ω.1 l ≠ 0 ↔ l ∈ T.toLeft) ∧ (ω.2.1 l ≠ 0 ↔ l ∈ T.toRight) := by
  constructor
  · intro h l hl
    rw [← h]
    simp [pairs, faults, hl]
  · intro h
    ext (l | l)
    · have hs : Sum.inl l ∈ T → l ∈ S := fun h => inl_mem_disjSum.1 (ht h)
      by_cases hl : l ∈ S
      · simpa [pairs, faults, hl] using (h l hl).1
      · simp [hl, mt hs hl]
    · have hs : Sum.inr l ∈ T → l ∈ S := fun h => inr_mem_disjSum.1 (ht h)
      by_cases hl : l ∈ S
      · simpa [pairs, faults, hl] using (h l hl).2
      · simp [hl, mt hs hl]

omit [Zero Lab] [DecidableEq Lab] in
/-- If a path predicate is a conjunction of local tests, summing over the
restricted paths is the same as zeroing the rejected Gram entries. -/
theorem sum_weight_of_tests {E : PairPath Loc Lab R → Prop} [DecidablePred E]
    (B : R → Prop) [DecidablePred B] (g : Loc → Lab × Lab → Prop)
    [∀ l, DecidablePred (g l)]
    (he : ∀ ω, E ω ↔ ∀ l ∈ S, g l (ω.1 l, ω.2.1 l)) :
    ∑ ω with E ω ∧ B ω.2.2, weight x H A ω =
      form (select x B) H (fun l q => if l ∈ S then
        if g l q then gram (A l) (A l) q else 0 else gram (A l) (A l) q) := by
  simp only [sum_filter, PairPath, Fintype.sum_prod_type, form, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun s _ => ?_
  simp only [he]
  by_cases hs : B s
  swap
  · simp [select, hs]
  simp only [weight, hs, and_true, select, ite_true]
  split_ifs with h
  · refine congrArg (· * _) (prod_congr rfl fun l _ => ?_)
    by_cases hl : l ∈ S
    · simp only [hl, h l hl, ite_true]
    · simp only [hl, ite_false]
  · simp only [not_forall] at h
    obtain ⟨l, hl, h⟩ := h
    rw [prod_eq_zero (mem_univ l) (by simp only [hl, ite_true, ite_eq_right h]), zero_mul]

/-- The sum over a cylinder is exactly an expectation with masked local Gram matrices
on the observed set, unmodified channels elsewhere, and a selected set of outcomes. -/
theorem sum_weight_pattern (ht : T ⊆ S.disjSum S) (B : R → Prop) [DecidablePred B] :
    ∑ ω with (pairs near C).faults ω ∩ S.disjSum S = T ∧ B ω.2.2, weight x H A ω =
      form (select x B) H (fun l q => if l ∈ S then
        block (A l) (l ∈ T.toLeft) (l ∈ T.toRight) q else gram (A l) (A l) q) := by
  exact sum_weight_of_tests B
    (fun l q => (q.1 ≠ 0 ↔ l ∈ T.toLeft) ∧ (q.2 ≠ 0 ↔ l ∈ T.toRight)) (pattern_iff ht)

omit [Fintype Loc] in
theorem prod_norm_block_le (ha : ∀ l, Small (A l) η) (ht : T ⊆ S.disjSum S) :
    ∏ l ∈ S, ∑ q, ‖block (A l) (l ∈ T.toLeft) (l ∈ T.toRight) q‖ ≤ η ^ #T := by
  have hl : T.toLeft ⊆ S := fun _ h => inl_mem_disjSum.1 (ht (mem_toLeft.1 h))
  have hr : T.toRight ⊆ S := fun _ h => inr_mem_disjSum.1 (ht (mem_toRight.1 h))
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    fun l _ => (ha l).sum_norm_block_le (l ∈ T.toLeft) (l ∈ T.toRight)).trans ?_
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.2 hl,
    inter_eq_right.2 hr, prod_const, prod_const, ← pow_add, card_toLeft_add_card_toRight]

/-- Normalization of every hybrid formed by deterministic Pauli replacements. -/
def Hybrid [DecidableEq J] (j₀ : J) (x : (Loc → Lab) → R → N → ℂ)
    (A : Loc → J → Lab → ℂ) : Prop :=
  ∀ (S : Finset Loc) (y : Loc → Lab),
    Normalized x fun l => if l ∈ S then pauliFamily j₀ (y l) else A l

variable [DecidableEq J] {j₀ : J}

theorem Hybrid.normalized (h : Hybrid j₀ x A) : Normalized x A := by
  simpa only [notMem_empty, ite_false] using h ∅ 0

/-- **Paired cylinder estimate.** Each prescribed nonidentity label costs one factor of
`η`. There is no dependence on the size of the untouched part of the circuit. -/
theorem Hybrid.cylinderBound [DecidableEq V] (h : Hybrid j₀ x A) (ha : ∀ l, Small (A l) η)
    (hH : Contracts H) (near : V → Finset Loc) (C : R → Finset V) :
    (pairs near C).CylinderBound (weight x H A) η := by
  intro U T ht B
  rw [seen_pairs] at ht ⊢
  change ‖∑ ω with (pairs near C).faults ω ∩ _ = T ∧ C ω.2.2 ∈ B, weight x H A ω‖ ≤ _
  rw [sum_weight_pattern ht (fun s => C s ∈ B)]
  exact (norm_form_le_of_replacements j₀ hH _ (fun y =>
    subnormalized_select (h _ y) _) _).trans (prod_norm_block_le ha ht)

/-- The channel input to the two transfer estimates. One can verify this by bounding
Pauli columns, or by bounding whole Kraus operators on the two sides at once. -/
structure PairBound (near : V → Finset Loc) (C : R → Finset V)
    (x : (Loc → Lab) → R → N → ℂ) (A : Loc → J → Lab → ℂ) (η : ℝ) [DecidableEq V] : Prop where
  normalized : Normalized x A
  cylinder : ∀ H, Contracts H → (pairs near C).CylinderBound (weight x H A) η

theorem Hybrid.pairBound [DecidableEq V] (h : Hybrid j₀ x A) (ha : ∀ l, Small (A l) η)
    (near : V → Finset Loc) (C : R → Finset V) : PairBound near C x A η :=
  ⟨h.normalized, fun _ hH => h.cylinderBound ha hH _ _⟩

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Δ D r d : ℕ} {p z : ℝ} {ψ : N → ℂ}

/-- The three incidence bounds, before duplicating the locations for the two sides. -/
structure Layout (G : SimpleGraph V) [DecidableRel G.Adj] (near : V → Finset Loc)
    (Δ D r : ℕ) : Prop where
  degree : ∀ v, #(G.neighborFinset v) ≤ Δ
  size : ∀ v, #(near v) ≤ D
  spread : ∀ l, #{v | l ∈ near v} ≤ r

/-- Both vectors must be nonzero for a pair to contribute. -/
def Live (x : (Loc → Lab) → R → N → ℂ) (ω : PairPath Loc Lab R) : Prop :=
  x ω.1 ω.2.2 ≠ 0 ∧ x ω.2.1 ω.2.2 ≠ 0

omit [DecidableEq J] [Fintype R] [Fintype Lab] [DecidableEq Lab] [Zero Lab] [DecidableEq Loc] in
theorem live_of_weight_ne {ω : PairPath Loc Lab R} (hw : weight x H A ω ≠ 0) :
    Live x ω :=
  ⟨fun he => hw (by simp [weight, he]), fun he => hw (by simp [weight, he])⟩

/-- Each side pays at least the reported weight, on every union of active components. -/
def Balanced (G : SimpleGraph V) (near : V → Finset Loc) (C : R → Finset V)
    (x : (Loc → Lab) → R → N → ℂ) : Prop :=
  ∀ ω, Live x ω → ∀ K, G.IsComponentUnion ((pairs near C).active ω) K →
    2 * #(K ∩ C ω.2.2) ≤ (pairs near C).cost ω K

/-- The responses on a live pair of paths are multiples of the input if there is no
component of cost `d` or greater. -/
def Restores (G : SimpleGraph V) (near : V → Finset Loc) (C : R → Finset V)
    (x : (Loc → Lab) → R → N → ℂ) (ψ : N → ℂ) (d : ℕ) : Prop :=
  ∀ ω, Live x ω → ω ∉ (pairs near C).bad G d →
    ∃ b c : ℂ, x ω.1 ω.2.2 = b • ψ ∧ x ω.2.1 ω.2.2 = c • ψ

omit [DecidableEq J] in
theorem PairBound.bounds (h : PairBound near C x A η)
    (hl : Layout G near Δ D r) (hb : Balanced G near C x) (hH : Contracts H) :
    (pairs near C).Bounds G (weight x H A) Δ (2 * D) r 2 η where
  degree := hl.degree
  size v := by
    rw [pairs, card_disjSum, two_mul]
    exact Nat.add_le_add (hl.size v) (hl.size v)
  spread := by
    rintro (l | l) <;> simpa [pairs] using hl.spread l
  noise := h.cylinder _ hH
  local_min _ hw := hb _ (live_of_weight_ne hw)

omit [DecidableEq J] in
open scoped MatrixOrder in
/-- **Readout transfer for a circuit.** The reported set is locally stochastic, with
rate quadratic in the activity parameter `z`. The distance does not enter this result. -/
theorem PairBound.isLocalStochasticSet (h : PairBound near C x A η)
    (hl : Layout G near Δ D r) (hb : Balanced G near C x)
    (hr : Rates Δ (2 * D) r 2 η p z) :
    SmallSetFlip.IsLocalStochasticSet (readout x A) C (p * z ^ 2) := by
  classical
  have h1 : Contracts (1 : Matrix N N ℂ) :=
    contracts_of_effect (nonneg_iff_posSemidef.2 PosSemidef.one) le_rfl
  exact (h.bounds hl hb h1).isLocalStochasticSet hr fun R =>
    sum_readout_filter x A (fun s => R ⊆ C s)

omit [DecidableEq Lab] [Zero Lab] in
/-- A centered test vanishes term by term on all restored histories. This applies
to either convention for charging a location with errors on both sides. -/
theorem traceDistance_le_of_bounds [DecidableEq N] {L : Type} [Finite L] [DecidableEq L]
    {P : Paths (PairPath Loc Lab R) L V} {m : ℕ} (hn : Normalized x A)
    (h : ∀ H, Contracts H → P.Bounds G (weight x H A) Δ D r m η)
    (hr : Rates Δ D r m η p z) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hg : ∀ ω, Live x ω → ω ∉ P.bad G d →
      ∃ b c : ℂ, x ω.1 ω.2.2 = b • ψ ∧ x ω.2.1 ω.2.2 = c • ψ) :
    traceDistance (vecMulVec ψ (star ψ)) (outState x A) ≤
      Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  refine traceDistance_le_of_centered_form hψ hn fun H hH hz => ?_
  rw [← sum_weight]
  refine (h H hH).norm_sum_total_le hr d fun ω hω => ?_
  by_contra hw
  obtain ⟨b, c, h₁, h₂⟩ := hg ω (live_of_weight_ne hw) hω
  exact hw (by simp [weight, h₁, h₂, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, hz])

/-- **Trace-distance transfer for a circuit.** On good pairs a centered test vanishes
term by term. The estimate on all remaining pairs costs one copy of the unrooted bound. -/
theorem PairBound.traceDistance_le [DecidableEq N] (h : PairBound near C x A η)
    (hl : Layout G near Δ D r) (hb : Balanced G near C x)
    (hr : Rates Δ (2 * D) r 2 η p z) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hg : Restores G near C x ψ d) :
    traceDistance (vecMulVec ψ (star ψ)) (outState x A) ≤
      Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  exact traceDistance_le_of_bounds h.normalized (fun _ => h.bounds hl hb) hr hψ hg

end SyndromeTransfer
