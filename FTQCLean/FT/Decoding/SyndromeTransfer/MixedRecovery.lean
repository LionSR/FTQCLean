/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromeTransfer.EncodedRecovery

/-!
# Heterogeneous local channels with coherent and stochastic components

Group the two one-sided blocks of each local Gram matrix **before** taking norms.
The resulting map is controlled by the channel difference and the entanglement
infidelity. The two-sided block is completely positive and costs just the
infidelity. Keep both types of fault in a single cluster estimate, with a
different charge for each. This permits a per-qubit sum over the actual widths
and strengths of incident locations.
-/

open Finset Matrix IndependentNoise LocationChannels
open scoped ComplexOrder MatrixOrder Kronecker

namespace SyndromeTransfer

namespace Mixed

variable {Loc Y R V : Type} [Fintype Loc] [DecidableEq Loc] [Zero Y] [DecidableEq Y]
  {near : V → Finset Loc} {C : R → Finset V}

/-- Exactly one nonzero label, with either orientation. -/
abbrev oneSide (q : Y × Y) : Prop := q.1 = 0 ↔ q.2 ≠ 0

/-- Two nonzero labels in the same location. -/
abbrev both (q : Y × Y) : Prop := q.1 ≠ 0 ∧ q.2 ≠ 0

/-- The two summands mark locations with one and two changed labels, respectively. -/
def paths (near : V → Finset Loc) (C : R → Finset V) :
    Paths (PairPath Loc Y R) (Loc ⊕ Loc) V where
  touch v := (near v).disjSum (near v)
  faults ω := (univ.filter fun l => oneSide (ω.1 l, ω.2.1 l)).disjSum
    (univ.filter fun l => both (ω.1 l, ω.2.1 l))
  report ω := C ω.2.2

theorem seen (U : Finset V) : (paths (Y := Y) near C).seen U =
    (U.biUnion near).disjSum (U.biUnion near) := seen_pairs (Lab := Y) (C := C) U

theorem pattern {S : Finset Loc} {T : Finset (Loc ⊕ Loc)} (ht : T ⊆ S.disjSum S)
    (ω : PairPath Loc Y R) :
    (paths near C).faults ω ∩ S.disjSum S = T ↔
      ∀ l ∈ S, (oneSide (ω.1 l, ω.2.1 l) ↔ l ∈ T.toLeft) ∧
        (both (ω.1 l, ω.2.1 l) ↔ l ∈ T.toRight) := by
  constructor
  · intro h l hl
    rw [← h]
    simp [paths, hl]
  · intro h
    ext (l | l)
    · have hs : Sum.inl l ∈ T → l ∈ S := fun h => inl_mem_disjSum.1 (ht h)
      by_cases hl : l ∈ S
      · simpa [paths, hl] using (h l hl).1
      · simp [hl, mt hs hl]
    · have hs : Sum.inr l ∈ T → l ∈ S := fun h => inr_mem_disjSum.1 (ht h)
      by_cases hl : l ∈ S
      · simpa [paths, hl] using (h l hl).2
      · simp [hl, mt hs hl]

/-- A fault of the second type has double the charge of one of the first type. -/
def mass (k : Loc → ℕ) : Loc ⊕ Loc → ℕ := Sum.elim k (fun l => 2 * k l)

theorem charge_eq (ω : PairPath Loc Y R) (U : Finset V) (k : Loc → ℕ) :
    ∑ l ∈ (paths near C).faults ω ∩ (paths (Y := Y) near C).seen U, mass k l =
      ∑ l ∈ (pairs near C).faults ω ∩ (pairs (Lab := Y) near C).seen U, Sum.elim k k l := by
  rw [seen, seen_pairs, inter_comm, ← filter_mem_eq_inter]
  rw [inter_comm ((pairs near C).faults ω), ← filter_mem_eq_inter, sum_filter, sum_filter,
    sum_disjSum, sum_disjSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases h₁ : ω.1 l = 0 <;> by_cases h₂ : ω.2.1 l = 0 <;>
    simp [paths, pairs, faults, oneSide, both, h₁, h₂, mass, two_mul]

variable [Fintype V] [DecidableEq V]

theorem active (ω : PairPath Loc Y R) :
    (paths near C).active ω = (pairs near C).active ω := by
  ext v
  rw [Paths.mem_active, Paths.mem_active]
  refine or_congr Iff.rfl ?_
  have aux (P : Paths (PairPath Loc Y R) (Loc ⊕ Loc) V) :
      (P.touch v ∩ P.faults ω).Nonempty ↔
        ∃ l ∈ P.touch v, l ∈ P.faults ω := by simp [Finset.Nonempty]
  rw [aux, aux]
  simp only [paths, pairs, Sum.exists, inl_mem_disjSum, inr_mem_disjSum, faults, mem_filter,
    mem_univ, true_and, ← exists_or]
  exact exists_congr fun l => by
    by_cases h₁ : ω.1 l = 0 <;> by_cases h₂ : ω.2.1 l = 0 <;> simp [oneSide, both, h₁, h₂]

omit [DecidableEq V] in
theorem cost_le (ω : PairPath Loc Y R) (U : Finset V) {k : Loc → ℕ}
    (h : ∀ l, #{v | l ∈ near v} ≤ k l) :
    (pairs near C).cost ω U ≤
      ∑ l ∈ (paths near C).faults ω ∩ (paths (Y := Y) near C).seen U, mass k l := by
  rw [charge_eq]
  refine Paths.cost_le_sum (P := pairs near C) ?_ _ _
  rintro (l | l) <;> simpa [pairs] using h l

section Local

open ChannelMasks

variable {I J : Type} [Fintype J]

/-- Restrict the Gram matrix to one or both changed sides, or to its scalar entry. -/
def part (a : J → Y → ℂ) (s t : Prop) [Decidable s] [Decidable t] (q : Y × Y) : ℂ :=
  if (oneSide q ↔ s) ∧ (both q ↔ t) then gram a a q else 0

/-- Remove the scalar column. -/
def strip (a : J → Y → ℂ) (j : J) (y : Y) : ℂ := if y = 0 then 0 else a j y

/-- Algebraic description of the four restrictions. The two orientations of
a single change stay together, hence their cancellation survives. -/
theorem part_eq (a : J → Y → ℂ) (s t : Prop) [Decidable s] [Decidable t] :
    part a s t =
      if s then
        if t then 0 else gram a a - gram a a 0 • idGram - gram (strip a) (strip a)
      else if t then gram (strip a) (strip a) else gram a a 0 • idGram := by
  funext ⟨y, z⟩
  by_cases hs : s <;> by_cases ht : t <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    simp [part, oneSide, both, hs, ht, hy, hz, strip, gram, idGram, Prod.ext_iff]

variable [Fintype I] [DecidableEq I] [Fintype Y] {O : Y → Matrix I I ℂ}
  {a : J → Y → ℂ} {K : J → Matrix I I ℂ}

/-- The scalar block is a multiple of the identity channel. -/
theorem combo_clean (hO : O 0 = 1) (a : J → Y → ℂ) :
    combo O (gram a a 0 • idGram) =
      ((∑ j, ‖a j 0‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  have he : gram a a 0 = ((∑ j, ‖a j 0‖ ^ 2 : ℝ) : ℂ) := by
    simp only [gram, Prod.fst_zero, Prod.snd_zero, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
  rw [he, ← combo_idGram O hO]
  simp only [combo, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

/-- The double-change block is completely positive, with Kraus operators exactly
the residuals of the scalar split. -/
theorem combo_double (hO : O 0 = 1) (hA : ∀ j, ∑ y, a j y • O y = K j) :
    combo O (gram (strip a) (strip a)) =
      (KrausFamily.mk J fun j => K j - a j 0 • (1 : Matrix I I ℂ)).map := by
  rw [combo_gram]
  refine congrArg (fun f => (KrausFamily.mk J f).map) (funext fun j => ?_)
  rw [← hA, ← sum_erase_add _ _ (mem_univ (0 : Y)),
    ← sum_erase_add univ (fun y => a j y • O y) (mem_univ 0)]
  simp only [strip, ite_true, zero_smul, add_zero, hO, add_sub_cancel_right]
  exact sum_congr rfl fun y hy => by rw [ite_eq_right (mem_erase.mp hy).1]

/-- The diamond cost of each local block. An isolated change costs at most
`2δ + 2p`, where `δ` bounds half-diamond distance and `p` bounds the squared
residual and the missing scalar mass. A double change costs at most `p`. -/
theorem part_le (hO : O 0 = 1) (hA : ∀ j, ∑ y, a j y • O y = K j)
    {δ p : ℝ} (hδ : diamondNorm ((KrausFamily.mk J K).map - LinearMap.id) / 2 ≤ δ)
    (hc : ∑ j, ‖a j 0‖ ^ 2 ≤ 1) (hm : 1 - ∑ j, ‖a j 0‖ ^ 2 ≤ p)
    (he : KrausCenter.residual K (fun j => a j 0) ≤ p • (1 : Matrix I I ℂ))
    (s t : Prop) [Decidable s] [Decidable t] :
    diamondNorm (combo O (part a s t)) ≤
      (if s then 2 * δ + 2 * p else 1) * (if t then p else 1) := by
  let c := ∑ j, ‖a j 0‖ ^ 2
  let Φ := (KrausFamily.mk J K).map
  let Ψ := (KrausFamily.mk J fun j => K j - a j 0 • (1 : Matrix I I ℂ)).map
  have h₀ : 0 ≤ c := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : 0 ≤ 1 - c := sub_nonneg.mpr hc
  have hp : 0 ≤ p := h₁.trans hm
  have hb : 0 ≤ δ := (div_nonneg (diamondNorm_nonneg _) zero_le_two).trans hδ
  have hΨ : diamondNorm Ψ ≤ p := diamondNorm_map_le_of_effect hp he
  rw [part_eq]
  by_cases hs : s <;> by_cases ht : t <;> simp only [hs, ht, ite_true, ite_false, one_mul, mul_one]
  · simp only [combo, Pi.zero_apply, zero_smul, sum_const_zero, diamondNorm_zero]
    positivity
  · rw [combo_sub, combo_sub, combo_clean hO, combo_double hO hA, combo_gram,
      show (fun j => ∑ y, a j y • O y) = K from funext hA]
    have hi : Φ - (c : ℂ) • LinearMap.id =
        (Φ - LinearMap.id) + ((1 - c : ℝ) : ℂ) • LinearMap.id := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    change diamondNorm (Φ - (c : ℂ) • LinearMap.id - Ψ) ≤ _
    rw [hi]
    refine (diamondNorm_sub_le _ _).trans ((add_le_add (diamondNorm_add_le _ _) hΨ).trans ?_)
    rw [diamondNorm_smul, Complex.norm_of_nonneg h₁]
    have hu := mul_le_of_le_one_right h₁ (diamondNorm_id_le (k := I))
    change diamondNorm (Φ - LinearMap.id) / 2 ≤ δ at hδ
    change 1 - c ≤ p at hm
    linarith
  · rw [combo_double hO hA]
    exact hΨ
  · rw [combo_clean hO, diamondNorm_smul, Complex.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_right h₀ diamondNorm_id_le).trans hc

end Local

open ChannelMasks

variable {I B J : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype J]
  [Fintype R] [Fintype Y] {n : ℕ}
  {O : Fin n → Y → Matrix I I ℂ} {ψ : I × B → ℂ}
  {x : (Fin n → Y) → R → I × B → ℂ}
  {L : R → Matrix (I × B) (I × B) ℂ} {P : Matrix (I × B) (I × B) ℂ}

omit [Fintype V] in
/-- A product estimate for an arbitrary exact pattern on any observed subset.
Incompatible simultaneous marks at the same location simply give zero. -/
theorem cylinder {A : Fin n → J → Y → ℂ}
    (hL : ∑ s, (L s)ᴴ * L s = 1) (hP : Contracts P) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hx : ∀ u s, x u s = L s *ᵥ ((ordered O u ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ))
    (hn : ∀ l, diamondNorm (combo (O l) (gram (A l) (A l))) ≤ 1)
    {a : Fin n ⊕ Fin n → ℝ}
    (hd : ∀ l s t [Decidable s] [Decidable t], diamondNorm (combo (O l) (part (A l) s t)) ≤
      (if s then a (.inl l) else 1) * (if t then a (.inr l) else 1))
    (near : V → Finset (Fin n)) (C : R → Finset V) :
    (paths near C).PatternBound (weight x P A) (fun T => ∏ l ∈ T, a l) := by
  intro U T ht F
  rw [seen] at ht ⊢
  change ‖∑ ω with (paths near C).faults ω ∩ _ = T ∧ C ω.2.2 ∈ F, weight x P A ω‖ ≤ ∏ l ∈ T, a l
  rw [sum_weight_of_tests (fun s => C s ∈ F)
    (fun l q => (oneSide q ↔ l ∈ T.toLeft) ∧ (both q ↔ l ∈ T.toRight)) (pattern ht)]
  refine (norm_form_le hL hP hψ hx _ _).trans ?_
  let S := U.biUnion near
  have hprod : ∏ l : Fin n, (if l ∈ T.toLeft then a (.inl l) else 1) *
      (if l ∈ T.toRight then a (.inr l) else 1) = ∏ l ∈ T, a l := by
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter,
      prod_sum_eq_prod_toLeft_mul_prod_toRight]
  rw [← hprod]
  refine prod_le_prod₀ (fun _ _ => diamondNorm_nonneg _) fun l _ => ?_
  by_cases hs : l ∈ S
  · simp only [show l ∈ U.biUnion near from hs, ite_true]
    exact hd l _ _
  · have hl : l ∉ T.toLeft := fun h => hs (inl_mem_disjSum.mp (ht (mem_toLeft.mp h)))
    have hr : l ∉ T.toRight := fun h => hs (inr_mem_disjSum.mp (ht (mem_toRight.mp h)))
    simp only [show l ∉ U.biUnion near from hs, hl, hr, ite_false, one_mul]
    exact hn l

section Budgets

variable {Δ : ℕ} {p z : ℝ} {k : Loc → ℕ} {a : Loc ⊕ Loc → ℝ}

/-- A sufficient incident-sum criterion. Each location pays for closing a
neighborhood of every qubit it touches. The two charge types pay different
powers of the target rate. -/
def Budget (near : V → Finset Loc) (k : Loc → ℕ) (a : Loc ⊕ Loc → ℝ)
    (Δ : ℕ) (p z : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧ (∀ l, 0 ≤ a l) ∧
    ∃ s : Loc ⊕ Loc → ℝ, (∀ l, 0 ≤ s l) ∧
      (∀ v, ∑ l ∈ (near v).disjSum (near v), s l ≤ p) ∧
      ∀ l, a l ≤ s l * (((1 - p) ^ (Δ + 1)) ^ 2) ^ Sum.elim k k l *
        (z * (Real.sqrt p * (1 - p) ^ (Δ + 1))) ^ mass k l

omit [Fintype Loc] [DecidableEq Loc] in
private theorem close_product {s : Loc → ℝ} (hs : ∀ l, 0 ≤ s l) (hs' : ∀ l, s l ≤ 1)
    (A : Finset Loc) : 1 - ∑ l ∈ A, s l ≤ ∏ l ∈ A, (1 - s l) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert l A hl ih =>
    rw [prod_insert hl, sum_insert hl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hs' l)))
    linarith [mul_nonneg (hs l) (sum_nonneg fun i (_ : i ∈ A) => hs i)]

/-- Any budget yields the weighted transfer hypotheses. Clipping is only used for
locations with empty footprint. Such locations can never occur in an observed pattern. -/
theorem Budget.weighted {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : Budget near k a Δ p z) (hG : ∀ v, #(G.neighborFinset v) ≤ Δ)
    (hk : ∀ l, #{v | l ∈ near v} ≤ k l)
    {w : PairPath Loc Y R → ℂ}
    (hn : (paths near C).PatternBound w (fun T => ∏ l ∈ T, a l))
    (hb : ∀ ω, w ω ≠ 0 → ∀ U, G.IsComponentUnion ((pairs near C).active ω) U →
      2 * #(U ∩ C ω.2.2) ≤ (pairs near C).cost ω U) :
    ∃ W : Paths.MarkWeights (Loc ⊕ Loc), W.u = p ∧ W.mass = mass k ∧
      (paths near C).Weighted G w Δ 2 p z W := by
  obtain ⟨hp, hp', hz, hz', ha, s, hs, hroot, hprice⟩ := h
  let f := (1 - p) ^ (Δ + 1)
  have hf : 0 ≤ f := pow_nonneg (sub_nonneg.mpr hp') _
  have hf' : f ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self 1 hp)
  let W : Paths.MarkWeights (Loc ⊕ Loc) :=
    ⟨p, fun l => min (s l) 1, Sum.elim k k, mass k, 1 - p, f ^ 2, Real.sqrt p * f⟩
  have hs₀ (l) : 0 ≤ W.s l := le_min (hs l) zero_le_one
  have hs₁ (l) : W.s l ≤ 1 := min_le_right _ _
  have ht (v) : ∑ l ∈ (near v).disjSum (near v), W.s l ≤ p :=
    (sum_le_sum fun _ _ => min_le_left _ _).trans (hroot v)
  refine ⟨W, rfl, rfl, hG, ?_, hz, hz', hp, hp', hs₀, hs₁, sub_nonneg.mpr hp',
    sub_le_self _ hp, sq_nonneg f, ?_, mul_nonneg (Real.sqrt_nonneg _) hf,
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hf').trans (Real.sqrt_le_one.mpr hp'),
    by decide, ht, ?_, ?_, ?_, ?_⟩
  · rintro (l | l) <;> simpa [Paths.footprint, paths, W] using hk l
  · change f ^ 2 ≤ ((1 - p) * (1 - p)) ^ (Δ + 1)
    rw [mul_pow, sq]
  · intro v A hA
    exact (sub_le_sub_left ((sum_le_sum_of_subset_of_nonneg hA fun i _ _ => hs₀ i).trans
      (ht v)) 1).trans (close_product hs₀ hs₁ A)
  · change (Real.sqrt p * f) ^ 2 ≤ p * f ^ 2
    rw [mul_pow, Real.sq_sqrt hp]
  · intro U T hT F
    refine (hn U T hT F).trans (prod_le_prod₀ (fun _ _ => ha _) fun l hl => ?_)
    obtain ⟨v, -, hv⟩ := mem_biUnion.mp (hT hl)
    have h₁ : s l ≤ 1 :=
      (single_le_sum (fun i _ => hs i) hv).trans ((hroot v).trans hp')
    simp only [Paths.MarkWeights.activity, W, min_eq_left h₁]
    exact hprice l
  · intro ω hw U hU
    rw [active] at hU
    exact (hb _ hw _ hU).trans (cost_le _ _ hk)

/-- Transfer of the mixed cylinder estimates to both observables. The readout
argument uses no lower bound on the distance. -/
theorem Budget.transfer [DecidableEq J] {G : SimpleGraph V} [DecidableRel G.Adj] {N : Type}
    [Fintype N] [DecidableEq N] {y : (Loc → Y) → R → N → ℂ} {φ : N → ℂ}
    {A : Loc → J → Y → ℂ}
    (h : Budget near k a Δ p z) (hG : ∀ v, #(G.neighborFinset v) ≤ Δ)
    (hk : ∀ l, #{v | l ∈ near v} ≤ k l)
    (hn : Normalized y A) (hφ : star φ ⬝ᵥ φ = 1) (hb : Balanced G near C y)
    (hcy : ∀ H, Contracts H →
      (paths near C).PatternBound (weight y H A) (fun T => ∏ l ∈ T, a l)) :
    SmallSetFlip.IsLocalStochasticSet (readout y A) C (p * z ^ 2) ∧
      ∀ d, Restores G near C y φ d →
        traceDistance (vecMulVec φ (star φ)) (outState y A) ≤
          Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  classical
  have hW (H) (hH : Contracts H) :=
    h.weighted hG hk (hcy H hH) fun ω hw => hb ω (live_of_weight_ne hw)
  constructor
  · have h1 : Contracts (1 : Matrix N N ℂ) :=
      contracts_of_effect (nonneg_iff_posSemidef.2 PosSemidef.one) le_rfl
    obtain ⟨W, hu, -, hw⟩ := hW _ h1
    intro U
    rw [sum_readout_filter y A (fun s => U ⊆ C s), ← hu]
    exact (Complex.re_le_norm _).trans (hw.marked_report_le U)
  · intro d hg
    refine traceDistance_le_of_centered_form hφ hn fun H hH hz => ?_
    obtain ⟨W, -, hm, hw⟩ := hW H hH
    rw [← sum_weight]
    refine hw.marked_total_le d fun ω hω => ?_
    by_contra hnz
    have hgood : ω ∉ (pairs near C).bad G d := by
      intro hbad
      obtain ⟨U, hU, hd⟩ := Paths.mem_bad.mp hbad
      apply hω
      rw [hm]
      exact ⟨U, by rw [active]; exact hU, hd.trans (cost_le _ _ hk)⟩
    obtain ⟨b, c, h₁, h₂⟩ := hg ω (live_of_weight_ne hnz) hgood
    exact hnz (by simp [weight, h₁, h₂, star_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, hz])

omit [Fintype Loc] [DecidableEq Loc] [Fintype V] [DecidableEq V] in
/-- A convenient explicit budget for a desired support rate `q`. The exponent of
the inverse rate uses each location's own width. Only the prefactor and the
range of `q` use the maximum `r`. -/
theorem Budget.target {q : ℝ} {r : ℕ} (hr : 1 ≤ r) (hk : ∀ l, k l ≤ r)
    (hq : 0 < q) (hq' : 8 * r * (Δ + 1 : ℝ) * q ≤ 1) (ha : ∀ l, 0 ≤ a l)
    (hs : ∀ v, ∑ l ∈ near v, (a (.inl l) / Real.sqrt q ^ k l + a (.inr l) / q ^ k l)
      ≤ (16 * r * (Δ + 1 : ℝ))⁻¹) :
    let p := (8 * r * (Δ + 1 : ℝ))⁻¹
    let z := Real.sqrt (8 * r * (Δ + 1 : ℝ) * q)
    p * z ^ 2 = q ∧ Budget near k a Δ p z := by
  intro p z
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn : 0 < 8 * r * (Δ + 1 : ℝ) := by positivity
  have hp : 0 ≤ p := inv_nonneg.mpr hn.le
  have hp' : p ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) Δ])
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he : p * z ^ 2 = q := by
    unfold p z
    rw [Real.sq_sqrt (mul_nonneg hn.le hq.le), inv_mul_cancel_left₀ hn.ne']
  let s := fun l => 2 * (a l / Real.sqrt q ^ mass k l)
  refine ⟨he, hp, hp', hz, Real.sqrt_le_one.mpr hq', ha, s, fun l => ?_, ?_, ?_⟩
  · have := ha l
    unfold s
    positivity
  · intro v
    rw [sum_disjSum, ← sum_add_distrib]
    simp only [s, mass, Sum.elim_inl, Sum.elim_inr, pow_mul, Real.sq_sqrt hq.le, ← mul_add,
      ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hs v) zero_le_two).trans_eq ?_
    unfold p
    field_simp
    ring
  · intro l
    let f := (1 - p) ^ (Δ + 1)
    have hf : 0 ≤ f := pow_nonneg (sub_nonneg.mpr hp') _
    have hf' : f ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self 1 hp)
    have he' : z * Real.sqrt p = Real.sqrt q := by
      rw [← he, Real.sqrt_mul hp, Real.sqrt_sq hz, mul_comm]
    have hm : 2 * Sum.elim k k l + mass k l ≤ 4 * r := by
      cases l with
      | inl l => simp only [mass, Sum.elim_inl]; have := hk l; omega
      | inr l => simp only [mass, Sum.elim_inr]; have := hk l; omega
    have hb : (2 : ℝ)⁻¹ ≤ f ^ (2 * Sum.elim k k l + mass k l) := by
      refine le_trans ?_ (pow_le_pow_of_le_one hf hf' hm)
      unfold f
      rw [← pow_mul, sub_eq_add_neg]
      have h := one_add_mul_le_pow (show -2 ≤ -p by linarith) ((Δ + 1) * (4 * r))
      have h' : (↑((Δ + 1) * (4 * r) : ℕ) : ℝ) * p = 2⁻¹ := by
        unfold p
        push_cast
        field_simp
        ring
      rw [mul_neg, h'] at h
      linarith
    have hb' : s l * Real.sqrt q ^ mass k l = 2 * a l := by
      unfold s
      rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    rw [← mul_assoc z, he', mul_pow, ← pow_mul]
    refine le_trans ?_ (le_of_eq (show 2 * a l * f ^ (2 * Sum.elim k k l + mass k l) = _ by
      rw [← hb', pow_add]
      unfold f
      ring))
    linarith [mul_le_mul_of_nonneg_left hb (ha l)]

end Budgets

/-- Sufficient one-sided and two-sided activities from local channel data.
Here `δ` is a bound on half-diamond distance and `ε` bounds worst-input entanglement
infidelity, both on the embedded register. -/
def charges (δ ε : Loc → ℝ) : Loc ⊕ Loc → ℝ :=
  Sum.elim (fun l => 2 * δ l + 2 * ε l) ε

omit [Fintype Loc] [DecidableEq Loc] [Fintype V] [DecidableEq V] in
/-- Uniform strength specialization. If `N = 32 D r (Δ+1)`, it suffices that
`(N (δ+ε))² + N ε ≤ q^r`. Thus the stochastic contribution accumulates linearly
and the coherent one quadratically in `D (Δ+1)`. -/
theorem Budget.uniform {δ ε q : ℝ} {Δ D r : ℕ} (hr : 1 ≤ r)
    (hD : ∀ v, #(near v) ≤ D) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hq : 0 < q) (hq' : 8 * r * (Δ + 1 : ℝ) * q ≤ 1)
    (h : (32 * D * r * (Δ + 1 : ℝ) * (δ + ε)) ^ 2 + 32 * D * r * (Δ + 1 : ℝ) * ε ≤ q ^ r) :
    let p := (8 * r * (Δ + 1 : ℝ))⁻¹
    let z := Real.sqrt (8 * r * (Δ + 1 : ℝ) * q)
    p * z ^ 2 = q ∧
      Budget near (fun _ => r) (charges (fun _ => δ) (fun _ => ε)) Δ p z := by
  refine Budget.target hr (fun _ => le_rfl) hq hq' ?_ ?_
  · rintro (l | l) <;> simp only [charges, Sum.elim_inl, Sum.elim_inr] <;> positivity
  intro v
  simp only [charges, Sum.elim_inl, Sum.elim_inr, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (#(near v) : ℝ) ≤ D by exact_mod_cast hD v)
    (by positivity : 0 ≤ (2 * δ + 2 * ε) / Real.sqrt q ^ r + ε / q ^ r)).trans ?_
  let x := Real.sqrt q ^ r
  have hx : 0 < x := by unfold x; positivity
  have he : x ^ 2 = q ^ r := by
    unfold x
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq.le]
  rw [← he] at h ⊢
  change D * ((2 * δ + 2 * ε) / x + ε / x ^ 2) ≤ _
  have hr' : 0 < (r : ℝ) := by positivity
  have hsq := sq_nonneg (x - 32 * D * r * (Δ + 1 : ℝ) * (δ + ε))
  field_simp
  linarith

end Mixed

namespace LocalChannel

open ClusterChannels

variable {V κ J B : Type} [Fintype V] [DecidableEq V] [Fintype J] {n : ℕ}
  {T : Fin n → Finset V} {K : Fin n → J → QubitOp V} {δ ε : Fin n → ℝ}

/-- Local noise bounds that retain both the diamond and the infidelity parameters
at each individual location. Only the two reported metrics enter the budget. -/
structure MixedNoise (T : Fin n → Finset V) (K : Fin n → J → QubitOp V) (δ ε : Fin n → ℝ) :
    Prop where
  complete : ∀ l, ∑ j, (K l j)ᴴ * K l j = 1
  support : ∀ l j, Matrix.IsSupportedOn (X := fun _ : V => F2) (K l j) (T l)
  dist : ∀ l, diamondNorm ((KrausFamily.mk J (K l)).map - LinearMap.id) / 2 ≤ δ l
  infidelity : ∀ l, ∀ ρ : QubitOp V, ρ.PosSemidef → ρ.trace = 1 →
    1 - ‖KrausCenter.center (K l) ρ‖ ^ 2 ≤ ε l

theorem MixedNoise.nonneg (h : MixedNoise T K δ ε) (l : Fin n ⊕ Fin n) :
    0 ≤ Mixed.charges δ ε l := by
  have he (i) : 0 ≤ ε i := by
    obtain ⟨_, hc, hm, -⟩ :=
      KrausCenter.exists_centered_residual_le (h.complete i) (h.infidelity i)
    exact (sub_nonneg.mpr hc).trans hm
  cases l with
  | inl l =>
    have hδ := (div_nonneg (diamondNorm_nonneg _) zero_le_two).trans (h.dist l)
    exact add_nonneg (mul_nonneg zero_le_two hδ) (mul_nonneg zero_le_two (he l))
  | inr l => exact he l

local instance : Zero (Option (Pauli V)) := ⟨none⟩

/-- Choose a single expansion for each gate, simultaneously valid for all
input states, contracted observables and external references. -/
theorem MixedNoise.expansion (h : MixedNoise T K δ ε) :
    ∃ A : Fin n → J → Option (Pauli V) → ℂ,
      (∀ l j, op (T l) (A l j) = K l j) ∧
      ∀ l s t [Decidable s] [Decidable t],
        diamondNorm (ChannelMasks.combo (fun y => Pauli.toMatrix (localPauli (T l) y))
          (Mixed.part (A l) s t)) ≤ (if s then Mixed.charges δ ε (.inl l) else 1) *
            (if t then Mixed.charges δ ε (.inr l) else 1) := by
  choose c hc hm he using fun l =>
    KrausCenter.exists_centered_residual_le (h.complete l) (h.infidelity l)
  choose A hA hsum using fun l j => exists_coefficients (h.support l j) (c l j)
  have hf (l j) : op (T l) (A l j) = K l j := by
    rw [op, Fintype.sum_option, hsum, hA, localPauli, map_one]
    abel
  refine ⟨A, hf, fun l s t _ _ => ?_⟩
  refine Mixed.part_le (map_one Pauli.toMatrix) (hf l) (h.dist l) ?_ ?_ ?_ s t
  · simpa only [show (0 : Option (Pauli V)) = none from rfl, hA] using hc l
  · simpa only [show (0 : Option (Pauli V)) = none from rfl, hA] using hm l
  · simpa only [show (0 : Option (Pauli V)) = none from rfl, hA] using he l

variable [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]
  {S : StabCode V} {M : κ → Pauli V} {C : (κ → F2) → Symp V F2}
  {ψ : (V → F2) × B → ℂ} {k : Fin n → ℕ} {p z : ℝ}

/-- **Joint coherent and stochastic recovery estimate.** No uniform bound on the
number of locations touching a qubit is needed. It is enough that their charges
obey `Mixed.Budget`. At that same budget the entire syndrome law has a locally
stochastic representative, and ideal recovery protects the reference. -/
theorem MixedNoise.recovery (h : MixedNoise T K δ ε) (hM : S.IsGeneratedBy M)
    (hC : IsMinWeight M C) (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ∀ a, (fun b => ψ (b, a)) ∈ S.codeSpace)
    {w b : ℕ} (hw : ∀ i, Symp.weight (M i).toSymp ≤ w)
    (hb : ∀ v, #{i | v ∈ Symp.support (M i).toSymp} ≤ b)
    (hk : ∀ l, #(T l) ≤ k l)
    (hr : Mixed.Budget (near T) k (Mixed.charges δ ε) (b * (w - 1)) p z) :
    ReadoutLaw M C (syndromeLaw M (ordered K) ψ) (p * z ^ 2) ∧
      ∀ d, S.DistGE d → traceDistance (vecMulVec ψ (star ψ)) (recovered M C (ordered K) ψ) ≤
        Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  classical
  obtain ⟨A, hf, hp⟩ := h.expansion
  have hu := pauliResponse (T := T) (C := C) hM hψ
  have ho (j : Fin n → J) (s) : out (response M C ψ T) (fun l => A l (j l)) s =
      act (correct M C s * ordered K j) ψ := by
    simp only [out_response, hf, ordered]
  have hn := normalized_of_complete hM hψ1 ho
    (FT.sum_conjTranspose_mul_prod_ofFn n K h.complete)
  have hk' (l) : #{v | l ∈ near T v} ≤ k l := by
    simpa only [near, mem_filter, mem_univ, true_and, filter_mem_eq_inter, univ_inter]
      using hk l
  have hcy (H) (hH : Contracts H) : (Mixed.paths (near T) (reported C)).PatternBound
      (weight (response M C ψ T) H A) (fun U => ∏ l ∈ U, Mixed.charges δ ε l) := by
    let O := fun l y => Pauli.toMatrix (localPauli (T l) y)
    let L := fun s => correct M C s ⊗ₖ (1 : Matrix B B ℂ)
    refine Mixed.cylinder (O := O) (L := L) ?_ hH hψ1 ?_ ?_ hp _ _
    · simp only [L, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.one_mul, sum_kronecker_one, sum_correct hM.isHermitian hM.commute,
        one_kronecker_one]
    · intro u s
      rw [response, act, mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul, history,
        map_list_prod, List.map_ofFn]
      rfl
    · intro l
      have he : ChannelMasks.combo (O l) (gram (A l) (A l)) =
          (KrausFamily.mk J (K l)).map := by
        rw [ChannelMasks.combo_gram]
        exact congrArg (fun f => (KrausFamily.mk J f).map) (funext (hf l))
      rw [he]
      exact diamondNorm_map_le_one (h.complete l)
  obtain ⟨hread, hout⟩ :=
    hr.transfer (degree_coCheck_le hw hb) hk' hn hψ1 (hu.balanced hC) hcy
  have heq : recovered M C (ordered K) ψ = outState (response M C ψ T) A := by
    simp only [recovered, outState, ho]
  rw [heq, ← readout_eq_syndromeLaw ho]
  exact ⟨hu.readoutLaw_of_support hC hn hread, fun d hd => hout d (hu.restores hM hd hC)⟩

/-- The same bound holds in half-diamond distance on the logical register, for
every encoder onto the code. -/
theorem MixedNoise.diamond (h : MixedNoise T K δ ε) {Q : Type} [Fintype Q] [DecidableEq Q]
    (U : Encoder S.codeSpace Q) (hM : S.IsGeneratedBy M) (hC : IsMinWeight M C)
    {w b : ℕ} (hw : ∀ i, Symp.weight (M i).toSymp ≤ w)
    (hb : ∀ v, #{i | v ∈ Symp.support (M i).toSymp} ≤ b)
    (hk : ∀ l, #(T l) ≤ k l)
    (hr : Mixed.Budget (near T) k (Mixed.charges δ ε) (b * (w - 1)) p z)
    {d : ℕ} (hd : S.DistGE d) :
    diamondNorm ((process M C (ordered K)).map ∘ₗ (KrausFamily.single U.toMatrix).map -
      (KrausFamily.single U.toMatrix).map) / 2 ≤
      Real.exp (z ^ d * (Fintype.card V * p)) - 1 := by
  refine diamond_le_of_recovered U (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ?_))
    fun ψ hψ hs => (h.recovery hM hC hψ hs hw hb hk hr).2 d hd
  exact mul_nonneg (pow_nonneg hr.2.2.1 _) (mul_nonneg (Nat.cast_nonneg _) hr.1)

end LocalChannel

end SyndromeTransfer
