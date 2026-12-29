/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.KrausMasks
import FTQCLean.Quantum.Channel.DiamondNorm

/-!
# Masked superoperator products

For general local channels, we can charge a single fault for each location with
a nonzero label on at least one side. The masked product then has channel differences
at faulty locations, identities at certified clean locations and the original channels
everywhere else. This lets us use the diamond norm directly.
-/

open Finset Matrix IndependentNoise LocationChannels
open scoped Kronecker ComplexOrder

namespace SyndromeTransfer

namespace ChannelMasks

variable {N R I B J Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Fintype J]
  {n : ℕ}

noncomputable section

/-- Linear combination of left and right multiplications. -/
def combo (O : Y → Matrix I I ℂ) (c : Y × Y → ℂ) : Module.End ℂ (Matrix I I ℂ) :=
  ∑ q, c q • sandwich (O q.1) (O q.2)

omit [DecidableEq I] in
theorem combo_sub (O : Y → Matrix I I ℂ) (c e : Y × Y → ℂ) :
    combo O (c - e) = combo O c - combo O e := by
  simp only [combo, Pi.sub_apply, sub_smul, sum_sub_distrib]

theorem combo_idGram [Zero Y] [DecidableEq Y] (O : Y → Matrix I I ℂ) (h : O 0 = 1) :
    combo O idGram = LinearMap.id := by
  apply LinearMap.ext
  intro X
  simp [combo, idGram, ite_smul, h, sandwich_apply]

omit [DecidableEq I] in
theorem combo_gram (O : Y → Matrix I I ℂ) (a : J → Y → ℂ) :
    combo O (gram a a) = (KrausFamily.mk J fun j => ∑ y, a j y • O y).map := by
  apply LinearMap.ext
  intro X
  simp only [combo, LinearMap.sum_apply, LinearMap.smul_apply, gram, Finset.sum_smul,
    sandwich_apply, KrausFamily.map_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

omit [Fintype Y] in
theorem ordered_sandwich (O : Fin n → Y → Matrix I I ℂ) (u v : Fin n → Y) :
    ordered (fun l (q : Y × Y) => sandwich (O l q.1) (O l q.2)) (fun l => (u l, v l)) =
      sandwich (ordered O u) (ordered O v) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro X
    simp [ordered, sandwich_apply]
  | succ n ih =>
    have he := ih (fun i => O i.succ) (fun i => u i.succ) (fun i => v i.succ)
    unfold ordered at *
    simp only [List.ofFn_succ, List.prod_cons, he]
    apply LinearMap.ext
    intro X
    simp only [mul_apply_eq_comp, sandwich_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- Exact ordered expansion into pairs of assignments. -/
theorem prod_combo (O : Fin n → Y → Matrix I I ℂ) (c : Fin n → Y × Y → ℂ) :
    (List.ofFn fun l => combo (O l) (c l)).prod =
      ∑ u, ∑ v, (∏ l, c l (u l, v l)) • sandwich (ordered O u) (ordered O v) := by
  unfold combo
  rw [ordered_sum (fun l (q : Y × Y) => sandwich (O l q.1) (O l q.2)) c,
    ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Y) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  exact congrArg ((∏ l, c l (u l, v l)) • ·) (ordered_sandwich O u v)

theorem diamondNorm_prod_le (f : Fin n → Module.End ℂ (Matrix I I ℂ)) :
    diamondNorm (List.ofFn f).prod ≤ ∏ i, diamondNorm (f i) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero]
    exact diamondNorm_id_le
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (diamondNorm_comp_le (f 0) _).trans
      (mul_le_mul_of_nonneg_left (ih (fun i => f i.succ)) (diamondNorm_nonneg _))

variable [Fintype R] [Fintype N] {D : R → Matrix N N ℂ} {H : Matrix N N ℂ}

/-- Measure, retain the selected outcomes and take the expectation of `H`. -/
def test (D : R → Matrix N N ℂ) (H : Matrix N N ℂ) (b : R → Prop) [DecidablePred b] :
    Matrix N N ℂ →ₗ[ℂ] ℂ where
  toFun X := ∑ s with b s, trace (H * (D s * X * (D s)ᴴ))
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, trace_add, sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, RingHom.id_apply, Finset.smul_sum]

theorem test_dyad (D : R → Matrix N N ℂ) (H : Matrix N N ℂ) (b : R → Prop)
    [DecidablePred b] (u v : N → ℂ) :
    test D H b (vecMulVec u (star v)) =
      ∑ s with b s, star (D s *ᵥ v) ⬝ᵥ H *ᵥ (D s *ᵥ u) := by
  unfold test
  simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec, trace_vecMulVec]
  exact sum_congr rfl fun s _ => dotProduct_comm _ _

variable [DecidableEq N]

theorem norm_test_dyad_le (hD : ∑ s, (D s)ᴴ * D s = 1) (hH : Contracts H)
    (b : R → Prop) [DecidablePred b] {u v : EuclideanSpace ℂ N} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    ‖test D H b (euclideanOuterProduct u v)‖ ≤ 1 := by
  have hs (x : EuclideanSpace ℂ N) (hx : ‖x‖ = 1) :
      ∑ s, (star (D s *ᵥ x.ofLp) ⬝ᵥ D s *ᵥ x.ofLp).re = 1 := by
    simp only [← Complex.re_sum, star_mulVec_dotProduct_mulVec, ← dotProduct_sum,
      ← sum_mulVec, hD, one_mulVec]
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hx]
    simp
  rw [euclideanOuterProduct, test_dyad]
  refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset b univ)
    (fun _ _ _ => norm_nonneg _)).trans ((sum_le_sum fun _ _ => hH _ _).trans ?_))
  rw [← sum_div, sum_add_distrib, hs u hu, hs v hv]
  norm_num

/-- Trace-norm contractivity for the selected expectation, valid for arbitrary complex
matrices, including nonpositive terms in a fault expansion. -/
theorem norm_test_le (hD : ∑ s, (D s)ᴴ * D s = 1) (hH : Contracts H)
    (b : R → Prop) [DecidablePred b] (X : Matrix N N ℂ) :
    ‖test D H b X‖ ≤ rectangularTraceNorm X := by
  obtain ⟨t, u, v, ht, hu, hv, hs, he⟩ := exists_weighted_unit_dyads X
  rw [← hs, he, map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hi : t i = 0
  · simp [hi]
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (ht i)]
  exact mul_le_of_le_one_right (ht i) (norm_test_dyad_le hD hH b (hu i hi) (hv i))

variable [Fintype B] [DecidableEq B]
  {O : Fin n → Y → Matrix I I ℂ} {ψ : I × B → ℂ}
  {x : (Fin n → Y) → R → I × B → ℂ}
  {L : R → Matrix (I × B) (I × B) ℂ} {P : Matrix (I × B) (I × B) ℂ}

/-- Recombine a restricted expectation from an ordered sequence of superoperators
specified in the local left/right basis. -/
theorem form_eq_test
    (hx : ∀ u s, x u s = L s *ᵥ ((ordered O u ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ))
    (b : R → Prop) [DecidablePred b] (c : Fin n → Y × Y → ℂ) :
    form (select x b) P c = test L P b
      (blockExt (List.ofFn fun l => combo (O l) (c l)).prod B (vecMulVec ψ (star ψ))) := by
  simp only [prod_combo, blockExt_sum_map, blockExt_smul_map, blockExt_sandwich,
    mul_vecMulVec, vecMulVec_mul, ← star_mulVec, map_sum, map_smul, test_dyad, form, smul_eq_mul]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => congrArg (_ * ·) ?_
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : b s <;> simp [select, hs, hx]

/-- Ordered superoperator bound. No factor involving the dimension of the reference,
the number of Pauli labels or the number of Kraus operators is necessary. -/
theorem norm_form_le (hL : ∑ s, (L s)ᴴ * L s = 1) (hP : Contracts P)
    (hψ : star ψ ⬝ᵥ ψ = 1)
    (hx : ∀ u s, x u s = L s *ᵥ ((ordered O u ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ))
    (b : R → Prop) [DecidablePred b] (c : Fin n → Y × Y → ℂ) :
    ‖form (select x b) P c‖ ≤ ∏ l, diamondNorm (combo (O l) (c l)) := by
  rw [form_eq_test hx]
  refine (norm_test_le hL hP b _).trans ((rectangularTraceNorm_blockExt_le _ _).trans ?_)
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef (posSemidef_vecMulVec_self_star _),
    trace_vecMulVec, dotProduct_comm, hψ, Complex.one_re, mul_one]
  exact diamondNorm_prod_le _

variable {Loc V : Type} [Fintype Loc] [DecidableEq Loc] [Zero Y] [DecidableEq Y]
  {near : V → Finset Loc} {C : R → Finset V}

/-- Count a fault once when either or both of its labels are nonzero. -/
def joint (near : V → Finset Loc) (C : R → Finset V) : Paths (PairPath Loc Y R) Loc V where
  touch := near
  faults ω := faults ω.1 ∪ faults ω.2.1
  report ω := C ω.2.2

omit [Fintype R] [Fintype Y] in
theorem joint_pattern {S T : Finset Loc} (ht : T ⊆ S) (ω : PairPath Loc Y R) :
    (joint near C).faults ω ∩ S = T ↔ ∀ l ∈ S, ((ω.1 l, ω.2.1 l) ≠ 0 ↔ l ∈ T) := by
  constructor
  · intro h l hl
    rw [← h]
    simp [joint, faults, hl, Prod.ext_iff, imp_iff_not_or]
  · intro h
    ext l
    by_cases hl : l ∈ S
    · simpa [joint, faults, hl, Prod.ext_iff, imp_iff_not_or] using h l hl
    · simp [hl, mt (@ht l) hl]

omit [DecidableEq N] in
/-- Restricted Gram matrices recombine into the full channel, the identity, or their
difference. The convention at the zero label is exact even for nonunital channels. -/
theorem sum_weight_joint {S T : Finset Loc} (ht : T ⊆ S) (b : R → Prop) [DecidablePred b]
    {y : (Loc → Y) → R → N → ℂ} {A : Loc → J → Y → ℂ}
    (hA : ∀ l, gram (A l) (A l) 0 = 1) :
    ∑ ω with (joint near C).faults ω ∩ S = T ∧ b ω.2.2, weight y H A ω =
      form (select y b) H (fun l => if l ∈ S then
        if l ∈ T then gram (A l) (A l) - idGram else idGram else gram (A l) (A l)) := by
  simp only [sum_filter, PairPath, Fintype.sum_prod_type, form, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun s _ => ?_
  simp only [joint_pattern ht]
  by_cases hs : b s
  swap
  · simp [select, hs]
  simp only [weight, hs, and_true, select, ite_true]
  split_ifs with h
  · refine congrArg (· * _) (prod_congr rfl fun l _ => ?_)
    by_cases hl : l ∈ S
    · by_cases ht' : l ∈ T
      · simp [hl, ht', idGram, (h l hl).2 ht']
      · have he := not_not.mp (mt (h l hl).1 ht')
        simp [hl, ht', idGram, he, hA]
    · simp only [hl, ite_false]
  · simp only [not_forall] at h
    obtain ⟨l, hl, h⟩ := h
    refine (congrArg (· * _) (prod_eq_zero (mem_univ l) ?_)).trans (zero_mul _) |>.symm
    by_cases ht' : l ∈ T
    · have he : (u l, v l) = 0 := by simpa [ht'] using h
      simp [hl, ht', idGram, he, hA]
    · have he : (u l, v l) ≠ 0 := by simpa [ht'] using h
      simp [hl, ht', idGram, he]

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Δ D' r d : ℕ} {a : ℝ} {y : (Loc → Y) → R → N → ℂ} {A : Loc → J → Y → ℂ}

omit [Fintype Y] [Fintype R] in
theorem active_joint (ω : PairPath Loc Y R) :
    (joint near C).active ω = (pairs near C).active ω := by
  ext v
  rw [Paths.mem_active, Paths.mem_active]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l, hl⟩
    obtain ⟨hs, hf⟩ := mem_inter.1 hl
    rcases mem_union.1 hf with h | h
    · exact ⟨Sum.inl l, mem_inter.2 ⟨inl_mem_disjSum.2 hs, inl_mem_disjSum.2 h⟩⟩
    · exact ⟨Sum.inr l, mem_inter.2 ⟨inr_mem_disjSum.2 hs, inr_mem_disjSum.2 h⟩⟩
  · rintro ⟨l | l, hl⟩
    · simp only [pairs, mem_inter, inl_mem_disjSum] at hl
      exact ⟨l, mem_inter.2 ⟨hl.1, mem_union_left _ hl.2⟩⟩
    · simp only [pairs, mem_inter, inr_mem_disjSum] at hl
      exact ⟨l, mem_inter.2 ⟨hl.1, mem_union_right _ hl.2⟩⟩

omit [Fintype Y] [Fintype R] [Fintype V] [DecidableEq V] in
theorem pairs_cost_le (ω : PairPath Loc Y R) (K : Finset V) :
    (pairs near C).cost ω K ≤ 2 * (joint near C).cost ω K := by
  rw [Paths.cost, Paths.cost, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have he : (pairs (Lab := Y) near C).touch v ∩ (pairs near C).faults ω =
      (near v ∩ faults ω.1).disjSum (near v ∩ faults ω.2.1) := by
    ext (l | l) <;> simp [pairs]
  rw [he, card_disjSum, two_mul]
  exact Nat.add_le_add
    (card_le_card (fun _ h => mem_inter.2 ⟨(mem_inter.1 h).1, mem_union_left _ (mem_inter.1 h).2⟩))
    (card_le_card (fun _ h => mem_inter.2 ⟨(mem_inter.1 h).1, mem_union_right _ (mem_inter.1 h).2⟩))

omit [DecidableEq N] in
theorem joint_bounds (hl : Layout G near Δ D' r) (hb : Balanced G near C y)
    (h : (joint near C).CylinderBound (weight y H A) a) :
    (joint near C).Bounds G (weight y H A) Δ D' r 1 a where
  degree := hl.degree
  size := hl.size
  spread := hl.spread
  noise := h
  local_min ω hw K hK := by
    rw [active_joint] at hK
    have hle := (hb _ (live_of_weight_ne hw) K hK).trans (pairs_cost_le ω K)
    rw [one_mul]
    exact Nat.le_of_mul_le_mul_left hle (by decide)

omit [Fintype N] [DecidableEq N] [DecidableRel G.Adj] in
theorem joint_restores {φ : N → ℂ} (hg : Restores G near C y φ d)
    (ω : PairPath Loc Y R) (h : Live y ω) (hw : ω ∉ (joint near C).bad G ((d + 1) / 2)) :
    ∃ b c : ℂ, y ω.1 ω.2.2 = b • φ ∧ y ω.2.1 ω.2.2 = c • φ := by
  apply hg _ h
  intro h'
  obtain ⟨K, hk, he⟩ := Paths.mem_bad.1 h'
  apply hw
  rw [Paths.mem_bad]
  refine ⟨K, by rw [active_joint]; exact hk, ?_⟩
  have := he.trans (pairs_cost_le ω K)
  omega

omit [Fintype V] in
/-- Direct diamond bound for exact fault patterns on any observed subset. -/
theorem joint_cylinder {A : Fin n → J → Y → ℂ} (hA : ∀ l, gram (A l) (A l) 0 = 1)
    (hO : ∀ l, O l 0 = 1)
    (hL : ∑ s, (L s)ᴴ * L s = 1) (hP : Contracts P) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hx : ∀ u s, x u s = L s *ᵥ ((ordered O u ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ))
    (hn : ∀ l, diamondNorm (combo (O l) (gram (A l) (A l))) ≤ 1)
    (hd : ∀ l, diamondNorm (combo (O l) (gram (A l) (A l)) - LinearMap.id) ≤ a)
    (near : V → Finset (Fin n)) (C : R → Finset V) :
    (joint near C).CylinderBound (weight x P A) a := by
  intro U T ht F
  change ‖∑ ω with (joint near C).faults ω ∩ _ = T ∧ C ω.2.2 ∈ F, weight x P A ω‖ ≤ a ^ #T
  rw [sum_weight_joint ht (fun s => C s ∈ F) hA]
  refine (norm_form_le hL hP hψ hx _ _).trans ?_
  let S := (joint (Y := Y) near C).seen U
  have hprod : ∏ l : Fin n, (if l ∈ T then a else 1) = a ^ #T := by
    rw [prod_ite_mem, univ_inter, prod_const]
  rw [← hprod]
  refine prod_le_prod₀ (fun _ _ => diamondNorm_nonneg _) fun l _ => ?_
  by_cases ht' : l ∈ T
  · rw [ite_eq_left (ht ht'), ite_eq_left ht', ite_eq_left ht', combo_sub, combo_idGram _ (hO l)]
    exact hd l
  · simp only [ht', ite_false]
    by_cases hs : l ∈ S
    · rw [ite_eq_left hs, combo_idGram _ (hO l)]
      exact diamondNorm_id_le
    · rw [ite_eq_right hs]
      exact hn l

end

end ChannelMasks

end SyndromeTransfer
