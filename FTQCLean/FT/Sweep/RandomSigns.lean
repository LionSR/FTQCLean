/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SignExpansion
import FTQCLean.FT.Sweep.LongRangeFailure

/-!
# The local memory with long-range interactions of random sign

As in `PowerLawMemory.lean`, all pairs of locations of a noise period interact. Now there is no
environment, the terms of a period commute with each other, and every term has a random sign: the
Hamiltonian of a period is `∑ s s', ε s s' g s s' O s s'`, where `O s s'` is a product of Pauli
operators at `s` and `s'`. The signs `ε s s' = ±1` are independent, uniform and new in every period.

* `exists_signExpansion_round`: the expansion of a round in the sets of terms that act.

## Proof

For one term, `E_ε exp(-i ε g O) ρ exp(i ε g O) = cos² g ρ + sin² g O ρ O`, because the mixed terms
have the factor `ε`. So the average state is that of stochastic noise, where every pair has an error
with the probability `sin² g`, independently (`SignExpansion.lean`). This noise is local stochastic
with the square root of the total probability at a location.

## Comparison

D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231, need `α > D` for concatenated codes,
where `D = 2` is the dimension, without a condition on the signs. A. Fowler and J. Martinis,
arXiv:1401.2466, study errors of pairs with a probability that decays as a power, which is the
average noise here, with numerical data. We found no earlier proof of the theorem.

## Limits

* The bound is for the state averaged over the signs. By Markov's inequality most choices of the
  signs are good, but this is not stated here.
* The signs are independent for all pairs and periods. Signs that stay the same in all rounds are
  not covered.
* The terms of one period commute, and there is no environment.
* The ideal operations (preparations, gates, readouts) are instantaneous, between the noise periods.
  The last syndrome measurement and the decoder have no faults. The bound for `lam` is very small.
* That the memory fails for `α < 1` is not proved.
-/

open Finset Matrix SignedNoise LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes
  PeriodHamiltonian PeriodEvents NonMarkovianModel SignExpansions
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK dataOperator recordEquiv)

variable {L T : ℕ}

/-! ### The noise -/

/-- The product of the Pauli operators of a pair of locations. -/
noncomputable def pairPauli {ι : Type} [Fintype ι] [DecidableEq ι] (P : Slot L → Label → Pauli ι)
    (label : Slot L → Slot L → Label × Label) (p : Slot L × Slot L) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Pauli.toMatrix (P p.1 (label p.1 p.2).1) * Pauli.toMatrix (P p.2 (label p.1 p.2).2)

/-- The pairs of locations of the period `k`. -/
noncomputable def stepPairs (L k : ℕ) : Finset (Slot L × Slot L) := stepSet L k ×ˢ stepSet L k

/-- **The operators of the pairs.** The term of `s` and `s'` has the Pauli operators with the labels
`(label s s').1` at `s` and `(label s s').2` at `s'`. The products are self-adjoint, and those of
one period commute with each other. The last period is on the data qubits only. -/
structure PairErrors (L : ℕ) where
  /-- the labels of the two Pauli operators -/
  label : Slot L → Slot L → Label × Label
  isHermitian : ∀ k < 6, ∀ p ∈ stepPairs L k, (pairPauli wirePauli label p).IsHermitian
  commute : ∀ k < 6, ∀ p ∈ stepPairs L k, ∀ p' ∈ stepPairs L k,
    Commute (pairPauli wirePauli label p) (pairPauli wirePauli label p')
  isHermitian_data : ∀ p ∈ stepPairs L 6, (pairPauli slotData label p).IsHermitian
  commute_data : ∀ p ∈ stepPairs L 6, ∀ p' ∈ stepPairs L 6,
    Commute (pairPauli slotData label p) (pairPauli slotData label p')

/-- The evolution of the period `k` for the signs `ε`: the time-ordered exponential of
`∑ s s', ε s s' g s s' O s s'`. The factor `Unit` stands for the absent environment. -/
noncomputable def signEvolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Slot L → Label → Pauli ι) (label : Slot L → Slot L → Label × Label)
    (g : Slot L → Slot L → ℝ) (k : ℕ) (ε : Slot L × Slot L → Bool) :
    Matrix ((ι → F2) × Unit) ((ι → F2) × Unit) ℂ :=
  timeOrderedExp (fun _ => ∑ p ∈ stepPairs L k,
    (sgn (ε p) * (g p.1 p.2 : ℂ)) • onSystem Unit (pairPauli P label p)) 1

/-- **The average state** of the data qubits after `T` rounds and the correction, over independent
uniform signs for all rounds and pairs. -/
noncomputable def randomSignState [NeZero L] {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ)
    (O : PairErrors L) (g : Slot L → Slot L → ℝ) (ψ : (Toric.Edge L → F2) → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ((2 : ℂ) ^ Fintype.card (Fin T × (Slot L × Slot L)))⁻¹ •
    ∑ ε : Fin T × (Slot L × Slot L) → Bool, periodState M ℓ
      (fun t k => signEvolution wirePauli O.label g k fun p => ε (t, p))
      (fun t => signEvolution slotData O.label g 6 fun p => ε (t, p)) ψ fun _ : Unit => 1

/-! ### The expansion of a period -/

section Expansion

variable {S₀ Ev₀ : Type} [DecidableEq S₀] [DecidableEq Ev₀] {supp : Ev₀ → Finset S₀} {π : Ev₀ → ℝ}
  {a : Slot L → S₀} {b : Slot L × Slot L → Ev₀}

/-- Errors at the locations of a round are errors at the locations of the circuit. -/
theorem faultSpan_comp {E : Type} {n m : Type} {f : (Slot L → Coef) → Matrix n m ℂ}
    (ha : Function.Injective a) {Φ : Finset (Slot L)} {M : Matrix (n × E) (m × E) ℂ}
    (hM : M ∈ faultSpan E f Φ) : M ∈ faultSpan E (fun v : S₀ → Coef => f (v ∘ a)) (Φ.image a) := by
  classical
  refine Submodule.span_le.2 ?_ hM
  rintro _ ⟨ω, B, hω, rfl⟩
  let ω' : S₀ → Label := fun s' => if hs : ∃ s, a s = s' then ω hs.choose else 0
  have h1 : ∀ s, ω' (a s) = ω s := fun s => by
    have hs : ∃ t, a t = a s := ⟨s, rfl⟩
    change (if hs : ∃ t, a t = a s then ω hs.choose else 0) = _
    rw [dite_eq_left hs, ha hs.choose_spec]
  have h2 : basis ω' ∘ a = basis ω := by
    funext s; rw [Function.comp_apply]; unfold basis; rw [h1]
  rw [← h2]
  refine mem_faultSpan (f := fun v : S₀ → Coef => f (v ∘ a)) (ω := ω') (fun s' hs' => ?_) B
  by_cases hs : ∃ s, a s = s'
  · obtain ⟨s, rfl⟩ := hs
    rw [h1]
    exact hω s fun h3 => hs' (mem_image_of_mem a h3)
  · exact dite_eq_right hs

section Step

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Slot L → Label → Pauli ι}
  {label : Slot L → Slot L → Label × Label} {k : ℕ}

open Classical in
/-- The operator of a pair of the period `k`, and the identity for other pairs. -/
noncomputable def stepPairOp (P : Slot L → Label → Pauli ι)
    (label : Slot L → Slot L → Label × Label) (k : ℕ) (p : Slot L × Slot L) :
    Matrix ((ι → F2) × Unit) ((ι → F2) × Unit) ℂ :=
  if p ∈ stepPairs L k then onSystem Unit (pairPauli P label p) else 1

theorem stepPairOp_of_mem {p : Slot L × Slot L} (hp : p ∈ stepPairs L k) :
    stepPairOp P label k p = onSystem Unit (pairPauli P label p) := ite_eq_left hp

theorem isHermitian_stepPairOp (hH : ∀ p ∈ stepPairs L k, (pairPauli P label p).IsHermitian)
    (p : Slot L × Slot L) : (stepPairOp P label k p).IsHermitian := by
  by_cases hp : p ∈ stepPairs L k
  · rw [stepPairOp_of_mem hp]
    change (_ ⊗ₖ _)ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, hH p hp]
  · rw [stepPairOp, ite_eq_right hp]; exact conjTranspose_one

theorem stepPairOp_mul_self (hH : ∀ p ∈ stepPairs L k, (pairPauli P label p).IsHermitian)
    (p : Slot L × Slot L) : stepPairOp P label k p * stepPairOp P label k p = 1 := by
  by_cases hp : p ∈ stepPairs L k
  · have h1 := (Unitary.mem_iff.1 (mul_mem
      (Pauli.toMatrix_mem_unitaryGroup (P p.1 (label p.1 p.2).1))
      (Pauli.toMatrix_mem_unitaryGroup (P p.2 (label p.1 p.2).2)))).1
    rw [star_eq_conjTranspose] at h1
    have h2 : (pairPauli P label p)ᴴ * pairPauli P label p = 1 := h1
    rw [hH p hp] at h2
    rw [stepPairOp_of_mem hp, ← mul_kronecker_mul, h2, Matrix.one_mul, one_kronecker_one]
  · rw [stepPairOp, ite_eq_right hp, mul_one]

theorem commute_stepPairOp (hc : ∀ p ∈ stepPairs L k, ∀ p' ∈ stepPairs L k,
    Commute (pairPauli P label p) (pairPauli P label p')) {p p' : Slot L × Slot L}
    (hp : p ∈ stepPairs L k) (hp' : p' ∈ stepPairs L k) :
    Commute (stepPairOp P label k p) (stepPairOp P label k p') := by
  rw [stepPairOp_of_mem hp, stepPairOp_of_mem hp']
  change _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, (hc p hp p' hp').eq]

/-- The operator of a pair is an error at its two locations. -/
theorem stepPairOp_mem (hP : IsLabelling P) {p : Slot L × Slot L} (hp : p ∈ stepPairs L k)
    {Ψ : Finset (Slot L)} (h1 : p.1 ∈ Ψ) (h2 : p.2 ∈ Ψ) :
    stepPairOp P label k p ∈ spanAlgebra Unit hP (fun s => stepOf s = k) (slots L) Ψ := by
  obtain ⟨hs, hs'⟩ := mem_product.1 hp
  have hgate : ∀ s ∈ stepSet L k, s ∈ Ψ → ∀ x, onSystem Unit (Pauli.toMatrix (P s x)) ∈
      spanAlgebra Unit hP (fun s => stepOf s = k) (slots L) Ψ := fun s hs h x =>
    IsGatePeriod.gate_mem hP slots_nodup
      (List.mem_toFinset.1 (by rw [slots_toFinset]; exact mem_univ s)) (mem_filter.1 hs).2
      (Submodule.subset_span ⟨x, rfl⟩) h
  have h3 := Subalgebra.mul_mem _ (hgate p.1 hs h1 (label p.1 p.2).1)
    (hgate p.2 hs' h2 (label p.1 p.2).2)
  rw [← mul_kronecker_mul, Matrix.one_mul] at h3
  rw [stepPairOp_of_mem hp]
  exact h3

end Step

/-- The operator of the terms in `F`, in one period. -/
noncomputable def stepTerm {ι : Type} [Fintype ι] [DecidableEq ι] (P : Slot L → Label → Pauli ι)
    (label : Slot L → Slot L → Label × Label) (g : Slot L → Slot L → ℝ) (k : ℕ)
    (b : Slot L × Slot L → Ev₀) (F : Finset Ev₀) :
    Matrix ((ι → F2) × Unit) ((ι → F2) × Unit) ℂ :=
  ((stepPairs L k).toList.map
    (signFactor (fun p => g p.1 p.2) (stepPairOp P label k) fun p => b p ∈ F)).prod

theorem stepTerm_mem {ι : Type} [Fintype ι] [DecidableEq ι] {P : Slot L → Label → Pauli ι}
    (hP : IsLabelling P) (label : Slot L → Slot L → Label × Label) (g : Slot L → Slot L → ℝ)
    (k : ℕ) (ha : Function.Injective a) (hsupp : ∀ p, supp (b p) = {a p.1, a p.2})
    (F : Finset Ev₀) : stepTerm P label g k b F ∈ faultSpan Unit
      (fun v : S₀ → Coef => listOp P (fun s => stepOf s = k) (slots L) (v ∘ a))
        (F.biUnion supp ∩ (stepSet L k).image a) := by
  set Ψ := (stepSet L k).filter fun s => a s ∈ F.biUnion supp with hΨ
  have h1 : stepTerm P label g k b F ∈
      spanAlgebra Unit hP (fun s => stepOf s = k) (slots L) Ψ := by
    refine Subalgebra.list_prod_mem _ fun M hM => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hM
    have hp' := mem_toList.1 hp
    obtain ⟨hs, hs'⟩ := mem_product.1 hp'
    unfold signFactor
    split_ifs with hF
    · refine Subalgebra.smul_mem _ (stepPairOp_mem hP hp' ?_ ?_) _
      · exact mem_filter.2 ⟨hs, mem_biUnion.2 ⟨b p, hF, by rw [hsupp]; exact mem_insert_self _ _⟩⟩
      · exact mem_filter.2 ⟨hs', mem_biUnion.2 ⟨b p, hF, by
          rw [hsupp]; exact mem_insert_of_mem (mem_singleton_self _)⟩⟩
    · exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  refine faultSpan_mono ?_ (faultSpan_comp ha (mem_spanAlgebra.1 h1))
  intro s hs
  obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
  exact mem_inter.2 ⟨(mem_filter.1 hs').2, mem_image_of_mem a (mem_filter.1 hs').1⟩

/-- The expansion of a noise period. -/
theorem exists_signExpansion_period {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Slot L → Label → Pauli ι} (hP : IsLabelling P) {label : Slot L → Slot L → Label × Label}
    {g : Slot L → Slot L → ℝ} {k : ℕ}
    (hH : ∀ p ∈ stepPairs L k, (pairPauli P label p).IsHermitian)
    (hc : ∀ p ∈ stepPairs L k, ∀ p' ∈ stepPairs L k,
      Commute (pairPauli P label p) (pairPauli P label p'))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hsupp : ∀ p, supp (b p) = {a p.1, a p.2})
    (hπ : ∀ p ∈ stepPairs L k, π (b p) = Real.sin (g p.1 p.2) ^ 2) :
    ∃ K : Finset Ev₀ → Matrix ((ι → F2) × Unit) ((ι → F2) × Unit) ℂ,
      SignExpansion (R := Unit) supp π ((stepSet L k).image a) ((stepPairs L k).image b)
        (fun F _ => K F) (fun ε _ => signEvolution P label g k (ε ∘ b))
          fun _ v => listOp P (fun s => stepOf s = k) (slots L) (v ∘ a) := by
  classical
  have hdep := (expansion_list (0 : Label) (fun s x => Pauli.toMatrix (P s x))
    (fun s => stepOf s = k) (slots_nodup (L := L))).depends
  refine ⟨stepTerm P label g k b, fun _ v v' hv => hdep _ _ fun s hs =>
    hv _ (mem_image_of_mem a hs), fun F => ?_, fun F _ => stepTerm_mem hP label g k ha hsupp F,
    fun F x => ?_, fun ε _ => ?_⟩
  · funext _
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    have h1 : b p ∈ (stepPairs L k).image b := mem_image_of_mem b (mem_toList.1 hp)
    simp only [signFactor, mem_inter, h1, and_true]
  · rw [nsq_unit]
    have h1 := nsq_prod_signFactor hb (θ := fun p => g p.1 p.2) (stepPairOp_mul_self hH)
      (isHermitian_stepPairOp hH) (ls := (stepPairs L k).toList) (π := π)
      (fun p hp => hπ p (mem_toList.1 hp)) (nodup_toList _) F x
    rwa [toList_toFinset] at h1
  · have h1 := stepExp_sum_eq hb (fun p => g p.1 p.2) (stepPairOp_mul_self hH)
      (nodup_toList (stepPairs L k)) (fun p hp p' hp' =>
        commute_stepPairOp hc (mem_toList.1 hp) (mem_toList.1 hp')) ε
    rw [toList_toFinset] at h1
    rw [signEvolution, timeOrderedExp_const _ zero_le_one]
    refine Eq.trans (congrArg (fun M => stepExp M 1) (sum_congr rfl fun p hp => ?_)) h1
    rw [stepPairOp_of_mem hp, Function.comp_apply]

/-- The pairs of the same period before the period `k`. -/
def pairsBefore (L k : ℕ) : Finset (Slot L × Slot L) :=
  univ.filter fun p => stepOf p.1 = stepOf p.2 ∧ stepOf p.1 < k

theorem pairsBefore_succ (k : ℕ) :
    stepPairs L k ∪ pairsBefore L k = pairsBefore L (k + 1) := by
  ext p
  simp only [stepPairs, stepSet, slots_toFinset, pairsBefore, mem_union, mem_product, mem_filter,
    mem_univ, true_and]
  omega

theorem disjoint_pairsBefore (k : ℕ) :
    Disjoint (stepPairs L k) (pairsBefore L k) := by
  refine Finset.disjoint_left.2 fun p h h' => ?_
  have h1 : stepOf p.1 = k := (mem_filter.1 (mem_product.1 h).1).2
  have h2 := (mem_filter.1 h').2.2
  omega

theorem pairsBefore_zero : pairsBefore L 0 = ∅ := by simp [pairsBefore]

/-- One more period, before the operators that are there already. -/
theorem SignExpansion.period (ha : Function.Injective a) (hb : Function.Injective b) {k : ℕ}
    {n : Type} [Fintype n] {U : (Ev₀ → Bool) → Matrix (Bits L × Unit) (Bits L × Unit) ℂ}
    (hU : ∃ K : Finset Ev₀ → Matrix (Bits L × Unit) (Bits L × Unit) ℂ,
      SignExpansion (R := Unit) supp π ((stepSet L k).image a) ((stepPairs L k).image b)
        (fun F _ => K F) (fun ε _ => U ε) fun _ (v : S₀ → Coef) => layerOp k (v ∘ a))
    {W : (Ev₀ → Bool) → Matrix (Bits L × Unit) (n × Unit) ℂ}
    {f : (Slot L → Coef) → Matrix (Bits L) n ℂ}
    (h : ∃ K : Finset Ev₀ → Matrix (Bits L × Unit) (n × Unit) ℂ,
      SignExpansion (R := Unit) supp π ((before L k).image a) ((pairsBefore L k).image b)
        (fun F _ => K F) (fun ε _ => W ε) fun _ (v : S₀ → Coef) => f (v ∘ a)) :
    ∃ K : Finset Ev₀ → Matrix (Bits L × Unit) (n × Unit) ℂ,
      SignExpansion (R := Unit) supp π ((before L (k + 1)).image a)
        ((pairsBefore L (k + 1)).image b) (fun F _ => K F) (fun ε _ => U ε * W ε)
          fun _ (v : S₀ → Coef) => layerOp k (v ∘ a) * f (v ∘ a) := by
  obtain ⟨K, hK⟩ := hU
  obtain ⟨K', hK'⟩ := h
  have h1 := (hK.mul ((disjoint_image ha).2 (disjoint_before k))
    ((disjoint_image hb).2 (disjoint_pairsBefore k)) hK').reindex (Equiv.punitProd Unit).symm
  rw [← image_union, ← image_union, pairsBefore_succ] at h1
  rw [← before_succ]
  exact ⟨_, h1⟩

/-- An ideal operation after the operators that are there already. -/
theorem SignExpansion.ideal {B : Finset S₀} {A : Finset Ev₀} {n m l : Type} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype l] {C : Matrix n m ℂ} (hC : Cᴴ * C = 1)
    {W : (Ev₀ → Bool) → Matrix (m × Unit) (l × Unit) ℂ} {f : (S₀ → Coef) → Matrix m l ℂ}
    (h : ∃ K : Finset Ev₀ → Matrix (m × Unit) (l × Unit) ℂ,
      SignExpansion (R := Unit) supp π B A (fun F _ => K F) (fun ε _ => W ε) fun _ => f) :
    ∃ K : Finset Ev₀ → Matrix (n × Unit) (l × Unit) ℂ,
      SignExpansion (R := Unit) supp π B A (fun F _ => K F)
        (fun ε _ => onSystem Unit C * W ε) fun _ v => C * f v := by
  obtain ⟨K, hK⟩ := h
  have h1 := ((signExpansion_const (X := Label) (E := Unit) (R := Unit) supp π (C := fun _ => C)
    (by simpa using hC)).mul (disjoint_empty_left _) (disjoint_empty_left _) hK).reindex
      (Equiv.punitProd Unit).symm
  rw [empty_union, empty_union] at h1
  exact ⟨_, h1⟩

/-- **The expansion of a round.** -/
theorem exists_signExpansion_round (O : PairErrors L) {g : Slot L → Slot L → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hsupp : ∀ p, supp (b p) = {a p.1, a p.2})
    (hπ : ∀ p, stepOf p.1 = stepOf p.2 → π (b p) = Real.sin (g p.1 p.2) ^ 2) :
    ∃ K : Finset Ev₀ → (Anc L → F2) →
        Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) ℂ,
      SignExpansion supp π (univ.image a) ((pairsBefore L 7).image b) K
        (fun ε => periodRound (fun k => signEvolution wirePauli O.label g k (ε ∘ b))
          (signEvolution slotData O.label g 6 (ε ∘ b))) fun r v => noisyRound (v ∘ a) r := by
  have hπ' : ∀ k, ∀ p ∈ stepPairs L k, π (b p) = Real.sin (g p.1 p.2) ^ 2 := fun k p hp =>
    hπ p (by
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact (mem_filter.1 h1).2.trans (mem_filter.1 h2).2.symm)
  have hU : ∀ k < 6, _ := fun k hk => exists_signExpansion_period (g := g) isLabelling_wirePauli
    (O.isHermitian k hk) (O.commute k hk) ha hb hsupp (hπ' k)
  obtain ⟨K₆, h6⟩ := exists_signExpansion_period (g := g) isLabelling_slotData
    O.isHermitian_data O.commute_data ha hb hsupp (hπ' 6)
  have h0 : ∃ K : Finset Ev₀ → Matrix (Bits L × Unit) ((Toric.Edge L → F2) × Unit) ℂ,
      SignExpansion (R := Unit) supp π ((before L 0).image a) ((pairsBefore L 0).image b)
        (fun F _ => K F) (fun _ _ => onSystem Unit (prepK L))
          fun _ (_ : S₀ → Coef) => prepK L := by
    rw [before_zero, pairsBefore_zero, image_empty, image_empty]
    exact ⟨_, signExpansion_const (X := Label) (E := Unit) (R := Unit) supp π
      (C := fun _ => prepK L) (by simpa using isometry_prepK)⟩
  let N₀ : (Slot L → Coef) → Matrix (Bits L) (Toric.Edge L → F2) ℂ := fun w =>
    layerOp 0 w * prepK L
  let N₁ := fun w : Slot L → Coef => layerOp 1 w * (matchK L .east * N₀ w)
  let N₂ := fun w : Slot L → Coef => layerOp 2 w * (matchK L .north * N₁ w)
  let N₃ := fun w : Slot L → Coef => layerOp 3 w * (matchK L .south * N₂ w)
  have e0 := SignExpansion.period ha hb (hU 0 (by norm_num)) (f := fun _ => prepK L) h0
  have e1 := SignExpansion.period ha hb (hU 1 (by norm_num)) (f := fun w => matchK L .east * N₀ w)
    (SignExpansion.ideal (isometry_matchK .east) e0)
  have e2 := SignExpansion.period ha hb (hU 2 (by norm_num)) (f := fun w => matchK L .north * N₁ w)
    (SignExpansion.ideal (isometry_matchK .north) e1)
  have e3 := SignExpansion.period ha hb (hU 3 (by norm_num)) (f := fun w => matchK L .south * N₂ w)
    (SignExpansion.ideal (isometry_matchK .south) e2)
  have e4 := SignExpansion.period ha hb (hU 4 (by norm_num)) (f := fun w => matchK L .west * N₃ w)
    (SignExpansion.ideal (isometry_matchK .west) e3)
  obtain ⟨K, h1⟩ := SignExpansion.period ha hb (hU 5 (by norm_num))
    (f := fun w => layerOp 4 w * (matchK L .west * N₃ w)) e4
  have h2 := ((signExpansion_const (X := Label) (E := Unit) supp π
    (complete_readK (L := L))).mul (disjoint_empty_left _) (disjoint_empty_left _) h1).reindex
      (Equiv.prodPUnit (Anc L → F2)).symm
  rw [empty_union, empty_union] at h2
  have h3 := (h6.mul ((disjoint_image ha).2 (disjoint_before 6))
    ((disjoint_image hb).2 (disjoint_pairsBefore 6)) h2).reindex
      (Equiv.punitProd (Anc L → F2)).symm
  rw [← image_union, ← image_union, pairsBefore_succ, before_succ, before_seven] at h3
  exact ⟨_, h3⟩

end Expansion

end LocalDecoder.Sweep.Circuit
