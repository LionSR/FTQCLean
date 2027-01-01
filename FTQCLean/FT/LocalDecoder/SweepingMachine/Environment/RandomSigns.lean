/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Injection.DecodedQubit
import FTQCLean.FT.Hamiltonian.BosonicBath.SignExpansion
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.LongRangeFailure

/-!
# The local memory with long-range interactions of random sign

As in `PowerLawMemory.lean`, all pairs of locations of a noise period interact. Now there is no
environment, the terms of a period commute with each other, and every term has a random sign: the
Hamiltonian of a period is `∑ s s', ε s s' g s s' O s s'`, where `O s s'` is a product of Pauli
operators at `s` and `s'`. The signs `ε s s' = ±1` are independent, uniform and new in every period.

* `random_sign_memory`: **the translation-invariant local memory for the toric code works on average
  over the signs**, if the sum of `sin² (g s s')` over all terms at any one location is at most
  `exp(-2A)`, `A ≥ 828`. In `pair_memory` this is the sum of the strengths, not of their squares.
* `random_sign_power_law_memory`: strengths `lam (1 + d)^(-α)` for every `α > 1`. For noise that an
  adversary chooses the condition is `α > 2`, and this is sharp (`power_law_no_memory`; the noise
  there also has an environment of one qubit).
* `flipErrors`: an example of the operators `O s s'`, the products of any two bit flips.

## Proof

For one term, `E_ε exp(-i ε g O) ρ exp(i ε g O) = cos² g ρ + sin² g O ρ O`, because the mixed terms
have the factor `ε`. So the average state is that of stochastic noise, where every pair has an error
with the probability `sin² g`, independently (`SignExpansion.lean`). This noise is local stochastic
with the square root of the total probability at a location.

The step from the average state to stochastic errors of pairs is the main step (`average_sign`,
`exists_signExpansion_memory`, `traceDistance_randomSign_le`). After it, `α > D/2 = 1` is the
condition that the probabilities `sin² g ≈ lam² (1 + d)^(-2α)` are summable. This is the expected
stochastic analogue of the condition `α > D` for amplitudes. The theorem does not say that disorder
helps against a fixed Hamiltonian: the signs are new in every period.

## Comparison

D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231, need `α > D` for concatenated codes,
where `D = 2` is the dimension, without a condition on the signs. A. Fowler and J. Martinis,
arXiv:1401.2466, study errors of pairs with a probability that decays as a power, which is the
average noise here, with numerical data. We found no earlier proof of the theorem.

## Limits

* The bound is for the state averaged over the signs, not for typical signs.
* The signs are independent for all pairs and periods. Quasi-static signs, which stay the same in
  all rounds, are not covered. This is the usual case of disorder in a device.
* The terms of one period commute, and there is no environment.
* The ideal operations (preparations, gates, readouts) are instantaneous, between the noise periods.
  The last syndrome measurement and the decoder have no faults. The bound for `lam` is very small.
* That the memory fails for `α < 1` is not proved.
-/

open Finset Matrix SignedNoise LocalFamilies BathFamilies BathAmplitudes PeriodAmplitudes
  PeriodHamiltonian PeriodEvents NonMarkovianModel SignExpansions
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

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

/-- A bit flip at a location; nothing at a readout. -/
def flipLabel (s : Slot L) (u : Bool → F2) : Label :=
  match s with
  | .read _ => 0
  | _ => (u, 0)

theorem flip_wirePauli (s : Slot L) (v : Bool → F2) :
    (wirePauli s (flipLabel s v)).z = 0 ∧ (wirePauli s (flipLabel s v)).phase = 0 := by
  cases s <;> refine ⟨?_, rfl⟩ <;> funext w <;> rcases w with (w | w) | w <;>
    simp [wirePauli, flipLabel, flipPauli]

theorem flip_slotData (s : Slot L) (v : Bool → F2) :
    (slotData s (flipLabel s v)).z = 0 ∧ (slotData s (flipLabel s v)).phase = 0 :=
  ⟨funext fun e => congrFun (flip_wirePauli s v).1 (Sum.inr e), (flip_wirePauli s v).2⟩

section Flips

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Pauli ι}

omit [DecidableEq ι] in
theorem flip_mul (hP : P.z = 0 ∧ P.phase = 0) (hQ : Q.z = 0 ∧ Q.phase = 0) :
    (P * Q).z = 0 ∧ (P * Q).phase = 0 := by
  rw [GenPauli.mul_z, GenPauli.mul_phase, hP.1, hQ.1, hP.2, hQ.2]; simp

theorem flip_commute (hP : P.z = 0 ∧ P.phase = 0) (hQ : Q.z = 0 ∧ Q.phase = 0) :
    Commute (Pauli.toMatrix P) (Pauli.toMatrix Q) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  exact GenPauli.ext (add_comm _ _) (add_comm _ _)
    ((flip_mul hP hQ).2.trans (flip_mul hQ hP).2.symm)

theorem flip_isHermitian (hP : P.z = 0 ∧ P.phase = 0) : (Pauli.toMatrix P).IsHermitian := by
  rw [IsHermitian, Pauli.conjTranspose_toMatrix]
  congr 1
  refine GenPauli.ext (funext fun i => ZModModule.neg_eq_self _)
    (funext fun i => ZModModule.neg_eq_self _) ?_
  rw [GenPauli.inv_phase, hP.1, hP.2]; simp

end Flips

/-- **An example:** the products of any two bit flips. The flips `u s s'` are arbitrary for all
pairs of locations that are not readouts. -/
noncomputable def flipErrors (u : Slot L → Slot L → (Bool → F2) × (Bool → F2)) :
    PairErrors L where
  label s s' := (flipLabel s (u s s').1, flipLabel s' (u s s').2)
  isHermitian _ _ _ _ := by
    rw [pairPauli, ← map_mul]
    exact flip_isHermitian (flip_mul (flip_wirePauli _ _) (flip_wirePauli _ _))
  commute _ _ _ _ _ _ := by
    rw [pairPauli, pairPauli, ← map_mul, ← map_mul]
    exact flip_commute (flip_mul (flip_wirePauli _ _) (flip_wirePauli _ _))
      (flip_mul (flip_wirePauli _ _) (flip_wirePauli _ _))
  isHermitian_data _ _ := by
    rw [pairPauli, ← map_mul]
    exact flip_isHermitian (flip_mul (flip_slotData _ _) (flip_slotData _ _))
  commute_data _ _ _ _ := by
    rw [pairPauli, pairPauli, ← map_mul, ← map_mul]
    exact flip_commute (flip_mul (flip_slotData _ _) (flip_slotData _ _))
      (flip_mul (flip_slotData _ _) (flip_slotData _ _))

/-- The evolution of the period `k` for the signs `ε`: the time-ordered exponential of
`∑ s s', ε s s' g s s' O s s'`. The factor `Unit` stands for the absent environment. -/
noncomputable def signEvolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Slot L → Label → Pauli ι) (label : Slot L → Slot L → Label × Label)
    (g : Slot L → Slot L → ℝ) (k : ℕ) (ε : Slot L × Slot L → Bool) :
    Matrix ((ι → F2) × Unit) ((ι → F2) × Unit) ℂ :=
  timeOrderedExp (fun _ => ∑ p ∈ stepPairs L k,
    (F2.boolSign ℂ (ε p) * (g p.1 p.2 : ℂ)) • onSystem Unit (pairPauli P label p)) 1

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

/-! ### All rounds -/

/-- **The expansion of the circuit.** `i` and `j` are the names of the locations and of the pairs.
-/
theorem exists_signExpansion_memory {S₀ Ev₀ : Type} [DecidableEq S₀] [DecidableEq Ev₀]
    {supp : Ev₀ → Finset S₀} {π : Ev₀ → ℝ} (O : PairErrors L) {g : Slot L → Slot L → ℝ} :
    ∀ {T : ℕ} {i : Fin T × Slot L → S₀} {j : Fin T × (Slot L × Slot L) → Ev₀}
      (_ : Function.Injective i) (_ : Function.Injective j)
      (_ : ∀ t p, supp (j (t, p)) = {i (t, p.1), i (t, p.2)})
      (_ : ∀ t p, stepOf p.1 = stepOf p.2 → π (j (t, p)) = Real.sin (g p.1 p.2) ^ 2),
      ∃ K : Finset Ev₀ → (Fin (T + 1) → Anc L → F2) →
          Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) ℂ,
        SignExpansion supp π (univ.image i) ((univ ×ˢ pairsBefore L 7).image j) K
          (fun ε => periodMemory
            (fun t k => signEvolution wirePauli O.label g k fun p => ε (j (t, p)))
            fun t => signEvolution slotData O.label g 6 fun p => ε (j (t, p)))
          fun rs v => noisyMemory (List.ofFn fun t s => v (i (t, s))) (List.ofFn rs) := by
  intro T
  induction T with
  | zero =>
    intro i j _ _ _ _
    have h := (signExpansion_const (X := Label) (E := Unit) supp π
      (complete_dataOperator (L := L))).reindex (Equiv.funUnique (Fin 1) (Anc L → F2))
    have h1 : (univ : Finset (Fin 0 × Slot L)).image i = ∅ := by simp
    have h2 : ((univ : Finset (Fin 0)) ×ˢ pairsBefore L 7).image j = ∅ := by simp
    rw [h1, h2]
    exact ⟨_, h⟩
  | succ T ih =>
    intro i j hi hj hsupp hπ
    obtain ⟨K, hK⟩ := ih (i := fun l => i (l.1.succ, l.2)) (j := fun e => j (e.1.succ, e.2))
      (fun a b h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hi h)
        exact Prod.ext (Fin.succ_injective _ h1) h2)
      (fun a b h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hj h)
        exact Prod.ext (Fin.succ_injective _ h1) h2)
      (fun t p => hsupp _ p) fun t p hp => hπ _ p hp
    obtain ⟨K₀, h₀⟩ := exists_signExpansion_round O (g := g) (a := fun s => i (0, s))
      (b := fun p => j (0, p)) (fun a b h => (Prod.mk.inj (hi h)).2)
      (fun a b h => (Prod.mk.inj (hj h)).2) (fun p => hsupp 0 p) fun p hp => hπ 0 p hp
    have hd1 : Disjoint ((univ : Finset (Fin T × Slot L)).image fun l => i (l.1.succ, l.2))
        (univ.image fun s => i (0, s)) := by
      refine Finset.disjoint_left.2 fun x h h' => ?_
      obtain ⟨l, -, rfl⟩ := mem_image.1 h
      obtain ⟨s, -, e⟩ := mem_image.1 h'
      exact Fin.succ_ne_zero _ (Prod.mk.inj (hi e)).1.symm
    have hd2 : Disjoint (((univ : Finset (Fin T)) ×ˢ pairsBefore L 7).image
        fun e => j (e.1.succ, e.2)) ((pairsBefore L 7).image fun p => j (0, p)) := by
      refine Finset.disjoint_left.2 fun x h h' => ?_
      obtain ⟨l, -, rfl⟩ := mem_image.1 h
      obtain ⟨s, -, e⟩ := mem_image.1 h'
      exact Fin.succ_ne_zero _ (Prod.mk.inj (hj e)).1.symm
    have hu1 : ((univ : Finset (Fin T × Slot L)).image fun l => i (l.1.succ, l.2)) ∪
        (univ.image fun s => i (0, s)) = univ.image i := by
      ext x
      simp only [mem_union, mem_image, mem_univ, true_and, Prod.exists]
      constructor
      · rintro (⟨t, s, e⟩ | ⟨s, e⟩)
        · exact ⟨_, _, e⟩
        · exact ⟨_, _, e⟩
      · rintro ⟨t, s, e⟩
        refine Fin.cases (fun e => .inr ⟨s, e⟩) (fun t e => .inl ⟨t, s, e⟩) t e
    have hu2 : (((univ : Finset (Fin T)) ×ˢ pairsBefore L 7).image fun e => j (e.1.succ, e.2)) ∪
        ((pairsBefore L 7).image fun p => j (0, p)) = (univ ×ˢ pairsBefore L 7).image j := by
      ext x
      simp only [mem_union, mem_image, mem_product, mem_univ, true_and]
      constructor
      · rintro (⟨q, hq, e⟩ | ⟨p, hp, e⟩)
        · exact ⟨_, hq, e⟩
        · exact ⟨(0, p), hp, e⟩
      · rintro ⟨⟨t, p⟩, hp, e⟩
        refine Fin.cases (fun e => .inr ⟨p, hp, e⟩) (fun t e => .inl ⟨(t, p), hp, e⟩) t e
    have h := (hK.mul hd1 hd2 h₀).reindex
      ((Fin.consEquiv fun _ => Anc L → F2).symm.trans (Equiv.prodComm _ _))
    rw [hu1, hu2] at h
    have hf : (fun (rs : Fin (T + 2) → Anc L → F2) (v : S₀ → Coef) =>
        noisyMemory (List.ofFn fun t s => v (i (t, s))) (List.ofFn rs)) = fun rs v =>
          noisyMemory (List.ofFn fun t s => v (i (t.succ, s))) (List.ofFn fun t => rs t.succ) *
            noisyRound (v ∘ fun s => i (0, s)) (rs 0) := by
      funext rs v
      rw [List.ofFn_succ, show List.ofFn rs = rs 0 :: List.ofFn fun t => rs t.succ from
        List.ofFn_succ]
      rfl
    rw [hf]
    exact ⟨_, h⟩

/-! ### The average state is that of stochastic noise -/

/-- The trace distance for a sum over sets of terms, which restore the state if they are not bad. -/
theorem traceDistance_le_of_weights {N 𝓕 Q : Type} [Fintype N] [DecidableEq N] [Fintype 𝓕]
    [Fintype Q] {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {y : 𝓕 → Q → N → ℂ} {w : 𝓕 → ℝ}
    (hw : ∀ F, nsq (y F) = w F) (hw1 : ∑ F, w F = 1) {Bad : 𝓕 → Prop} [DecidablePred Bad]
    (hgood : ∀ F, ¬ Bad F → ∀ q, ∃ c : ℂ, y F q = c • ψ) :
    traceDistance (vecMulVec ψ (star ψ)) (∑ F, ∑ q, vecMulVec (y F q) (star (y F q))) ≤
      ∑ F with Bad F, w F := by
  let ρ : 𝓕 → Matrix N N ℂ := fun F => ∑ q, vecMulVec (y F q) (star (y F q))
  have htr1 : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hψ]
  have htr : ∀ F, (ρ F).trace = (w F : ℂ) := fun F => by
    rw [← hw F, trace_sum]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_sum, Complex.ofReal_re, nsq]
      exact sum_congr rfl fun q _ => by rw [trace_vecMulVec, dotProduct_comm]
    · rw [Complex.im_sum, Complex.ofReal_im]
      exact sum_eq_zero fun q _ => by
        rw [trace_vecMulVec, dotProduct_comm]
        exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (y F q))).2.symm
  have hρ : ∀ F, ¬ Bad F → ρ F = (w F : ℂ) • vecMulVec ψ (star ψ) := fun F hF => by
    choose c hc using hgood F hF
    have h1 : ρ F = (∑ q, c q * star (c q)) • vecMulVec ψ (star ψ) := by
      rw [sum_smul]
      refine sum_congr rfl fun q _ => ?_
      rw [hc q, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
    have h2 := htr F
    rw [h1, trace_smul, htr1, smul_eq_mul, mul_one] at h2
    rw [h1, h2]
  have hpos : ∀ F, (ρ F).PosSemidef := fun F =>
    posSemidef_sum _ fun q _ => posSemidef_vecMulVec_self_star _
  have hw0 : ∀ F, 0 ≤ w F := fun F => by
    rw [← hw F]
    exact sum_nonneg fun q _ => (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (y F q))).1
  have hdiff : vecMulVec ψ (star ψ) - ∑ F, ρ F =
      (∑ F with Bad F, (w F : ℂ) • vecMulVec ψ (star ψ)) - ∑ F with Bad F, ρ F := by
    have h1 : vecMulVec ψ (star ψ) = ∑ F, (w F : ℂ) • vecMulVec ψ (star ψ) := by
      rw [← sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
    conv_lhs => rw [h1]
    rw [← sum_filter_add_sum_filter_not univ Bad fun F => (w F : ℂ) • vecMulVec ψ (star ψ),
      ← sum_filter_add_sum_filter_not univ Bad ρ,
      sum_congr rfl fun F hF => hρ F (mem_filter.1 hF).2]
    abel
  rw [traceDistance_congr_sub hdiff]
  refine (IndependentNoise.traceDistance_le_re_trace (posSemidef_sum _ fun F _ =>
    (posSemidef_vecMulVec_self_star ψ).smul (Complex.zero_le_real.2 (hw0 F)))
    (posSemidef_sum _ fun F _ => hpos F) ?_).trans (le_of_eq ?_)
  · rw [trace_sum, trace_sum]
    exact sum_congr rfl fun F _ => by rw [trace_smul, htr1, smul_eq_mul, mul_one, htr]
  · rw [trace_sum, Complex.re_sum]
    exact sum_congr rfl fun F _ => by
      rw [trace_smul, htr1, smul_eq_mul, mul_one, Complex.ofReal_re]

variable [NeZero L]

open Classical in
/-- **The bound for the average state**, by the probability of bad sets of pairs. -/
theorem traceDistance_randomSign_le (h2 : 2 ≤ L) {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ)
    (O : PairErrors L) (g : Slot L → Slot L → ℝ) {ψ : (Toric.Edge L → F2) → ℂ}
    (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace) (hψ1 : star ψ ⬝ᵥ ψ = 1) :
    traceDistance (vecMulVec ψ (star ψ)) (randomSignState M ℓ T O g ψ) ≤
      ∑ Φ with PhysicalFails h2 M ℓ Φ, eventPathWeight
        (fun e : Fin T × (Slot L × Slot L) => {(e.1, e.2.1), (e.1, e.2.2)})
        (faultWeight fun e => if stepOf e.2.1 = stepOf e.2.2 then
          Real.sin (g e.2.1 e.2.2) ^ 2 else 0) Φ := by
  set supp : Fin T × (Slot L × Slot L) → Finset (Fin T × Slot L) :=
    fun e => {(e.1, e.2.1), (e.1, e.2.2)}
  set π : Fin T × (Slot L × Slot L) → ℝ := fun e =>
    if stepOf e.2.1 = stepOf e.2.2 then Real.sin (g e.2.1 e.2.2) ^ 2 else 0
  obtain ⟨K, hK⟩ := exists_signExpansion_memory (supp := supp) (π := π) O (g := g)
    (T := T) (i := fun l => l) (j := fun e => e) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ => rfl) fun _ _ h => ite_eq_left h
  rw [image_id', image_id'] at hK
  set A : Finset (Fin T × (Slot L × Slot L)) := univ ×ˢ pairsBefore L 7
  have hA : ∀ e ∉ A, π e = 0 := fun e he => by
    refine ite_eq_right fun h => he (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h, ?_⟩⟩)
    exact Nat.lt_succ_of_le (stepOf_le _)
  let Ψ : (Toric.Edge L → F2) × Unit → ℂ := withBath ψ fun _ => 1
  have hΨ : star Ψ ⬝ᵥ Ψ = 1 := withBath_dotProduct hψ1 (by simp [dotProduct])
  let C : (Fin (T + 1) → Anc L → F2) → Matrix ((Toric.Edge L → F2) × Unit)
    ((Toric.Edge L → F2) × Unit) ℂ := fun rs =>
      onSystem Unit (Pauli.toMatrix (correction M ℓ T (List.ofFn rs)))
  let y : Finset (Fin T × (Slot L × Slot L)) → (Fin (T + 1) → Anc L → F2) × Unit →
      (Toric.Edge L → F2) → ℂ := fun F q x =>
    if F ⊆ A then ((C q.1 * K F q.1) *ᵥ Ψ) (x, q.2) else 0
  -- the average over the signs
  have hstate : randomSignState M ℓ T O g ψ =
      ∑ F, ∑ q, vecMulVec (y F q) (star (y F q)) := by
    have h1 : ∀ (ε : Fin T × (Slot L × Slot L) → Bool) q, (fun x => (periodKraus M ℓ
        (fun t k => signEvolution wirePauli O.label g k fun p => ε (t, p))
        (fun t => signEvolution slotData O.label g 6 fun p => ε (t, p)) q.1 *ᵥ Ψ) (x, q.2)) =
          ∑ F, signs F ε • y F q := by
      intro ε q
      funext x
      have h2 := hK.total ε q.1
      rw [periodKraus, h2, Matrix.mul_sum, sum_mulVec, Finset.sum_apply, Finset.sum_apply,
        ← sum_subset (subset_univ A.powerset) fun F _ hF => by
          have : ¬ F ⊆ A := fun h => hF (mem_powerset.2 h)
          simp only [y, Pi.smul_apply, this, ite_false, smul_zero]]
      refine sum_congr rfl fun F hF => ?_
      simp only [y, Pi.smul_apply, mem_powerset.1 hF, ite_true, C]
      rw [Matrix.mul_smul, smul_mulVec, Pi.smul_apply]
    have h3 : randomSignState M ℓ T O g ψ =
        ((2 : ℂ) ^ Fintype.card (Fin T × (Slot L × Slot L)))⁻¹ •
          ∑ ε : Fin T × (Slot L × Slot L) → Bool, ∑ q, vecMulVec (∑ F, signs F ε • y F q)
            (star (∑ F, signs F ε • y F q)) := by
      unfold randomSignState periodState
      simp only [← h1]
      rfl
    rw [h3, sum_comm, smul_sum, sum_comm (s := univ) (t := univ)
      (f := fun F q => vecMulVec (y F q) (star (y F q)))]
    exact sum_congr rfl fun q _ => average_sign fun F => y F q
  have hw : ∀ F, nsq (y F) = faultWeight π F := by
    intro F
    by_cases hF : F ⊆ A
    · have h1 : y F = fun q x => ((C q.1 * K F q.1) *ᵥ Ψ) (x, q.2) := by
        funext q x; simp only [y, hF, ite_true]
      rw [h1, nsq_slice fun rs => (C rs * K F rs) *ᵥ Ψ, nsq_correction M ℓ fun rs => K F rs,
        hK.norm, hΨ, Complex.one_re, mul_one, ← weight_univ, weight, weight]
      refine prod_subset (subset_univ A) fun e _ he => ?_
      rw [ite_eq_right fun h => he (hF h), hA e he, sub_zero]
    · obtain ⟨e, heF, heA⟩ := not_subset.1 hF
      have h1 : y F = 0 := by funext q x; simp only [y, hF, ite_false]; rfl
      rw [h1, faultWeight, prod_eq_zero heF (hA e heA), zero_mul]
      simp [nsq]
  rw [hstate, sum_eventPathWeight_filter]
  refine traceDistance_le_of_weights hψ1 hw (sum_faultWeight π) fun F hF q => ?_
  by_cases hFA : F ⊆ A
  · obtain ⟨c, hc⟩ := good_span hF hψ (fun _ : Unit => 1) q.1 q.2 (K := K F q.1) (by
      have h1 := hK.mem F q.1
      rwa [inter_univ] at h1)
    exact ⟨c, by rw [← hc]; funext x; simp only [y, hFA, ite_true]; rfl⟩
  · exact ⟨0, by funext x; simp only [y, hFA, ite_false]; simp⟩

omit [NeZero L] in
/-- The probability of the pairs at one location. -/
theorem sum_pair_prob_le {g : Slot L → Slot L → ℝ} {P : ℝ}
    (hsum : ∀ l, ∑ s, (Real.sin (g l s) ^ 2 + Real.sin (g s l) ^ 2) ≤ P) (l : Fin T × Slot L)
    [DecidablePred fun e : Fin T × (Slot L × Slot L) =>
      l ∈ ({(e.1, e.2.1), (e.1, e.2.2)} : Finset (Fin T × Slot L))] :
    ∑ e : Fin T × (Slot L × Slot L) with l ∈ ({(e.1, e.2.1), (e.1, e.2.2)} : Finset _),
      (if stepOf e.2.1 = stepOf e.2.2 then Real.sin (g e.2.1 e.2.2) ^ 2 else 0) ≤ P := by
  classical
  refine le_trans ?_ (hsum l.2)
  rw [sum_filter]
  calc _ ≤ ∑ e : Fin T × (Slot L × Slot L),
        ((if e.1 = l.1 ∧ e.2.1 = l.2 then Real.sin (g e.2.1 e.2.2) ^ 2 else 0) +
          if e.1 = l.1 ∧ e.2.2 = l.2 then Real.sin (g e.2.1 e.2.2) ^ 2 else 0) := by
        refine sum_le_sum fun e _ => ?_
        have h0 : 0 ≤ Real.sin (g e.2.1 e.2.2) ^ 2 := sq_nonneg _
        by_cases h3 : l ∈ ({(e.1, e.2.1), (e.1, e.2.2)} : Finset (Fin T × Slot L))
        · rw [ite_eq_left h3]
          have h4 : (if stepOf e.2.1 = stepOf e.2.2 then Real.sin (g e.2.1 e.2.2) ^ 2 else 0) ≤
              Real.sin (g e.2.1 e.2.2) ^ 2 := by split_ifs <;> linarith
          rcases mem_insert.1 h3 with h5 | h5
          · rw [ite_eq_left (show e.1 = l.1 ∧ e.2.1 = l.2 by rw [h5]; exact ⟨rfl, rfl⟩)]
            split_ifs at h4 ⊢ <;> linarith
          · rw [ite_eq_left (show e.1 = l.1 ∧ e.2.2 = l.2 by
              rw [mem_singleton.1 h5]; exact ⟨rfl, rfl⟩)]
            split_ifs at h4 ⊢ <;> linarith
        · rw [ite_eq_right h3]; split_ifs <;> linarith
    _ = _ := by
        rw [sum_add_distrib, sum_add_distrib]
        congr 1
        · rw [Fintype.sum_prod_type, sum_eq_single_of_mem l.1 (mem_univ _) fun t _ ht =>
            sum_eq_zero fun p _ => ite_eq_right fun h => ht h.1, Fintype.sum_prod_type,
            sum_eq_single_of_mem l.2 (mem_univ _) fun s _ hs =>
              sum_eq_zero fun p _ => ite_eq_right fun h => hs h.2]
          simp
        · rw [Fintype.sum_prod_type, sum_eq_single_of_mem l.1 (mem_univ _) fun t _ ht =>
            sum_eq_zero fun p _ => ite_eq_right fun h => ht h.1, Fintype.sum_prod_type_right,
            sum_eq_single_of_mem l.2 (mem_univ _) fun s _ hs =>
              sum_eq_zero fun p _ => ite_eq_right fun h => hs h.2]
          simp

/-! ### The memory -/

/-- **A translation-invariant local memory for the toric code with interactions of random sign.**
For every `L ≥ 5000` there is one machine without positions and without a clock, with at most
`2 (log₂ L)²` bits for every site and latency at most `L`, such that the following holds for every
number `T` of rounds. In each of the seven noise periods of a round the qubits evolve for the time
`1` with `∑ s s', ε s s' g s s' O s s'`, where the `O s s'` are products of Pauli operators at the
locations `s` and `s'` of the period, which commute with each other. If the sum of `sin² (g s s')`
over all terms at one location is at most `exp(-2A)`, `A ≥ 828`, the state decoded by two copies of
the machine, averaged over independent uniform signs `ε s s' = ±1` for all periods and pairs, has
trace distance at most `2 (T+1) L² exp(-A L^(1/7) / 63)` to the encoded pure state `ψ`. The other
operations are ideal and instantaneous.

The bound is for the average state, not for typical signs. Signs that are fixed over time are not
covered. -/
theorem random_sign_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 828 ≤ A → ∀ (O : PairErrors L) (g : Slot L → Slot L → ℝ),
        (∀ l, ∑ s, (Real.sin (g l s) ^ 2 + Real.sin (g s l) ^ 2) ≤ Real.exp (-(2 * A))) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (randomSignState M ℓ T O g ψ) ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63))) := by
  classical
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := physical_invariant_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA O g hsum ψ hψ hψ1 => ?_⟩
  refine (traceDistance_randomSign_le _ M ℓ T O g hψ hψ1).trans ?_
  have hρ : Real.exp (-(2 * A)) ≤ Real.exp (-A) ^ 2 := by
    rw [← Real.exp_natCast_mul]; exact le_of_eq (by congr 1; push_cast; ring)
  have hw : IsLocalStochastic (faultWeight fun e : Fin T × (Slot L × Slot L) =>
      if stepOf e.2.1 = stepOf e.2.2 then Real.sin (g e.2.1 e.2.2) ^ 2 else 0) _ :=
    isLocalStochastic_faultWeight (fun e => by split_ifs <;> positivity)
      fun e => by split_ifs <;> [exact Real.sin_sq_le_one _; exact zero_le_one]
  have hw' := hw.pathWeight (fun e => {(e.1, e.2.1), (e.1, e.2.2)}) two_pos
    (fun _ => card_le_two) (Real.exp_nonneg _) (fun l => sum_pair_prob_le hsum l)
    (Real.exp_nonneg (-A)) (Real.exp_le_one_iff.2 (by linarith)) hρ
  exact le_trans (le_of_eq (sum_congr (by congr) fun _ _ => rfl)) (h3 T A hA _ hw')

/-- **Long-range interactions of random sign.** The strengths are at most a power
`lam (1 + d(s, s'))^(-α)` of the distance on the torus. The memory works on average over the signs
for every `α > 1`, if `512 lam² Z(2α) ≤ exp(-2A)`, `A ≥ 828`, where `Z(2α) = ∑ r ≥ 0, (r + 1)^(1 -
2α)` does not depend on `L`. For couplings that an adversary chooses, with an environment of one
qubit, `α > 2` is necessary (`power_law_no_memory`).

The average noise has errors of pairs with probabilities of about `lam² (1 + d)^(-2α)`, and `α > 1`
is the condition that they are summable. The bound is for the average state, not for typical signs.
Signs that are fixed over time are not covered. -/
theorem random_sign_power_law_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 828 ≤ A → ∀ α lam : ℝ, 1 < α →
        512 * lam ^ 2 * shellSum (2 * α) ≤ Real.exp (-(2 * A)) →
        ∀ (O : PairErrors L) (g : Slot L → Slot L → ℝ),
        (∀ s s', |g s s'| ≤ lam * (1 + (siteDist s s' : ℝ)) ^ (-α)) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (randomSignState M ℓ T O g ψ) ≤
            2 * ((T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 63))) := by
  obtain ⟨B, hB, M, ℓ, h1, h2, h3⟩ := random_sign_memory hL
  refine ⟨B, hB, M, ℓ, h1, h2, fun T A hA α lam hα hlam O g hg => h3 T A hA O g fun l => ?_⟩
  have hsin : ∀ s s', Real.sin (g s s') ^ 2 ≤
      lam ^ 2 * (1 + (siteDist s s' : ℝ)) ^ (-(2 * α)) := fun s s' => by
    have h4 : (lam * (1 + (siteDist s s' : ℝ)) ^ (-α)) ^ 2 =
        lam ^ 2 * (1 + (siteDist s s' : ℝ)) ^ (-(2 * α)) := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + (siteDist s s' : ℝ)) ^ (-α)),
        ← Real.rpow_mul (by positivity)]
      congr 2; push_cast; ring
    rw [← h4, ← sq_abs (Real.sin _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans (hg s s')) 2
  exact (sum_le_sum fun s _ => add_le_add (hsin l s) (hsin s l)).trans
    ((sum_pair_powerLaw_le (by linarith) (sq_nonneg lam) l).trans hlam)

end LocalDecoder.Sweep.Circuit
