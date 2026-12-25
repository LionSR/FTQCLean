/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Timed
import FTQCLean.FT.AlgorithmicFT.CleanLaw

/-!
# Outputs that are random without noise, and the parities that are reliable

A transversal Clifford circuit that starts in `|0̄⟩` and `|+̄⟩` has outputs that are random even
without noise. An error that only flips such a random output does no harm: the law of all outputs is
the same with and without the flip. So the decoder fails only if the residual error flips a
*reliable* parity of the outputs, a parity that has a definite value without noise.

This is the starting point of algorithmic fault tolerance (Zhou et al., `2406.17653v2`), where the
initial syndromes of `|+̄⟩` in the `Z`-checks are random and no decoder can fix them. The paper
follows these random signs with frame variables. Here they do not appear: the noiseless law is a
Fourier sum over the reliable parities, so it is invariant under every flip that no reliable parity
sees.

## Main statements

* `FlatCircuit.cleanDetObsProb_add`: the noiseless law is invariant under a flip `v` of the
  observables if `v` is orthogonal to every parity whose operator has a nonzero expectation in the
  input state.
* `FlatCircuit.dotProduct_eq_zero_of_cleanDetObsProb_ne_zero`: a parity whose operator fixes the
  input state is `0` with certainty.
* `ComposableFT.tvDist_mixedDecodedOutLaw_le_reliable`: the distance of the decoded law from the
  noiseless law is at most the probability that the residual error flips a reliable parity.
* `IsProbDist.eq_uniform_of_invariant`: the noiseless law is uniform on the outputs whose reliable
  parities are `0`.
* `QuantumCircuit.eq_of_trace_mul_productKet_ne_zero`: a Pauli operator with a nonzero expectation
  in a product of the states `|0⟩` and `|+⟩` acts by `X` only on qubits in `|+⟩` and by `Z` only on
  qubits in `|0⟩`.
-/

open Matrix Finset FTQCLean.Semantics QuantumCircuit

namespace FlatCircuit

section Law

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- The sum of two commuting parities is a commuting parity. -/
theorem IsCommutingCheck.add {c : FlatCircuit Q} {v w : Fin (numMeas c) → F2}
    (hv : IsCommutingCheck c v) (hw : IsCommutingCheck c w) : IsCommutingCheck c (v + w) := by
  induction c with
  | nil => trivial
  | cons i c ih =>
    cases i with
    | gate g => exact ih hv hw
    | mpp P =>
      refine ⟨?_, ih hv.2 hw.2⟩
      have h : (fun m : Fin (numMeas c) => (v + w) m.succ) =
          (fun m : Fin (numMeas c) => v m.succ) + fun m : Fin (numMeas c) => w m.succ := rfl
      rw [h, backPropSymp_add, map_add, LinearMap.add_apply, hv.1, hw.1, add_zero]

/-- **The noiseless law as a Fourier sum** over all parities of detectors and observables. -/
theorem cleanDetObsProb_eq_sum {c : FlatCircuit Q} (hc : MeasHermitian c)
    (δ : DetectorData c D O) {ρ : Matrix (Q → F2) (Q → F2) ℂ}
    (hcomm : ∀ s : D ⊕ O → F2, IsCommutingCheck c (s ᵥ* Matrix.fromRows δ.det δ.obs))
    (x : (D → F2) × (O → F2)) :
    cleanDetObsProb c δ ρ x = (((2 : ℂ) ^ Fintype.card (D ⊕ O))⁻¹ * ∑ s : D ⊕ O → F2,
      (-1 : ℂ) ^ (s ⬝ᵥ Sum.elim x.1 x.2).val *
        (Pauli.toMatrix (backPropPauli c (s ᵥ* Matrix.fromRows δ.det δ.obs)) * ρ).trace).re := by
  let δ' : DetectorData c Empty (D ⊕ O) :=
    { det := fun d => d.elim, obs := Matrix.fromRows δ.det δ.obs }
  have h := sum_cleanDetObsProb_eq c hc δ' hcomm ρ (Sum.elim x.1 x.2)
  rw [Fintype.sum_unique] at h
  rw [← h]
  unfold cleanDetObsProb Circuit.outcomeProb
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
  obtain ⟨d, o⟩ := x
  simp only [cleanDetObsReadout, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨Subsingleton.elim _ _, ?_⟩
    funext i
    rcases i with i | i <;> rfl
  · rintro ⟨-, h⟩
    exact ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩

/-- **The noiseless law does not see a flip `v` of the observables** that is orthogonal to every
parity whose operator has a nonzero expectation in the input state. -/
theorem cleanDetObsProb_add {c : FlatCircuit Q} (hc : MeasHermitian c)
    (δ : DetectorData c D O) {ρ : Matrix (Q → F2) (Q → F2) ℂ}
    (hcomm : ∀ s : D ⊕ O → F2, IsCommutingCheck c (s ᵥ* Matrix.fromRows δ.det δ.obs))
    {v : O → F2}
    (hv : ∀ s : D ⊕ O → F2,
      (Pauli.toMatrix (backPropPauli c (s ᵥ* Matrix.fromRows δ.det δ.obs)) * ρ).trace ≠ 0 →
        (fun o => s (.inr o)) ⬝ᵥ v = 0) (d : D → F2) (o : O → F2) :
    cleanDetObsProb c δ ρ (d, o + v) = cleanDetObsProb c δ ρ (d, o) := by
  rw [cleanDetObsProb_eq_sum hc δ hcomm, cleanDetObsProb_eq_sum hc δ hcomm]
  congr 2
  refine sum_congr rfl fun s _ => ?_
  by_cases h : (Pauli.toMatrix (backPropPauli c (s ᵥ* Matrix.fromRows δ.det δ.obs)) * ρ).trace = 0
  · rw [h, mul_zero, mul_zero]
  · have h1 := hv s h
    have h2 : s ⬝ᵥ Sum.elim d (o + v) = s ⬝ᵥ Sum.elim d o := by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
        mul_add, sum_add_distrib] at h1 ⊢
      rw [h1, add_zero]
    simp only [h2]

/-- **A parity with a definite value.** If the parity `s` of detectors and observables is a
commuting check whose operator has expectation `1` in the input state, every outcome of nonzero
probability has parity `0`. -/
theorem dotProduct_eq_zero_of_cleanDetObsProb_ne_zero {c : FlatCircuit Q} (hc : MeasHermitian c)
    (δ : DetectorData c D O) {ψ : (Q → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (s : D ⊕ O → F2)
    (hcomm : IsCommutingCheck c (s ᵥ* Matrix.fromRows δ.det δ.obs))
    (htr : (Pauli.toMatrix (backPropPauli c (s ᵥ* Matrix.fromRows δ.det δ.obs)) *
      vecMulVec ψ (star ψ)).trace = 1) {x : (D → F2) × (O → F2)}
    (hx : cleanDetObsProb c δ (vecMulVec ψ (star ψ)) x ≠ 0) :
    s ⬝ᵥ Sum.elim x.1 x.2 = 0 := by
  set t := s ᵥ* Matrix.fromRows δ.det δ.obs with ht
  let δ' : DetectorData c Empty Unit := { det := fun d => d.elim, obs := fun _ => t }
  have hrow : ∀ a : Empty ⊕ Unit → F2, a ᵥ* Matrix.fromRows δ'.det δ'.obs = a (.inr ()) • t := by
    intro a
    funext m
    change ∑ i, a i * Matrix.fromRows δ'.det δ'.obs i m = a (.inr ()) * t m
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Fintype.sum_unique]
    rfl
  have h4 : ∀ c : FlatCircuit Q, backPropPauli c (0 : Fin (numMeas c) → F2) = 1 := by
    intro c
    induction c with
    | nil => rfl
    | cons i c ih =>
      cases i with
      | gate g => exact (congrArg _ ih).trans (map_one _)
      | mpp P => exact (congrArg₂ _ (ite_eq_right zero_ne_one) ih).trans (one_mul 1)
  have h0 : ∀ a : F2, IsCommutingCheck c (a • t) ∧
      (Pauli.toMatrix (backPropPauli c (a • t)) * vecMulVec ψ (star ψ)).trace = 1 := by
    intro a
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · have h1 := hcomm.add hcomm
      rw [F2.vec_add_self] at h1
      rw [zero_smul]
      refine ⟨h1, ?_⟩
      rw [h4, map_one, one_mul, trace_vecMulVec, dotProduct_comm, hψ]
    · rw [one_smul]
      exact ⟨hcomm, htr⟩
  have h1 := cleanDetObsProb_eq_ite hc δ' (fun a => by rw [hrow]; exact (h0 _).1)
    (fun a => by rw [hrow]; exact (h0 _).2)
    (default, fun _ => s ⬝ᵥ Sum.elim x.1 x.2)
  by_contra hne
  rw [ite_eq_right fun h => hne (congrFun (congrArg Prod.snd h) ())] at h1
  refine hx (le_antisymm ?_ ((ComposableFT.isProbDist_cleanDetObsProb c hc δ hψ).nonneg x))
  rw [← h1]
  unfold cleanDetObsProb Circuit.outcomeProb
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    subst hp
    refine Prod.ext (Subsingleton.elim _ _) (funext fun _ => ?_)
    change t ⬝ᵥ _ = _
    rw [ht, ← dotProduct_mulVec]
    congr 1
    funext i
    rcases i with i | i <;> rfl
  · rw [Circuit.prob_vecMulVec]
    exact sum_nonneg fun _ _ => sq_nonneg _

end Law

end FlatCircuit

/-- **A probability distribution on bit strings that is invariant under a linear space and supported
on it is uniform.** -/
theorem IsProbDist.eq_uniform_of_invariant {O R : Type*} [Fintype O] [DecidableEq O] [Finite R]
    {π : (O → F2) → ℝ} (hπ : IsProbDist π) (A : Matrix R O F2)
    [DecidablePred fun o : O → F2 => A *ᵥ o = 0]
    (hinv : ∀ v, A *ᵥ v = 0 → ∀ o, π (o + v) = π o) (hsupp : ∀ o, A *ᵥ o ≠ 0 → π o = 0)
    (o : O → F2) :
    π o = if A *ᵥ o = 0 then ((#{o : O → F2 | A *ᵥ o = 0} : ℝ))⁻¹ else 0 := by
  have h : ∀ o, π o = if A *ᵥ o = 0 then π 0 else 0 := by
    intro o
    split_ifs with ho
    · rw [← hinv o ho 0, zero_add]
    · exact hsupp o ho
  have h1 := hπ.sum_eq_one
  rw [sum_congr rfl fun o _ => h o, ← sum_filter, sum_const, nsmul_eq_mul] at h1
  rw [h o, eq_inv_of_mul_eq_one_right h1]

namespace ComposableFT

variable {Q D O R : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O] [Fintype R] [DecidableEq R]

/-- The problem of a decoder that has to protect only the parities `A` of the observables. It has
the same checks, so a decoder for all observables is a decoder for this problem. -/
def _root_.DistProblem.mapObs {ι : Type*} [Fintype ι] (P : DistProblem D O ι) (A : Matrix R O F2) :
    DistProblem D R ι where
  H := P.H
  L := A * P.L

/-- A decoder for all observables, seen as a decoder that has to protect the parities `A`. -/
def _root_.Decoder.mapObs {ι : Type*} [Fintype ι] {P : DistProblem D O ι} (dec : Decoder P)
    (A : Matrix R O F2) : Decoder (P.mapObs A) where
  decode := dec.decode

/-- **The output law of a decoded circuit with random outputs.** Let the noiseless law of the
observables be invariant under every flip that changes none of the parities `A`. Then the decoded
law is within the probability of a residual flip of such a parity of the noiseless law. -/
theorem tvDist_mixedDecodedOutLaw_le_reliable (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsConsistent)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLawAt c δ ρ d₀)) (A : Matrix R O F2)
    (hinv : ∀ v, A *ᵥ v = 0 → ∀ o, cleanObsLawAt c δ ρ d₀ (o + v) = cleanObsLawAt c δ ρ d₀ o)
    {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (cleanObsLawAt c δ ρ d₀)) ≤
      failProb (dec.mapObs A) w := by
  refine tvDist_mixture_le_pred hw0 hw1
    (fun E => isProbDist_decodedOutLaw_random c δ Λ dec ρ d₀ hz hπ (F2.indicator E))
    (isProbDist_liftIdeal hπ) _ fun E hE => ?_
  set f := F2.indicator E
  have hres : A *ᵥ ((dem c δ Λ).L *ᵥ (f + dec.decode ((dem c δ Λ).H *ᵥ f))) = 0 := by
    rw [mulVec_mulVec]
    exact not_not.1 hE
  set r := (dem c δ Λ).L *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f)
  rw [mulVec_add] at hres
  funext y
  have hs : (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ = (dem c δ Λ).H *ᵥ f := by
    rw [add_comm d₀, add_assoc, F2.vec_add_self, add_zero]
  have hdecode : ∀ o, decodeDetObs (dem c δ Λ) dec d₀ (d₀ + (dem c δ Λ).H *ᵥ f, o) =
      some (o + r) := by
    intro o
    change (if (dem c δ Λ).H *ᵥ dec.decode ((d₀ + (dem c δ Λ).H *ᵥ f) + d₀) =
        (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ then
        some (o + (dem c δ Λ).L *ᵥ dec.decode ((d₀ + (dem c δ Λ).H *ᵥ f) + d₀))
      else none) = _
    rw [hs, hdec f, ite_eq_left rfl]
  rw [decodedOutLaw_eq_of_detDet c δ Λ dec ρ d₀ hz]
  simp only [hdecode]
  have h2 : ∀ o, cleanObsLawAt c δ ρ d₀ (o + (dem c δ Λ).L *ᵥ f) =
      cleanObsLawAt c δ ρ d₀ (o + r) := by
    intro o
    rw [← hinv _ hres (o + r), add_comm ((dem c δ Λ).L *ᵥ f) r, ← add_assoc, add_assoc o r r,
      F2.vec_add_self, add_zero]
  simp only [h2]
  rw [Fintype.sum_equiv (Equiv.addRight r)
    (fun o => cleanObsLawAt c δ ρ d₀ (o + r) * if some (o + r) = y then 1 else 0)
    (fun o => cleanObsLawAt c δ ρ d₀ o * if some o = y then 1 else 0) fun _ => rfl]
  cases y with
  | none => simp [liftIdeal]
  | some o => simp [liftIdeal]

end ComposableFT

namespace QuantumCircuit

/-- **A Pauli operator with a nonzero expectation in a product of the states `|0⟩` and `|+⟩`** acts
by `X` only on qubits in `|+⟩` and by `Z` only on qubits in `|0⟩`. -/
theorem eq_of_trace_mul_productKet_ne_zero {Q : Type} [Fintype Q] [DecidableEq Q]
    {b : Q → CheckBasis} {P : Pauli Q}
    (h : (Pauli.toMatrix P * vecMulVec (productKet b) (star (productKet b))).trace ≠ 0) (q : Q) :
    (P.x q ≠ 0 → b q = .X) ∧ (P.z q ≠ 0 → b q = .Z) := by
  set S : Pauli Q := Pauli.framed b (Pi.single q 1) with hS
  have hS1 : Pauli.toMatrix S *ᵥ productKet b = productKet b :=
    toMatrix_framed_mulVec_productKet fun _ _ => rfl
  have hform : Symp.form P.toSymp S.toSymp = (b q).flips (P.x q, P.z q) := by
    rw [hS, Pauli.form_toSymp_framed, sum_eq_single q (fun i _ hi => by simp [hi]) (by simp),
      Pi.single_eq_same, mul_one]
  have hherm : S.IsHermitian := by
    have : S = (b q).op q := by
      ext i
      iterate 2
        by_cases hi : i = q
        · subst hi
          cases hb : b i <;> simp [hS, Pauli.framed, CheckBasis.op, GenPauli.X, GenPauli.Z,
            GenPauli.ofX, GenPauli.ofZ, hb]
        · cases hb : b q <;> simp [hS, Pauli.framed, CheckBasis.op, GenPauli.X, GenPauli.Z,
            GenPauli.ofX, GenPauli.ofZ, hi]
      cases hb : b q <;> simp [hS, Pauli.framed, CheckBasis.op, GenPauli.X, GenPauli.Z,
        GenPauli.ofX, GenPauli.ofZ]
    rw [this]
    exact CheckBasis.isHermitian_op _ _
  have h0 : Symp.form P.toSymp S.toSymp = 0 := by
    by_contra h1
    have h1 : Symp.form P.toSymp S.toSymp = 1 := (F2.eq_zero_or_eq_one _).resolve_left h1
    have hanti := Pauli.toMatrix_mul_eq_neg_iff.2 h1
    refine h ?_
    have hleft : star (productKet b) ᵥ* Pauli.toMatrix S = star (productKet b) := by
      conv_rhs => rw [← hS1, star_mulVec, (Pauli.isHermitian_toMatrix_iff.2 hherm).eq]
    have h2 : star (productKet b) ⬝ᵥ (Pauli.toMatrix P *ᵥ productKet b) =
        -(star (productKet b) ⬝ᵥ (Pauli.toMatrix P *ᵥ productKet b)) := by
      nth_rewrite 2 [← hS1]
      rw [mulVec_mulVec, hanti, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
        hleft]
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact self_eq_neg.1 h2
  rw [hform] at h0
  cases hb : b q <;> simp_all [CheckBasis.flips]

end QuantumCircuit
