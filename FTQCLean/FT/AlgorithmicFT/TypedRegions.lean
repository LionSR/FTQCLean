/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.ReliableLaw

/-!
# The noiseless law of a circuit with regions of type `X` and of type `Z`

In a circuit of `CNOT` gates and of preparations and measurements in the bases `X` and `Z`, every
parity of outcomes in the basis `t` is the measurement of a product of operators of type `t` on the
input. This file computes the joint law of all outcomes from these regions, when the input is a
product of the states `|0⟩` and `|+⟩`. A parity is **reliable** if its outcomes all have the same
type `t` and its region at the start lies on qubits that are prepared in the basis `t`. Reliable
parities are `0` with certainty, and the outcomes are uniform apart from that.

This is the structure of the logical outputs in Zhou et al. (`2406.17653v2`), Methods.

## Main definitions

* `TimedCircuit.IsReliable`: a parity of observables is reliable.
* `TimedCircuit.reliableParities`: the matrix of all reliable parities.

## Main statements

* `TimedCircuit.cleanDetObsProb_eq_zero_of_typed`: detectors whose regions fix the input are `0`.
* `TimedCircuit.cleanObsLaw_add_of_typed`: a flip that changes no reliable parity does not change
  the law of the observables.
* `TimedCircuit.cleanObsLaw_eq_of_typed`: the observables are uniform on the space where all
  reliable parities are `0`.
-/

open Matrix Finset FlatCircuit QuantumCircuit ComposableFT

theorem FlatCircuit.parityMask_add {ι : Type} [Fintype ι] (u v : ι → F2) (c : FlatCircuit ι) :
    parityMask (u + v) c = parityMask u c + parityMask v c :=
  funext fun _ => add_dotProduct _ _ _

namespace TimedCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : TimedCircuit ι}

omit [Fintype ι] in
theorem isRegion_zero (t : CheckBasis) : C.IsRegion (fun _ _ => t) 0 0 where
  last := rfl
  pull n _ op _ := by cases op <;> simp [TimedOp.Pull]
  stay _ _ _ _ := ⟨rfl, rfl⟩

/-- The operator of a parity at the start of the circuit. -/
theorem IsRegion.hasRegion_flat {φ : ℕ → ι → CheckBasis} {u : ι → F2} {R : ℕ → ι → F2}
    (h : C.IsRegion φ u R) : HasRegion u C.flat (φ 0) (R 0) :=
  h.hasRegion_tail (Nat.zero_le _)

section Typed

variable {I : Type} [Fintype I] {σ : I → CheckBasis} {U : I → ι → F2} {R : I → ℕ → ι → F2}

omit [Fintype ι] in
/-- The regions of one type can be added. -/
theorem isRegion_sum_type (hR : ∀ i, C.IsRegion (fun _ _ => σ i) (U i) (R i)) (s : I → F2)
    (t : CheckBasis) : C.IsRegion (fun _ _ => t) (∑ i with σ i = t, s i • U i)
      (fun n => ∑ i with σ i = t, s i • R i n) := by
  rcases isEmpty_or_nonempty I with h | h
  · simpa using! isRegion_zero (C := C) t
  have h1 := IsRegion.sum_smul (C := C) (φ := fun _ _ => t) s
    (u := fun i => if σ i = t then U i else 0) (R := fun i => if σ i = t then R i else 0)
    fun i => by
      by_cases hi : σ i = t
      · simpa only [hi, ite_true] using hi ▸ hR i
      · simpa only [hi, ite_false] using isRegion_zero (C := C) t
  convert h1 using 1
  · rw [sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  · funext n
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem sum_eq_sum_type (s : I → F2) (V : I → ι → F2) :
    ∑ i, s i • V i = ∑ i with σ i = .X, s i • V i + ∑ i with σ i = .Z, s i • V i := by
  rw [← sum_filter_add_sum_filter_not univ (fun i => σ i = .X)]
  congr 2
  ext i
  cases h : σ i <;> simp [h]

theorem isCommutingCheck_of_typed (hR : ∀ i, C.IsRegion (fun _ _ => σ i) (U i) (R i))
    (s : I → F2) : IsCommutingCheck C.flat (parityMask (∑ i, s i • U i) C.flat) := by
  rw [sum_eq_sum_type (σ := σ), parityMask_add]
  exact (isRegion_sum_type hR s .X).hasRegion_flat.comm.add
    (isRegion_sum_type hR s .Z).hasRegion_flat.comm

/-- **A parity with a nonzero expectation** in the product state of the bases `b` has its region of
type `t` at the start on qubits prepared in the basis `t`. -/
theorem eq_of_trace_ne_zero_of_typed (hR : ∀ i, C.IsRegion (fun _ _ => σ i) (U i) (R i))
    {b : ι → CheckBasis} {s : I → F2}
    (h : (Pauli.toMatrix (backPropPauli C.flat (parityMask (∑ i, s i • U i) C.flat)) *
      vecMulVec (productKet b) (star (productKet b))).trace ≠ 0) (t : CheckBasis) {q : ι}
    (hq : (∑ i with σ i = t, s i • R i 0) q ≠ 0) : b q = t := by
  have hX := (isRegion_sum_type hR s .X).hasRegion_flat.backProp
  have hZ := (isRegion_sum_type hR s .Z).hasRegion_flat.backProp
  have h1 := eq_of_trace_mul_productKet_ne_zero h q
  have h2 : (backPropPauli C.flat (parityMask (∑ i, s i • U i) C.flat)).toSymp =
      (Pauli.framed (fun _ => .X) (∑ i with σ i = .X, s i • R i 0)).toSymp +
        (Pauli.framed (fun _ => .Z) (∑ i with σ i = .Z, s i • R i 0)).toSymp := by
    rw [sum_eq_sum_type (σ := σ), parityMask_add, toSymp_backPropPauli, backPropSymp_add,
      ← toSymp_backPropPauli, ← toSymp_backPropPauli, hX, hZ]
  have hx := congrFun (congrArg Symp.x h2) q
  have hz := congrFun (congrArg Symp.z h2) q
  simp only [GenPauli.toSymp, Symp.x_mk, Symp.z_mk, map_add, Pi.add_apply,
    Pauli.framed, reduceCtorEq, ite_true, ite_false, add_zero, zero_add] at hx hz
  cases t with
  | X => exact h1.1 (hx ▸ hq)
  | Z => exact h1.2 (hz ▸ hq)

/-- A parity of outcomes of type `t` whose region at the start lies on qubits prepared in the basis
`t` fixes the input. -/
theorem trace_eq_one_of_typed (hR : ∀ i, C.IsRegion (fun _ _ => σ i) (U i) (R i))
    {b : ι → CheckBasis} {s : I → F2} {t : CheckBasis} (hs : ∀ i, s i ≠ 0 → σ i = t)
    (hb : ∀ q, (∑ i, s i • R i 0) q ≠ 0 → b q = t) :
    (Pauli.toMatrix (backPropPauli C.flat (parityMask (∑ i, s i • U i) C.flat)) *
      vecMulVec (productKet b) (star (productKet b))).trace = 1 := by
  have hf : ∀ V : I → ι → F2, ∑ i with σ i = t, s i • V i = ∑ i, s i • V i := fun V =>
    sum_filter_of_ne fun i _ hi => hs i fun h => hi (by rw [h, zero_smul])
  have h := (isRegion_sum_type hR s t).hasRegion_flat
  rw [hf U] at h
  rw [h.backProp]
  refine trace_framed_mul_productKet fun q hq => (hb q ?_).symm
  rwa [← hf]

end Typed

section Law

variable {D O : Type} [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]

/-- A parity `a` of observables with the types `σ` and the regions `R` is **reliable** of type `t`
for the input bases `b`: its observables have the type `t`, and its region at the start lies on
qubits prepared in the basis `t`. -/
def IsReliable (σ : O → CheckBasis) (R : O → ℕ → ι → F2) (b : ι → CheckBasis) (t : CheckBasis)
    (a : O → F2) : Prop :=
  (∀ o, a o ≠ 0 → σ o = t) ∧ ∀ q, (∑ o, a o • R o 0) q ≠ 0 → b q = t

open Classical in
/-- The matrix of all reliable parities: the row `(t, a)` is `a` if the parity `a` is reliable of
type `t`, and `0` if it is not. -/
noncomputable def reliableParities (σ : O → CheckBasis) (R : O → ℕ → ι → F2)
    (b : ι → CheckBasis) : Matrix (CheckBasis × (O → F2)) O F2 :=
  fun p => if IsReliable σ R b p.1 p.2 then p.2 else 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq O] in
theorem reliableParities_mulVec_eq_zero_iff {σ : O → CheckBasis} {R : O → ℕ → ι → F2}
    {b : ι → CheckBasis} {v : O → F2} :
    reliableParities σ R b *ᵥ v = 0 ↔ ∀ t a, IsReliable σ R b t a → a ⬝ᵥ v = 0 := by
  constructor
  · intro h t a ha
    have := congrFun h (t, a)
    simpa only [mulVec, reliableParities, ha, ite_true, Pi.zero_apply] using this
  · intro h
    funext ⟨t, a⟩
    by_cases ha : IsReliable σ R b t a
    · simpa only [mulVec, reliableParities, ha, ite_true, Pi.zero_apply] using h t a ha
    · simp [mulVec, reliableParities, ha]

variable {δ : DetectorData C.flat D O} {σd : D → CheckBasis} {σo : O → CheckBasis}
  {Ud : D → ι → F2} {Uo : O → ι → F2} {Rd : D → ℕ → ι → F2} {Ro : O → ℕ → ι → F2}
  {b : ι → CheckBasis}

omit [DecidableEq D] [DecidableEq O] in
theorem vecMul_fromRows_eq_parityMask (hd : ∀ d, δ.det d = parityMask (Ud d) C.flat)
    (ho : ∀ o, δ.obs o = parityMask (Uo o) C.flat) (s : D ⊕ O → F2) :
    s ᵥ* Matrix.fromRows δ.det δ.obs = parityMask (∑ i, s i • Sum.elim Ud Uo i) C.flat := by
  funext m
  have hrow : ∀ i, Matrix.fromRows δ.det δ.obs i m = parityMask (Sum.elim Ud Uo i) C.flat m := by
    rintro (d | o)
    · exact congrFun (hd d) m
    · exact congrFun (ho o) m
  simp only [vecMul, dotProduct, hrow]
  simp only [parityMask, sum_dotProduct, smul_dotProduct, smul_eq_mul]

omit [Fintype ι] [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O] in
/-- The regions of all detectors and observables. -/
theorem isRegion_elim (hRd : ∀ d, C.IsRegion (fun _ _ => σd d) (Ud d) (Rd d))
    (hRo : ∀ o, C.IsRegion (fun _ _ => σo o) (Uo o) (Ro o)) (i : D ⊕ O) :
    C.IsRegion (fun _ _ => Sum.elim σd σo i) (Sum.elim Ud Uo i) (Sum.elim Rd Ro i) := by
  rcases i with d | o
  · exact hRd d
  · exact hRo o

/-- **Detectors are `0` without noise** if their regions at the start fix the input. -/
theorem cleanDetObsProb_eq_zero_of_typed (hd : ∀ d, δ.det d = parityMask (Ud d) C.flat)
    (ho : ∀ o, δ.obs o = parityMask (Uo o) C.flat)
    (hRd : ∀ d, C.IsRegion (fun _ _ => σd d) (Ud d) (Rd d))
    (hRo : ∀ o, C.IsRegion (fun _ _ => σo o) (Uo o) (Ro o))
    (hbd : ∀ d q, Rd d 0 q ≠ 0 → b q = σd d) (d : D → F2) (o : O → F2) (hne : d ≠ 0) :
    cleanDetObsProb C.flat δ (vecMulVec (productKet b) (star (productKet b))) (d, o) = 0 := by
  by_contra hx
  refine hne (funext fun d₁ => ?_)
  have hsum : ∀ V : D ⊕ O → ι → F2,
      ∑ i, (Pi.single (Sum.inl d₁) 1 : D ⊕ O → F2) i • V i = V (.inl d₁) := fun V => by
    rw [sum_eq_single (Sum.inl d₁) (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul])
      (by simp), Pi.single_eq_same, one_smul]
  have h := dotProduct_eq_zero_of_cleanDetObsProb_ne_zero C.measHermitian_flat δ
    (star_productKet_dotProduct b) (Pi.single (.inl d₁) 1) ?_ ?_ hx
  · simpa using h
  · rw [vecMul_fromRows_eq_parityMask hd ho]
    exact isCommutingCheck_of_typed (isRegion_elim hRd hRo) _
  · rw [vecMul_fromRows_eq_parityMask hd ho]
    refine trace_eq_one_of_typed (isRegion_elim hRd hRo) (t := σd d₁) (fun i hi => ?_)
      fun q hq => ?_
    · obtain rfl : i = .inl d₁ := by
        by_contra h
        exact hi (Pi.single_eq_of_ne h _)
      rfl
    · rw [hsum fun i => Sum.elim Rd Ro i 0] at hq
      exact hbd d₁ q hq

/-- **A reliable parity is `0` without noise.** -/
theorem cleanDetObsProb_eq_zero_of_not_reliable
    (hd : ∀ d, δ.det d = parityMask (Ud d) C.flat) (ho : ∀ o, δ.obs o = parityMask (Uo o) C.flat)
    (hRd : ∀ d, C.IsRegion (fun _ _ => σd d) (Ud d) (Rd d))
    (hRo : ∀ o, C.IsRegion (fun _ _ => σo o) (Uo o) (Ro o)) (d : D → F2) (o : O → F2)
    (hne : reliableParities σo Ro b *ᵥ o ≠ 0) :
    cleanDetObsProb C.flat δ (vecMulVec (productKet b) (star (productKet b))) (d, o) = 0 := by
  by_contra hx
  refine hne (reliableParities_mulVec_eq_zero_iff.2 fun t a ha => ?_)
  have hsum : ∀ V : D ⊕ O → ι → F2,
      ∑ i, (Sum.elim 0 a : D ⊕ O → F2) i • V i = ∑ o, a o • V (.inr o) := fun V => by
    simp [Fintype.sum_sum_type]
  have h := dotProduct_eq_zero_of_cleanDetObsProb_ne_zero C.measHermitian_flat δ
    (star_productKet_dotProduct b) (Sum.elim 0 a) ?_ ?_ hx
  · simpa [dotProduct, Fintype.sum_sum_type] using h
  · rw [vecMul_fromRows_eq_parityMask hd ho]
    exact isCommutingCheck_of_typed (isRegion_elim hRd hRo) _
  · rw [vecMul_fromRows_eq_parityMask hd ho]
    refine trace_eq_one_of_typed (isRegion_elim hRd hRo) (t := t) (fun i hi => ?_) fun q hq => ?_
    · rcases i with i | i
      · exact absurd rfl hi
      · exact ha.1 i hi
    · rw [hsum fun i => Sum.elim Rd Ro i 0] at hq
      exact ha.2 q hq

/-- **Flips that change no reliable parity do not change the noiseless law.** -/
theorem cleanObsLaw_add_of_typed (hd : ∀ d, δ.det d = parityMask (Ud d) C.flat)
    (ho : ∀ o, δ.obs o = parityMask (Uo o) C.flat)
    (hRd : ∀ d, C.IsRegion (fun _ _ => σd d) (Ud d) (Rd d))
    (hRo : ∀ o, C.IsRegion (fun _ _ => σo o) (Uo o) (Ro o))
    (hbd : ∀ d q, Rd d 0 q ≠ 0 → b q = σd d) (v : O → F2)
    (hv : reliableParities σo Ro b *ᵥ v = 0) (o : O → F2) :
    cleanObsLawAt C.flat δ (vecMulVec (productKet b) (star (productKet b))) 0 (o + v) =
      cleanObsLawAt C.flat δ (vecMulVec (productKet b) (star (productKet b))) 0 o := by
  refine cleanDetObsProb_add C.measHermitian_flat δ (fun s => ?_) (fun s hs => ?_) _ _
  · rw [vecMul_fromRows_eq_parityMask hd ho]
    exact isCommutingCheck_of_typed (isRegion_elim hRd hRo) _
  rw [vecMul_fromRows_eq_parityMask hd ho] at hs
  have h1 := eq_of_trace_ne_zero_of_typed (isRegion_elim hRd hRo) hs
  have h2 : ∀ t, IsReliable σo Ro b t fun o => if σo o = t then s (.inr o) else 0 := by
    intro t
    refine ⟨fun o ho => ?_, fun q hq => ?_⟩
    · by_contra h
      exact ho (ite_eq_right h)
    by_cases hq' : (∑ i with Sum.elim σd σo i = t, s i • Sum.elim Rd Ro i 0) q = 0
    swap
    · exact h1 t hq'
    have h3 : (∑ d with σd d = t, s (.inl d) • Rd d 0) q ≠ 0 := by
      intro h4
      refine hq ?_
      have h5 : ∑ i with Sum.elim σd σo i = t, s i • Sum.elim Rd Ro i 0 =
          ∑ d with σd d = t, s (.inl d) • Rd d 0 +
            ∑ o, (if σo o = t then s (.inr o) else 0) • Ro o 0 := by
        rw [sum_filter, Fintype.sum_sum_type, sum_filter]
        exact congrArg _ (sum_congr rfl fun o _ => by
          by_cases h : σo o = t <;> simp [h])
      rw [h5, Pi.add_apply, h4, zero_add] at hq'
      exact hq'
    rw [Finset.sum_apply] at h3
    obtain ⟨d, hd, hdq⟩ := exists_ne_zero_of_sum_ne_zero h3
    rw [← (mem_filter.1 hd).2]
    exact hbd d q fun h => hdq (by rw [Pi.smul_apply, h, smul_zero])
  rw [reliableParities_mulVec_eq_zero_iff] at hv
  have h3 := (congrArg₂ (· + ·) (hv .X _ (h2 .X)) (hv .Z _ (h2 .Z))).trans (add_zero 0)
  rw [← h3, ← add_dotProduct]
  congr 1
  funext o
  cases h : σo o <;> simp [h]

/-- The noiseless law of the observables is a probability distribution. -/
theorem isProbDist_cleanObsLaw_of_typed (hd : ∀ d, δ.det d = parityMask (Ud d) C.flat)
    (ho : ∀ o, δ.obs o = parityMask (Uo o) C.flat)
    (hRd : ∀ d, C.IsRegion (fun _ _ => σd d) (Ud d) (Rd d))
    (hRo : ∀ o, C.IsRegion (fun _ _ => σo o) (Uo o) (Ro o))
    (hbd : ∀ d q, Rd d 0 q ≠ 0 → b q = σd d) :
    IsProbDist (cleanObsLawAt C.flat δ (vecMulVec (productKet b) (star (productKet b))) 0) :=
  isProbDist_cleanObsLawAt _ C.measHermitian_flat δ (star_productKet_dotProduct b) _
    fun d o hne => cleanDetObsProb_eq_zero_of_typed hd ho hRd hRo hbd d o hne

open Classical in
/-- **The noiseless law of the observables** is uniform on the space where all reliable parities
are `0`. -/
theorem cleanObsLaw_eq_of_typed (hd : ∀ d, δ.det d = parityMask (Ud d) C.flat)
    (ho : ∀ o, δ.obs o = parityMask (Uo o) C.flat)
    (hRd : ∀ d, C.IsRegion (fun _ _ => σd d) (Ud d) (Rd d))
    (hRo : ∀ o, C.IsRegion (fun _ _ => σo o) (Uo o) (Ro o))
    (hbd : ∀ d q, Rd d 0 q ≠ 0 → b q = σd d) (o : O → F2) :
    cleanObsLawAt C.flat δ (vecMulVec (productKet b) (star (productKet b))) 0 o =
      if reliableParities σo Ro b *ᵥ o = 0 then
        ((#{o : O → F2 | reliableParities σo Ro b *ᵥ o = 0} : ℝ))⁻¹ else 0 :=
  (isProbDist_cleanObsLaw_of_typed hd ho hRd hRo hbd).eq_uniform_of_invariant
    (reliableParities σo Ro b) (cleanObsLaw_add_of_typed hd ho hRd hRo hbd)
    (fun o => cleanDetObsProb_eq_zero_of_not_reliable hd ho hRd hRo 0 o) o

end Law

end TimedCircuit
