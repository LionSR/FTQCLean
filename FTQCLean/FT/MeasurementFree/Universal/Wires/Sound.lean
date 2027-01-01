/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.Coherent
/-!
# Phase errors on classical data do not change the outcome (Section 15.3.1)

Gottesman, Section 15.3.1, p. 287: "we don't care about phase errors on the classical data". For
a channel circuit with a classical record (`ChCircuit.IsClassical`), every realization without
faults whose locations are coherently ideal (`ChCircuit.CohRealization`: each Kraus operator is
a sum over the labels of the ideal Kraus operators times environment operators, which contains
every operator diagonal in the bits read by the location) has the ideal outcome distribution.

The state after `m` locations is `∑ |v α⟩⟨v β| ⊗ E α β` over the histories `α`, `β` of labels,
with `v α` the vector of the ideal history. Trace preservation makes `tr (E α α) = 1`, and for
`α ≠ β` either `tr (E α β) = 0` (the last labels that differ do not have orthogonal ranges:
`KFam.CohIdealOn.gram`) or `v α` and `v β` have different configurations everywhere (the record).
So the diagonal of the reduced state is the diagonal of the ideal state.

## Main statements

* `ChCircuit.CohRealization.diag_ptr_state`, `ChCircuit.CohRealization.out_eq_ideal`.
* `ChCircuit.ideal_eq_of_spanLE`: a circuit and the circuit with finer labels and a classical
  record have the same ideal outcome distribution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace KFam

variable {L R : Type} [Fintype L] [Fintype R]

/-- A product operator `P ⊗ A`, applied to `|x⟩⟨y| ⊗ E` on the left and `Q ⊗ B` on the right
by conjugation, gives `|P x⟩⟨Q y| ⊗ A E B†`. -/
theorem kronecker_mul_vecMulVec_kronecker_mul (P Q : Matrix L L ℂ) (A B E : Matrix R R ℂ)
    (x y : L → ℂ) : (P ⊗ₖ A) * (vecMulVec x (star y) ⊗ₖ E) * (Q ⊗ₖ B)ᴴ =
      vecMulVec (P *ᵥ x) (star (Q *ᵥ y)) ⊗ₖ (A * E * Bᴴ) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_vecMulVec,
    vecMulVec_mul, star_mulVec]

/-- A map applied to a finite sum of operators. -/
theorem app_sum {X : Type} [Fintype X] (K : KFam X) {ι : Type} (s : Finset ι)
    (ρ : ι → Matrix X X ℂ) : K.app (∑ i ∈ s, ρ i) = ∑ i ∈ s, K.app (ρ i) := by
  unfold app
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

/-- **A coherently ideal location applied to `|x⟩⟨y| ⊗ E`**: with the Kraus operators
`K k = ∑ₐ G a ⊗ A k a`, the image is `∑ a b, |G a x⟩⟨G b y| ⊗ ∑ k, A k a E (A k b)†`. -/
theorem app_vecMulVec_kronecker {G : KFam L} {K : KFam (L × R)}
    (A : K.idx → G.idx → Matrix R R ℂ) (hA : ∀ k, K.op k = ∑ a, G.op a ⊗ₖ A k a)
    (x y : L → ℂ) (E : Matrix R R ℂ) :
    K.app (vecMulVec x (star y) ⊗ₖ E) = ∑ a, ∑ b,
      vecMulVec (G.op a *ᵥ x) (star (G.op b *ᵥ y)) ⊗ₖ ∑ k, A k a * E * (A k b)ᴴ := by
  unfold app
  simp only [hA, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
    kronecker_mul_vecMulVec_kronecker_mul, HilbertExRec.kronecker_sum]
  refine (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **A coherently ideal location applied to `∑ α β, |v α⟩⟨v β| ⊗ E α β`**: the image has the
same form, indexed by the pairs of an index and a label of `G`. -/
theorem app_sum_vecMulVec_kronecker {G : KFam L} {K : KFam (L × R)}
    (A : K.idx → G.idx → Matrix R R ℂ) (hA : ∀ k, K.op k = ∑ a, G.op a ⊗ₖ A k a)
    {I : Type} [Fintype I] (v : I → L → ℂ) (E : I → I → Matrix R R ℂ) :
    K.app (∑ α, ∑ β, vecMulVec (v α) (star (v β)) ⊗ₖ E α β) =
      ∑ p : I × G.idx, ∑ q : I × G.idx, vecMulVec (G.op p.2 *ᵥ v p.1)
        (star (G.op q.2 *ᵥ v q.1)) ⊗ₖ ∑ k, A k p.2 * E p.1 q.1 * (A k q.2)ᴴ := by
  simp only [app_sum, app_vecMulVec_kronecker A hA, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm

/-- A map applied to `∑ α, |v α⟩⟨v α|` gives `∑ (α, a), |G a v α⟩⟨G a v α|`. -/
theorem app_sum_vecMulVec (G : KFam L) {I : Type} [Fintype I] (v : I → L → ℂ) :
    G.app (∑ α, vecMulVec (v α) (star (v α))) =
      ∑ p : I × G.idx, vecMulVec (G.op p.2 *ᵥ v p.1) (star (G.op p.2 *ᵥ v p.1)) := by
  rw [app_sum, Fintype.sum_prod_type]
  simp only [app, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The trace of the environment operator `∑ k, A k a E (A k b)†` of a coherently ideal
location. -/
theorem trace_sum_mul_mul_conjTranspose {κ : Type} [Fintype κ] (A B : κ → Matrix R R ℂ)
    (E : Matrix R R ℂ) : (∑ k, A k * E * (B k)ᴴ).trace = ((∑ k, (B k)ᴴ * A k) * E).trace := by
  rw [trace_sum, Matrix.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun k _ => Matrix.trace_mul_cycle _ _ _

omit [Fintype L] in
/-- The diagonal of the reduced state of `∑ α β, |v α⟩⟨v β| ⊗ E α β`. -/
theorem partialTraceRight_sum_vecMulVec_kronecker_apply {I : Type} [Fintype I]
    (v : I → L → ℂ) (E : I → I → Matrix R R ℂ) (x : L) :
    partialTraceRight (∑ α, ∑ β, vecMulVec (v α) (star (v β)) ⊗ₖ E α β) x x =
      ∑ α, ∑ β, (E α β).trace * (v α x * star (v β x)) := by
  simp only [HilbertExRec.partialTraceRight_sum, partialTraceRight_kronecker, Matrix.sum_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]

end KFam

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : ChCircuit n L Out}

namespace CohRealization

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The state after `m` locations as a sum over histories of labels**: without faults, the
state of a realization with coherently ideal locations is `∑ α β, |v α⟩⟨v β| ⊗ E α β` and the
ideal state is `∑ α, |v α⟩⟨v α|`, where `tr E α α = 1`, the configurations of the vectors `v α`
before the end are those of the record, and for `α ≠ β` either `tr E α β = 0` or `v α` and `v β`
have no configuration in common. -/
theorem exists_sum_vecMulVec_kronecker {S : Type} {cfg : L → S} {inv : ℕ → S → Prop}
    (hC : C.IsClassical cfg inv) (r : C.CohRealization R ∅) (m : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (v : I → L → ℂ) (E : I → I → Matrix R R ℂ),
      r.state m = ∑ α, ∑ β, vecMulVec (v α) (star (v β)) ⊗ₖ E α β ∧
      C.idealState m = ∑ α, vecMulVec (v α) (star (v α)) ∧
      (∀ α, (E α α).trace = 1) ∧
      (m < n + 2 → ∀ α x, v α x ≠ 0 → inv m (cfg x)) ∧
      ∀ α β, α ≠ β → (E α β).trace = 0 ∨ ∀ x y, v α x ≠ 0 → v β y ≠ 0 → cfg x ≠ cfg y := by
  induction m with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => C.input, fun _ _ => r.toShadow.env, ?_, ?_,
      fun _ => r.toShadow.env_trace, fun _ _ x hx => hC.inv_input x hx,
      fun α β h => absurd (Subsingleton.elim α β) h⟩
    · simp only [Fintype.sum_unique]
      rw [state, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
      rfl
    · simp only [Fintype.sum_unique]
      rw [idealState, KFam.chain, KFam.app_one]
      rfl
  | succ m ih =>
    obtain ⟨I, _, v, E, hs, hi, htr, hinv, hoff⟩ := ih
    have hs' : r.state (m + 1) = (r.toShadow.locN m).app (r.state m) :=
      r.toShadow.state_succ m
    by_cases hm : m < n + 2
    swap
    · have hloc : r.toShadow.locN m = KFam.one := by
        simp [StripCircuit.Realization.locN, hm]
      have hgate : C.gateN m = KFam.one := by simp [gateN, hm]
      refine ⟨I, inferInstance, v, E, ?_, ?_, htr, fun h => absurd (Nat.lt_of_succ_lt h) hm,
        hoff⟩
      · rw [hs', hloc, KFam.app_one, hs]
      · rw [C.idealState_succ, hgate, KFam.app_one, hi]
    set j : Fin (n + 2) := ⟨m, hm⟩
    have hloc : r.toShadow.locN m = r.loc j := by
      simp [StripCircuit.Realization.locN, hm]
      rfl
    have hgate : C.gateN m = C.gate j := by simp [gateN, hm, j]
    choose A hA using r.loc_ideal j (Finset.notMem_empty j)
    obtain ⟨hA1, hA0⟩ := KFam.CohIdealOn.gram (C.gate_proj j) (r.loc_tp j) A hA
    have hsupp : ∀ (a : (C.gate j).idx) (α : I) (x : L), ((C.gate j).op a *ᵥ v α) x ≠ 0 →
        ∃ z, (C.gate j).op a x z ≠ 0 ∧ v α z ≠ 0 := by
      intro a α x hx
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact ⟨z, left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩
    have htrE : ∀ p q : I × (C.gate j).idx, (∑ k, A k p.2 * E p.1 q.1 * (A k q.2)ᴴ).trace =
        ((∑ k, (A k q.2)ᴴ * A k p.2) * E p.1 q.1).trace := fun p q =>
      KFam.trace_sum_mul_mul_conjTranspose _ _ _
    refine ⟨I × (C.gate j).idx, inferInstance, fun p => (C.gate j).op p.2 *ᵥ v p.1,
      fun p q => ∑ k, A k p.2 * E p.1 q.1 * (A k q.2)ᴴ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs', hloc, hs, KFam.app_sum_vecMulVec_kronecker A hA]
    · rw [C.idealState_succ, hgate, hi, KFam.app_sum_vecMulVec]
    · rintro ⟨α, a⟩
      rw [htrE, hA1, Matrix.one_mul, htr]
    · rintro - ⟨α, a⟩ x hx
      obtain ⟨z, hxz, hz⟩ := hsupp a α x hx
      exact hC.inv_step j a z x (hinv hm α z hz) hxz
    · rintro ⟨α, a⟩ ⟨β, b⟩ hne
      by_cases hab : a = b
      · subst hab
        have hαβ : α ≠ β := fun h => hne (by rw [h])
        rcases hoff α β hαβ with h0 | hcfg
        · left
          rw [htrE, hA1, Matrix.one_mul, h0]
        · right
          intro x y hx hy hxy
          obtain ⟨z, hxz, hz⟩ := hsupp a α x hx
          obtain ⟨w, hyw, hw⟩ := hsupp a β y hy
          exact hcfg z w hz hw (hC.inj j a z x w y hxz hyw hxy)
      · by_cases hGG : ((C.gate j).op b)ᴴ * (C.gate j).op a = 0
        · right
          have h0 := congrArg conjTranspose hGG
          rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h0
          intro x y hx hy
          obtain ⟨z, hxz, hz⟩ := hsupp a α x hx
          obtain ⟨w, hyw, hw⟩ := hsupp b β y hy
          exact hC.sep j a b hab h0 z x w y (hinv hm α z hz) (hinv hm β w hw) hxz hyw
        · left
          rw [htrE, hA0 b a (Ne.symm hab) hGG, Matrix.zero_mul, trace_zero]

/-- **Without faults, the diagonal of the reduced state of a realization with coherently ideal
locations is the diagonal of the ideal state**, for a circuit with a classical record. -/
theorem diag_ptr_state {S : Type} {cfg : L → S} {inv : ℕ → S → Prop}
    (hC : C.IsClassical cfg inv) (r : C.CohRealization R ∅) (m : ℕ) (x : L) :
    partialTraceRight (r.state m) x x = C.idealState m x x := by
  obtain ⟨I, _, v, E, hs, hi, htr, -, hoff⟩ := exists_sum_vecMulVec_kronecker hC r m
  rw [hs, hi, KFam.partialTraceRight_sum_vecMulVec_kronecker_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hβ : ∀ β, β ≠ α → (E α β).trace * (v α x * star (v β x)) = 0 := by
    intro β hβ
    rcases hoff α β (Ne.symm hβ) with h0 | hcfg
    · rw [h0, zero_mul]
    · by_cases hα : v α x = 0
      · rw [hα, zero_mul, mul_zero]
      · by_cases hβx : v β x = 0
        · rw [hβx, star_zero, mul_zero, mul_zero]
        · exact absurd rfl (hcfg x x hα hβx)
  rw [Finset.sum_eq_single α (fun β _ h => hβ β h) (fun h => absurd (mem_univ α) h), htr,
    one_mul, vecMulVec_apply, Pi.star_apply]

/-- **Without faults a realization with coherently ideal locations of a circuit with a classical
record has the ideal outcome distribution** (Gottesman, Section 15.3.1: phase errors on the
classical data do not matter). -/
theorem out_eq_ideal [DecidableEq Out] {S : Type} {cfg : L → S} {inv : ℕ → S → Prop}
    (hC : C.IsClassical cfg inv) (r : C.CohRealization R ∅) : r.out = C.ideal := by
  funext o
  rw [out_eq_readout, Realization.readout_eq, ideal]
  exact Finset.sum_congr rfl fun x _ => by rw [diag_ptr_state hC r]

end CohRealization

/-- **Without faults the class of `CMCircuit.cohCond` has the ideal outcome distribution**, for a
circuit with a classical record (Section 15.3.1: phase errors on the classical data do not
matter). -/
theorem out_eq_ideal_of_meets_cohCond [DecidableEq Out] {S : Type} {cfg : L → S}
    {inv : ℕ → S → Prop} (hC : C.IsClassical cfg inv) {R : Type} [Fintype R] [DecidableEq R]
    (r : C.toCM.ViewRealization R univ) {Q : C.toCM.LocCond R}
    (h : r.Meets ∅ (C.toCM.cohCond R) Q) : r.out = C.toCM.ideal :=
  (CohRealization.out_eq_ideal hC ⟨r, h.1, fun _ _ => trivial⟩).trans C.toCM_ideal.symm

/-- **Finer labels with a classical record do not change the ideal outcome distribution**: if
every Kraus operator of every location of `C` is a combination of Kraus operators of the same
location of `C'`, the two circuits have the same input and readout, and `C'` has a classical
record, they have the same ideal outcome distribution. -/
theorem ideal_eq_of_spanLE [DecidableEq Out] {C' : ChCircuit n L Out}
    (hin : C.input = C'.input) (hread : C.read = C'.read)
    (hG : ∀ j, KFam.SpanLE (C.gate j) (C'.gate j)) {S : Type} {cfg : L → S}
    {inv : ℕ → S → Prop} (hC' : C'.IsClassical cfg inv) : C.ideal = C'.ideal := by
  set r₀ := C.trivialRealization Unit ()
  let r : C'.CohRealization Unit ∅ :=
    .ofShadow { r₀.toShadow with } fun j _ => KFam.cohIdealOn_extOne_of_spanLE (hG j)
  have hs : ∀ m, r.state m = r₀.state m := fun m => by
    change (KFam.chain r.toShadow.locN 0 m).app (vecMulVec C'.input (star C'.input) ⊗ₖ r₀.env) =
      (KFam.chain r₀.toShadow.locN 0 m).app (vecMulVec C.input (star C.input) ⊗ₖ r₀.env)
    rw [hin]
    rfl
  rw [← CohRealization.out_eq_ideal hC' r, ← r₀.out_eq_ideal_of_empty]
  funext o
  rw [CohRealization.out_eq_readout, Realization.out, Realization.readout_eq,
    Realization.readout_eq, hs, hread]

end ChCircuit

end HilbertStrip
