/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.CoherentMX

/-!
# Deferred measurements in diagonal circuits with a bath

In the gadgets of the phase code no qubit is touched after its `X` measurement. The measurements
can then be deferred to the end: the run with the outcomes `m` (`DiagCirc.evolveH`) is the run of
the steps without the measurements (`DiagCirc.evolveD`: the `CZ`s and the faults, a single linear
operator), followed by the projectors of the outcomes (`DiagCirc.projRec`). This is the form in
which the amplitude bound of part (c1) (`BiasedHam.norm_sum_isBad_pathOp_le`), a bound on one
operator, applies to the records.

## Main statements

* `DiagCirc.evolveH_eq_projRec`: deferral of the measurements.
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- A step with its measurement deferred: a `CZ` acts, a measurement does nothing. -/
noncomputable def stepD : Step Q → HVec Q H → HVec Q H
  | .cz a c, Ψ => stepOpH (.cz a c) false Ψ
  | .measX _, Ψ => Ψ

/-- **The run with the measurements deferred**: the faults and the `CZ`s. -/
noncomputable def evolveD : List (Step Q) → (ℕ → (Q → Bool) → H →ₗ[ℂ] H) → HVec Q H → HVec Q H
  | [], _, Ψ => Ψ
  | s :: ss, F, Ψ => evolveD ss (fun k => F (k + 1)) (stepD s fun x => F 0 x (Ψ x))

/-- The projectors of the outcomes `m` of the measurements of the steps. -/
noncomputable def projRec : List (Step Q) → (ℕ → Bool) → HVec Q H → HVec Q H
  | [], _, Ψ => Ψ
  | .cz _ _ :: ss, m, Ψ => projRec ss (fun k => m (k + 1)) Ψ
  | .measX q :: ss, m, Ψ => projRec ss (fun k => m (k + 1)) (stepOpH (.measX q) (m 0) Ψ)

/-- The qubit `q` is not touched by the steps `ss` nor by the faults `F`. -/
def Untouched (q : Q) (ss : List (Step Q)) (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H) : Prop :=
  (∀ s ∈ ss, Avoids q s) ∧ ∀ j x, F j (flipAt q x) = F j x

/-- **No qubit is touched after its measurement.** -/
def MeasLast : List (Step Q) → (ℕ → (Q → Bool) → H →ₗ[ℂ] H) → Prop
  | [], _ => True
  | .cz _ _ :: ss, F => MeasLast ss fun k => F (k + 1)
  | .measX q :: ss, F => Untouched q ss (fun k => F (k + 1)) ∧ MeasLast ss fun k => F (k + 1)

/-- A measurement commutes with a step not touching its qubit. -/
theorem stepD_projX {q : Q} {s : Step Q} (hs : Avoids q s) (b : Bool) (Ψ : HVec Q H) :
    stepD s (stepOpH (.measX q) b Ψ) = stepOpH (.measX q) b (stepD s Ψ) := by
  cases s with
  | cz a c =>
    obtain ⟨ha, hc⟩ := hs
    funext x
    simp only [stepD, stepOpH, flipAt_of_ne ha, flipAt_of_ne hc, smul_add, smul_smul]
    ring_nf
  | measX _ => rfl

/-- A measurement commutes with faults not depending on its qubit. -/
theorem fault_projX {q : Q} {F : (Q → Bool) → H →ₗ[ℂ] H} (hF : ∀ x, F (flipAt q x) = F x)
    (b : Bool) (Ψ : HVec Q H) :
    (fun x => F x (stepOpH (.measX q) b Ψ x)) = stepOpH (.measX q) b fun x => F x (Ψ x) := by
  funext x
  simp [stepOpH, hF x, map_add, map_smul]

/-- **A measurement commutes with the deferred run of steps and faults not touching its
qubit.** -/
theorem evolveD_projX {q : Q} (b : Bool) : ∀ (ss : List (Step Q))
    (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H), Untouched q ss F → ∀ Ψ : HVec Q H,
    evolveD ss F (stepOpH (.measX q) b Ψ) = stepOpH (.measX q) b (evolveD ss F Ψ)
  | [], _, _, _ => rfl
  | s :: ss, F, ⟨hs, hF⟩, Ψ => by
    simp only [evolveD]
    rw [fault_projX (hF 0), stepD_projX (hs s (List.mem_cons_self ..))]
    exact evolveD_projX b ss _ ⟨fun s' hs' => hs s' (List.mem_cons_of_mem _ hs'),
      fun j x => hF (j + 1) x⟩ _

/-- **Deferral of the measurements**: when no qubit is touched after its measurement, the run
with the outcomes `m` is the deferred run followed by the projectors of the outcomes. -/
theorem evolveH_eq_projRec : ∀ (ss : List (Step Q)) (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H),
    MeasLast ss F → ∀ (m : ℕ → Bool) (Ψ : HVec Q H),
    evolveH ss F m Ψ = projRec ss m (evolveD ss F Ψ)
  | [], _, _, _, _ => rfl
  | .cz a c :: ss, F, h, m, Ψ => by
    simp only [evolveH, evolveD, projRec, stepD]
    exact evolveH_eq_projRec ss _ h _ _
  | .measX q :: ss, F, ⟨hU, h⟩, m, Ψ => by
    simp only [evolveH, evolveD, projRec, stepD]
    rw [evolveH_eq_projRec ss _ h, evolveD_projX _ ss _ hU]

/-! ### The records are orthogonal branches -/

/-- The records of the steps: the outcomes at the measurements, `false` at the other steps. -/
def cons (b : Bool) (m : ℕ → Bool) : ℕ → Bool := fun k => Nat.casesOn k b m

theorem cons_injective : Function.Injective fun p : Bool × (ℕ → Bool) => cons p.1 p.2 := by
  rintro ⟨b, m⟩ ⟨b', m'⟩ h
  have h0 := congrFun h 0
  simp only [cons] at h0
  refine Prod.ext h0 (funext fun k => ?_)
  exact congrFun h (k + 1)

/-- The records of the measurements of the steps (with `false` at the `CZ`s). -/
noncomputable def recSet : List (Step Q) → Finset (ℕ → Bool)
  | [] => {fun _ => false}
  | .cz _ _ :: ss => (recSet ss).map
      ⟨cons false, fun m m' h => by have := @cons_injective (false, m) (false, m') h; simpa⟩
  | .measX _ :: ss => (univ ×ˢ recSet ss).map ⟨fun p => cons p.1 p.2, cons_injective⟩

section Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype Q]

/-- The squared norm of a state of the qubits and the bath. -/
noncomputable def nsq (Ψ : HVec Q H) : ℝ := ∑ x, ‖Ψ x‖ ^ 2

omit [DecidableEq Q] [Fintype Q] in
theorem sum_flipAt {M : Type*} [AddCommMonoid M] [Fintype Q] [DecidableEq Q] (q : Q)
    (g : (Q → Bool) → M) : ∑ x, g (flipAt q x) = ∑ x, g x :=
  Fintype.sum_equiv (Function.Involutive.toPerm _ fun x => flipAt_flipAt q x) _ _ fun _ => rfl

/-- **The two outcomes of a measurement are orthogonal branches.** -/
theorem nsq_projX (q : Q) (Ψ : HVec Q H) :
    nsq (stepOpH (.measX q) false Ψ) + nsq (stepOpH (.measX q) true Ψ) = nsq Ψ := by
  unfold nsq
  rw [← sum_add_distrib]
  have h : ∀ x, ‖stepOpH (.measX q) false Ψ x‖ ^ 2 + ‖stepOpH (.measX q) true Ψ x‖ ^ 2 =
      (‖Ψ x‖ ^ 2 + ‖Ψ (flipAt q x)‖ ^ 2) / 2 := by
    intro x
    simp only [stepOpH, F2.boolSign, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul,
      ← sub_eq_add_neg,
      norm_smul]
    have h1 := parallelogram_law_with_norm ℂ (Ψ x) (Ψ (flipAt q x))
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h3, mul_pow, mul_pow]
    nlinarith [h1]
  rw [sum_congr rfl fun x _ => h x, ← sum_div, sum_add_distrib, sum_flipAt q fun x => ‖Ψ x‖ ^ 2]
  ring

/-- **The records are orthogonal branches**: the squared norms of the branches of the records
add up to the squared norm of the state, when no qubit is measured twice. -/
theorem sum_nsq_projRec : ∀ (ss : List (Step Q)) (Ψ : HVec Q H),
    ∑ m ∈ recSet ss, nsq (projRec ss m Ψ) = nsq Ψ
  | [], Ψ => by simp [recSet, projRec]
  | .cz a c :: ss, Ψ => by
    rw [recSet, sum_map]
    simp only [projRec]
    exact sum_nsq_projRec ss Ψ
  | .measX q :: ss, Ψ => by
    rw [recSet, sum_map, sum_product]
    simp only [Function.Embedding.coeFn_mk, projRec, Fintype.sum_bool]
    change ∑ m ∈ recSet ss, nsq (projRec ss m (stepOpH (.measX q) true Ψ)) +
      ∑ m ∈ recSet ss, nsq (projRec ss m (stepOpH (.measX q) false Ψ)) = nsq Ψ
    rw [sum_nsq_projRec ss, sum_nsq_projRec ss, add_comm, nsq_projX]

omit [Fintype Q] in
theorem projRec_add : ∀ (ss : List (Step Q)) (m : ℕ → Bool) (Ψ Ψ' : HVec Q H),
    projRec ss m (Ψ + Ψ') = projRec ss m Ψ + projRec ss m Ψ'
  | [], _, _, _ => rfl
  | .cz _ _ :: ss, m, Ψ, Ψ' => projRec_add ss _ Ψ Ψ'
  | .measX q :: ss, m, Ψ, Ψ' => by
    simp only [projRec]
    rw [← projRec_add]
    congr 1
    funext x
    simp only [stepOpH, Pi.add_apply, smul_add]
    abel

/-- **The wrong records carry at most the squared norm of the bad part.** If the state is
`g + b` and the branches of `g` vanish on the records of `W`, the branches of the records of `W`
carry at most the squared norm of `b`. -/
theorem sum_nsq_le_of_vanish (ss : List (Step Q)) {W : Finset (ℕ → Bool)} (hW : W ⊆ recSet ss)
    (g b : HVec Q H) (hg : ∀ m ∈ W, projRec ss m g = 0) :
    ∑ m ∈ W, nsq (projRec ss m (g + b)) ≤ nsq b := by
  calc ∑ m ∈ W, nsq (projRec ss m (g + b)) = ∑ m ∈ W, nsq (projRec ss m b) :=
        sum_congr rfl fun m hm => by rw [projRec_add, hg m hm, zero_add]
    _ ≤ ∑ m ∈ recSet ss, nsq (projRec ss m b) :=
        sum_le_sum_of_subset_of_nonneg hW fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    _ = nsq b := sum_nsq_projRec ss b

omit [InnerProductSpace ℂ H] in
/-- The squared norm is the squared norm of the Hilbert space `ℓ²(Q → Bool) ⊗ H`. -/
theorem nsq_eq_norm (Ψ : HVec Q H) : nsq Ψ = ‖WithLp.toLp 2 Ψ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

/-- **The `CZ` as an operator of `ℓ²(Q → Bool) ⊗ H`, of norm at most `1`.** -/
noncomputable def czOp (a c : Q) : PiLp 2 (fun _ : Q → Bool => H) →L[ℂ]
    PiLp 2 (fun _ : Q → Bool => H) :=
  LinearMap.mkContinuous
    { toFun := fun v => WithLp.toLp 2 (stepOpH (.cz a c) false (WithLp.ofLp v))
      map_add' := fun v w => by
        ext x
        simp [stepOpH, smul_add]
      map_smul' := fun r v => by
        ext x
        simp [stepOpH, smul_smul, mul_comm] }
    1 fun v => by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_eq ?_)
      rw [← nsq_eq_norm, PiLp.norm_sq_eq_of_L2]
      unfold nsq
      refine sum_congr rfl fun x _ => ?_
      have : ‖F2.boolSign ℂ (x a && x c)‖ = 1 := by unfold F2.boolSign; split_ifs <;> simp
      change ‖F2.boolSign ℂ (x a && x c) • v.ofLp x‖ ^ 2 = _
      rw [norm_smul, this, one_mul]

theorem norm_czOp_le (a c : Q) : ‖(czOp a c : PiLp 2 (fun _ : Q → Bool => H) →L[ℂ] _)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end Norm

end DiagCirc
