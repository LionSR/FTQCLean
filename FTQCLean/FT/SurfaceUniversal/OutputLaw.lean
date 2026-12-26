/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.Born
import FTQCLean.FT.Tower.MagicRealize

/-!
# The operator of a run and the scalars of its good paths

Two elementary facts about a computation of `n` noisy steps, used for the output law of a
surface-code computation (Gottesman, *Surviving as a Quantum Computer in a Classical World*,
§17.3.5 and Theorem 10.4).

* `vecNormSq`, `runProd`: the squared norm of a vector, and the operator of a run of `n` steps
  whose `t`-th operator depends on the path.
* `sum_prod_normSq_le_one`: if the squared scalars of the good outcomes of every step sum to at
  most one for every past, fault and record, then so do the products of the scalars over the good
  paths of the run.
* `MagicRealize.RGate.mat_mem_unitaryGroup`: the gates `H`, `T`, `T†`, `CNOT` are unitary.
-/

open Finset Matrix

namespace SurfaceComputation

/-- The squared norm of a vector. -/
def vecNormSq {V : Type*} [Fintype V] (ψ : V → ℂ) : ℝ := ∑ v, Complex.normSq (ψ v)

/-- The squared norm of a multiple of a vector. -/
theorem vecNormSq_smul {V : Type*} [Fintype V] (κ : ℂ) (ψ : V → ℂ) :
    vecNormSq (κ • ψ) = Complex.normSq κ * vecNormSq ψ := by
  simp [vecNormSq, Complex.normSq_mul, mul_sum]

section Causal

variable {V Θ Φ R X : Type*} [Fintype V] [DecidableEq V] [Fintype Θ]

/-- The operator of a run of `n` steps, step `0` first; the `t`-th operator is `A t ω`. -/
def runProd {I : Type*} (n : ℕ) (A : Fin n → I → Matrix V V ℂ) (ω : I) : Matrix V V ℂ :=
  (List.ofFn fun t => A t ω).reverse.prod

open Classical in
/-- **Scalars of a causal run.** Paths are words `ω : Fin n → Θ`; the scalar `c t ω` and the
event `good t ω` of step `t` depend on `ω` up to time `t`. If for every step, every past, every
fault `f` and record `l` the squared scalars of the good outcomes with that fault and record
sum to at most one, then for every word of faults and of records the products of the squared
scalars over the good paths sum to at most one. -/
theorem sum_prod_normSq_le_one (n : ℕ) (c : Fin n → (Fin n → Θ) → ℂ)
    (good : Fin n → (Fin n → Θ) → Prop) (flt : Θ → Φ) (rec : Θ → R)
    (hc : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω'))
    (hsum : ∀ t ω (f : Φ) (l : R),
      ∑ θ with flt θ = f ∧ rec θ = l ∧ good t (Function.update ω t θ),
        Complex.normSq (c t (Function.update ω t θ)) ≤ 1)
    (f : Fin n → Φ) (l : Fin n → R) :
    ∑ ω with ∀ t, flt (ω t) = f t ∧ rec (ω t) = l t ∧ good t ω,
      ∏ t, Complex.normSq (c t ω) ≤ 1 := by
  induction n with
  | zero =>
    calc _ ≤ ∑ ω : Fin 0 → Θ, ∏ t, Complex.normSq (c t ω) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by simp
      _ = 1 := by simp
  | succ n ih =>
    rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
    · have : IsEmpty (Fin (n + 1) → Θ) := ⟨fun ω => IsEmpty.false (ω 0)⟩
      simp
    set c' : Fin n → (Fin n → Θ) → ℂ := fun t ω' => c t.castSucc (Fin.snoc ω' θ₀)
    set good' : Fin n → (Fin n → Θ) → Prop := fun t ω' => good t.castSucc (Fin.snoc ω' θ₀)
    have hcs : ∀ (t : Fin n) (ω' : Fin n → Θ) θ, c t.castSucc (Fin.snoc ω' θ) = c' t ω' ∧
        (good t.castSucc (Fin.snoc ω' θ) ↔ good' t ω') := by
      intro t ω' θ
      refine hc _ _ _ fun s hs => ?_
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (hs.trans_lt
        (Fin.castSucc_lt_last t)))
      simp
    have ih' := ih c' good'
      (fun t ω ω' h => hc _ _ _ fun s hs => by
        obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (hs.trans_lt
          (Fin.castSucc_lt_last t)))
        simpa using h s' (Fin.castSucc_le_castSucc_iff.mp hs))
      (fun t ω' f' l' => by
        simpa only [c', good', Fin.snoc_update] using hsum t.castSucc (Fin.snoc ω' θ₀) f' l')
      (fun t => f t.castSucc) (fun t => l t.castSucc)
    rw [sum_filter, ← (Fin.snocEquiv fun _ => Θ).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine (sum_le_sum fun ω' _ => ?_).trans ((sum_filter _ _).symm.le.trans ih')
    have h1 : ∀ θ t, c t.castSucc (Fin.snoc ω' θ) = c' t ω' := fun θ t => (hcs t ω' θ).1
    have h2 : ∀ θ t, good t.castSucc (Fin.snoc ω' θ) ↔ good' t ω' := fun θ t => (hcs t ω' θ).2
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.forall_fin_succ',
      Fin.snoc_castSucc, Fin.snoc_last, h1, h2]
    have hG : 0 ≤ ∏ t, Complex.normSq (c' t ω') :=
      prod_nonneg fun _ _ => Complex.normSq_nonneg _
    split_ifs with hP'
    · simp only [hP', implies_true, true_and]
      rw [← sum_filter, ← mul_sum]
      refine mul_le_of_le_one_right hG ?_
      simpa only [Fin.update_snoc_last] using hsum (Fin.last n) (Fin.snoc ω' θ₀) (f (Fin.last n))
        (l (Fin.last n))
    · simp [hP']

end Causal

/-- The matrix of a Clifford + `T` gate is unitary. -/
theorem _root_.MagicRealize.RGate.mat_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : MagicRealize.RGate ι) : g.mat ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  cases g with
  | had j => exact Clifford.hadamard_mem_unitaryGroup j
  | t j => exact Clifford.rot_mem_unitaryGroup _ j
  | tdg j => exact Clifford.rot_mem_unitaryGroup _ j
  | cx c u h => exact Clifford.cnot_mem_unitaryGroup h

end SurfaceComputation
