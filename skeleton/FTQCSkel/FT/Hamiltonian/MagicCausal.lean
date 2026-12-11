/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.MagicModel

/-!
# The Hamiltonian evolution with feed-forward is causal

The cells of the record written in earlier time steps are constants of the motion of the later
steps, and on the states in which they have given values the controlled system Hamiltonian of a
step is that of the circuit of the record decoded from them. Hence the component of the final
state at a configuration `p` is the one produced by the Hamiltonian model of the single circuit
of the record decoded from the register of `p`; the same holds for every fault-path operator.
This reduces the Hamiltonian model with feed-forward to the Hamiltonian model `QHam.HamModel` of
the circuits of the logical records, the Hamiltonian counterpart of `QFF.FFNoise.pathOp_apply`.

## Main definitions

* `QHam.FFHamModel.pastProj`: the projection onto the configurations whose cells of the earlier
  time steps have given values.

## Main statements

* `NonMarkovianModel.timeOrderedExp_mul_eq_of_agree`: two generators that agree on the range of
  an element commuting with one of them have evolutions that agree there.
* `QHam.FFHamModel.stepEvol_mul_pastProj`: one time step.
* `QHam.FFHamModel.W_apply`, `QHam.FFHamModel.evolution_apply`: causality of the fault-path
  operators and of the evolution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308): the classical computer is noiseless, so measurement
outcomes, once recorded, are not changed by the later evolution.
-/

open Matrix Finset

namespace NonMarkovianModel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
/-- Powers of two elements that agree on the range of `P`, the second commuting with `P`, agree
on the range of `P`. -/
theorem pow_mul_eq_of_agree {x y P : A} (hc : Commute P y) (h : x * P = y * P) (n : ℕ) :
    x ^ n * P = y ^ n * P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, ← hc.eq, ← mul_assoc, ih, mul_assoc, hc.eq, ← mul_assoc,
      ← pow_succ]

omit [NormOneClass A] in
/-- Steps of the evolutions of two generators that agree on the range of `P`, the second
commuting with `P`, agree on the range of `P`. -/
theorem stepExp_mul_eq_of_agree {x y P : A} (hc : Commute P y) (h : x * P = y * P) (Δ : ℝ) :
    stepExp x Δ * P = stepExp y Δ * P := by
  set c : ℂ := -(Δ : ℂ) * Complex.I
  have hc' : Commute P (c • y) := hc.smul_right c
  have h' : (c • x) * P = (c • y) * P := by rw [smul_mul_assoc, h, smul_mul_assoc]
  refine HasSum.unique ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • x)).mul_right P) ?_
  have := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • y)).mul_right P
  simp only [smul_mul_assoc, pow_mul_eq_of_agree hc' h'] at this ⊢
  exact this

omit [NormOneClass A] in
/-- The Riemann products of two generators that agree on the range of `P` on `[0, T)`, the
second commuting with `P`, agree on the range of `P`. -/
theorem riemann_mul_eq_of_agree {X Y : ℝ → A} {P : A} {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ s ∈ Set.Ico 0 T, Commute P (Y s)) (h : ∀ s ∈ Set.Ico 0 T, X s * P = Y s * P)
    (N : ℕ) : riemann X T N * P = riemann Y T N * P := by
  rcases hT.eq_or_lt with rfl | hT
  · rw [riemann_zero_time, riemann_zero_time]
  unfold riemann
  have key : ∀ n ≤ N, tprod (fun j => stepExp (X (j * (T / N))) (T / N)) n * P =
      tprod (fun j => stepExp (Y (j * (T / N))) (T / N)) n * P ∧
      Commute P (tprod (fun j => stepExp (Y (j * (T / N))) (T / N)) n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨rfl, Commute.one_right P⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hs := sample_mem_Ico hT (show n < N by omega)
      have hcn : Commute P (stepExp (Y (n * (T / N))) (T / N)) :=
        ((hc _ hs).smul_right _).exp_right
      refine ⟨?_, ?_⟩
      · rw [tprod_succ, tprod_succ, mul_assoc, ih1, ← ih2.eq, ← mul_assoc,
          stepExp_mul_eq_of_agree (hc _ hs) (h _ hs), mul_assoc, ih2.eq, mul_assoc]
      · rw [tprod_succ]
        exact hcn.mul_right ih2
  exact (key N le_rfl).1

/-- **Evolutions of generators that agree on the range of `P`.** If `X s * P = Y s * P` and `P`
commutes with `Y s` at all times, the time-ordered exponentials of `X` and `Y` agree after
multiplication by `P`. -/
theorem timeOrderedExp_mul_eq_of_agree {X Y : ℝ → A} {P : A} {T : ℝ} (hT : 0 ≤ T)
    (hX : ContinuousOn X (Set.Icc 0 T)) (hY : ContinuousOn Y (Set.Icc 0 T))
    (hc : ∀ s ∈ Set.Ico 0 T, Commute P (Y s)) (h : ∀ s ∈ Set.Ico 0 T, X s * P = Y s * P) :
    timeOrderedExp X T * P = timeOrderedExp Y T * P := by
  refine tendsto_nhds_unique ((tendsto_riemann hT hX).mul_const P) ?_
  simp only [riemann_mul_eq_of_agree hT hc h]
  exact (tendsto_riemann hT hY).mul_const P

end NonMarkovianModel

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

namespace FFHamModel

variable {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- **The projection onto a past of the record**: the component at a configuration is kept when
the cells of the locations performed before the time step `j` have the values of the register
`c`, and set to zero otherwise. -/
noncomputable def pastProj (j : ℕ) (c : lv.B.L → Bool) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  selOp (fun s : lv.B.L → Bool => decide (∀ l, M.time l < j → s l = c l))
    fun b => if b then 1 else 0

/-- The projection onto a past of the record, at a configuration. -/
theorem pastProj_apply (j : ℕ) (c : lv.B.L → Bool) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.pastProj j c Ψ p = if ∀ l, M.time l < j → p.1 l = c l then Ψ p else 0 := by
  rw [pastProj, selOp_apply]
  by_cases h : ∀ l, M.time l < j → p.1 l = c l
  · rw [ite_eq_left h, decide_eq_true h]
    rfl
  · rw [ite_eq_right h, decide_eq_false h]
    rfl

-- SKEL unit=g15.magic_causal size=M route=terms of step j act on its cells, qubits and bath only
/-- **One time step is causal**: on the states whose cells of the earlier time steps are those of
the register `c`, the evolution of the step `j` with the coupling switched off outside `Ξ` is
that of the model of the record decoded from `c`. -/
theorem stepEvol_mul_pastProj (hg : IGood A lv) (Ξ : Finset (Option lv.B.L)) {j : ℕ}
    (hj : j < M.steps) (c : lv.B.L → Bool) :
    timeOrderedExp (fun s => ∑ i, blockTerms M.HS M.HB M.hSB M.cloc Ξ j i s) 1 *
        M.pastProj j c =
      (M.slice (lv.dec (regRec lv.B.prog c))).stepEvol Ξ j * M.pastProj j c := by
  sorry

-- SKEL unit=g15.magic_causal size=M route=induction on the steps with pastProj of the register p
/-- **The evolution with the coupling switched off outside `Ξ` is causal.** -/
theorem switchedEvolution_apply (hg : IGood A lv) (Ξ : Finset (Option lv.B.L))
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ Ψ p =
      switchedEvolution (M.slice (lv.dec (regRec lv.B.prog p.1))).HS M.HB M.hSB M.cloc
        M.steps Ξ Ψ p := by
  sorry

/-- **The fault-path operators with feed-forward are causal**: at a configuration `p`, the
fault-path operator of `Ω` is that of the Hamiltonian model of the circuit of the record decoded
from the register of `p`. -/
theorem W_apply (hg : IGood A lv) (Ω : Finset lv.B.L) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.W Ω Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).W Ω Ψ p := by
  simp only [W, HamModel.W, limitW, FunLike.coe_sum, Finset.sum_apply,
    WithLp.ofLp_sum, FunLike.coe_smul, Pi.smul_apply, WithLp.ofLp_smul]
  exact sum_congr rfl fun Ξ _ => by rw [M.switchedEvolution_apply hg]; rfl

/-- **The evolution with feed-forward is causal**: at a configuration `p` it is the evolution of
the Hamiltonian model of the circuit of the record decoded from the register of `p`. -/
theorem evolution_apply (hg : IGood A lv) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.evolution Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).evolution Ψ p := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact Subsingleton.elim _ _
  rw [← M.sum_W, ← HamModel.sum_W]
  simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum]
  exact sum_congr rfl fun Ω _ => M.W_apply hg Ω Ψ p

end FFHamModel

end QHam
