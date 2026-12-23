/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.DegreeReduction
import FTQCLean.Circuit.ReversibleArithmetic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-!
# Ideal coherent degree reduction on the polynomial code

This verifies the superposition step in the preprint's §5.3. The same
ancillary superposition is present after the operation, and addition on
the target fiber permutes its summands. The source is not measured.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Bounded-degree polynomials with fixed evaluation at zero. -/
def PolyFiber (K : Type) [Field K] (d : Nat) (a : K) :=
  {p : degreeLT K (d + 1) // p.val.eval 0 = a}

namespace PolyFiber

noncomputable instance [Fintype K] [DecidableEq K] (d : Nat) :
    Fintype (degreeLT K (d + 1)) :=
  Fintype.ofEquiv (Fin (d + 1) → K) (degreeLTEquiv K (d + 1)).toEquiv.symm

noncomputable instance [Fintype K] [DecidableEq K] (d : Nat) (a : K) :
    Fintype (PolyFiber K d a) :=
  inferInstanceAs (Fintype {p : degreeLT K (d + 1) // p.val.eval 0 = a})

def poly {d : Nat} {a : K} (p : PolyFiber K d a) : K[X] := p.val.val

@[simp] theorem eval_zero {d : Nat} {a : K} (p : PolyFiber K d a) :
    p.poly.eval 0 = a := p.property

theorem natDegree_le {d : Nat} {a : K} (p : PolyFiber K d a) :
    p.poly.natDegree ≤ d := by
  have hp := Polynomial.mem_degreeLT.mp p.val.property
  by_cases h : p.poly = 0
  · simp [h]
  · change p.poly.degree < (d + 1 : Nat) at hp
    rw [degree_eq_natDegree h] at hp
    exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hp)

noncomputable def translate {d : Nat} {a : K} (δ : degreeLT K (d + 1)) :
    PolyFiber K d a ≃ PolyFiber K d (a + δ.val.eval 0) where
  toFun p := ⟨p.val + δ, by simp [← p.property]⟩
  invFun p := ⟨p.val - δ, by simp [eval_sub, p.property]⟩
  left_inv p := Subtype.ext (add_sub_cancel_right _ _)
  right_inv p := Subtype.ext (sub_add_cancel _ _)

end PolyFiber

/-- Coordinate action on amplitudes of an exact reversible basis
permutation. -/
def permuteAmplitude {B : Type} (e : B ≃ B) (ψ : B → ℂ) : B → ℂ :=
  fun b => ψ (e.symm b)

noncomputable def basisKet {B : Type} (b : B) : B → ℂ := by
  classical
  exact fun a => if b = a then 1 else 0

theorem permuteAmplitude_basisKet {B : Type} (e : B ≃ B) (b : B) :
    permuteAmplitude e (basisKet b) = basisKet (e b) := by
  classical
  funext a
  simp [permuteAmplitude, basisKet, Equiv.eq_symm_apply]

/-- Draw opening columns from the zero fiber and a target from the
requested fiber, all with the same coefficient. -/
noncomputable def reductionAmplitude [Fintype K] [DecidableEq K]
    (α : I → K) (β : J → K) (f : K[X]) (d : Nat) (b : K) :
    ReductionBasis K I J → ℂ :=
  ∑ a : I → PolyFiber K d 0, ∑ g : PolyFiber K d b,
    basisKet (fun j => f.eval (α j), fun i j => (a j).poly.eval (β i),
      fun i => g.poly.eval (β i))

private noncomputable def shiftFor (α : I → K) (f : K[X]) {d : Nat}
    (a : I → PolyFiber K d 0) : degreeLT K (d + 1) :=
  ⟨reducedTarget α f 0 (fun j => (a j).poly), by
    apply Polynomial.mem_degreeLT.mpr
    have h := reducedTarget_degree α f 0 (fun j => (a j).poly)
      (by simp : (0 : K[X]).natDegree ≤ d) (fun j => (a j).natDegree_le)
    exact (degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast Nat.lt_succ_self d)⟩

private theorem shiftFor_eval_zero (α : I → K) (f : K[X]) {d : Nat}
    (a : I → PolyFiber K d 0) :
    (shiftFor α f a).val.eval 0 = f.eval 0 := by
  have h := reducedTarget_eval_zero α f 0 (fun j => (a j).poly)
    (fun j => (a j).eval_zero)
  simpa [shiftFor] using h

/-- Ideal degree reduction on the complete unnormalized amplitude sum.
In particular, no ancillary which-coordinate information remains when
the source, opening columns and target start in the stipulated fibers. -/
theorem degreeReduction_amplitude [Fintype K] [DecidableEq K]
    (α : I → K) (hα : Function.Injective α) (β : J → K) (f : K[X])
    (hf : f.degree < Fintype.card I) (d : Nat) (b : K) :
    permuteAmplitude (degreeReductionPerm (zeroWeight α)) (reductionAmplitude α β f d b) =
      reductionAmplitude α β f d (b + f.eval 0) := by
  classical
  unfold reductionAmplitude
  funext x
  simp only [permuteAmplitude, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  let δ := shiftFor α f a
  have hδ : δ.val.eval 0 = f.eval 0 := shiftFor_eval_zero α f a
  let e : PolyFiber K d b ≃ PolyFiber K d (b + f.eval 0) :=
    (PolyFiber.translate δ).trans (Equiv.cast (by rw [hδ]))
  let F : PolyFiber K d (b + f.eval 0) → ℂ := fun g =>
    basisKet (fun j => f.eval (α j), fun i j => (a j).poly.eval (β i),
      fun i => g.poly.eval (β i)) x
  rw [← e.sum_comp F]
  apply Finset.sum_congr rfl
  intro g _
  have he := degreeReductionPerm_eval α hα β f g.poly (fun j => (a j).poly) hf
  have h := congrFun (permuteAmplitude_basisKet (degreeReductionPerm (zeroWeight α))
    (fun j => f.eval (α j), fun i j => (a j).poly.eval (β i), fun i => g.poly.eval (β i))) x
  rw [he] at h
  change _ = F (e g)
  have hg : (e g).poly = reducedTarget α f g.poly (fun j => (a j).poly) := by
    have hcast : ∀ (c c' : K) (hc : c = c') (z : PolyFiber K d c),
        (Equiv.cast (congrArg (PolyFiber K d) hc) z).poly = z.poly := by
      intro c c' hc
      subst c'
      intro z
      rfl
    have hlabel : b + δ.val.eval 0 = b + f.eval 0 := congrArg (b + ·) hδ
    change (Equiv.cast (congrArg (PolyFiber K d) hlabel) ((PolyFiber.translate δ) g)).poly = _
    rw [hcast _ _ hlabel]
    change g.poly + reducedTarget α f 0 (fun j => (a j).poly) = _
    simp [reducedTarget, add_assoc]
  simpa only [F, hg, permuteAmplitude] using h

/-- The transformation does not depend on the representative polynomial
of a fixed source label; it acts coherently on arbitrary input amplitudes
in that fiber. The same proof also applies when those amplitudes are the
columns of a reference-entangled state. -/
theorem degreeReduction_coherent_source [Fintype K] [DecidableEq K]
    (α : I → K) (hα : Function.Injective α) (β : J → K) {dSource : Nat}
    (hdeg : dSource < Fintype.card I) (d : Nat) (a b : K)
    (amplitude : PolyFiber K dSource a → ℂ) :
    permuteAmplitude (degreeReductionPerm (zeroWeight α))
      (∑ f, amplitude f • reductionAmplitude α β f.poly d b) =
      ∑ f, amplitude f • reductionAmplitude α β f.poly d (b + a) := by
  classical
  funext x
  simp only [permuteAmplitude, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro f _
  have hf : f.poly.degree < Fintype.card I :=
    (degree_le_of_natDegree_le f.natDegree_le).trans_lt (by exact_mod_cast hdeg)
  have he := congrFun (degreeReduction_amplitude α hα β f.poly hf d b) x
  rw [PolyFiber.eval_zero] at he
  simp only [permuteAmplitude] at he
  rw [he]

/-- The basis permutation acts by its actual matrix on the coherent
encoded-source superposition, not just on a sampled basis label. -/
theorem degreeReduction_matrix_coherent_source [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J]
    (α : I → K) (hα : Function.Injective α) (β : J → K) {dSource : Nat}
    (hdeg : dSource < Fintype.card I) (d : Nat) (a b : K)
    (amplitude : PolyFiber K dSource a → ℂ) :
    (ReversibleArithmetic.forwardMatrix (degreeReductionPerm (zeroWeight α))).mulVec
      (∑ f, amplitude f • reductionAmplitude α β f.poly d b) =
      ∑ f, amplitude f • reductionAmplitude α β f.poly d (b + a) := by
  rw [ReversibleArithmetic.forwardMatrix_mulVec]
  exact degreeReduction_coherent_source α hα β hdeg d a b amplitude

end FTQCLean.AharonovBenOr
