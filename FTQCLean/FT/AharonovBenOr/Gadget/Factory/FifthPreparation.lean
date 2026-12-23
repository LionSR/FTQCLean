/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.ZeroLabelEncoder
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual

/-!
# Native state preparation for the fifth block

Start all m physical dits in zero. Apply a Fourier gate at each of
the d information sites, then fill the other sites with the verified
systematic SUM schedule. The information sites belong to the output
codeword, so no coefficient register needs to be discarded.
-/

open Matrix Finset QuantumCircuit Module
open scoped Kronecker
open FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.FifthPreparation

open ZeroLabelEncoder
open FeedbackGate

variable {I R : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

private noncomputable def amplitude : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹

/-- Onsite Fourier only on the selected output sites. -/
noncomputable def seedFourier (e : Fin d ↪ I) :
    UnitaryCircuit (Geometry.sites I) (fun _ : I => ZMod p) := by
  classical
  refine UnitaryCircuit.onsite
    (fun i => if i ∈ Set.range e then weightedFourier p 1 else 1) ?_
  intro i
  split_ifs
  · exact weightedFourier_unitary p 1
  · exact one_mem _

private theorem weightedFourier_zero (a : ZMod p) : weightedFourier p 1 a 0 = amplitude p := by
  rw [weightedFourier_apply]
  simp [amplitude]

open scoped Classical in
theorem seedFourier_zero (e : Fin d ↪ I) (x : Word I p) :
    (seedFourier p e).op x 0 =
      if ∀ i ∉ Set.range e, x i = 0 then amplitude p ^ d else 0 := by
  classical
  rw [seedFourier, UnitaryCircuit.op_onsite, Matrix.piKronecker_apply]
  by_cases hx : ∀ i ∉ Set.range e, x i = 0
  · rw [ite_eq_left hx]
    have hi (i : I) :
        (if i ∈ Set.range e then weightedFourier p 1 else 1) (x i) ((0 : Word I p) i) =
          if i ∈ Set.range e then amplitude p else 1 := by
      split_ifs with h
      · exact weightedFourier_zero p _
      · rw [Matrix.one_apply, hx i h]
        exact ite_eq_left rfl
    rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, one_pow, mul_one]
    have hS : (Finset.univ : Finset I).filter (fun i => i ∈ Set.range e) =
        (Finset.univ : Finset (Fin d)).map e := by
      ext i
      simp [Set.mem_range]
    rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hx]
    push Not at hx
    obtain ⟨i, hi, hn⟩ := hx
    apply Finset.prod_eq_zero (mem_univ i)
    rw [ite_eq_right hi, Matrix.one_apply]
    exact ite_eq_right hn

omit [DecidableEq I] [Fintype I] in
private theorem amplitude_eq (C : AddSubgroup (Word I p)) (hcard : Nat.card C = p ^ d) :
    syndromeAmplitude C = amplitude p ^ d := by
  have hs (n : ℕ) : Real.sqrt ((p : ℝ) ^ n) = (Real.sqrt p) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), ih, pow_succ]
  rw [syndromeAmplitude, hcard, Nat.cast_pow, hs, Complex.ofReal_inv, Complex.ofReal_pow,
    amplitude, inv_pow]

/-- The actual matrix of the preparation after allocating a blank output
block. The right factor is the onsite Fourier layer and the left factor
is the physical chronological SUM fill. -/
noncomputable def preparationOp (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) : Matrix (Word I p) (Word I p) ℂ :=
  eval ((schedule e (encode α ha h₀ e)).map FeedbackGate.addressed) * (seedFourier p e).op

/-- The fifth block is prepared in the published polynomial |S0> state,
including its exact amplitudes, rather than only the right classical support. -/
theorem preparationOp_zero (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (y : Word I p) :
    preparationOp p α ha h₀ e y 0 = polynomialLabelKet α h₀ d 0 y := by
  classical
  let E := schedulePerm (schedule e (encode α ha h₀ e))
  have hcard : Nat.card (zeroLabelCode α h₀ d).toAddSubgroup = p ^ d := by
    change Nat.card (zeroLabelCode α h₀ d) = _
    rw [← Nat.card_congr (encodeEquiv α ha h₀ e).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [preparationOp, FeedbackGate.eval_addressed, Qudit.permMatrix_mul_apply, seedFourier_zero,
    polynomialLabelKet, show (fun _ : I => (0 : ZMod p)) = 0 from rfl, sub_zero,
    syndromeTarget, amplitude_eq p _ hcard]
  have h : (∀ i ∉ Set.range e, (E.symm y) i = 0) ↔ y ∈ zeroLabelCode α h₀ d := by
    constructor
    · intro hs
      have he := schedule_on_seeds α ha h₀ e (E.symm y) hs
      change E (E.symm y) = _ at he
      rw [Equiv.apply_symm_apply] at he
      rw [he]
      exact encode_mem α ha h₀ e _
    · intro hy
      let x : Word I p := fun i => if i ∈ Set.range e then y i else 0
      have hx (i : I) (hi : i ∉ Set.range e) : x i = 0 := ite_eq_right hi
      have hr : readSeeds e x = readSeeds e y := by
        funext j
        exact ite_eq_left (show e j ∈ Set.range e from ⟨j, rfl⟩)
      have he := schedule_on_seeds α ha h₀ e x hx
      change E x = encode α ha h₀ e (readSeeds e x) at he
      rw [hr, encode_readSeeds α ha h₀ e hy] at he
      simpa only [← he, Equiv.symm_apply_apply] using hx
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

/-- Physical fifth resource attachment with arbitrary untouched reference. -/
noncomputable def prepare (R : Type) [DecidableEq R] (α : I → ZMod p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) :
    KrausFamily R (R × Word I p) :=
  KrausFamily.attach R (fun _ : Unit => fun y => preparationOp p α ha h₀ e y 0)

variable [DecidableEq R]

theorem prepare_eq (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) :
    prepare p R α ha h₀ e = KrausFamily.attach R (fun _ : Unit => polynomialLabelKet α h₀ d 0) := by
  unfold prepare
  congr 1
  exact funext fun _ => funext (preparationOp_zero p α ha h₀ e)

theorem prepare_isTP [Fintype R] (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) : (prepare p R α ha h₀ e).IsTP := by
  rw [prepare_eq]
  apply KrausFamily.isTP_attach
  rw [Fintype.sum_unique]
  simp only [dotProduct, polynomialLabelKet, Pi.star_apply,
    show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
  exact syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup

end FTQCLean.AharonovBenOr.FifthPreparation
