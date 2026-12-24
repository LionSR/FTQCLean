/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness

/-!
# Fourier duality and degree reduction

The weighted Fourier transform exchanges polynomial codes of dual degrees, and degree reduction is
exact when the operations are ideal.
-/

section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-!
## Ideal open–interpolate–close degree reduction

For each source coordinate, open it into the corresponding ancillary
column, add the weighted interpolation of each row into the target,
and close the columns. The basis transformation is reversible and
returns the ancillary words exactly, while shifting the logical label
of the target. Noise at opening and closing is not covered here.
-/

/-- Open a source coordinate by adding it into every wire in its column. -/
def openColumns (source : I → K) (ancilla : J → I → K) : J → I → K :=
  fun i j => ancilla i j + source j

/-- Undo the coherent opening with the unchanged source data. -/
def closeColumns (source : I → K) (ancilla : J → I → K) : J → I → K :=
  fun i j => ancilla i j - source j

omit [Fintype I] [DecidableEq I] in
theorem close_open (s : I → K) (a : J → I → K) :
    closeColumns s (openColumns s a) = a := by
  funext i j
  exact add_sub_cancel_right (a i j) (s j)

/-- Add a weighted row sum into each target coordinate. -/
def rowAdd (c : I → K) (rows : J → I → K) (t : J → K) : J → K :=
  fun i => t i + ∑ j, c j * rows i j

/-- Physical labels of the three registers, with source unchanged. -/
abbrev ReductionBasis (K I J : Type) := (I → K) × (J → I → K) × (J → K)

/-- The ideal open–interpolate–close transformation is a permutation,
including on input strings outside the code. -/
noncomputable def degreeReductionPerm (c : I → K) :
    ReductionBasis K I J ≃ ReductionBasis K I J where
  toFun := fun (s, a, t) =>
    (s, closeColumns s (openColumns s a), rowAdd c (openColumns s a) t)
  invFun := fun (s, a, t) =>
    (s, a, fun i => t i - ∑ j, c j * openColumns s a i j)
  left_inv := by
    rintro ⟨s, a, t⟩
    simp [close_open, rowAdd]
  right_inv := by
    rintro ⟨s, a, t⟩
    simp only [close_open, Prod.mk.injEq, true_and]
    funext i
    exact sub_add_cancel (t i) _

/-- Polynomial describing the retained target after the coherent row
operation. The zero-coefficient label of the source is added as a
constant rather than importing its potentially high degree. -/
noncomputable def reducedTarget (α : I → K) (source target : K[X])
    (ancilla : I → K[X]) : K[X] :=
  target + (∑ j, C (zeroWeight α j) * ancilla j) + C (source.eval 0)

theorem reducedTarget_degree (α : I → K) (source target : K[X])
    (ancilla : I → K[X]) {d : Nat} (ht : target.natDegree ≤ d)
    (ha : ∀ j, (ancilla j).natDegree ≤ d) :
    (reducedTarget α source target ancilla).natDegree ≤ d := by
  unfold reducedTarget
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le ht
    exact natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      (natDegree_C_mul_le _ _).trans (ha j))
  · simp

theorem reducedTarget_eval_zero (α : I → K) (source target : K[X])
    (ancilla : I → K[X]) (ha : ∀ j, (ancilla j).eval 0 = 0) :
    (reducedTarget α source target ancilla).eval 0 = target.eval 0 + source.eval 0 := by
  simp [reducedTarget, eval_finsetSum, ha]

/-- Ideal action on a source word, a family of opening columns, and a
target word. This is the row algebra of §5.3 in the preprint. -/
theorem degreeReductionPerm_eval (α : I → K) (hα : Function.Injective α)
    (β : J → K) (f g : K[X]) (a : I → K[X]) (hf : f.degree < Fintype.card I) :
    degreeReductionPerm (J := J) (zeroWeight α)
      (fun j => f.eval (α j), fun i j => (a j).eval (β i), fun i => g.eval (β i)) =
    (fun j => f.eval (α j), fun i j => (a j).eval (β i),
      fun i => (reducedTarget α f g a).eval (β i)) := by
  simp only [degreeReductionPerm, Equiv.coe_fn_mk, close_open, Prod.mk.injEq, true_and]
  funext i
  simp only [rowAdd, openColumns, reducedTarget, eval_add, eval_C, eval_finsetSum, eval_mul]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, sum_zeroWeight_eval α hα f hf, add_assoc]

/-!
## Ideal coherent degree reduction on the polynomial code

This verifies the superposition step in the preprint's §5.3. The same
ancillary superposition is present after the operation, and addition on
the target fiber permutes its summands. The source is not measured.
-/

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

end

/-!
## Weighted Fourier duality of the Aharonov–Ben-Or polynomial code

Published §4.5 Claim 2 uses the weighted pairing from evaluation at zero.
The orthogonal of the zero-label subcode under this pairing is the
Reed–Solomon code of dimension `m - d`, so its degree bound is
`m - d - 1`. The weighted Fourier image is described on all basis words.
-/

section

open scoped Matrix Polynomial
open Matrix Module Polynomial

namespace FTQCLean.AharonovBenOr

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Coordinate-wise weighting in the standard duality pairing. -/
def weightedFourierWord (c : I → (ZMod p)ˣ) : (I → ZMod p) ≃ₗ[ZMod p] (I → ZMod p) where
  toFun y i := (c i : ZMod p) * y i
  invFun y i := (↑((c i)⁻¹) : ZMod p) * y i
  left_inv y := funext fun i => by
    change (↑((c i)⁻¹) : ZMod p) * ((c i : ZMod p) * y i) = y i
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv y := funext fun i => by
    change (c i : ZMod p) * ((↑((c i)⁻¹) : ZMod p) * y i) = y i
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' x y := funext fun i => by simp [mul_add]
  map_smul' t y := funext fun i => by simp [mul_left_comm]

omit [DecidableEq I] in
private theorem degree_mul_lt_card {d : ℕ} (hd : d < Fintype.card I)
    (f g : Polynomial (ZMod p)) (hf : f.natDegree ≤ d)
    (hg : g.degree < (Fintype.card I - d : ℕ)) :
    (f * g).degree < Fintype.card I := by
  by_cases h : g = 0
  · simp [h]
  have hgd := (Polynomial.natDegree_lt_iff_degree_lt h).mpr hg
  exact (Polynomial.degree_le_of_natDegree_le
    (Polynomial.natDegree_mul_le.trans (show f.natDegree + g.natDegree ≤
      Fintype.card I - 1 by omega))).trans_lt (by exact_mod_cast (show
        Fintype.card I - 1 < Fintype.card I by omega))

/-- Weighted image of the complementary-degree code is exactly the
standard dual of the zero-label subcode. -/
private theorem weightedReedSolomon_eq_dual (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) :
    (reedSolomon α (Fintype.card I - d)).map
        (weightedFourierWord (polynomialFourierWeights p α hα hα₀)).toLinearMap =
      (zeroLabelCode α hα₀ d).dual := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨y, hy, rfl⟩
    apply LinearCode.mem_dual.mpr
    intro x hx
    obtain ⟨f, hf, hf0, hfx⟩ := (mem_zeroLabelCode α hα₀).mp hx
    obtain ⟨g, hg, hgy⟩ := mem_reedSolomon.mp hy
    calc
      _ = ∑ i, (polynomialFourierWeights p α hα hα₀ i : ZMod p) *
          (f.eval (α i) * g.eval (α i)) := by
        apply Finset.sum_congr rfl
        intro i _
        change x i * ((polynomialFourierWeights p α hα hα₀ i : ZMod p) * y i) = _
        rw [← hfx i, ← hgy i]
        ring
      _ = f.eval 0 * g.eval 0 :=
        polynomialFourierWeights_pairing p α hα hα₀ f g (degree_mul_lt_card hd f g hf hg)
      _ = 0 := by rw [hf0, zero_mul]
  · rw [LinearEquiv.finrank_map_eq, finrank_reedSolomon hα (by omega)]
    have h := LinearCode.finrank_dual_add_finrank (zeroLabelCode α hα₀ d)
    rw [finrank_zeroLabelCode α hα₀ hα hd.le] at h
    omega

/-- The full weighted annihilator condition holds exactly on the code
of degree strictly below the complementary dimension. -/
theorem weightedAnnihilator_iff_reedSolomon (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (y : I → ZMod p) :
    (∀ x ∈ zeroLabelCode α hα₀ d,
        x ⬝ᵥ weightedFourierWord (polynomialFourierWeights p α hα hα₀) y = 0) ↔
      y ∈ reedSolomon α (Fintype.card I - d) := by
  rw [← LinearCode.mem_dual, ← weightedReedSolomon_eq_dual α hα hα₀ hd]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact (LinearEquiv.injective _ hxy) ▸ hx
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- The normalized basis amplitudes of the given polynomial code. The
underlying zero-label code and constant-word translation specify the
fiber at `a`. -/
noncomputable def polynomialLabelKet (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (a : ZMod p) (x : I → ZMod p) : ℂ :=
  syndromeTarget (zeroLabelCode α hα₀ d).toAddSubgroup (x - fun _ => a)

omit [Fintype I] [DecidableEq I] in
theorem mem_polynomialLabelFiber_iff (α : I → ZMod p) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (a : ZMod p) (x : I → ZMod p) :
    x - (fun _ => a) ∈ zeroLabelCode α hα₀ d ↔
      ∃ f : PolyFiber (ZMod p) d a, ∀ i, f.poly.eval (α i) = x i := by
  rw [mem_zeroLabelCode]
  constructor
  · rintro ⟨g, hg, hg₀, hgx⟩
    let f := g + Polynomial.C a
    have hf : f.natDegree ≤ d := Polynomial.natDegree_add_le_of_degree_le hg (by simp)
    let F : PolyFiber (ZMod p) d a :=
      ⟨⟨f, Polynomial.mem_degreeLT.mpr
        ((Polynomial.degree_le_of_natDegree_le hf).trans_lt (by
          exact_mod_cast Nat.lt_succ_self d))⟩,
        by simp [f, hg₀]⟩
    refine ⟨F, fun i => ?_⟩
    change f.eval (α i) = x i
    rw [show f = g + Polynomial.C a from rfl, eval_add, eval_C, hgx i]
    exact sub_add_cancel (x i) a
  · rintro ⟨f, hf⟩
    refine ⟨f.poly - Polynomial.C a, ?_, by simp, fun i => by simp [hf i]⟩
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le f.natDegree_le (by simp))

omit [Fintype I] [DecidableEq I] in
private theorem card_code [Finite I] (C : LinearCode (ZMod p) I) :
    Nat.card C.toAddSubgroup = p ^ finrank (ZMod p) C := by
  let : Fintype C := Fintype.ofFinite C
  change Nat.card C = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := C), ZMod.card]

open scoped Classical in
private theorem sum_codeCharacter (C : LinearCode (ZMod p) I) (y : I → ZMod p) :
    (∑ x : I → ZMod p, if x ∈ C then QuditPauli.phaseChar p (x ⬝ᵥ y) else 0) =
      if y ∈ C.dual then (Nat.card C : ℂ) else 0 := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let f : C →+ ZMod p :=
    { toFun := fun x => x.val ⬝ᵥ y
      map_zero' := by simp
      map_add' := fun x z => by
        change (x.val + z.val) ⬝ᵥ y = x.val ⬝ᵥ y + z.val ⬝ᵥ y
        rw [add_dotProduct] }
  let ψ := (QuditPauli.phaseChar p).compAddMonoidHom f
  rw [← Finset.sum_filter,
    Finset.sum_subtype (p := fun x : I → ZMod p => x ∈ C) _ (fun x => by simp)]
  change (∑ x : C, ψ x) = _
  by_cases h : y ∈ C.dual
  · rw [ite_eq_left h, Nat.card_eq_fintype_card]
    have hψ (x : C) : ψ x = 1 := by
      change QuditPauli.phaseChar p (x.val ⬝ᵥ y) = 1
      rw [LinearCode.mem_dual.mp h x.val x.property, AddChar.map_zero_eq_one]
    simp [hψ]
  · rw [ite_eq_right h]
    apply AddChar.sum_eq_zero_of_ne_one
    intro hψ
    apply h
    apply LinearCode.mem_dual.mpr
    intro x hx
    have he := DFunLike.congr_fun hψ (⟨x, hx⟩ : C)
    change QuditPauli.phaseChar p (x ⬝ᵥ y) = 1 at he
    rw [← (QuditPauli.phaseChar p).map_zero_eq_one] at he
    exact ZMod.injective_stdAddChar he

open scoped Classical in
/-- Root-of-unity sum over the actual weighted dual, with exact cancellation
for every word off the polynomial support. -/
theorem polynomialDual_characterSum (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (y : I → ZMod p) :
    let z := weightedFourierWord (polynomialFourierWeights p α hα hα₀) y
    (∑ x : I → ZMod p,
      if x ∈ zeroLabelCode α hα₀ d then QuditPauli.phaseChar p (x ⬝ᵥ z) else 0) =
      if y ∈ reedSolomon α (Fintype.card I - d) then (p : ℂ) ^ d else 0 := by
  dsimp only
  rw [sum_codeCharacter]
  simp only [LinearCode.mem_dual, weightedAnnihilator_iff_reedSolomon α hα hα₀ hd]
  have hcard := card_code (zeroLabelCode α hα₀ d)
  rw [finrank_zeroLabelCode α hα₀ hα hd.le] at hcard
  exact ite_congr rfl (fun _ => by exact_mod_cast hcard) (fun _ => rfl)

private noncomputable def quditAmplitude (p : ℕ) : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹

private theorem syndromeAmplitude_eq_pow {W : Type} [AddCommGroup W]
    (C : AddSubgroup W) {p k : ℕ} (h : Nat.card C = p ^ k) :
    syndromeAmplitude C = quditAmplitude p ^ k := by
  have hs (n : ℕ) : Real.sqrt ((p : ℝ) ^ n) = (Real.sqrt p) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), ih, pow_succ]
  rw [syndromeAmplitude, h, Nat.cast_pow, hs, Complex.ofReal_inv,
    Complex.ofReal_pow, quditAmplitude, inv_pow]

private theorem fourierScale_mul_card (p : ℕ) [Fact p.Prime] {m d : ℕ} (hd : d ≤ m) :
    quditAmplitude p ^ m * quditAmplitude p ^ d * (p : ℂ) ^ d = quditAmplitude p ^ (m - d) := by
  let s := quditAmplitude p
  have h : s ^ 2 * (p : ℂ) = 1 := by
    unfold s quditAmplitude
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  change s ^ m * s ^ d * (p : ℂ) ^ d = s ^ (m - d)
  calc
    _ = (s ^ (m - d) * s ^ d) * s ^ d * (p : ℂ) ^ d := by
      have hpow : s ^ m = s ^ (m - d) * s ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hd]
      rw [← hpow]
    _ = s ^ (m - d) * (s ^ 2 * (p : ℂ)) ^ d := by
      rw [pow_two, mul_pow, mul_pow]
      ring
    _ = _ := by rw [h, one_pow, mul_one]

private theorem polynomialKernel_word (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (x y : I → ZMod p) :
    let c := polynomialFourierWeights p α hα hα₀
    (weightedFourierCircuit p c).op y x =
      quditAmplitude p ^ Fintype.card I *
        QuditPauli.phaseChar p (x ⬝ᵥ weightedFourierWord c y) := by
  dsimp only
  rw [weightedFourierCircuit_op, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← AddChar.map_sum_eq_prod]
  unfold quditAmplitude
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change _ = x i * ((polynomialFourierWeights p α hα hα₀ i : ZMod p) * y i)
  ring

open scoped Classical in
/-- Exact output amplitude on every physical word. A word outside the
complementary-degree code has zero amplitude. On a supported word the
constant term is reconstructed by the same interpolation weights. -/
theorem polynomialFourier_labelKet_apply (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (a : ZMod p)
    (y : I → ZMod p) :
    let c := polynomialFourierWeights p α hα hα₀
    let z := weightedFourierWord c y
    let C := reedSolomon α (Fintype.card I - d)
    ((weightedFourierCircuit p c).op.mulVec (polynomialLabelKet α hα₀ d a)) y =
      if y ∈ C then
        syndromeAmplitude C.toAddSubgroup * QuditPauli.phaseChar p ((fun _ => a) ⬝ᵥ z)
      else 0 := by
  dsimp only
  let c := polynomialFourierWeights p α hα hα₀
  let z := weightedFourierWord c y
  let C := zeroLabelCode α hα₀ d
  let s : I → ZMod p := fun _ => a
  let D := reedSolomon α (Fintype.card I - d)
  let b := quditAmplitude p ^ Fintype.card I * QuditPauli.phaseChar p (s ⬝ᵥ z) *
    syndromeAmplitude C.toAddSubgroup
  have hin :
      (∑ x, (weightedFourierCircuit p c).op y x * polynomialLabelKet α hα₀ d a x) =
        ∑ x, b * (if x ∈ C then QuditPauli.phaseChar p (x ⬝ᵥ z) else 0) := by
    symm
    apply Fintype.sum_equiv (Equiv.addRight s)
    intro x
    change _ = (weightedFourierCircuit p c).op y (x + s) *
      syndromeTarget C.toAddSubgroup (x + s - s)
    rw [add_sub_cancel_right, polynomialKernel_word, add_dotProduct,
      AddChar.map_add_eq_mul]
    by_cases hx : x ∈ C
    · simp [syndromeTarget, hx, b, z, c]
      ring
    · simp [syndromeTarget, hx]
  change (∑ x, (weightedFourierCircuit p c).op y x * polynomialLabelKet α hα₀ d a x) = _
  rw [hin, ← Finset.mul_sum, polynomialDual_characterSum α hα hα₀ hd y]
  have hC : Nat.card C.toAddSubgroup = p ^ d :=
    (card_code C).trans (congrArg (fun n => p ^ n) (finrank_zeroLabelCode α hα₀ hα hd.le))
  have hD : Nat.card D.toAddSubgroup = p ^ (Fintype.card I - d) :=
    (card_code D).trans (congrArg (fun n => p ^ n) (finrank_reedSolomon hα (Nat.sub_le _ _)))
  by_cases hy : y ∈ D
  · simp only [D] at hy
    rw [ite_eq_left hy, ite_eq_left hy]
    change b * (p : ℂ) ^ d = syndromeAmplitude D.toAddSubgroup *
      QuditPauli.phaseChar p (s ⬝ᵥ z)
    dsimp only [b]
    rw [syndromeAmplitude_eq_pow _ hC, syndromeAmplitude_eq_pow _ hD]
    calc
      _ = (quditAmplitude p ^ Fintype.card I * quditAmplitude p ^ d * (p : ℂ) ^ d) *
          QuditPauli.phaseChar p (s ⬝ᵥ z) := by ring
      _ = _ := by rw [fourierScale_mul_card p hd.le]
  · simp only [D] at hy
    rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

/-- Claim 2 on an evaluated dual-degree word. The matrix entry is the
logical Fourier coefficient times the normalized amplitude in its fiber. -/
theorem polynomialFourier_labelKet_eval (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (a : ZMod p)
    {b : ZMod p} (f : PolyFiber (ZMod p) (Fintype.card I - d - 1) b) :
    ((weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op.mulVec
      (polynomialLabelKet α hα₀ d a)) (fun i => f.poly.eval (α i)) =
      Qudit.fourier p b a *
        polynomialLabelKet α hα₀ (Fintype.card I - d - 1) b (fun i => f.poly.eval (α i)) := by
  let y : I → ZMod p := fun i => f.poly.eval (α i)
  let C := zeroLabelCode α hα₀ (Fintype.card I - d - 1)
  let D := reedSolomon α (Fintype.card I - d)
  have hfdeg : f.poly.degree < (Fintype.card I - d : ℕ) :=
    (Polynomial.degree_le_of_natDegree_le f.natDegree_le).trans_lt
      (by exact_mod_cast (show Fintype.card I - d - 1 < Fintype.card I - d by omega))
  have hy : y ∈ D := mem_reedSolomon.mpr ⟨f.poly, hfdeg, fun _ => rfl⟩
  have hφ : (fun _ => a) ⬝ᵥ weightedFourierWord (polynomialFourierWeights p α hα hα₀) y =
      b * a := by
    calc
      _ = a * ∑ i, zeroWeight α i * f.poly.eval (α i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rfl
      _ = _ := by
        rw [sum_zeroWeight_eval α hα f.poly
          (hfdeg.trans_le (by exact_mod_cast Nat.sub_le (Fintype.card I) d)),
          PolyFiber.eval_zero, mul_comm]
  have hC : Nat.card C.toAddSubgroup = p ^ (Fintype.card I - d - 1) :=
    (card_code C).trans (congrArg (fun n => p ^ n)
      (finrank_zeroLabelCode α hα₀ hα (by omega)))
  have hD : Nat.card D.toAddSubgroup = p ^ (Fintype.card I - d) :=
    (card_code D).trans (congrArg (fun n => p ^ n) (finrank_reedSolomon hα (Nat.sub_le _ _)))
  have hmem : y - (fun _ => b) ∈ C :=
    (mem_polynomialLabelFiber_iff α hα₀ _ b y).mpr ⟨f, fun _ => rfl⟩
  rw [polynomialFourier_labelKet_apply α hα hα₀ hd, ite_eq_left hy, hφ]
  change syndromeAmplitude D.toAddSubgroup * QuditPauli.phaseChar p (b * a) =
    Qudit.fourier p b a * syndromeTarget C.toAddSubgroup (y - fun _ => b)
  rw [syndromeTarget, ite_eq_left (show y - (fun _ => b) ∈ C.toAddSubgroup from hmem),
    syndromeAmplitude_eq_pow _ hC, syndromeAmplitude_eq_pow _ hD]
  change quditAmplitude p ^ (Fintype.card I - d) * QuditPauli.phaseChar p (b * a) =
    (quditAmplitude p * QuditPauli.phaseChar p (b * a)) *
      quditAmplitude p ^ (Fintype.card I - d - 1)
  have hp : quditAmplitude p ^ (Fintype.card I - d) =
      quditAmplitude p ^ (Fintype.card I - d - 1) * quditAmplitude p := by
    rw [← pow_succ, show Fintype.card I - d - 1 + 1 = Fintype.card I - d by omega]
  rw [hp]
  ring

omit [DecidableEq I] in
private theorem fiberLabel_eq_of_word (α : I → ZMod p) (hα : Function.Injective α)
    {d : ℕ} (hd : d < Fintype.card I) {b c : ZMod p}
    (f : PolyFiber (ZMod p) d b) (g : PolyFiber (ZMod p) d c)
    (h : ∀ i, f.poly.eval (α i) = g.poly.eval (α i)) : b = c := by
  classical
  have hf := (Polynomial.degree_le_of_natDegree_le f.natDegree_le).trans_lt
    (show (d : WithBot ℕ) < Fintype.card I by exact_mod_cast hd)
  have hg := (Polynomial.degree_le_of_natDegree_le g.natDegree_le).trans_lt
    (show (d : WithBot ℕ) < Fintype.card I by exact_mod_cast hd)
  rw [← f.eval_zero, ← g.eval_zero, ← sum_zeroWeight_eval α hα f.poly hf,
    ← sum_zeroWeight_eval α hα g.poly hg]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- Claim 2 as an equality of vectors, with the complete encoded logical
Fourier superposition and the exact complementary degree. -/
theorem polynomialFourier_labelKet_eq_sum (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (a : ZMod p) :
    (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op.mulVec
      (polynomialLabelKet α hα₀ d a) =
      fun y => ∑ b : ZMod p, Qudit.fourier p b a *
        polynomialLabelKet α hα₀ (Fintype.card I - d - 1) b y := by
  funext y
  let e := Fintype.card I - d - 1
  let D := reedSolomon α (Fintype.card I - d)
  have he : e < Fintype.card I := by dsimp [e]; omega
  have hzero (b : ZMod p) (h : ¬ ∃ f : PolyFiber (ZMod p) e b, ∀ i, f.poly.eval (α i) = y i) :
      polynomialLabelKet α hα₀ e b y = 0 := by
    have hn := mt (mem_polynomialLabelFiber_iff α hα₀ e b y).mp h
    exact ite_eq_right (show y - (fun _ => b) ∉ (zeroLabelCode α hα₀ e).toAddSubgroup from hn)
  by_cases hy : y ∈ D
  · obtain ⟨g, hg, hgy⟩ := mem_reedSolomon.mp hy
    let b := g.eval 0
    let G : PolyFiber (ZMod p) e b := ⟨⟨g, Polynomial.mem_degreeLT.mpr (by
      rwa [show e + 1 = Fintype.card I - d by dsimp [e]; omega])⟩, rfl⟩
    have hG : (fun i => G.poly.eval (α i)) = y := funext hgy
    rw [Finset.sum_eq_single b]
    · rw [← hG]
      exact polynomialFourier_labelKet_eval α hα hα₀ hd a G
    · intro c _ hcb
      rw [hzero c, mul_zero]
      rintro ⟨F, hF⟩
      exact hcb (fiberLabel_eq_of_word α hα he F G (fun i => (hF i).trans (hgy i).symm))
    · simp
  · rw [polynomialFourier_labelKet_apply α hα hα₀ hd, ite_eq_right hy]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [hzero b, mul_zero]
    rintro ⟨F, hF⟩
    apply hy
    exact mem_reedSolomon.mpr ⟨F.poly,
      (Polynomial.degree_le_of_natDegree_le F.natDegree_le).trans_lt (by
        exact_mod_cast (show e < Fintype.card I - d by dsimp [e]; omega)), hF⟩

/-- Fourier converts the supplied zero-label state to the normalized
uniform target that the SUM syndrome half-round consumes. -/
theorem polynomialFourier_zeroLabel_eq_target (α : I → ZMod p) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) :
    (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op.mulVec
      (polynomialLabelKet α hα₀ d 0) =
      syndromeTarget (reedSolomon α (Fintype.card I - d)).toAddSubgroup := by
  funext y
  rw [polynomialFourier_labelKet_apply α hα hα₀ hd]
  simp [syndromeTarget]
  rfl

/-- At the published block length the degree-twice-zero ancilla rotates
to the degree-d target code used by the dit-flip check. -/
theorem polynomialFourier_zeroLabel_twiceDegree_eq_target
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) :
    (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op.mulVec
      (polynomialLabelKet α hα₀ (2 * d) 0) =
      syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup := by
  rw [polynomialFourier_zeroLabel_eq_target α hα hα₀ (by omega),
    show Fintype.card I - 2 * d = d + 1 by omega]

/-- The zero-label state of degree d supplies the degree-twice-d target
code for syndrome extraction in the rotated basis. -/
theorem polynomialFourier_zeroLabel_eq_twiceDegree_target
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) :
    (weightedFourierCircuit p (polynomialFourierWeights p α hα hα₀)).op.mulVec
      (polynomialLabelKet α hα₀ d 0) =
      syndromeTarget (reedSolomon α (2 * d + 1)).toAddSubgroup := by
  rw [polynomialFourier_zeroLabel_eq_target α hα hα₀ (by omega),
    show Fintype.card I - d = 2 * d + 1 by omega]

end FTQCLean.AharonovBenOr

end

/-!
## Exact influence at the opening/interpolation boundary

Aharonov–Ben-Or insert error correction before the transverse row
operation. These identities separate a row-local perturbation from a
whole erroneous column. In the ideal algebra an erroneous column can
affect every target coordinate. This is not a counterexample to the
corrected procedure.
-/

section

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Change one entry of the opened register before interpolation.
Every target row except that entry's own row is unchanged. -/
theorem rowAdd_entry_delta [DecidableEq J] (c : I → K) (rows : J → I → K)
    (t : J → K) (i₀ : J) (j₀ : I) (δ : K) (i : J) :
    rowAdd c (fun u j => rows u j + if u = i₀ ∧ j = j₀ then δ else 0) t i =
      rowAdd c rows t i + if i = i₀ then c j₀ * δ else 0 := by
  unfold rowAdd
  simp_rw [mul_add, Finset.sum_add_distrib, add_assoc]
  congr 1
  by_cases hi : i = i₀
  · simp [hi, mul_ite, sum_ite_eq']
  · simp [hi]

/-- In contrast, an error shared by all entries in one opened column
adds the same nonzero offset to every output row (when its weighted
amplitude is nonzero). -/
theorem rowAdd_column_delta (c : I → K) (rows : J → I → K)
    (t : J → K) (j₀ : I) (δ : K) (i : J) :
    rowAdd c (fun u j => rows u j + if j = j₀ then δ else 0) t i =
      rowAdd c rows t i + c j₀ * δ := by
  simp [rowAdd, mul_add, Finset.sum_add_distrib, add_assoc, mul_ite, sum_ite_eq']

/-- Translating the unprotected source coordinate before opening induces
the column perturbation, even though closing still cleans the ancilla. -/
theorem degreeReductionPerm_source_delta (c : I → K) (s : I → K)
    (a : J → I → K) (t : J → K) (j₀ : I) (δ : K) :
    degreeReductionPerm c ((fun j => s j + if j = j₀ then δ else 0), a, t) =
      ((fun j => s j + if j = j₀ then δ else 0), a,
        fun i => rowAdd c (openColumns s a) t i + c j₀ * δ) := by
  simp only [degreeReductionPerm, Equiv.coe_fn_mk, close_open, Prod.mk.injEq, true_and]
  funext i
  have he : openColumns (fun j => s j + if j = j₀ then δ else 0) a =
      fun u j => openColumns s a u j + if j = j₀ then δ else 0 := by
    funext u j
    rw [openColumns, openColumns, add_assoc]
  rw [he, rowAdd_column_delta]

theorem rowAdd_column_no_coordinate_survives (c : I → K) (rows : J → I → K)
    (t : J → K) (j₀ : I) (δ : K) (h : c j₀ * δ ≠ 0) :
    ∀ i, rowAdd c (fun u j => rows u j + if j = j₀ then δ else 0) t i ≠
      rowAdd c rows t i := by
  intro i hi
  rw [rowAdd_column_delta] at hi
  exact h (add_left_cancel (hi.trans (add_zero _).symm))

end FTQCLean.AharonovBenOr

end
