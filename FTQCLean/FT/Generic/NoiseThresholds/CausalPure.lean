/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.CausalHam

/-!
# Purity of the state at a cut from a product form of the runs

Gottesman, Lemma 14.5 and Section 15.8.3. The comparison of one block of measurements under
Hamiltonian noise (`Kit.sum_abs_step_levSeq`) asks that the good runs of the ideal circuit before
the cut have the conditional weights `κ v r'` of the block: the Gram form of the projection `E v r'`
on the runs with the class `v` of their records is `κ v r'` times their inner product. This file
derives this from a product form of the runs. The systems are split into those of the block and the
others; every good run before the cut with the records `o` is a vector `a (cls o)` of the systems of
the block, the same for all good runs, times a vector of the other systems; and the projections act
on the systems of the block. Then `κ v r'` is the weight of the projection `E v r'` in `a v`.

## Main statements

* `CausalLaw.dotProduct_recD_kronecker`: the Gram forms record by record.
* `CausalLaw.dotProduct_mulVec_of_prod`: the Gram form of an operator on a part of the systems
  between two product vectors.
* `Kit.ACircuit.pure_of_slices`, `Kit.ACircuit.pure_of_prod`: **the conditional weights of the
  block**, from the Gram forms record by record, and from the product form of the runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix
open scoped Kronecker

namespace CausalLaw

section Rec

variable {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

/-- **The Gram forms record by record**: an operator on the systems, applied on the records of a
class, pairs two vectors as the sum over the records of the pairings of their slices. -/
theorem dotProduct_recD_kronecker (χ : R → ℂ) (E : Matrix S S ℂ) (ξ ξ' : R × S → ℂ) :
    star ξ ⬝ᵥ ((recD χ * ((1 : Matrix R R ℂ) ⊗ₖ E)) *ᵥ ξ') =
      ∑ o, χ o * (star (fun q => ξ (o, q)) ⬝ᵥ (E *ᵥ fun q => ξ' (o, q))) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, recD, diagonal_mul, kroneckerMap_apply,
    Pi.star_apply, mul_sum]
  refine sum_congr rfl fun o _ => sum_congr rfl fun q _ => ?_
  rw [sum_eq_single o (fun o' _ ho' => sum_eq_zero fun q' _ => by
    rw [one_apply_ne (Ne.symm ho')]; ring) (fun h => absurd (mem_univ o) h)]
  refine sum_congr rfl fun q' _ => ?_
  rw [one_apply_eq]
  ring

theorem dotProduct_recD (χ : R → ℂ) (ξ ξ' : R × S → ℂ) :
    star ξ ⬝ᵥ ((recD χ : Matrix (R × S) (R × S) ℂ) *ᵥ ξ') =
      ∑ o, χ o * (star (fun q => ξ (o, q)) ⬝ᵥ fun q => ξ' (o, q)) := by
  have h := dotProduct_recD_kronecker χ (1 : Matrix S S ℂ) ξ ξ'
  rw [one_kronecker_one, Matrix.mul_one] at h
  rw [h]
  simp only [one_mulVec]

end Rec

section Prod

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] (P : B → Prop)
  [DecidablePred P]

/-- The configuration of the systems in `P`. -/
def inP (q : B → Lb) : {b // P b} → Lb :=
  fun b => q b.val

/-- The configuration of the systems outside `P`. -/
def outP (q : B → Lb) : {b // ¬ P b} → Lb :=
  fun b => q b.val

/-- **The Gram form of an operator on a part of the systems between two product vectors**: if the
operator `E` acts as `Ec` on the systems in `P` and as the identity on the others, then it pairs
`a ⊗ w` and `a' ⊗ w'` as `Ec` pairs `a` and `a'`, times the pairing of `w` and `w'`. -/
theorem dotProduct_mulVec_of_prod {Ec : Matrix ({b // P b} → Lb) ({b // P b} → Lb) ℂ}
    {E : Matrix (B → Lb) (B → Lb) ℂ}
    (hE : ∀ q q', E q q' = Ec (inP P q) (inP P q') * if outP P q = outP P q' then 1 else 0)
    (a a' : ({b // P b} → Lb) → ℂ) (w w' : ({b // ¬ P b} → Lb) → ℂ) :
    star (fun q => a (inP P q) * w (outP P q)) ⬝ᵥ (E *ᵥ fun q => a' (inP P q) * w' (outP P q)) =
      (star a ⬝ᵥ (Ec *ᵥ a')) * (star w ⬝ᵥ w') := by
  let e := Equiv.piEquivPiSubtypeProd P fun _ => Lb
  have key : ∀ f : (B → Lb) → ℂ, ∑ q, f q = ∑ x, ∑ y, f (e.symm (x, y)) := fun f =>
    (e.symm.sum_comp f).symm.trans (Fintype.sum_prod_type' fun x y => f (e.symm (x, y)))
  have h1 : ∀ x y, inP P (e.symm (x, y)) = x := fun x y => by
    have := congrArg Prod.fst (e.apply_symm_apply (x, y))
    exact this
  have h2 : ∀ x y, outP P (e.symm (x, y)) = y := fun x y => by
    have := congrArg Prod.snd (e.apply_symm_apply (x, y))
    exact this
  simp only [dotProduct, mulVec, Pi.star_apply, key, hE, h1, h2]
  have h3 : ∀ x y, ∑ x', ∑ y', Ec x x' * (if y = y' then 1 else 0) * (a' x' * w' y') =
      (∑ x', Ec x x' * a' x') * w' y := fun x y => by
    rw [sum_mul]
    refine sum_congr rfl fun x' _ => ?_
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq, mem_univ, ite_true]
    ring
  simp only [h3]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [star_mul']
  ring

end Prod

end CausalLaw

namespace HilbertMB

namespace Kit

namespace ACircuit

open HilbertStrip QHam CausalLaw

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B M Out} {k : ℕ}
  {𝒢 : Set (Finset (Fin (n + 2)))} {R R' : Type} [DecidableEq R] {cls : C.Rec → R}
  {E : R → R' → Matrix (B → Lb) (B → Lb) ℂ} {κ : R → R' → ℝ}

/-- **The conditional weights of a block from the Gram forms record by record**: if on the slices
of the runs before the cut with the records `o`, the projection `E (cls o) r'` has the weight
`κ (cls o) r'`, then it has this weight on the runs of every class. -/
theorem pure_of_slices
    (h : ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ o, ∀ y ∈ C.prefV k Ω (C.visR o), ∀ y' ∈ C.prefV k Ω' (C.visR o),
      ∀ r', star y ⬝ᵥ (E (cls o) r' *ᵥ y') = (κ (cls o) r' : ℂ) * (star y ⬝ᵥ y')) :
    ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ ξ ∈ C.prefSpan k Ω, ∀ ξ' ∈ C.prefSpan k Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf cls v) * ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ E v r')) *ᵥ ξ') =
        (κ v r' : ℂ) * (star ξ ⬝ᵥ (recD (indOf cls v) *ᵥ ξ')) := by
  intro Ω hΩ Ω' hΩ' ξ hξ ξ' hξ' v r'
  rw [dotProduct_recD_kronecker, dotProduct_recD, mul_sum]
  refine sum_congr rfl fun o _ => ?_
  unfold indOf
  split_ifs with ho
  · rw [one_mul, one_mul, ← ho]
    exact h Ω hΩ Ω' hΩ' o _ (hξ o) _ (hξ' o) r'
  · rw [zero_mul, zero_mul, mul_zero]

/-- **The conditional weights of a block from the product form of the runs** (Gottesman, Lemma 14.5
and Section 15.8.3): if every good run before the cut with the records `o` is the vector
`a (cls o)` of the systems in `P` times a vector of the others, if the projections `E v r'` act on
the systems in `P` as `Ec v r'`, and if `Ec v r'` has the weight `κ v r'` in `a v`, then the
projections have the weights `κ` on the good runs of every class. -/
theorem pure_of_prod (P : B → Prop) [DecidablePred P] (a : R → ({b // P b} → Lb) → ℂ)
    (hfac : ∀ Ω ∈ 𝒢, ∀ o, ∀ y ∈ C.prefV k Ω (C.visR o),
      ∃ w : ({b // ¬ P b} → Lb) → ℂ, y = fun q => a (cls o) (inP P q) * w (outP P q))
    {Ec : R → R' → Matrix ({b // P b} → Lb) ({b // P b} → Lb) ℂ}
    (hE : ∀ v r' q q', E v r' q q' =
      Ec v r' (inP P q) (inP P q') * if outP P q = outP P q' then 1 else 0)
    (ha : ∀ v r', star (a v) ⬝ᵥ (Ec v r' *ᵥ a v) = (κ v r' : ℂ) * (star (a v) ⬝ᵥ a v)) :
    ∀ Ω ∈ 𝒢, ∀ Ω' ∈ 𝒢, ∀ ξ ∈ C.prefSpan k Ω, ∀ ξ' ∈ C.prefSpan k Ω', ∀ v r',
      star ξ ⬝ᵥ ((recD (indOf cls v) * ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ E v r')) *ᵥ ξ') =
        (κ v r' : ℂ) * (star ξ ⬝ᵥ (recD (indOf cls v) *ᵥ ξ')) := by
  refine pure_of_slices fun Ω hΩ Ω' hΩ' o y hy y' hy' r' => ?_
  obtain ⟨w, rfl⟩ := hfac Ω hΩ o y hy
  obtain ⟨w', rfl⟩ := hfac Ω' hΩ' o y' hy'
  have h1 := dotProduct_mulVec_of_prod P (hE (cls o) r') (a (cls o)) (a (cls o)) w w'
  have h2 := dotProduct_mulVec_of_prod P (Ec := 1) (E := 1) (fun q q' => by
      by_cases h : q = q'
      · subst h
        simp
      · rw [one_apply_ne h]
        by_cases h' : inP P q = inP P q'
        · rw [h', one_apply_eq, one_mul, eq_comm, ite_eq_right_iff]
          intro h''
          refine absurd (funext fun b => ?_) h
          by_cases hb : P b
          · exact congrFun h' ⟨b, hb⟩
          · exact congrFun h'' ⟨b, hb⟩
        · rw [one_apply_ne h', zero_mul])
    (a (cls o)) (a (cls o)) w w'
  rw [one_mulVec, one_mulVec] at h2
  rw [h1, h2, ha, mul_assoc]

end ACircuit

end Kit

end HilbertMB
