/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Line

/-!
# Assembling a register from its actual prepared blocks

The tensor product has unit mass for every choice of normalized
blocks. On a positive tape its physical Pauli is an ordinary register
frame and the product of all private phases still has norm one.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Bell (Frame Live)
open Initialization (Square)
open Relay (Packet)
variable {m n : ℕ}

namespace Setup

abbrev Family (n m : ℕ) := Fin n → PatchWord m → ℂ

noncomputable def product (f : Family n m) (x : SurfReg n m) := ∏ i, f i (getP i x)

def collect (n m : ℕ) : (Fin n → PatchWord m) ≃ SurfReg n m where
  toFun f q := f q.1 q.2
  invFun x i := getP i x
  left_inv _ := rfl
  right_inv _ := rfl

theorem mass_product (f : Family n m) : mass (product f) = ∏ i, mass (f i) := by
  rw [mass, ← (collect n m).sum_comp]
  simp only [product, map_prod]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => PatchWord m)
    (fun i x => Complex.normSq (f i x))).symm

theorem phase {f g : Family n m} (h : ∀ i, Scanned.Phase (f i) (g i)) :
    Scanned.Phase (product f) (product g) := by
  unfold Scanned.Phase at h
  choose c hc he using h
  refine ⟨∏ i, c i, by simp [map_prod, hc], ?_⟩
  funext x
  simp only [product, he, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]

theorem patch (i : Fin n) (M : QubitOp (SurfaceQubit m)) (f : Family n m) :
    onPatch i M *ᵥ product f = product (Function.update f i (M *ᵥ f i)) := by
  funext x
  let p := ∏ j ∈ univ.erase i, f j (getP j x)
  have eval (w : PatchWord m) : product f (setP i x w) = f i w * p := by
    rw [product, ← mul_prod_erase _ _ (mem_univ i), getP_setP]
    exact congrArg (f i w * ·) (prod_congr rfl fun j hj => by
      rw [getP_setP_ne (ne_of_mem_erase hj)])
  rw [onPatch_mulVec]
  simp only [eval, ← mul_assoc, ← Finset.sum_mul]
  rw [product, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  exact congrArg ((M *ᵥ f i) (getP i x) * ·) (prod_congr rfl fun j hj =>
    by rw [Function.update_of_ne (ne_of_mem_erase hj)])

theorem part (a : Frame n m) (f : Family n m) (s : Finset (Fin n)) :
    a.part s *ᵥ product f = product (fun i => if i ∈ s then pa (a i) *ᵥ f i else f i) := by
  induction s using Finset.induction_on with
  | empty => simp [show a.part ∅ = 1 from rfl]
  | @insert i s hi ih =>
    rw [Frame.part_single _ (mem_insert_self i s), erase_insert hi,
      ← Matrix.mulVec_mulVec, ih, patch]
    apply congrArg product
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    simp [hj]

theorem framed (a : Frame n m) (f : Family n m) :
    a.op *ᵥ product f = product (fun i => pa (a i) *ᵥ f i) := by
  simp only [Frame.op, part, mem_univ, ↓reduceIte]

noncomputable def assemble (u : Fin n → Square m) := product fun i => (u i).ket

theorem unit (u : Fin n → Square m) : mass (assemble u) = 1 := by
  rw [assemble, mass_product]
  simp only [Initialization.Block.unit, prod_const_one]

theorem loaded {R : Type} {D : R → Bell.EndDraw m} {u : Fin n → Square m}
    {b : Fin n → Target} (h : ∀ i, Supplied D (u i) (b i)) :
    ∃ a : Frame n m, Live D a ∧ Scanned.Phase (assemble u)
      (a.op *ᵥ product fun i => Target.ket m (b i)) := by
  unfold Supplied at h
  choose a ha he using h
  refine ⟨a, ha, ?_⟩
  rw [framed]
  exact phase he

end Setup

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
