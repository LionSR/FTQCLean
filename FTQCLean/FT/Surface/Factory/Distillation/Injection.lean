/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Measurement

/-!
# Injection of an arbitrary encoded child

The first smooth merge selects one component of the child on each
data basis state. Move that component into a diagonal factor on the
input, keeping the actual decoded parity bit. The rest of the compiled
T circuit can then run unchanged, including its S correction.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical SurfaceCNOT CodeDeformation

variable {n m : ℕ}

/-- A normalized patch after the terminal code test, for every private record. -/
structure Patch (m : ℕ) where
  ket : PatchWord m → ℂ
  encoded : ket ∈ (surfaceCode m).toStabCode.codeSpace
  unit : mass ket = 1

def Patch.Perfect (p : Patch m) : Prop := ∃ c : ℂ, p.ket = c • Target.ket m .t

noncomputable def pristine (m : ℕ) : Patch m :=
  ⟨Target.ket m .t, Target.mem _ _, Target.norm _ _⟩

theorem pristine_perfect (m : ℕ) : (pristine m).Perfect := ⟨1, (one_smul ..).symm⟩

noncomputable def resetZero (m : ℕ) : Patch m :=
  ⟨Target.ket m .zero, Target.mem _ _, Target.norm _ _⟩

noncomputable def invRoot : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem invRoot_ne : invRoot ≠ 0 := by unfold invRoot; positivity

noncomputable def disturbed (m : ℕ) (f : F2 → ℂ) :=
  (invRoot * f 0) • (surfaceLogicalBlock m).ket 0 +
  (invRoot * tPhase * f 1) • (surfaceLogicalBlock m).ket 1

theorem disturbed_one (m : ℕ) : disturbed m 1 = Target.ket m .t := by
  simp only [disturbed, Pi.one_apply, mul_one, Target.ket, LogicalBlock.ketT,
    LogicalBlock.ketPhase, smul_add, smul_smul, invRoot, tPhase]

theorem Patch.factors (p : Patch m) :
    ∃ (c : ℂ) (f : F2 → ℂ), p.ket = c • disturbed m f ∧ (p.Perfect → f = 1) := by
  by_cases h : p.Perfect
  · obtain ⟨c, hc⟩ := h
    exact ⟨c, 1, by rw [disturbed_one, hc], fun _ => rfl⟩
  obtain ⟨α, β, he⟩ := Gadget.superposition p.encoded
  let f : F2 → ℂ := fun b => if b = 0 then α / invRoot else β / (invRoot * tPhase)
  refine ⟨1, f, ?_, fun hp => (h hp).elim⟩
  have ht : tPhase ≠ 0 := Complex.exp_ne_zero _
  rw [he, one_smul, disturbed]
  simp [f, mul_div_cancel₀ _ invRoot_ne, mul_div_cancel₀ _ (mul_ne_zero invRoot_ne ht)]

private theorem z_eigen (m : ℕ) (x : Logical.Bits n) (i : Fin n) :
    ZL i *ᵥ basis m x = F2.sign ℂ (x i) • basis m x := by
  funext u
  rw [ZL, patch_basis, Pi.smul_apply, basis_at i,
    show Pauli.ofZ (surfaceZLogRight m) = (surfaceLogicalBlock m).logZ from rfl,
    LogicalBlock.logZ_mulVec_ket, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

def zz (i : Fin n) : Pair (n + 1) := ⟨0, i.succ, (Fin.succ_ne_zero i).symm, false⟩

theorem merge_basis (m : ℕ) (x : Logical.Bits n) (i : Fin n) (b t : F2) :
    (zz i).ideal m b *ᵥ basis m (Fin.cons t x) =
      if t = b + x i then basis m (Fin.cons t x) else 0 := by
  change PatchRegister.lift 0 i.succ (Split.parityProj m b) *ᵥ _ = _
  rw [lift_parityProj_mulVec (Fin.succ_ne_zero i).symm b (basis_mem _ _),
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, z_eigen, Matrix.mulVec_smul, z_eigen, Fin.cons_zero, Fin.cons_succ]
  rw [smul_smul, smul_smul, ← F2.sign_add, ← F2.sign_add]
  by_cases eq : t = b + x i
  · rw [ite_eq_left eq, eq, F2.add_self, F2.sign_zero, one_smul]
    module
  · have hne : b + x i + t ≠ 0 := by
      intro he
      apply eq
      exact (by simpa only [add_assoc, F2.add_self, add_zero, zero_add] using
        (congrArg (· + t) he).symm)
    rw [ite_eq_right eq, (ZMod.two_ne_zero_iff_eq_one _).mp hne, F2.sign_one]
    simp

private theorem work_basis (x : Logical.Bits n) (z : PatchWord m) (b : F2) :
    Readout.ideal 0 ((surfaceLogicalBlock m).ket b) z *ᵥ basis m (extend x) =
      Target.ket m .zero z • basis m (Fin.cons b x) := by
  funext u
  rw [Readout.ideal, patch_basis, extend_zero, Readout.replace, vecMulVec_single_mulVec,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, basis_at 0 (Fin.cons b x),
    Fin.cons_zero, Target.ket, mul_assoc]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_mem_erase hj)
  rw [extend_succ, Fin.cons_succ]

theorem reset_add (i : Fin n) (v w : PatchWord m → ℂ) (z : PatchWord m) :
    Readout.ideal i (v + w) z = Readout.ideal i v z + Readout.ideal i w z := by
  apply Matrix.mulVec_injective
  funext ψ u
  simp only [Matrix.add_mulVec, Pi.add_apply, Readout.ideal_apply, mul_add]

theorem merge_factor_basis (x : Logical.Bits n) (z : PatchWord m) (i : Fin n) (b : F2)
    (f : F2 → ℂ) :
    (zz i).ideal m b *ᵥ (Readout.ideal 0 (disturbed m f) z *ᵥ basis m (extend x)) =
      f (b + x i) •
      ((zz i).ideal m b *ᵥ (Readout.ideal 0 (Target.ket m .t) z *ᵥ basis m (extend x))) := by
  rw [← disturbed_one]
  simp only [disturbed, reset_add, Readout.ideal_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    work_basis, Matrix.mulVec_add, Matrix.mulVec_smul, merge_basis, Pi.one_apply, mul_one]
  rcases F2.eq_zero_or_eq_one (b + x i) with h | h <;> simp [h] <;> module

noncomputable def damp (i : Fin n) (f : F2 → ℂ) (ψ : Logical.State n) : Logical.State n :=
  fun x => f (x i) * ψ x

/-- The full encoded register may be entangled across all data patches. -/
theorem merge_factor (ψ : Logical.State n) (z : PatchWord m) (i : Fin n) (b : F2)
    (f : F2 → ℂ) :
    (zz i).ideal m b *ᵥ (Readout.ideal 0 (disturbed m f) z *ᵥ encode m ψ) =
      (zz i).ideal m b *ᵥ (Readout.ideal 0 (Target.ket m .t) z *ᵥ
        encode m (damp i (fun t => f (b + t)) ψ)) := by
  rw [encode_sum, encode_sum]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, merge_factor_basis, damp, mul_smul]
  refine sum_congr rfl fun _ _ => ?_
  rw [smul_comm]

theorem phase_apply (i : Fin n) (ψ : Logical.State n) :
    (Logical.Gate.phase i).apply ψ = damp i (fun b => tPhase ^ b.val) ψ := by
  funext x
  rw [Logical.Gate.apply, linear, Finset.sum_apply]
  simp only [Logical.Gate.column, ket, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, damp]
  rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h, ZMod.val_one, tPhase, mul_comm]

theorem damp_phase (i : Fin n) (f : F2 → ℂ) (ψ : Logical.State n) :
    (Logical.Gate.phase i).apply (damp i f ψ) =
      damp i (fun b => tPhase ^ b.val * f b) ψ := by
  funext x
  rw [phase_apply, damp, damp, damp, mul_assoc]

end LatticeSurgery.Seam.Parallel.Register.Factory
