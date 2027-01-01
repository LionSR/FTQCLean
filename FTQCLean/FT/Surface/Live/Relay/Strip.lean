/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Packet

/-!
# A destructive terminal on a rectangular growth strip

The two stabilizer resets are the normalized encoded plus and zero
of the grown CSS code. Their Bell measurement uses the same two
transversal CNOT matchings, local reads, spectator waits and noisy
feedback as the register terminal. The two measured words supply
the terminal syndromes to the old growth decoders.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Strip

open CodeGrowth
open Memory.Extraction (Stamp)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z]

noncomputable def factor (ψ : (P → F2) → ℂ) := (Real.sqrt (mass ψ) : ℂ)⁻¹

noncomputable def unitKet (ψ : (P → F2) → ℂ) := factor ψ • ψ

theorem unit_mass {ψ : (P → F2) → ℂ} (h : ψ ≠ 0) : mass (unitKet ψ) = 1 := by
  rw [unitKet, mass_smul, factor, map_inv₀, Complex.normSq_ofReal,
    Real.mul_self_sqrt (mass_nonneg ψ), inv_mul_cancel₀ (mt (mass_eq_zero_iff ψ).mp h)]

variable (C : CodeGrowth.Code P X Z)

noncomputable def positive := C.proj *ᵥ (1 : (P → F2) → ℂ)
noncomputable def plus := unitKet (positive C)
noncomputable def zero := unitKet C.ket0

theorem positive_entry (x : P → F2) :
    positive C x = if C.HZ *ᵥ x = 0 then 1 else 0 := by
  have h : xMeas C.HX 0 *ᵥ (1 : (P → F2) → ℂ) = 1 := by
    have e := xMeas_zph C.HX 0 0 (Φ := (1 : (P → F2) → ℂ))
      (fun _ => funext fun _ => LatticeSurgery.Seam.Time.shift_apply _ _ _)
    simpa using e
  rw [positive, Code.proj, M, ← Matrix.mulVec_mulVec, h, zMeas, Matrix.mulVec_diagonal,
    Pi.one_apply, mul_one]

theorem positive_ne : positive C ≠ 0 := by
  intro h
  have e := positive_entry C 0
  simp [h] at e

theorem resets :
    mass (plus C) = 1 ∧ mass (zero C) = 1 ∧ plus C ∈ C.space ∧ zero C ∈ C.space ∧
      Persistent.shift C.xL *ᵥ plus C = plus C ∧ zph C.zL *ᵥ zero C = zero C := by
  refine ⟨unit_mass (positive_ne C), unit_mass C.ket0_ne,
    Submodule.smul_mem _ _ (C.proj_mem _), Submodule.smul_mem _ _ C.ket0_mem, ?_, ?_⟩
  · rw [plus, unitKet, Matrix.mulVec_smul]
    have h : Persistent.shift C.xL *ᵥ positive C = positive C := by
      funext x
      rw [LatticeSurgery.Seam.Time.shift_apply, positive_entry, positive_entry, Matrix.mulVec_add,
        C.hxL,
        add_zero]
    rw [h]
  · rw [zero, unitKet, Matrix.mulVec_smul, C.zph_zL_ket0]

theorem zero_entry (x : P → F2) : C.ket0 x = xMeas C.HX 0 x 0 := by
  rw [Code.ket0, Code.proj, M, zMeas_mul_xMeas C.orth, ← Matrix.mulVec_mulVec]
  have h : zMeas C.HZ 0 *ᵥ (Pi.single 0 1 : (P → F2) → ℂ) = Pi.single 0 1 := by
    funext y
    by_cases hy : y = 0 <;> simp [hy, zMeas, Matrix.mulVec_diagonal]
  rw [h]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The scalar is left unnormalized in the comparison. Both actual
ancillas are normalized before the first noisy pulse. -/
theorem kernel_eq : Bell.kernel (plus C) (zero C) =
    (factor (positive C) * factor C.ket0) • C.proj := by
  classical
  ext y x
  rw [Matrix.smul_apply, Code.proj, M, zMeas_mul_xMeas C.orth]
  simp only [Bell.kernel, Matrix.of_apply, plus, zero, unitKet, Pi.smul_apply, positive_entry,
    zero_entry, zMeas, Matrix.mul_diagonal, smul_eq_mul, xzero, add_zero]
  split_ifs <;> ring

def words (r : Bell.Mask P) : Expansion.Readings X Z := (C.HZ *ᵥ r.1, C.HX *ᵥ r.2)

noncomputable def sector (r : Bell.Mask P) :=
  M C.HZ C.HX (words C r).1 (words C r).2

theorem byproduct (r : Bell.Mask P) : C.proj * pa r = pa r * sector C r := by
  rw [pa, Code.proj, M_mul_W, zero_add, zero_add]
  rfl

variable (d : Bell.Draw P) (c : Bell.Mask P → Bell.Mask P)

noncomputable def terminal (r : Bell.Mask P) :=
  pa d.feedback * (pa (c r + r) * d.measure (plus C) (zero C) r)

theorem terminal_tp : Kraus.IsTP (terminal C d c) :=
  tp_correct (tp_correct (d.measure_tp (resets C).1 (resets C).2.1)
    (A := fun r => pa (c r + r)) (fun _ => pa_iso _)) (fun _ => pa_iso d.feedback)

theorem measure_scale (r : Bell.Mask P) :
    Scales (d.measure (plus C) (zero C) r)
      (pa (Bell.residual d.total) * (pa r * (sector C r * pa d.arrive))) := by
  refine (d.measure_scale _ _ _).trans ?_
  apply Scales.left
  refine (clean_kernel ..).trans ?_
  rw [kernel_eq, Matrix.smul_mul]
  refine (show Scales _ (C.proj * pa (r + d.arrive)) from ⟨_, rfl⟩).trans ?_
  refine ((pa_split r d.arrive).left _).trans ?_
  rw [← Matrix.mul_assoc, byproduct, Matrix.mul_assoc]

theorem terminal_scale (r : Bell.Mask P) :
    Scales (terminal C d c r)
      (pa d.release * (pa (c r) * (sector C r * pa d.arrive))) := by
  have k : c r + r + r = c r :=
    by rw [add_assoc, show r + r = 0 from Prod.ext (F2.vec_add_self _) (F2.vec_add_self _),
      add_zero]
  refine (((measure_scale C d r).left (pa (c r + r))).left (pa d.feedback)).trans ?_
  refine ((pa_swap _ _ _).left _).trans ?_
  refine (pa_group _ _ _).trans ?_
  apply Scales.left
  refine (pa_group _ _ _).trans ?_
  rw [k]

/-- Explicit local matrices with one joint mark per CNOT. -/
noncomputable def native (f : P → Pulse → Stamp) (r : Bell.Mask P) :=
  let e := c r + r
  let U := loadPair (plus C) (zero C)
  let V := Native.noise f .read * (Native.noise f .consume * (Native.mix P *
    (Native.noise f .create * (Native.make P * Native.noise f .load)))) * U
  Native.single (Native.atWire f .feedback .output) *
    (Native.single (fun i => (e.1 i, e.2 i)) * (Native.destroy r * V))

theorem native_eq (f : P → Pulse → Stamp) (r : Bell.Mask P) :
    native C c f r = terminal C (packet f) c r := by
  have a : Native.make P = perm create := Matrix.ext fun y x => (Native.first y x).symm
  have b : Native.mix P = perm Bell.consume := Matrix.ext fun y x => (Native.second y x).symm
  have e : Native.destroy r = read r := Matrix.ext fun y x => (Native.measure r y x).symm
  unfold native
  simp only [← Native.noise_eq, ← Native.single_eq, a, b, e]
  rfl

end Strip

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
