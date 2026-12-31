/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFactoryStatic

/-!
# Amplitudes of the five-qubit surface patch

At distance two the four corners and one central qubit have two
independent X checks. The projector used in the growth library sends
all-zero input to a ket with amplitude 1/4 on its four support words.
We compute this normalization as well as the two Z checks explicitly.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Raw

open SurfaceGrowth SurfaceDelivery CodeGrowth GateTeleportation

open Toric.Extraction (bitSign)

abbrev Wire := RQ 1 1
abbrev Bits5 := Wire → F2

def nw : Wire := .inl (0, 0)
def ne : Wire := .inl (0, 1)
def sw : Wire := .inl (1, 0)
def se : Wire := .inl (1, 1)
def mid : Wire := .inr (0, 0)

private theorem independent (g : RX 1 1 → F2) : (HX 1 1)ᵀ *ᵥ g = 0 ↔ g = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  funext p
  obtain ⟨i, j⟩ := p
  have eq := congrFun h (.inl (0, j))
  rw [Subsingleton.elim i 0]
  simp only [HX, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
    hgpHX_apply_inl, ite_mul, zero_mul] at eq
  simpa [openRepCheck_apply] using eq

theorem ket0_zero : (rect 1 1).ket0 0 = 1 / 4 := by
  rw [Code.ket0, Code.proj, M, ← Matrix.mulVec_mulVec]
  simp only [zMeas, Matrix.mulVec_diagonal, Matrix.mulVec_zero, ↓reduceIte, one_mul]
  rw [ZFrame.xMeas, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec,
    Finset.sum_apply]
  have e (g : RX 1 1 → F2) :
      ((bitSign ((0 : RX 1 1 → F2) ⬝ᵥ g) • Persistent.shift ((HX 1 1)ᵀ *ᵥ g)) *ᵥ
        (Pi.single 0 1 : Bits5 → ℂ)) 0 = if g = 0 then 1 else 0 := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, LatticeSurgery.Seam.Time.shift_apply, zero_dotProduct,
      zero_add]
    simp [bitSign, Pi.single_apply, independent]
  simp only [rect_HX, e, sum_ite_eq', mem_univ, ↓reduceIte, mul_one]
  norm_num [RX]

theorem check (x : Bits5) : HZ 1 1 *ᵥ x = 0 ↔
    x nw + x ne + x mid = 0 ∧ x sw + x se + x mid = 0 := by
  have row (i : Fin 2) : (HZ 1 1 *ᵥ x) (i, 0) =
      x (.inl (i, 0)) + x (.inl (i, 1)) + x mid := by
    fin_cases i <;>
      simp [HZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, openRepCheck_apply, mid]
  constructor
  · intro h
    exact ⟨(row 0).symm.trans (congrFun h (0, 0)), (row 1).symm.trans (congrFun h (1, 0))⟩
  · intro h
    funext ⟨i, j⟩
    rw [Subsingleton.elim j 0, row]
    fin_cases i
    · exact h.1
    · exact h.2

theorem logical (x : Bits5) : zL 1 1 ⬝ᵥ x = x nw + x sw := by
  simp [zL, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, nw, sw]

theorem enc_apply (v : F2 → ℂ) (x : Bits5) :
    SurfaceDelivery.enc 1 v x =
      if HZ 1 1 *ᵥ x = 0 then v (x nw + x sw) / 4 else 0 := by
  let C := rect 1 1
  have a := C.apply_eq_of_mem C.ket0_mem C.zph_zL_ket0
  have h : zL 1 1 ⬝ᵥ xL 1 1 = 1 := by rw [dotProduct_comm, xL_zL]
  rw [SurfaceDelivery.enc, Code.magic, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, LatticeSurgery.Seam.Time.shift_apply, rect_xL, a x, a (x + xL 1 1)]
  simp only [C, rect_zL, rect_HZ, Matrix.mulVec_add, HZ_xL, add_zero, dotProduct_add, h,
    logical, ket0_zero]
  rcases F2.eq_zero_or_eq_one (x nw + x sw) with e | e <;>
    by_cases hx : HZ 1 1 *ᵥ x = 0 <;> simp [hx, e, F2.add_self] <;> ring

end Raw

end LatticeSurgery.Seam.Parallel.Register.Factory
