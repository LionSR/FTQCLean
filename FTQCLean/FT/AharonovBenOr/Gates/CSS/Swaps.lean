/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Vertices

/-!
# Physical wire rotation using two neighboring swaps

The cycle and its inverse use opposite orders of the two SWAP
operations. Every inactive endpoint waits during each operation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open LevelReduction

open ReversibleArithmetic

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem parallel_perm (p : Equiv.Perm X) (q : Equiv.Perm Y) :
    (permutation p).val ⊗ₖ (permutation q).val =
      (permutation (Equiv.prodCongr p q)).val := by
  ext ⟨x, y⟩ ⟨i, j⟩
  change forwardMatrix p x i * forwardMatrix q y j =
    forwardMatrix (Equiv.prodCongr p q) (x, y) (i, j)
  rw [forward_entry, forward_entry, forward_entry]
  change _ = if (p.symm x, q.symm y) = (i, j) then 1 else 0
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem transport_perm (e : X ≃ Y) (q : Equiv.Perm Y) :
    (permutation q).val.submatrix e e =
      (permutation (e.trans (q.trans e.symm))).val := by
  ext x i
  change forwardMatrix q (e x) (e i) = forwardMatrix (e.trans (q.trans e.symm)) x i
  rw [forward_entry, forward_entry]
  apply ite_congr
  · apply propext
    exact (e.symm_apply_eq).symm
  · exact fun _ => rfl
  exact fun _ => rfl

def leftSwap := (double .swap).par idle rfl
def rightSwap := (idle.par (double .swap) rfl).route
  (Wiring.assoc cell cell cell) (Wiring.assoc cell cell cell)

def pLeft : Equiv.Perm Cube := Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)
def pRight : Equiv.Perm Cube :=
  let e := Equiv.prodAssoc Bool Bool Bool
  e.trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans e.symm)

theorem identity_perm :
    (permutation (Equiv.refl X)).val = 1 :=
  congrArg Subtype.val (permutation_one (N := X))

theorem leftSwap_exact : leftSwap.Exact (permutation pLeft).val := by
  have h := (double_exact .swap).par idle_exact rfl
  rw [← identity_perm (X := Bool)] at h
  exact fun _ ht => (h _ ht).trans
    (parallel_perm (Equiv.prodComm Bool Bool) (Equiv.refl Bool))

theorem rightSwap_exact : rightSwap.Exact (permutation pRight).val := by
  have h := idle_exact.par (double_exact .swap) rfl
  rw [← identity_perm (X := Bool)] at h
  have h' := h.route (Wiring.assoc cell cell cell) (Wiring.assoc cell cell cell)
  intro T ht
  rw [h' _ ht]
  change ((permutation (Equiv.refl Bool)).val ⊗ₖ
    (permutation (Equiv.prodComm Bool Bool)).val).submatrix _ _ = _
  rw [parallel_perm]
  exact transport_perm (Equiv.prodAssoc Bool Bool Bool)
    (Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm Bool Bool))

theorem cycle_exact : (leftSwap.seq rightSwap).Exact (permutation cycle).val := by
  rw [show cycle = pRight * pLeft by rfl, permutation_mul]
  exact leftSwap_exact.seq rightSwap_exact

theorem uncycle_exact :
    (rightSwap.seq leftSwap).Exact ((permutation cycle)⁻¹ : U₃).val := by
  rw [← permutation_inv, show cycle⁻¹ = pLeft * pRight by rfl, permutation_mul]
  exact rightSwap_exact.seq leftSwap_exact

end

end FTQCLean.AharonovBenOr.CSSGates
