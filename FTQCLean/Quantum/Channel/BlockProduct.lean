/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity
import FTQCLean.Quantum.Code.ErasureRecovery

/-!
# Composition of finite quantum capacity codes

A code on m uses can be repeated on any finite index set of disjoint
blocks. This realizes a tensor product of logical channels, with exact
agreement on entangled inputs. Encoder and decoder transformations
act only by parallel repetition, outer processing and relabelling.
-/

open Finset Matrix KrausFamily

namespace KrausFamily

variable {α β : Type} [Fintype α]

theorem map_eq_of_index_equiv {K L : KrausFamily α β} (e : K.Index ≃ L.Index)
    (h : ∀ i, K.op i = L.op (e i)) : K.map = L.map := by
  refine LinearMap.ext fun ρ => ?_
  rw [KrausFamily.map_apply, KrausFamily.map_apply, ← e.sum_comp]
  simp only [h]

end KrausFamily

namespace Capacity

variable {α β X Y ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype ι] [DecidableEq ι] {n m b M : ℕ} {N : KrausFamily α β}

/-- A channel code where the physical uses have been grouped by a
chosen pair of basis bijections. -/
def CapacityCode.relabel (N : KrausFamily α β)
    (e : X ≃ (Fin n → α)) (f : Y ≃ (Fin n → β)) {U : KrausFamily (Fin M) X}
    {D : KrausFamily Y (Fin M)} (hu : U.IsTP) (hd : D.IsTP) : CapacityCode N n M where
  enc := U.reindex (Equiv.refl _) e.symm
  dec := D.reindex f.symm (Equiv.refl _)
  isTP_enc := hu.reindex _ _
  isTP_dec := hd.reindex _ _

omit [DecidableEq α] [DecidableEq X] in
theorem CapacityCode.relabel_channel (e : X ≃ (Fin n → α)) (f : Y ≃ (Fin n → β))
    {U : KrausFamily (Fin M) X} {D : KrausFamily Y (Fin M)} (hu : U.IsTP) (hd : D.IsTP) :
    (CapacityCode.relabel N e f hu hd).channel =
      D.map ∘ₗ ((N.tensorPow n).reindex e f).map ∘ₗ U.map := by
  refine LinearMap.ext fun ρ => ?_
  simp only [relabel, channel, LinearMap.comp_apply, map_reindex_eq]
  rfl

/-- Consecutive groups, in the order given by the finite equivalence. -/
noncomputable def concatenate (ι : Type) [Fintype ι] (m : ℕ) (X : Type) :
    (ι → Fin m → X) ≃ (Fin (Fintype.card ι * m) → X) :=
  (Equiv.curry ι (Fin m) X).symm.trans
    (Equiv.arrowCongr (Fintype.equivFinOfCardEq (by simp)) (Equiv.refl _))

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorPow_blocks (N : KrausFamily α β) (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    ((N.tensorPow (Fintype.card ι * m)).reindex (concatenate ι m α) (concatenate ι m β)).map =
      (KrausFamily.pi (fun _ : ι => N.tensorPow m)).map := by
  symm
  apply map_eq_of_index_equiv (concatenate ι m N.Index)
  intro i
  change ι → Fin m → N.Index at i
  ext y x
  symm
  let e : ι × Fin m ≃ Fin (Fintype.card ι * m) := Fintype.equivFinOfCardEq (by simp)
  change (∏ j, N.op (concatenate ι m N.Index i j) (concatenate ι m β y j)
    (concatenate ι m α x j)) = ∏ a, ∏ b, N.op (i a b) (y a b) (x a b)
  rw [← e.prod_comp]
  have h (A : Type) (v : ι → Fin m → A) (j : ι × Fin m) :
      concatenate ι m A v (e j) = v j.1 j.2 := by
    change v (e.symm (e j)).1 (e.symm (e j)).2 = _
    rw [Equiv.symm_apply_apply]
  simp only [h, Fintype.prod_prod_type]

namespace CapacityCode

/-- Logical Kraus channel of a finite code. -/
def logical (C : CapacityCode N m b) : KrausFamily (Fin b) (Fin b) :=
  (C.dec.comp (N.tensorPow m)).comp C.enc

theorem isTP_logical (C : CapacityCode N m b) (hN : N.IsTP) : C.logical.IsTP :=
  (C.isTP_dec.comp (isTP_tensorPow hN _)).comp C.isTP_enc

variable {U : KrausFamily (Fin M) X} {D : KrausFamily X (Fin M)}

/-- Use one fixed inner code on disjoint blocks. The outer encoder
and decoder act on X, an arbitrary labelling of the logical registers. -/
noncomputable def blocks (C : CapacityCode N m b) (e : X ≃ (ι → Fin b))
    (hu : U.IsTP) (hd : D.IsTP) : CapacityCode N (Fintype.card ι * m) M :=
  relabel N (concatenate ι m α) (concatenate ι m β)
    ((isTP_pi (fun _ : ι => C.isTP_enc)).comp (hu.reindex (Equiv.refl _) e.symm))
    ((hd.reindex e.symm (Equiv.refl _)).comp (isTP_pi (fun _ : ι => C.isTP_dec)))

omit [DecidableEq α] in
/-- The entire logical map factors, including on entangled inputs. -/
theorem blocks_channel (C : CapacityCode N m b) (e : X ≃ (ι → Fin b))
    (hu : U.IsTP) (hd : D.IsTP) :
    (C.blocks e hu hd).channel =
      D.map ∘ₗ ((KrausFamily.pi fun _ : ι => C.logical).reindex e e).map ∘ₗ U.map := by
  rw [blocks, relabel_channel, tensorPow_blocks]
  refine LinearMap.ext fun ρ => ?_
  simp only [logical, LinearMap.comp_apply, map_comp, map_reindex_eq, map_pi_comp]
  rfl

end CapacityCode

end Capacity
