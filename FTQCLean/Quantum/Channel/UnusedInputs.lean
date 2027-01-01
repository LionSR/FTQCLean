/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.BlockProduct
import FTQCLean.Quantum.Channel.Capacity.RegularizedConverse

/-!
# Unused physical inputs

Additional channel uses can be filled with a fixed state and their
outputs discarded. The logical channel is unchanged. This permits
capacity constructions at every sufficiently large length.
-/

open Matrix KrausFamily
open scoped Kronecker

namespace Capacity

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {N : KrausFamily α β} {n m M : ℕ}

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem tensorPow_append (N : KrausFamily α β) (n m : ℕ) :
    ((N.tensorPow (n + m)).reindex (Fin.appendEquiv n m) (Fin.appendEquiv n m)).map =
      ((N.tensorPow n).prod (N.tensorPow m)).map := by
  symm
  apply KrausFamily.map_eq_of_equiv (Fin.appendEquiv n m)
  rintro ⟨i, j⟩
  ext ⟨y, y'⟩ ⟨x, x'⟩
  exact (tensorPow_op_append N i j y y' x x').symm

namespace CapacityCode

variable [Nonempty α]

/-- Send a fixed basis state on the last m uses. -/
noncomputable def appendUnused (C : CapacityCode N n M) (m : ℕ) : CapacityCode N (n + m) M :=
  let e := (Equiv.prodUnique (Fin M) (Fin 1)).symm
  relabel N (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    ((C.isTP_enc.prod (isTP_prepareFin (fun _ : Fin m => Classical.arbitrary α))).reindex
      e (Equiv.refl _))
    ((C.isTP_dec.prod (isTP_discardFin (Fin m → β))).reindex (Equiv.refl _) e)

theorem appendUnused_channel (C : CapacityCode N n M) (hN : N.IsTP) (m : ℕ) :
    (C.appendUnused m).channel = C.channel := by
  let e := (Equiv.prodUnique (Fin M) (Fin 1)).symm
  let P := prepareFin (fun _ : Fin m => Classical.arbitrary α)
  let D := discardFin (Fin m → β)
  have ht : (D.comp ((N.tensorPow m).comp P)).IsTP :=
    (isTP_discardFin _).comp ((isTP_tensorPow hN _).comp (isTP_prepareFin _))
  have hp : D.map ((N.tensorPow m).map (P.map 1)) = 1 := by
    rw [← map_comp (N.tensorPow m) P, ← map_comp, map_eq_id_of_fin_one ht, LinearMap.id_apply]
  rw [appendUnused, relabel_channel, tensorPow_append]
  refine LinearMap.ext fun ρ => ?_
  have he : ρ.submatrix e.symm e.symm = ρ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp [e, kroneckerMap_apply, Subsingleton.elim j j']
  simp only [LinearMap.comp_apply, map_reindex_eq, Equiv.refl_symm, Equiv.coe_refl,
    submatrix_id_id]
  change (((C.dec.prod D).map (((N.tensorPow n).prod (N.tensorPow m)).map
    ((C.enc.prod P).map (ρ.submatrix e.symm e.symm)))).submatrix e e) = _
  rw [he, KrausFamily.map_prod, KrausFamily.map_prod, KrausFamily.map_prod, hp]
  ext i j
  simp [e, kroneckerMap_apply, Equiv.prodUnique_symm_apply, channel]

/-- Extend a code to any larger number of inputs. -/
noncomputable def pad (C : CapacityCode N n M) (h : n ≤ m) : CapacityCode N m M :=
  (Nat.add_sub_of_le h) ▸ C.appendUnused (m - n)

theorem pad_channel (C : CapacityCode N n M) (hN : N.IsTP) (h : n ≤ m) :
    (C.pad h).channel = C.channel := by
  suffices ∀ r (he : n + r = m),
      (he ▸ C.appendUnused r : CapacityCode N m M).channel = C.channel from
    this _ (Nat.add_sub_of_le h)
  intro r he
  subst m
  exact C.appendUnused_channel hN r

end CapacityCode

end Capacity
