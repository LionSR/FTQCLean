/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.KrausLayers
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Fold

/-!
# The Kraus operator of the folded engine as a product over the time steps of the clock

In Gottesman's basic model a circuit proceeds in time steps, the gates of one time step acting in
parallel on disjoint qubits (`arXiv:1310.2984v3`, `References/arXiv/1310.2984/src/main.tex`, l.95
and l.111). The engine with the pairs as inputs, folded onto the qubits of the clock along
`Spec.placeQ` (`CSSTower.Circuit.fold`), has as the Kraus operator of a branch the product of the
Kraus operators of its operations along its program, the first rightmost
(`CSSTower.Circuit.krausOf`). This file writes it as the product, in time order, of the operators
of the time steps of the clock `Spec.clockTime P₀`.

The operator of the time step `u` (`Spec.engineLayer`) is the product of the Kraus operators of
the folded operations at `u`, taken as a product over a finite set (`FTQCLean.Tower.layerProd`):
two distinct operations at one time step act on disjoint qubits of the clock
(`Spec.disjoint_placeQ_of_clockTime_eq`, for `0 < P₀` and `outQ` injective), so their Kraus
operators commute (`CSSTower.kraus_commute_of_disjoint`), and no order of the operations of a time
step enters. The program of the engine is not sorted by time; an operation listed after an
operation of a later time step shares no name with it (`Spec.pairwise_progJ_clockTime`), hence no
qubit of the clock (`Spec.injOn_placeQ`), and the two Kraus operators commute. So the Kraus
operator of every branch of the folded engine, for all bases, Pauli faults and outcomes, is the
product of the operators of the time steps `0, 1, …, engineDepth - 1`, the first rightmost
(`Spec.krausOf_fold_eq_prod_engineLayer`).

The initial preparations of the block register are at the time step `0`; they are inert
(`Spec.eq_l0_of_mem_supp_progJ`), and for `0 < P₀` they share no time step with a counted
operation.

## Main definitions

* `SingleShotBlocks.Phys.Spec.engineLayer`: the Kraus operator of a time step of the folded
  engine.
* `SingleShotBlocks.Phys.Spec.engineDepth`: a bound on the time steps of the engine.

## Main statements

* `SingleShotBlocks.Phys.Spec.krausOf_fold_eq_prod_engineLayer`: the Kraus operator of a branch
  of the folded engine is the product of the operators of its time steps.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95 (every location takes one
time step), l.111 (gates in parallel, no qubit in more than one gate at a time) and Section 2,
lines 95–125 (one circuit on one register).
-/

open Finset CSSTower SingleShotCirc SingleShotSpace FTQCLean.Tower

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {ιT Out' : Type} [Fintype ιT] [DecidableEq ιT]
  {X : ιT → FTQCLean.Tower.Circ Out'} (outQ : Fin (Nt + Ni) → Q ⊕ Q → Σ k, (X k).Q)

/-- An operation of `Spec.circProgJ` is an operation of `Spec.progJ`. -/
theorem mem_progJ_of_mem_circProgJ {x : E.labsJ × CSSTower.Op E.Name} (hx : x ∈ E.circProgJ) :
    (x.1.val, x.2) ∈ E.progJ := by
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hx
  exact hy

-- The qubits of the clock are nested sums of products.
set_option synthInstance.maxSize 4096 in
omit [Fintype ιT] in
/-- **Folded operations of the engine on disjoint names act on disjoint qubits of the clock**,
for `outQ` injective. -/
theorem disjoint_supp_mapOp_placeQ
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    {x y : E.labsJ × CSSTower.Op E.Name} (hx : x ∈ E.circProgJ) (hy : y ∈ E.circProgJ)
    (h : x.2.supp.Disjoint y.2.supp) :
    (QLocal.mapOp (E.placeQ outQ) x.2).supp.Disjoint (QLocal.mapOp (E.placeQ outQ) y.2).supp := by
  have hx' := E.mem_progJ_of_mem_circProgJ hx
  have hy' := E.mem_progJ_of_mem_circProgJ hy
  rw [E.supp_mapOp_placeQ outQ hout hx', E.supp_mapOp_placeQ outQ hout hy']
  intro r hrx hry
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hrx
  obtain ⟨n', hn', he⟩ := List.mem_map.1 hry
  rw [E.injOn_placeQ outQ hout ⟨_, hy', hn'⟩ ⟨_, hx', hn⟩ he] at hn'
  exact h hn hn'

/-- **A bound on the time steps of the engine**: one more than the latest time step of the clock
`Spec.clockTime P₀` of a label of the engine. -/
noncomputable def engineDepth (P₀ : ℕ) : ℕ :=
  E.labsJ.sup (E.clockTime P₀) + 1

/-- Every label of the engine is at a time step below `Spec.engineDepth`. -/
theorem clockTime_lt_engineDepth (P₀ : ℕ) (l : E.labsJ) :
    E.clockTime P₀ l.val < E.engineDepth P₀ :=
  Nat.lt_succ_of_le (Finset.le_sup l.property)

-- The qubits of the clock are nested sums of products.
open Classical in
set_option synthInstance.maxSize 4096 in
/-- **The Kraus operator of a time step of the folded engine** (Gottesman `arXiv:1310.2984v3`,
l.95 and l.111): with the bases `bas`, the Pauli faults `F` and the outcomes `m`, the product of
the Kraus operators of the operations of `Spec.circProgJ` at the time step `u` of the clock
`Spec.clockTime P₀`, folded onto the qubits of the clock along `Spec.placeQ outQ`, as a product
over a finite set. For `0 < P₀` and `outQ` injective, distinct operations at one time step act on
disjoint qubits of the clock, so their Kraus operators commute; no order enters. -/
noncomputable def engineLayer {P₀ : ℕ} (hP₀ : 0 < P₀)
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    (bas : E.labsJ → Bool) (F : E.labsJ → Fault) (m : E.labsJ → Bool) (u : ℕ) :
    Matrix ((Fin B × Q) ⊕ (Fin T × Fin B × (CX ⊕ CZ)) ⊕ (Σ k, (X k).Q) → F2)
      ((Fin B × Q) ⊕ (Fin T × Fin B × (CX ⊕ CZ)) ⊕ (Σ k, (X k).Q) → F2) ℂ :=
  layerProd E.circProgJ.toFinset (fun x => E.clockTime P₀ x.1.val)
    (fun x => kraus (bas x.1) (QLocal.mapOp (E.placeQ outQ) x.2) (F x.1) (m x.1))
    (fun x hx y hy hxy ht => by
      rw [List.mem_toFinset] at hx hy
      refine kraus_commute_of_disjoint (E.disjoint_supp_mapOp_placeQ outQ hout hx hy ?_) _ _ _ _
        _ _
      have hd := E.disjoint_placeQ_of_clockTime_eq outQ hP₀ hout
        (E.mem_progJ_of_mem_circProgJ hx) (E.mem_progJ_of_mem_circProgJ hy)
        (fun he => hxy (Prod.ext (Subtype.ext (Prod.ext_iff.1 he).1) (Prod.ext_iff.1 he).2)) ht
      intro n hnx hny
      exact hd (List.mem_map_of_mem hnx) (List.mem_map_of_mem hny))
    u

-- The qubits of the clock are nested sums of products.
open Classical in
set_option synthInstance.maxSize 4096 in
/-- **The Kraus operator of the folded engine is the product of its time steps** (Gottesman
`arXiv:1310.2984v3`, l.95 and l.111; Section 2, lines 95–125): for `0 < P₀`, `outQ` injective,
every read-out `rdo`, bases `bas`, Pauli faults `F` and outcomes `m`, the Kraus operator of the
branch `m` of the engine `Spec.circJ` with the bases `bas`, folded onto the qubits of the clock
along `Spec.placeQ outQ`, is the product of the operators `Spec.engineLayer` of the time steps
`0, 1, …, engineDepth - 1` of the clock `Spec.clockTime P₀`, the first rightmost. -/
theorem krausOf_fold_eq_prod_engineLayer {Out : Type} (rdo : (E.Lab → Bool) → Out)
    {P₀ : ℕ} (hP₀ : 0 < P₀)
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    (bas : E.labsJ → Bool) (F : E.labsJ → Fault) (m : E.labsJ → Bool) :
    ((CSSInput.rebase ((E.circJ rdo).withProg E.circProgJ (List.Perm.refl _)) bas).fold
        (E.placeQ outQ)).krausOf F m =
      ((List.range (E.engineDepth P₀)).map
        (E.engineLayer outQ hP₀ hout bas F m)).reverse.prod := by
  have hnd : E.circProgJ.Nodup := (E.circJ rdo).nodup.of_map
  unfold CSSTower.Circuit.krausOf kprod engineLayer
  rw [List.foldl_map, ← prod_reverse_map_mul_eq_foldl, mul_one]
  refine prod_reverse_map_eq_layerProd_of_commute hnd (fun a => List.mem_toFinset.symm) ?_
    fun x _ => E.clockTime_lt_engineDepth P₀ x.1
  refine (List.pairwise_pmap _).2 ((E.pairwise_progJ_clockTime P₀).imp_of_mem
    fun {x y} hx hy h hx' hy' hlt => ?_)
  have hx'' : ((⟨x.1, hx'⟩ : E.labsJ), x.2) ∈ E.circProgJ :=
    List.mem_pmap.2 ⟨x, hx, rfl⟩
  have hy'' : ((⟨y.1, hy'⟩ : E.labsJ), y.2) ∈ E.circProgJ :=
    List.mem_pmap.2 ⟨y, hy, rfl⟩
  refine kraus_commute_of_disjoint (E.disjoint_supp_mapOp_placeQ outQ hout hx'' hy'' ?_) _ _ _ _
    _ _
  intro n hnx hny
  exact absurd (h ⟨n, hnx, hny⟩).1 (not_le.2 hlt)

end SingleShotBlocks.Phys.Spec
