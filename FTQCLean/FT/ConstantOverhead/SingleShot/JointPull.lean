/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.InjectSteane

/-!
# A sample of the joint noise read on a subfamily of the towers

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
local stochastic noise model on all locations of the simulating circuit, those of the circuits
preparing the ancillas included (Section 6, lines 441–502). When the noise is put on the
locations of a family `Y` of `N` towers, of which a run uses only the towers `π c` for an
embedding `π : Fin M ↪ Fin N`, a sample of the joint noise of `Y` restricts to a sample of the
joint noise of the family `c ↦ Y (π c)`: the same fault path on the circuit locations and on the
locations of the towers used, the same choices and the same ideal records at those towers
(`ConstantOverheadJointNoise.JointSampleOf.pull`). The fault path, the faults, the unencoded
ancilla error and the bad region of a tower used are those of the full sample at its index.

## Main definitions

* `ConstantOverheadJointNoise.pullLoc`: the locations of the subfamily inside those of `Y`.
* `ConstantOverheadJointNoise.JointSampleOf.pull`: the sample read on the subfamily.

## Main statements

* `ConstantOverheadJointNoise.toLeft_pull`: the faulty circuit locations are unchanged.
* `ConstantOverheadJointNoise.towerPath_pull`, `ConstantOverheadJointNoise.towerFault_pull`:
  the fault path and the faults of tower `c` of the subfamily are those of tower `π c`.
* `SingleShotCirc.pairTowerAnc_pull`, `SingleShotCirc.pairTowerReg_pull`: the same for the
  unencoded ancilla error and the bad region of a tower.
-/

open Finset

namespace ConstantOverheadJointNoise

open FTQCLean.Tower

variable {N M : ℕ} {Out : Type} {Y : Fin N → Circ Out} {α : Type*}

/-- **The locations of a subfamily of the towers inside the locations of the family**: the
circuit locations are kept, a location `l` of tower `c` of the family `c ↦ Y (π c)` is the
location `l` of tower `π c`. -/
def pullLoc (π : Fin M ↪ Fin N) : JointLoc (fun c => Y (π c)) α → JointLoc Y α :=
  Sum.map id (Sigma.map π fun _ => id)

theorem pullLoc_injective (π : Fin M ↪ Fin N) :
    Function.Injective (pullLoc (Y := Y) (α := α) π) :=
  Function.injective_id.sumMap (π.injective.sigma_map fun _ => Function.injective_id)

/-- **A sample of the joint noise read on the towers `π c`**: the fault path on the circuit
locations and on the locations of the towers `π c`, the adversary's choice at the circuit
locations and at the towers `π c`, and the ideal records of the towers `π c`. -/
noncomputable def JointSampleOf.pull (π : Fin M ↪ Fin N) {C : Type*} (ω : JointSampleOf Y α C) :
    JointSampleOf (fun c => Y (π c)) α C :=
  ((ω.1.1.preimage (pullLoc π) (pullLoc_injective π).injOn,
      (ω.1.2.1, fun c l => ω.1.2.2 (π c) l)), fun c => ω.2 (π c))

variable (π : Fin M ↪ Fin N) {C : Type*} (ω : JointSampleOf Y α C)

/-- The faulty circuit locations of the sample read on a subfamily are those of the sample. -/
@[simp] theorem toLeft_pull : (ω.pull π).1.1.toLeft = ω.1.1.toLeft := by
  ext a
  simp [JointSampleOf.pull, pullLoc]

/-- **Reading on a subfamily commutes with relabelling the locations of the circuit**: the fault
path relabelled along `jointLocMap j` and read on the towers `π c` is the fault path read on them
and relabelled. -/
theorem preimage_pullLoc_map_jointLocMap {α' : Type*} (j : α ↪ α') (Ψ : Finset (JointLoc Y α)) :
    (Ψ.map (jointLocMap j)).preimage (pullLoc π) (pullLoc_injective π).injOn =
      (Ψ.preimage (pullLoc π) (pullLoc_injective π).injOn).map (jointLocMap j) := by
  ext x
  rcases x with a | ⟨k, l⟩ <;>
    simp [mem_preimage, mem_map, pullLoc, jointLocMap, Function.Embedding.coe_sumMap, Sigma.map]

/-- The fault path of tower `c` of the subfamily is the fault path of tower `π c`. -/
@[simp] theorem towerPath_pull (c : Fin M) :
    towerPath (ω.pull π).1.1 c = towerPath ω.1.1 (π c) := by
  ext l
  simp [JointSampleOf.pull, pullLoc, Sigma.map]

/-- The faults of tower `c` of the subfamily are the faults of tower `π c`. -/
@[simp] theorem towerFault_pull (c : Fin M) :
    towerFault (ω.pull π).1.1 (ω.pull π).1.2.2 c = towerFault ω.1.1 ω.1.2.2 (π c) := by
  funext l
  simp only [towerFault, towerPath_pull]
  rfl

end ConstantOverheadJointNoise

namespace SingleShotCirc

open ConstantOverheadJointNoise FTQCLean.Tower

variable {Out P : Type} {N M : ℕ} {α C : Type*}
  (Z : Fin N → PairTower Out P) (π : Fin M ↪ Fin N) (ω : JointSampleOf (towerCircs Z) α C)

/-- The unencoded ancilla error of tower `c` of a subfamily of towers is that of tower `π c`. -/
@[simp] theorem pairTowerAnc_pull (c : Fin M) :
    pairTowerAnc (fun c => Z (π c)) (ω.pull π) c = pairTowerAnc Z ω (π c) := by
  simp only [pairTowerAnc]
  rw [towerFault_pull π ω c]
  rfl

/-- The bad region of tower `c` of a subfamily of towers is that of tower `π c`. -/
@[simp] theorem pairTowerReg_pull [Fintype P] (c : Fin M) :
    pairTowerReg (fun c => Z (π c)) (ω.pull π) c = pairTowerReg Z ω (π c) := by
  simp only [pairTowerReg]
  rw [towerPath_pull π ω c]

end SingleShotCirc
