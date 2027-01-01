/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Truncated
import FTQCLean.FT.Threshold.Steane.Hadamard.ThreeRoundTransfer

/-!
# Partially truncated CNOT on arbitrary incident syndrome sectors

Resolve each leading EC into its physical sector-to-sector maps before the joint
gate and any retained trailing EC. The 64 incoming labels on each bank have
independent logical components. A faulty EC can change that component.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.Layout.ThreeRound.Hadamard
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.CNOT

/-- One transfer entry, with the physical input projection and output embedding. -/
noncomputable def sectorTerm (L : EndBlock) (u v : Sector) : EndBlock :=
  (embedSector u).comp ((Hadamard.transfer L u v).comp
    ((LinearMap.proj v).comp sectorCoordinates.toLinearMap))

/-- The scheduled leading EC filters every block, also on unencoded inputs. -/
theorem expand_bank (r : Transcript) (c : Circuit) :
    r.branch c = ∑ u ∈ correctableSectors, ∑ v : Sector, sectorTerm (r.branch c) u v := by
  apply LinearMap.ext
  intro x
  have hf (d : Ket) : r.branch c d ∈ code.errorSpace 1 := by
    rw [r.branch_apply]
    exact arbitrary_input c r.first r.middle r.last d
  simpa only [sectorTerm, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.id_apply] using filtered_transfer _ hf LinearMap.id x

def Path.input (p : Path) (target : Bool) : Circuit :=
  match p with
  | .fault (.inl (b, a)) F =>
    if b = target then .fault a.1 a.2.1 a.2.2 F else .ideal
  | _ => .ideal

theorem Path.leading_eq (p : Path) (r : Boundary) :
    p.leading r = r.run (p.input false) (p.input true) := by
  cases p with
  | ideal => rfl
  | fault l F =>
    rcases l with ⟨b, a⟩ | i | ⟨b, a⟩
    · cases b <;> rfl
    · rfl
    · rfl

private theorem blocks_sum {K : Type*} (S : Finset K) (A : K → EndBlock) (B : EndBlock) :
    blocks (∑ k ∈ S, A k) B = ∑ k ∈ S, blocks (A k) B ∧
      blocks B (∑ k ∈ S, A k) = ∑ k ∈ S, blocks B (A k) := by
  constructor <;> apply product_ext <;> intro x y <;> funext t <;>
    simp [tensorBlock, sum_mul, mul_sum]

noncomputable def Path.entries (p : Path) (r : Boundary) (bank : Bool) :=
  sectorTerm ((if bank then r.target else r.control).branch (p.input bank))

/-- Operator equality on all physical states. Each leading EC has 64 incoming
sectors and only 22 possible outgoing sectors; the two transfer entries act jointly
on an entangled state. They retain the raw branch amplitudes and logical maps. -/
theorem Path.leading_sectors (p : Path) (r : Boundary) :
    p.leading r = ∑ u ∈ correctableSectors, ∑ v : Sector,
      ∑ w ∈ correctableSectors, ∑ z : Sector,
        blocks (p.entries r false u v) (p.entries r true w z) := by
  rw [p.leading_eq, Boundary.run]
  conv_lhs =>
    rw [expand_bank r.control (p.input false), expand_bank r.target (p.input true)]
  simp only [(blocks_sum _ _ _).1, (blocks_sum _ _ _).2, Path.entries, Bool.false_eq_true,
    ite_false, ite_true]

/-- Exact physical transfer on an arbitrary incoming data/reference state. The
next operation can consume the delegated ECs. The logical maps in the entries
depend on the incoming sectors when a leading bank is faulty. -/
theorem Suffix.all_sectors {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Suffix) (r : Boundary) (p : s.AllowedPath) (d : I → State)
    (next : (I → State) →ₗ[ℂ] V) :
    let after := (s.run (p.val.output false) (p.val.output true)).comp p.val.gate.matrix.mulVecLin
    next (fun j => s.branch r p (d j)) = ∑ u ∈ correctableSectors, ∑ v : Sector,
      ∑ w ∈ correctableSectors, ∑ z : Sector, next (fun j => after
        (blocks (p.val.entries r false u v) (p.val.entries r true w z) (d j))) := by
  dsimp only
  simp only [← map_sum]
  refine congrArg _ ?_
  funext j
  simp only [Suffix.branch, LinearMap.comp_apply, Finset.sum_apply, ← map_sum]
  rw [p.val.leading_sectors r]
  simp only [LinearMap.sum_apply]

end Steane713.Syndrome.CNOT
