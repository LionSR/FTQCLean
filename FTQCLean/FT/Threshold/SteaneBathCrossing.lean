/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneBoundarySectors
import FTQCLean.FT.Threshold.SteaneDecoderObstruction

/-!
# A shared bath can obstruct transport past an intervening gate

On the first data wait the bath selects identity or a one-wire X. An intervening
operation XORs wire 0 of the other physical Steane bank into that bath. On the
fixed transcript, moving the later operator before the crossing changes an
observable marginal for every proposed replacement confined to the producer and bath.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.DecoderBoundary

abbrev Memory := Bool → Ket
abbrev JointMemory := Word → Memory

/-- A single bath-controlled local fault on the first wait. Keep the fixed
raw-6 transcript and decoded zero-syndrome amplitude. -/
noncomputable def controlledRow : Memory →ₗ[ℂ] Memory :=
  LinearMap.pi fun t => (CNOT.logicalRow (CNOT.repeated (raw 6))
    (firstWait 0 (if t then dataBitFlip else 1)) 0).comp (LinearMap.proj t)

/-- Matrix blocks of the two-qubit controlled X, indexed by output and input bath. -/
def waitBlock (t i : Bool) : Matrix F2 F2 ℂ := if t = i then (if t then dataBitFlip else 1) else 0

/-- The local fault is a reversible basis permutation on one data qubit and the bath. -/
def waitPerm : (Bool × F2) ≃ (Bool × F2) where
  toFun v := (v.1, if v.1 then v.2 + 1 else v.2)
  invFun v := (v.1, if v.1 then v.2 + 1 else v.2)
  left_inv := by decide
  right_inv := by decide

theorem waitBlock_entry (t i : Bool) (x y : F2) :
    waitBlock t i x y = if (t,x) = waitPerm (i,y) then 1 else 0 := by
  cases t <;> cases i <;> simp [waitBlock, waitPerm, dataBitFlip, Matrix.one_apply]

/-- The coupled fault at this one wait has exactly the stated fixed-transcript
map when the physical bath-index contractions are performed. -/
theorem controlledRow_blocks (d : Memory) (t : Bool) : controlledRow d t =
    ∑ i : Bool, CNOT.logicalRow (CNOT.repeated (raw 6)) (firstWait 0 (waitBlock t i)) 0 (d i) := by
  rw [sum_eq_single t]
  · simp [controlledRow, waitBlock]
  · intro i _ hi
    rw [waitBlock, ite_eq_right (Ne.symm hi)]
    change (sectorCoordinates ((CNOT.repeated (raw 6)).branch (firstWait 0 0) (d i)) 0).val = 0
    rw [wait_branch]
    have eq : (Layout.onWire (0 : Wire) 0).val = 0 := by
      ext y x
      change Qubit.onSite (0 : Wire) 0 y x = 0
      rw [Qubit.onSite_eq_piKronecker, Matrix.piKronecker_update_apply]
      simp
    simp [eq]
  · simp

/-- This particular wait occurs before ideal extraction, so every output is
already encoded. Reading row zero leaves the entire physical raw branch. -/
theorem firstWait_row (r : Hadamard.Transcript) (M : Matrix F2 F2 ℂ) (d : Ket) :
    CNOT.logicalRow r (firstWait 0 M) 0 d = r.branch (firstWait 0 M) d := by
  let v := r.branch (firstWait 0 M) d
  have codeword : v ∈ code.codeSpace := by
    dsimp only [v]
    rw [wait_branch]
    exact r.ideal_code _
  let x : code.codeSpace := ⟨v,codeword⟩
  have coords : sectorCoordinates v = Pi.single 0 x := by
    apply sectorCoordinates.symm.injective
    change assemble (sectorCoordinates v) = assemble _
    rw [assemble_coordinates, assemble_single, show representative 0 = 1 from by decide]
    simp [act, x]
  change (sectorCoordinates v 0).val = v
  rw [coords, Pi.single_eq_same]

/-- The operator used in the obstruction is the whole unnormalized physical
branch for the chosen raw log, with the output bath retained. -/
theorem controlledRow_physical (d : Memory) (t : Bool) : controlledRow d t =
    ∑ i : Bool, (CNOT.repeated (raw 6)).branch (firstWait 0 (waitBlock t i)) (d i) := by
  simp only [controlledRow_blocks, firstWait_row]

/-- Extend a producer/bath map by the identity on the spectator. -/
def onProducer (A : Memory →ₗ[ℂ] Memory) : JointMemory →ₗ[ℂ] JointMemory :=
  LinearMap.pi fun s => A.comp (LinearMap.proj s)

/-- Wire 0 of the spectator bank controls a bit flip on the bath. The pending Steane
data ket is untouched, including on coherent superpositions of both bits. -/
def cross : JointMemory →ₗ[ℂ] JointMemory where
  toFun d s t := d s (decide (s (0 : Wire) = 1) ^^ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cross_involution (d : JointMemory) : cross (cross d) = d := by
  funext s t
  change d s (_ ^^ (_ ^^ t)) = d s t
  cases h : decide (s (0 : Wire) = 1) <;> cases t <;> rfl

/-- Exact raw amplitudes distinguish the two memory basis components on the
same input. The identity insertion at the named wait is evaluated physically. -/
theorem controlledRow_witness :
    ∃ d : Ket, controlledRow (fun _ => d) false = 0 ∧ controlledRow (fun _ => d) true ≠ 0 := by
  obtain ⟨x,y,d,hin,_,_,hout,hy⟩ := decoder_counterexample
  let r := CNOT.repeated (raw 6)
  have zero : r.branch (firstWait 0 1) d = 0 := by
    rw [wait_branch]
    change r.branch .ideal (Qubit.onSite (0 : Wire) 1 *ᵥ d) = 0
    rw [Qubit.onSite_one, one_mulVec, r.ideal_sector, hin]
    have different : sector r.first ≠ sector (raw 1) := by decide
    simp [Pi.single_eq_of_ne different]
  refine ⟨d, ?_, ?_⟩
  · change (sectorCoordinates (r.branch (firstWait 0 1) d) 0).val = 0
    simp [zero]
  · change (sectorCoordinates (r.branch waitX d) 0).val ≠ 0
    rw [show sectorCoordinates (r.branch waitX d) = _ from hout, Pi.single_eq_same]
    intro h
    exact hy (h ▸ Submodule.zero_mem _)

/-- Failure of every producer-local replacement, even when it may act on the
entire bath and may depend on the fixed crossing and raw record. -/
theorem no_producer_map :
    ¬ ∃ A : Memory →ₗ[ℂ] Memory,
      cross.comp (onProducer A) = (onProducer controlledRow).comp cross := by
  rintro ⟨A,eq⟩
  obtain ⟨d,h0,h1⟩ := controlledRow_witness
  let input : JointMemory := fun _ _ => d
  have fixed : cross input = input := rfl
  have result := LinearMap.congr_fun eq input
  simp only [LinearMap.comp_apply, fixed] at result
  have left := congrFun (congrFun result (0 : Word)) false
  have right := congrFun (congrFun result (fun _ => (1 : F2))) true
  change A (fun _ => d) false = controlledRow (fun _ => d) false at left
  change A (fun _ => d) false = controlledRow (fun _ => d) true at right
  exact h1 (right.symm.trans (left.trans h0))

/-- Marginalize the final bath and physical word, keeping the classical raw
record and a specified computational outcome of the spectator bank. -/
noncomputable def rowMass (v : Memory) : ℝ := ∑ t : Bool, ∑ w : Word, Complex.normSq (v t w)

private theorem mass_zero (v : Memory) : rowMass v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext t w
    have nonneg (t : Bool) (_ : t ∈ (univ : Finset Bool)) :
        0 ≤ ∑ x : Word, Complex.normSq (v t x) := sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have ht := (sum_eq_zero_iff_of_nonneg nonneg).mp h t (mem_univ _)
    have hw := (sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg (v t x)).mp ht w
      (mem_univ _)
    exact Complex.normSq_eq_zero.mp hw
  · rintro rfl
    simp [rowMass]

/-- Even after discarding the bath, pending data and a finite private Kraus
index, no producer-local operation reproduces the raw-record and spectator
marginal for all inputs. No normalization assumptions on the operators are needed. -/
theorem no_producer_marginal {K : Type*} [Fintype K] :
    ¬ ∃ A : K → Memory →ₗ[ℂ] Memory, ∀ (d : JointMemory) (s : Word),
      (∑ k, rowMass (cross (onProducer (A k) d) s)) =
        rowMass (onProducer controlledRow (cross d) s) := by
  rintro ⟨A,agree⟩
  obtain ⟨d,h0,h1⟩ := controlledRow_witness
  let q : Memory := fun t => if t then 0 else d
  let input : JointMemory := fun _ => q
  have flat (s : Word) (k : K) : rowMass (cross (onProducer (A k) input) s) = rowMass (A k q) := by
    unfold rowMass
    rw [Fintype.sum_bool, Fintype.sum_bool]
    change (∑ w, Complex.normSq (A k q (_ ^^ true) w)) +
      (∑ w, Complex.normSq (A k q (_ ^^ false) w)) =
      (∑ w, Complex.normSq (A k q true w)) + (∑ w, Complex.normSq (A k q false w))
    cases h : decide (s (0 : Wire) = 1) <;> simp [add_comm]
  have dark : onProducer controlledRow (cross input) (0 : Word) = 0 := by
    funext t
    cases t
    · exact h0
    · exact (CNOT.logicalRow (CNOT.repeated (raw 6)) waitX 0).map_zero
  have bright : onProducer controlledRow (cross input) (fun _ => 1) ≠ 0 := by
    intro h
    exact h1 (congrFun h true)
  have a := agree input 0
  have b := agree input (fun _ => 1)
  simp_rw [flat] at a b
  rw [dark, (mass_zero 0).mpr rfl] at a
  rw [a] at b
  exact bright ((mass_zero _).mp b.symm)

end Steane713.Syndrome.DecoderBoundary
