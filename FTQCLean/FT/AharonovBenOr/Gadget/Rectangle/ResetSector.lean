/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetFourier
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PairSpace

/-!
# Single-block error spaces for polynomial recovery

The objects of the span are matrices with a whole logical input
column index. A linear combination must use the same coefficients
for every logical value. This keeps the correction statement valid
on entanglement with arbitrary other wires and with an environment.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeReset JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "M" => Matrix W W ℂ
local notation "C" => reedSolomon f.points (f.degree + 1)
local notation "D" => reedSolomon f.points (2 * f.degree + 1)
local notation "B" => zeroLabelCode f.points f.nz (2 * f.degree)
local notation "U" => weightedFourierCircuit p f.weights

open RecoveryLaneFault
local notation "Op" => Matrix W Q ℂ

def shiftWord (e z : W) : Matrix W W ℂ :=
  QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I)

theorem shiftWord_zero : shiftWord (0 : W) 0 = 1 :=
  (QuditPauli.toMatrix (d := p) (ι := I)).map_one

def disturbed (e z : W) : Op := shiftWord e z * f.encodeWord

theorem disturbed_apply (e z u : W) (q : Q) :
    f.disturbed e z u q =
      QuditPauli.phaseChar p (z ⬝ᵥ (u - e)) *
        polynomialLabelKet f.points f.nz f.degree q (u - e) := by
  change (shiftWord e z *ᵥ polynomialLabelKet f.points f.nz f.degree q) u = _
  rw [shiftWord, pauli_mulVec]
  simp

def sector (n : ℕ) : Submodule ℂ Op :=
  Submodule.span ℂ {E | ∃ (S : Finset I) (e z : W), S.card ≤ n ∧ wordSupport e ⊆ S ∧
    wordSupport z ⊆ S ∧ E = f.disturbed e z}

theorem disturbed_mem {S : Finset I} {n : ℕ} (hs : S.card ≤ n) (e z : W)
    (he : wordSupport e ⊆ S) (hz : wordSupport z ⊆ S) :
    f.disturbed e z ∈ f.sector n :=
  Submodule.subset_span ⟨S, e, z, hs, he, hz, rfl⟩

theorem encoder_mem (n : ℕ) : f.encodeWord ∈ f.sector n := by
  have h : wordSupport (0 : W) ⊆ ∅ := by simp [wordSupport]
  have he := f.disturbed_mem (by simp : (∅ : Finset I).card ≤ n) 0 0 h h
  rwa [disturbed, shiftWord_zero, Matrix.one_mul] at he

theorem sector_mono {a b : ℕ} (h : a ≤ b) : f.sector a ≤ f.sector b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, e, z, hs, he, hz, rfl⟩
  exact f.disturbed_mem (hs.trans h) _ _ he hz

omit [DecidableEq I] in
private theorem empty_word {e : W} (he : wordSupport e ⊆ ∅) : e = 0 := by
  funext i
  by_contra hn
  exact notMem_empty i (he ((mem_wordSupport e i).mpr hn))

theorem sector_zero {E : Op} (he : E ∈ f.sector 0) : ∃ a : ℂ, E = a • f.encodeWord := by
  suffices h : f.sector 0 ≤ Submodule.span ℂ ({f.encodeWord} : Set Op) by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h he)
    exact ⟨a, ha.symm⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨S, e, z, hs, hx, hz, rfl⟩
  have hS := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  subst S
  rw [empty_word hx, empty_word hz, disturbed, shiftWord_zero, Matrix.one_mul]
  exact Submodule.subset_span (Set.mem_singleton _)

variable {w : Waits I p} {j : Bool} {n : ℕ}
local notation "Env" => OtherPorts I p
local instance ccsectorInst1 : Fintype Env := inferInstance

theorem piece_on_shift (k : Piece (f.schedule w j)) (hk : k.masks.charge ≤ n) (hn : n ≤ f.budget)
    {S : Finset I} (hs : S.card ≤ f.budget) (e z : W) (he : wordSupport e ⊆ S)
    (hz : wordSupport z ⊆ S) : k.op f.weights * f.disturbed e z ∈ f.sector n := by
  obtain ⟨r⟩ := f.pieceResponse k hs (hk.trans hn) e z he hz
  have heq : k.op f.weights * f.disturbed e z =
      ∑ a, r.amp a (k.x, k.z) • f.disturbed (r.x a) (r.z a) := by
    ext u q
    rw [disturbed, ← Matrix.mul_assoc, Matrix.sum_apply]
    have h : (k.op f.weights * shiftWord e z) =
        (k.full f.weights e z).submatrix (fun x => ((k.x, k.z), x)) id := by
      rw [← k.mul f.weights e z]
      rfl
    rw [h]
    exact (r.evaluate q (k.x, k.z) u).trans <| sum_congr rfl fun a _ => by
      rw [Matrix.smul_apply, smul_eq_mul, disturbed_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (f.disturbed_mem (k.masks.terminal_le_charge.trans hk) _ _ (r.xSupport a) (r.zSupport a))

/-- Operational form of fresh-error confinement, independent of the
arbitrary incoming coherent combination of correctable shifts. -/
theorem recovery_sector {T : M} (ht : T ∈ blockSpace (f.schedule w j) f.weights n)
    (hn : n ≤ f.budget) {E : Op} (he : E ∈ f.sector f.budget) :
    T * E ∈ f.sector n := by
  change E ∈ (f.sector n).comap (post T)
  refine (Submodule.span_le.mpr ?_) he
  rintro _ ⟨S, e, z, hs, hx, hz, rfl⟩
  change T ∈ (f.sector n).comap (pre (f.disturbed e z))
  refine (Submodule.span_le.mpr ?_) ht
  rintro _ ⟨k, hk, rfl⟩
  exact f.piece_on_shift k hk hn hs e z hx hz

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
