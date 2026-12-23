/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.JointColumns

/-!
# Logical SUM and its outgoing physical factors

Reversing the reference-column identification retains all phases.
In particular the outgoing expression is a coherent span of products.
It need not be a convex mixture of errors or a single fixed support.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

def pairSector (n : ℕ) : Submodule ℂ Cols :=
  Submodule.span ℂ {V | ∃ L ∈ f.sector n, ∃ R ∈ f.sector n, V = outputPair L R}

theorem pair_sector_of_pauli (P : QuditPauli p (Wire I)) {S : Finset I} {n : ℕ}
    (hs : S.card ≤ n) (hp : P.support ⊆ region S) :
    QuditPauli.toMatrix P * outputPair f.encodeWord f.encodeWord ∈ f.pairSector n := by
  let x (j : Option Unit) : W := fun i => P.x (j, i)
  let z (j : Option Unit) : W := fun i => P.z (j, i)
  have hx (j) : wordSupport (x j) ⊆ S := by
    intro i hi
    exact (mem_region S (j, i)).mp (hp (GenPauli.mem_support.mpr
      (Or.inl ((mem_wordSupport (x j) i).mp hi))))
  have hz (j) : wordSupport (z j) ⊆ S := by
    intro i hi
    exact (mem_region S (j, i)).mp (hp (GenPauli.mem_support.mpr
      (Or.inr ((mem_wordSupport (z j) i).mp hi))))
  let l := f.disturbed (x none) (z none)
  let r := f.disturbed (x (some ())) (z (some ()))
  have hw (u : Pair) : u = wireWords (fun i => u (none, i)) (fun i => u (some (), i)) := by
    obtain ⟨a, b, rfl⟩ := wireWords_surjective u
    rfl
  have he : QuditPauli.toMatrix P * outputPair f.encodeWord f.encodeWord =
      QuditPauli.phaseChar p P.phase • outputPair l r := by
    ext y q
    obtain ⟨a, b, rfl⟩ := wireWords_surjective y
    change (QuditPauli.toMatrix P *ᵥ (fun w => outputPair f.encodeWord f.encodeWord w q))
      (wireWords a b) = _
    rw [pauli_mulVec, Matrix.smul_apply, smul_eq_mul]
    rw [hw P.x, hw P.z, wireWords_sub, wireWords_dot, AddChar.map_add_eq_mul]
    change (_ * (_ * _)) * (f.encodeWord (a - x none) q.1 *
      f.encodeWord (b - x (some ())) q.2) =
        _ * (f.disturbed (x none) (z none) a q.1 *
          f.disturbed (x (some ())) (z (some ())) b q.2)
    rw [disturbed_apply, disturbed_apply]
    rw [mul_assoc, mul_mul_mul_comm (QuditPauli.phaseChar p _) (QuditPauli.phaseChar p _)]
    rfl
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, f.disturbed_mem hs _ _ (hx none)
    (hz none), _, f.disturbed_mem hs _ _ (hx (some ())) (hz (some ())), rfl⟩)

theorem sum_factor {V : Cols} {n : ℕ}
    (hv : asState V ∈ tier n (f.code (sumLabels (labelColumns p)))) :
    ∃ Y ∈ f.pairSector n, V = Y * logicalSUM p := by
  let L := (f.pairSector n).map (pre (logicalSUM p))
  suffices V ∈ L by
    obtain ⟨Y, hy, he⟩ := this
    exact ⟨Y, hy, he.symm⟩
  change asColumns (asState V) ∈ L
  apply tier_induction hv
  intro S hs v h
  change v ∈ L.comap asColumns
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨P, hp, rfl⟩
  change asColumns (onPair _ _) ∈ L
  rw [asColumns_on, sum_columns, ← Matrix.mul_assoc]
  exact Submodule.mem_map_of_mem (f.pair_sector_of_pauli P hs hp)

variable {w : Waits I p} {A : Type} [DecidableEq A]

theorem transversal_factor (c : f.Clock w ↪ A) (F : Finset A) (d : f.Devices w)
    (u : (f.transversal c F d).Outcome) {X Y : Op} {a b n : ℕ}
    (hx : X ∈ f.sector a) (hy : Y ∈ f.sector b)
    (hn : a + b + (sumDrawColumns c F).card ≤ n) :
    ∃ Z ∈ f.pairSector n,
      (f.transversal c F d).operator u * outputPair X Y = Z * logicalSUM p := by
  let P := f.transversal c F d
  apply f.sum_factor
  rw [asState_mul]
  apply tier_induction (f.state_mem hx hy)
  intro S hs v hv
  have he : nativeSUMColumns P = sumDrawColumns c F :=
    native_columns_from_pairedClock _ F P (d.gate.marked _ _)
  have h := nativeSUM_encoded_mem P (fullSchedule I).order_nodup (fullSchedule I).all_lanes
    f.points f.nz f.degree S (labelColumns p) hv u
  apply mem_tier _ h
  rw [he]
  exact (card_union_le _ _).trans ((Nat.add_le_add hs le_rfl).trans hn)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
