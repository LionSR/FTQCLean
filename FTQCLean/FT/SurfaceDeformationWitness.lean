/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFrameWitness

/-!
# Detectors for code deformation with random first checks

The same detection problem handles a cut in a patch rotation and a growth
step with no cut. This is the general part of `RotationTransitions`. Keeping
it independent of the specific rotation geometry lets the growth and
factory proofs use it directly.
-/

open Finset Matrix

namespace LatticeSurgery.DeformDem

open FrameDem

variable {P Q O : Type*} [Fintype P] [Fintype Q] [Fintype O] [DecidableEq Q]
variable (B0 B : Matrix Q P F2) (old : Q → Prop) [DecidablePred old] (Lo : Matrix O P F2)
  (T : ℕ)

/-- The detector matrix of a deformation step: in the first round only the old checks have a
detector, reading the old check `B0`; later detectors are those of the frame problem of `B`. -/
def detMat : Matrix (Fin (T + 2) × Q) (Fault P Q T) F2 := fun k f =>
  if k.1.val = 0 then (if old k.2 then FrameDem.detMat B0 T k f else 0)
  else FrameDem.detMat B T k f

/-- **The decoding problem of a code deformation step.** -/
def problem : DistProblem (Fin (T + 2) × Q) O (Fault P Q T) where
  H := detMat B0 B old T
  L := FrameDem.obsMat Lo T

variable {B0 B old Lo T}

theorem detMat_mulVec (f : Fault P Q T → F2) (k : Fin (T + 2) × Q) :
    (detMat B0 B old T *ᵥ f) k =
      if k.1.val = 0 then (if old k.2 then (FrameDem.detMat B0 T *ᵥ f) k else 0)
      else (FrameDem.detMat B T *ᵥ f) k := by
  simp only [detMat, mulVec, dotProduct]
  split_ifs <;> simp

/-! #### The record -/

omit [Fintype Q] [DecidableEq Q] in
variable (B0 B old) in
/-- The detectors computed from the record: the reports `r` of the `T + 1` noisy rounds and the
perfect readout, the outcomes `u` of the qubits measured once at the step, and the known
values `κ` of the old checks before the step. -/
def detect (r : Fin (T + 2) → Q → F2) (u : P → F2) (κ : Q → F2) :
    Fin (T + 2) × Q → F2 := fun k =>
  if k.1.val = 0 then
    (if old k.2 then r 0 k.2 + ∑ q, (B0 k.2 q + B k.2 q) * u q + κ k.2 else 0)
  else FrameDem.detect T r k

omit [Fintype Q] [DecidableEq Q] in
private theorem detect_shift (r : Fin (T + 2) → Q → F2) (s : Q → F2) (k : Fin (T + 2) × Q)
    (hk : k.1.val ≠ 0) : FrameDem.detect T (fun i => s + r i) k = FrameDem.detect T r k := by
  simp only [FrameDem.detect, hk, ↓reduceDIte, Pi.add_apply]
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]

/-- **The decoder sees only the record.** If the checks have first values `s` (random for the
new checks), the cut qubits have ideal outcomes `g`, and the known value of every old check is
`κ c = s c + ∑_q (B0 - B) c q g q`, then the detectors computed from the record of a fault
history are its syndrome. -/
theorem detect_tape (f : Fault P Q T → F2) (s : Q → F2) (g : P → F2) (κ : Q → F2)
    (hκ : ∀ c, old c → κ c = s c + ∑ q, (B0 c q + B c q) * g q) :
    detect B0 B old (fun i => s + record B f i) (g + data f 0) κ = detMat B0 B old T *ᵥ f := by
  funext ⟨i, c⟩
  rw [detMat_mulVec]
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    subst this
    simp only [detect, Fin.val_zero, ↓reduceIte]
    split_ifs with ho
    · rw [FrameDem.detMat_mulVec]
      simp only [record, Pi.add_apply, acc_zero, flipP, Fin.val_zero, ↓reduceDIte,
        Pi.zero_apply, add_zero]
      have e : ∑ q, (B0 c q + B c q) * (g q + data f 0 q) =
          ∑ q, (B0 c q + B c q) * g q + ((B0 *ᵥ data f 0) c + (B *ᵥ data f 0) c) := by
        simp only [mul_add, sum_add_distrib, mulVec, dotProduct, add_mul]
      rw [e, hκ c ho]
      generalize s c = s1
      generalize (B *ᵥ data f 0) c = a
      generalize flipE f 0 c = fl
      generalize (∑ q, (B0 c q + B c q) * g q) = G
      generalize (B0 *ᵥ data f 0) c = x
      revert s1 a fl G x
      decide
    · rfl
  · simp only [detect, hi, ↓reduceIte]
    rw [← FrameDem.detect_record, detect_shift _ _ _ hi]

/-! #### Distance -/

omit [DecidableEq Q] [Fintype O] in
variable (B0 old Lo) in
/-- The old checks **protect `Lo` to distance `d`**: a data error invisible to every old check
and lighter than `d` does not flip `Lo`. -/
def Protects (d : ℕ) : Prop :=
  ∀ v : P → F2, (∀ c, old c → (B0 *ᵥ v) c = 0) → hammingNorm v < d → Lo *ᵥ v = 0

omit [Fintype Q] [DecidableEq Q] in
theorem norm_mix_le {cut : P → Prop} [DecidablePred cut] (f : Fault P Q T → F2) :
    hammingNorm (fun q => if cut q then data f 0 q else final f q) ≤
      ∑ j, hammingNorm (data f j) := by
  classical
  unfold hammingNorm
  calc #(univ.filter fun q => (if cut q then data f 0 q else final f q) ≠ 0)
      ≤ #(univ.biUnion fun j => univ.filter fun q => data f j q ≠ 0) := by
        apply card_le_card
        intro q hq
        simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hq ⊢
        split_ifs at hq
        · exact ⟨0, hq⟩
        · by_contra hn
          push Not at hn
          apply hq
          simp only [final, Finset.sum_apply]
          exact sum_eq_zero fun j _ => hn j
    _ ≤ ∑ j, #(univ.filter fun q => data f j q ≠ 0) := card_biUnion_le

/-- **Distance of a deformation step.** If the old checks protect `Lo` to distance `d`, and the
old checks `B0` differ from the new checks `B` only on the cut `cut`, on which `B` and `Lo`
vanish, then every fault history with no detection event that flips `Lo` has weight at least
`d`, whatever the number of rounds. -/
theorem distGE {d : ℕ} {cut : P → Prop} (hP : Protects B0 old Lo d)
    (h1 : ∀ c q, ¬ cut q → B0 c q = B c q) (h2 : ∀ c q, cut q → B c q = 0)
    (h3 : ∀ o q, cut q → Lo o q = 0) : (problem B0 B old Lo T).DistGE d := by
  classical
  intro f ⟨hH, hL⟩
  change detMat B0 B old T *ᵥ f = 0 at hH
  change FrameDem.obsMat Lo T *ᵥ f ≠ 0 at hL
  rw [FrameDem.obsMat_mulVec] at hL
  by_contra small
  push Not at small
  set v : P → F2 := fun q => if cut q then data f 0 q else final f q with hv
  have hB : ∀ c, (B *ᵥ final f) c = (B *ᵥ data f 0) c + flip f 0 c := by
    intro c
    rw [FrameDem.syndrome_final, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin (T + 1), (FrameDem.detMat B T *ᵥ f) (i.succ, c) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have h := congrFun hH (i.succ, c)
      rw [detMat_mulVec] at h
      simpa using h
    rw [hrest, add_zero, FrameDem.detMat_mulVec]
    simp [flipE, flipP]
  have hold : ∀ c, old c → (B0 *ᵥ v) c = 0 := by
    intro c hc
    have h0 := congrFun hH (0, c)
    rw [detMat_mulVec] at h0
    simp only [Fin.val_zero, ↓reduceIte, hc, Pi.zero_apply] at h0
    rw [FrameDem.detMat_mulVec] at h0
    simp only [flipE, flipP, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Pi.zero_apply,
      add_zero] at h0
    have hpt : ∀ q, B0 c q * v q = B c q * final f q + (B c q + B0 c q) * data f 0 q := by
      intro q
      simp only [hv]
      by_cases hq : cut q
      · simp [hq, h2 c q hq]
      · simp only [hq, ↓reduceIte, h1 c q hq]
        ring_nf
        have h2' : (2 : F2) = 0 := rfl
        simp [h2']
    have e : (B0 *ᵥ v) c = (B *ᵥ final f) c + ((B *ᵥ data f 0) c + (B0 *ᵥ data f 0) c) := by
      simp only [mulVec, dotProduct, hpt, sum_add_distrib, add_mul]
    rw [e, hB c]
    have : (B0 *ᵥ data f 0) c = flip f 0 c := CharTwo.add_eq_zero.mp h0
    rw [this]
    ring_nf
    have h2' : (2 : F2) = 0 := rfl
    simp [h2']
  have hLo : Lo *ᵥ v = Lo *ᵥ final f := by
    funext o
    simp only [mulVec, dotProduct, hv]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : cut q
    · simp [hq, h3 o q hq]
    · simp [hq]
  have hw : hammingNorm v < d := by
    have := norm_mix_le (cut := cut) f
    rw [← hv] at this
    rw [FrameDem.hammingNorm_eq] at small
    omega
  exact hL (by rw [← hLo]; exact hP v hold hw)

omit [Fintype Q] [Fintype O] [DecidableEq Q] [DecidablePred old] in
/-- **Inherited protection.** If every check of a code `A` is an old check of the step, and `A`
protects `Lo` to distance `d`, so do the old checks. -/
theorem protects_of_rows {Qa : Type*} {A : Matrix Qa P F2}
    (hrows : ∀ a, ∃ c, old c ∧ B0 c = A a) {d : ℕ} (hA : FrameDem.Protects A Lo d) :
    Protects B0 old Lo d := by
  intro v hv hw
  refine hA v ?_ hw
  funext a
  obtain ⟨c, hc, e⟩ := hrows a
  have := hv c hc
  simp only [mulVec, dotProduct, e] at this
  simpa [mulVec, dotProduct] using this

/-! #### Degree -/

theorem row_le {w : ℕ} (hw0 : B0.RowWeightLe w) (hw : B.RowWeightLe w) (k : Fin (T + 2) × Q) :
    hammingNorm ((detMat B0 B old T).row k) ≤ w + 2 := by
  by_cases hk : k.1.val = 0
  · by_cases ho : old k.2
    · have e : (detMat B0 B old T).row k = (FrameDem.detMat B0 T).row k := by
        funext f; simp [detMat, Matrix.row, hk, ho]
      rw [e]; exact FrameDem.row_le hw0 k
    · have e : (detMat B0 B old T).row k = 0 := by
        funext f; simp [detMat, Matrix.row, hk, ho]
      rw [e, hammingNorm_zero]; omega
  · have e : (detMat B0 B old T).row k = (FrameDem.detMat B T).row k := by
      funext f; simp [detMat, Matrix.row, hk]
    rw [e]; exact FrameDem.row_le hw k

omit [Fintype P] in
theorem col_le {cw : ℕ} (hc0 : B0.ColWeightLe cw) (hc : B.ColWeightLe cw) (f : Fault P Q T) :
    hammingNorm ((detMat B0 B old T).col f) ≤ 2 * max cw 2 := by
  classical
  have hsub : (univ.filter fun k => (detMat B0 B old T).col f k ≠ 0) ⊆
      (univ.filter fun k => (FrameDem.detMat B0 T).col f k ≠ 0) ∪
        univ.filter fun k => (FrameDem.detMat B T).col f k ≠ 0 := by
    intro k hk
    have hk' : detMat B0 B old T k f ≠ 0 := (mem_filter.mp hk).2
    unfold detMat at hk'
    split_ifs at hk'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hk'⟩)
    · exact absurd rfl hk'
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hk'⟩)
  calc hammingNorm ((detMat B0 B old T).col f)
      ≤ hammingNorm ((FrameDem.detMat B0 T).col f) + hammingNorm ((FrameDem.detMat B T).col f) :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ max cw 2 + max cw 2 := add_le_add (FrameDem.col_le hc0 f) (FrameDem.col_le hc f)
    _ = 2 * max cw 2 := by ring

instance [DecidableEq P] : DecidableRel (problem B0 B old Lo T).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

/-- **Degree of a deformation step.** -/
theorem degree_le [DecidableEq P] {w cw : ℕ} (hw0 : B0.RowWeightLe w) (hw : B.RowWeightLe w)
    (hc0 : B0.ColWeightLe cw) (hc : B.ColWeightLe cw) (f : Fault P Q T) :
    ((problem B0 B old Lo T).adjGraph.neighborFinset f).card ≤ (w + 1) * (2 * max cw 2) := by
  have h := (problem B0 B old Lo T).degree_adjGraph_le (r := w + 2) (c := 2 * max cw 2)
    (row_le hw0 hw) (col_le hc0 hc) f
  simpa using h

end LatticeSurgery.DeformDem
