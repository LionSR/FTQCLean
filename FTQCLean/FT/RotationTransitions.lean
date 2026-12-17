/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSplitWitness

/-!
# Cluster witnesses for the stage transitions of the patch rotation (Fig. 17.24)

`FTQCLean.FT.SurfaceSplitWitness` witnesses the noisy rounds *within* each of the nine stage
codes of the patch rotation. This file witnesses the eight **transitions** between them (four
merges with ancilla patches, four splits), for both error types and every `L ≥ 2`: each
transition is a spacetime decoding problem of a *time-dependent* code with distance `L` and
degree `≤ 40`, so a cluster-halving (e.g. minimum-weight) decoder leaves a wrong frame with
cluster-bound weight.

## The transition problem

`LatticeSurgery.DeformDem.problem B0 B old Lo T` describes one code deformation step for one
error type. The input is the previous code with a known Pauli frame (the previous gadget ends
with a perfect readout, as in `FrameDem`); then `T + 1` noisy rounds of the checks `B` of the
new code, then a perfect readout of `B`. Fault locations are those of `FrameDem.Fault`.

* A check `c` with `old c` has a known first value; its first detector compares its first
  report with that value. If the step also measures some qubits once (the cut of a split),
  the known quantity is the old check `B0 c` (= `B c` plus the cut qubits next to it), read
  as the first report of `c` plus the cut outcomes: the first detector is `B0 c` on the data
  error before the first round, plus the first report flip. A check with `¬ old c` (a new
  check of a merge, whose first value is random) has **no first-round detector**, as in
  `LatticeSurgery.ReadoutDem`.
* All later detectors are changes between consecutive rounds, and the last one compares the
  perfect readout with the last noisy report.
* The observable `Lo` reads the accumulated error before the perfect readout.

Main results: `DeformDem.detect_tape` (the detectors are computed from the classical record:
reports, the random first values of the new checks and the cut outcomes, given the known values
of the old checks); **`DeformDem.distGE`**: if the old checks `B0` protect `Lo` to distance `d`
(`DeformDem.Protects`: a data error invisible to every old check and lighter than `d` does not
flip `Lo`), and `B0`, `B` differ only on the cut, on which `B` and `Lo` vanish, then the problem
has distance `d`, for every `T` (there is no time-like logical: the observable is the frame
before the perfect readout, and the random first values only fix gauge degrees of freedom);
`DeformDem.degree_le` (degree `≤ 2 (w + 1) max c 2`); `DeformDem.protects_of_rows`: the
protection is inherited from any code whose checks are all old checks.

## The rotation

The universe is the set of qubits of the cross `merged4 L` (every qubit ever used). The checks
of type `t` at the check sites of a region `S`, reading their neighbours in a region `R`, are
`PatchRotation.RegionCode.hmS U S R t`; `PatchRotation.RegionCode.protectsE`: a region
encoding one qubit at distance `d` (`EncodesOneIn`, proved for all nine stages in
`FTQCLean.FT.PatchRotationStages`) and a logical string inside it commuting with the checks of
the other type give the protection of the string to distance `d` by the checks of the region.
`trProblem L T S R0 t old P` is the transition to the region `S` for the checks of type `t`
(`R0`: the region before the step, whose support the old checks read at the first round;
`P`: the observable string); `trProblem_distGE` reduces its distance to a stage certificate.

* **Merges** (`rotMerge1 … rotMerge4`). For the error type detected by the checks of the type
  the merge does not make random, every check of the merged patch is old, and the protection
  comes from the merged patch. For the other type the new checks are those in the seam
  (`seamT`, `seamR`, `seamB`, `seamL`, no first-round detector), and the protection comes
  from the patch before the merge, whose checks are all unchanged checks of the merged patch.
* **Splits** (`rotSplit1 … rotSplit4`). For the checks that lose the cut qubits, the old
  check is the check before the split (`R0`), read with the cut outcomes, and the protection
  comes from the patch before the split, through a string avoiding the cut; for the other type
  every check is unchanged and the protection comes from the data part after the split (`D1`,
  `D2`, `D3`, `patchDRot`), whose checks see no qubit of the split-off part.
* `rotation_transitions_distGE`: all sixteen transition problems have distance `L` for every
  `L ≥ 2` and every `T`; `trProblem_degree_le`: degree `≤ 40`; `witnessed_transition` and
  `witnessed_rotation_transition`: cluster witnesses.

## Model and restrictions

Phenomenological noise (data errors before each round and before the perfect readout, flips of
reports; a flip of a single-qubit cut outcome is a data error on that qubit). The observable of
each transition is one logical string supported on a stage code of distance `L` and commuting
with the checks of the other type of that code (`zM1`, `xD`, `xM2`, `zM3`, `xM4`, `zD1`,
`xD2`, `zD3`, `xRot`); that the string is also a
logical operator of the deformed code with the sign tracked by the frame is the content of
`PatchRotation.rounds_check` (kernel-checked at `L = 3`), not re-proved here for all `L`. The
transitions are decoding problems with explicit detectors and observables, not a Hilbert-space
`SurfaceComputation.Step` of the rotation: the Hilbert-space model of the rotation
(`FTQCLean.FT.PatchRotation`) is noiseless and at `L = 3`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.3 (robust syndrome decoding), §17.3.3 (merging and splitting), §17.3.4 (Fig. 17.24).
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

/-! ### Checks of regions as operators on a common universe of qubits -/

namespace PatchRotation.RegionCode

open SurfaceComputation LatticeSurgery

variable {Wb Hb : ℕ}

/-- The checks of type `t` at the check sites of `S`, each acting on its neighbours in `R`, as
operators on the qubits of the universe `U`. -/
def hmS (U S R : Region) (t : Bool) : Matrix (cs Wb Hb S t) (qs Wb Hb U) F2 :=
  fun c q => if R q.val.1 q.val.2 = true then ind (adj q.val c.val) else 0

/-- The observable of a string `P` on the qubits of the universe `U`. -/
def strRow (U P : Region) : Matrix Unit (qs Wb Hb U) F2 := fun _ q => ind (P q.val.1 q.val.2)

private theorem hmS_ne_zero {U S R : Region} {t : Bool} {c : cs Wb Hb S t} {q : qs Wb Hb U}
    (h : hmS U S R t c q ≠ 0) : adj q.val c.val = true := by
  by_contra hn
  apply h
  simp only [Bool.not_eq_true] at hn
  simp [hmS, hn, ind]

theorem hmS_rowWeightLe (U S R : Region) (t : Bool) :
    (hmS (Wb := Wb) (Hb := Hb) U S R t).RowWeightLe 4 := by
  intro c
  unfold hammingNorm
  refine (card_le_card ?_).trans (card_adj_le (qs Wb Hb U) c.val)
  intro q hq
  exact mem_filter.2 ⟨mem_univ _, hmS_ne_zero (mem_filter.1 hq).2⟩

theorem hmS_colWeightLe (U S R : Region) (t : Bool) :
    (hmS (Wb := Wb) (Hb := Hb) U S R t).ColWeightLe 4 := by
  intro q
  unfold hammingNorm
  refine (card_le_card ?_).trans (card_adj_le (cs Wb Hb S t) q.val)
  intro c hc
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [adj_comm]
  exact hmS_ne_zero (mem_filter.1 hc).2

variable {U R : Region}

theorem qs_mono (hRU : ∀ x y, R x y = true → U x y = true) {p : Site} (hp : p ∈ qs Wb Hb R) :
    p ∈ qs Wb Hb U := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_qs.1 hp
  exact mem_qs.2 ⟨h1, h2, hRU _ _ h3, h4⟩

/-- The qubits of `R` among those of `U`. -/
def incl (hRU : ∀ x y, R x y = true → U x y = true) : qs Wb Hb R → qs Wb Hb U :=
  fun q => ⟨q.val, qs_mono hRU q.property⟩

theorem incl_injective (hRU : ∀ x y, R x y = true → U x y = true) :
    Function.Injective (incl (Wb := Wb) (Hb := Hb) hRU) := fun a b h =>
  Subtype.ext (by simpa [incl] using congrArg Subtype.val h)

/-- The restriction of an error on `U` to the qubits of `R`. -/
def res (hRU : ∀ x y, R x y = true → U x y = true) (v : qs Wb Hb U → F2) : qs Wb Hb R → F2 :=
  fun q => v (incl hRU q)

theorem sum_res (hRU : ∀ x y, R x y = true → U x y = true) (g : qs Wb Hb U → F2)
    (hg : ∀ q : qs Wb Hb U, R q.val.1 q.val.2 = false → g q = 0) :
    ∑ q, g q = ∑ q : qs Wb Hb R, g (incl hRU q) := by
  symm
  refine Fintype.sum_of_injective (incl hRU) (incl_injective hRU) _ _ ?_ (fun _ => rfl)
  intro q hq
  apply hg
  by_contra hR
  simp only [Bool.not_eq_false] at hR
  obtain ⟨h1, h2, -, h4⟩ := mem_qs.1 q.property
  exact hq ⟨⟨q.val, mem_qs.2 ⟨h1, h2, hR, h4⟩⟩, rfl⟩

theorem norm_res_le (hRU : ∀ x y, R x y = true → U x y = true) (v : qs Wb Hb U → F2) :
    hammingNorm (res hRU v) ≤ hammingNorm v := by
  unfold hammingNorm
  rw [← card_map ⟨incl hRU, incl_injective hRU⟩]
  refine card_le_card fun q hq => ?_
  obtain ⟨q', hq', rfl⟩ := mem_map.1 hq
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq').2⟩

theorem hmS_mulVec (hRU : ∀ x y, R x y = true → U x y = true) {t : Bool} (v : qs Wb Hb U → F2)
    (c : cs Wb Hb R t) : (hmS U R R t *ᵥ v) c = (hm Wb Hb R t *ᵥ res hRU v) c := by
  simp only [mulVec, dotProduct]
  rw [sum_res hRU _ (fun q hq => by simp [hmS, hq])]
  refine sum_congr rfl fun q _ => ?_
  have hq : R q.val.1 q.val.2 = true := (mem_qs.1 q.property).2.2.1
  simp [hmS, hm, incl, res, hq]

/-- **A logical string protected by the distance of a region.** If `R` encodes one qubit with
distance `≥ d`, and the string `P ⊆ R` commutes with the checks of `R` of the other type, then
the checks of type `t` of `R` (on the universe `U`) protect the string to distance `d`. -/
theorem protectsE (hRU : ∀ x y, R x y = true → U x y = true) (hR : Inside Wb Hb R) {t : Bool}
    {d : ℕ} (hE : EncodesOneIn Wb Hb R d) {P : Region} (hPR : ∀ x y, P x y = true → R x y = true)
    (hpar : ∀ x y, R x y = true → isCheck (!t) x y = true → nbP P x y = 0) :
    FrameDem.Protects (hmS (Wb := Wb) (Hb := Hb) U R R t) (strRow U P) d := by
  obtain ⟨hc, -, hx, hz⟩ := hE
  have hstr : hm Wb Hb R (!t) *ᵥ sv Wb Hb R P = 0 :=
    mulVec_sv_eq_zero hR fun x y h1 h2 => by rw [nbPar_eq_nbP hPR]; exact hpar x y h1 h2
  intro v hv hw
  have hres : hm Wb Hb R t *ᵥ res hRU v = 0 := by
    funext c
    have := congrFun hv c
    rwa [hmS_mulVec hRU] at this
  have hw' : hammingNorm (res hRU v) < d := (norm_res_le hRU v).trans_lt hw
  have hobs : strRow U P *ᵥ v = fun _ => sv Wb Hb R P ⬝ᵥ res hRU v := by
    funext u
    simp only [mulVec, dotProduct, strRow]
    rw [sum_res hRU _ (fun q hq => by
      have : P q.val.1 q.val.2 = false := by
        by_contra hP
        simp only [Bool.not_eq_false] at hP
        rw [hPR _ _ hP] at hq
        exact absurd hq (by decide)
      simp [this, ind])]
    rfl
  rw [hobs]
  funext u
  have key : ∀ (M : Matrix (cs Wb Hb R (!t)) (qs Wb Hb R) F2), M *ᵥ sv Wb Hb R P = 0 →
      res hRU v ∈ LinearCode.ofGenerator M → sv Wb Hb R P ⬝ᵥ res hRU v = 0 := by
    intro M hM hmem
    obtain ⟨cc, hcc⟩ := LinearCode.mem_ofGenerator.1 hmem
    rw [← hcc, dotProduct_comm, ← dotProduct_mulVec, hM, dotProduct_zero]
  cases t
  · exact key _ hstr ((CSSCode.xDistGE_ofCheck_iff _ _ hc).1 hx _ hres hw')
  · exact key _ hstr ((CSSCode.zDistGE_ofCheck_iff _ _ hc).1 hz _ hres hw')

/-! ### The transition problems of the rotation -/

variable (L T : ℕ)

/-- **A transition of the rotation** for the error type detected by the checks of type `t`:
after the step the checks of type `t` at the check sites of `S` are measured; the old checks
(`old`, with a first-round detector) read, at the first round, their support in the region `R0`
before the step (the cut qubits of a split are measured once); the observable is the string
`P`. The universe is the set of qubits of the cross `merged4 L`. -/
noncomputable abbrev trProblem (S R0 : Region) (t : Bool) (old : Site → Bool) (P : Region) :=
  DeformDem.problem (hmS (Wb := W L) (Hb := H L) (merged4 L) S R0 t)
    (hmS (merged4 L) S S t) (fun c => old c.val = true) (strRow (merged4 L) P) T

variable {L T}

/-- **Distance of a transition from a stage certificate.** Suppose a region `R` (inside the
cross) encodes one qubit with distance `≥ d`, the string `P ⊆ R` commutes with its checks of
the other type, every check of type `t` of `R` is an old check site of `S` whose neighbours in
`R0` are its neighbours in `R`, and `R0` and `S` differ only on the cut, which `S` and `P`
avoid. Then the transition has distance `d`. -/
theorem trProblem_distGE {S R0 R P : Region} {t : Bool} {old : Site → Bool} {d : ℕ}
    (cutS : Site → Prop) (hRU : ∀ x y, R x y = true → merged4 L x y = true)
    (hE : EncodesOneIn (W L) (H L) R d) (hPR : ∀ x y, P x y = true → R x y = true)
    (hpar : ∀ x y, R x y = true → isCheck (!t) x y = true → nbP P x y = 0)
    (hrows : ∀ x y, R x y = true → isCheck t x y = true → S x y = true ∧ old (x, y) = true ∧
      ∀ u v, isQ u v = true → adj (u, v) (x, y) = true → R0 u v = R u v)
    (h1 : ∀ u v, isQ u v = true → ¬ cutS (u, v) → R0 u v = S u v)
    (h2 : ∀ u v, cutS (u, v) → S u v = false) (h3 : ∀ u v, cutS (u, v) → P u v = false) :
    (trProblem L T S R0 t old P).DistGE d := by
  have hR : Inside (W L) (H L) R := fun x y h => merged4_bounds (hRU x y h)
  refine DeformDem.distGE (cut := fun q : qs (W L) (H L) (merged4 L) => cutS q.val) ?_ ?_ ?_ ?_
  · refine DeformDem.protects_of_rows (A := hmS (merged4 L) R R t) ?_
      (protectsE hRU hR hE hPR hpar)
    rintro ⟨⟨x, y⟩, ha⟩
    obtain ⟨hx, hy, hRa, hta⟩ := mem_cs.1 ha
    obtain ⟨hS, hold, hnb⟩ := hrows x y hRa hta
    refine ⟨⟨(x, y), mem_cs.2 ⟨hx, hy, hS, hta⟩⟩, hold, ?_⟩
    funext q
    obtain ⟨⟨u, v⟩, hq⟩ := q
    simp only [hmS]
    by_cases hadj : adj (u, v) (x, y) = true
    · rw [hnb u v (mem_qs.1 hq).2.2.2 hadj]
    · simp only [Bool.not_eq_true] at hadj
      simp [hadj, ind]
  · rintro c ⟨⟨u, v⟩, hq⟩ hc
    simp only [hmS]
    rw [h1 u v (mem_qs.1 hq).2.2.2 hc]
  · rintro c ⟨⟨u, v⟩, hq⟩ hc
    simp [hmS, h2 u v hc]
  · rintro o ⟨⟨u, v⟩, hq⟩ hc
    simp [strRow, h3 u v hc, ind]

/-- **Degree of a transition.** -/
theorem trProblem_degree_le (S R0 : Region) (t : Bool) (old : Site → Bool) (P : Region)
    (f : FrameDem.Fault (qs (W L) (H L) (merged4 L)) (cs (W L) (H L) S t) T) :
    ((trProblem L T S R0 t old P).adjGraph.neighborFinset f).card ≤ 40 :=
  (DeformDem.degree_le (hmS_rowWeightLe _ _ _ _) (hmS_rowWeightLe _ _ _ _)
    (hmS_colWeightLe _ _ _ _) (hmS_colWeightLe _ _ _ _) f).trans (by norm_num)

variable {Ω Loc : Type*} {path : Ω → Finset Loc}

/-- **A transition of distance `d` has cluster witnesses**: a cluster-halving decoder of the
transition problem leaves a logical residual with weight `clusterBound V 40 d p`. -/
theorem witnessed_transition {S R0 : Region} {t : Bool} {old : Site → Bool} {P : Region} {d : ℕ}
    (hdist : (trProblem L T S R0 t old P).DistGE d) (hd : 1 ≤ d)
    {dec : Decoder (trProblem L T S R0 t old P)} (hdec : dec.IsClusterHalving)
    (emb : FrameDem.Fault (qs (W L) (H L) (merged4 L)) (cs (W L) (H L) S t) T ↪ Loc) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 40 * Real.sqrt p < 1)
    (loc : Ω → Finset (FrameDem.Fault (qs (W L) (H L) (merged4 L)) (cs (W L) (H L) S t) T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (trProblem L T S R0 t old P).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((trProblem L T S R0 t old P).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (clusterBound (Fintype.card (FrameDem.Fault (qs (W L) (H L) (merged4 L))
        (cs (W L) (H L) S t) T)) 40 d p) :=
  witnessed_decoder _ hdec (trProblem_degree_le S R0 t old P) (by norm_num) hdist hd emb hp
    (by exact_mod_cast hr) loc hloc

end PatchRotation.RegionCode

namespace PatchRotation.RegionCode

variable {L T : ℕ}

/-! ### Merges and splits as transitions -/

/-- A transition without cut (a merge, or the unchanged check type of a split): the old checks
read their current support. -/
theorem trProblem_distGE_same {S R P : Region} {t : Bool} {old : Site → Bool} {d : ℕ}
    (hRU : ∀ x y, R x y = true → merged4 L x y = true) (hE : EncodesOneIn (W L) (H L) R d)
    (hPR : ∀ x y, P x y = true → R x y = true)
    (hpar : ∀ x y, R x y = true → isCheck (!t) x y = true → nbP P x y = 0)
    (hrows : ∀ x y, R x y = true → isCheck t x y = true → S x y = true ∧ old (x, y) = true ∧
      ∀ u v, isQ u v = true → adj (u, v) (x, y) = true → S u v = R u v) :
    (trProblem L T S S t old P).DistGE d :=
  trProblem_distGE (fun _ => False) hRU hE hPR hpar hrows (fun _ _ _ _ => rfl)
    (fun _ _ h => h.elim) (fun _ _ h => h.elim)

theorem cut_check {R : Region} {Q : List Site} {t : Bool} {x y : ℕ} (hc : isCheck t x y = true)
    (hQ : Q.contains (x, y) = false) : cut R Q t x y = R x y := by
  have h' : isCheck (!t) x y = false := by
    cases t <;> simp only [isCheck, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at hc ⊢ <;> omega
  simp only [cut, hQ, h', Bool.not_false, Bool.and_true, Bool.false_and]

/-- The cut check type of a split: the qubits `Q` are measured, and the old checks read their
support before the split, `R₀`. -/
theorem trProblem_distGE_cut {R0 R P : Region} {Q : List Site} {t : Bool} {d : ℕ}
    (hRU : ∀ x y, R x y = true → merged4 L x y = true) (hE : EncodesOneIn (W L) (H L) R d)
    (hPR : ∀ x y, P x y = true → R x y = true)
    (hpar : ∀ x y, R x y = true → isCheck (!t) x y = true → nbP P x y = 0)
    (hrows : ∀ x y, R x y = true → isCheck t x y = true → Q.contains (x, y) = false ∧
      R0 x y = true ∧ ∀ u v, isQ u v = true → adj (u, v) (x, y) = true → R0 u v = R u v)
    (hcut : ∀ u v, Q.contains (u, v) = true → P u v = false) :
    (trProblem L T (cut R0 Q t) R0 t (fun _ => true) P).DistGE d := by
  refine trProblem_distGE (fun p => Q.contains p = true) hRU hE hPR hpar
    (fun x y h hc => ?_) (fun u v hq hn => ?_) (fun u v h => ?_) hcut
  · obtain ⟨hQ, h0, hnb⟩ := hrows x y h hc
    exact ⟨by rw [cut_check hc hQ, h0], rfl, hnb⟩
  · rw [cut_qubit hq, Bool.eq_false_iff.2 hn]
    simp
  · simp only [cut, h, Bool.not_true, Bool.and_false, Bool.false_and]

/-! ### Logical strings of the stages -/

/-- `Z̄` of the patch after the upper merge: up the left column and right along the seam. -/
def zM1 (L : ℕ) : Region :=
  uni (vrun (a L) (b L + 1) (b L + 2 * L - 1)) (hrun (a L + 1) (a L + 2 * L - 1) (b L + 2 * L))

/-- `X̄` of the data patch: its lowest row. -/
def xD (L : ℕ) : Region := hrun (a L) (a L + 2 * L - 2) (b L + 1)

/-- `X̄` of the patch after the right merge: the lowest row and the seam qubit below its end. -/
def xM2 (L : ℕ) : Region :=
  uni (hrun (a L) (a L + 2 * L - 2) (b L + 1)) (vrun (a L + 2 * L - 1) (b L) (b L))

/-- `Z̄` of the patch after the lower merge: the row of the lower seam, across the right
ancilla. -/
def zM3 (L : ℕ) : Region := hrun (a L - 1) (a L + 4 * L - 1) (b L)

/-- The `X̄` strings of the cross: the column `a + 2j - 1`, across the upper ancilla if
`j ≥ 1`. -/
def xM4 (L j : ℕ) : Region := fun x y => decide (x = a L + 2 * j - 1 ∧ b L - 2 * L ≤ y ∧
  y % 2 = 0 ∧ (y ≤ b L + 2 * L ∨ (1 ≤ j ∧ y ≤ b L + 4 * L)))

/-- `X̄` of the data parts after the second and third splits: the column `a - 1`. -/
def xD2 (L : ℕ) : Region := vrun (a L - 1) (b L - 2 * L) (b L + 2 * L - 2)

/-- `X̄` of the rotated patch: its leftmost column. -/
def xRot (L : ℕ) : Region := vrun (a L - 1) (b L) (b L + 2 * L - 2)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem zM1_par (x y : ℕ) (h : merged1 L x y = true) (hc : isCheck true x y = true) :
    nbP (zM1 L) x y = 0 := by
  simp only [zM1]; par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem xD_par (x y : ℕ) (h : patchD L x y = true) (hc : isCheck false x y = true) :
    nbP (xD L) x y = 0 := by
  simp only [xD]; par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem xM2_par (x y : ℕ) (h : merged2 L x y = true) (hc : isCheck false x y = true) :
    nbP (xM2 L) x y = 0 := by
  simp only [xM2]; par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem zM3_par (x y : ℕ) (h : merged3 L x y = true) (hc : isCheck true x y = true) :
    nbP (zM3 L) x y = 0 := by
  simp only [zM3]; par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem xM4_par (j : ℕ) (hj : j < L) (x y : ℕ) (h : merged4 L x y = true)
    (hc : isCheck false x y = true) : nbP (xM4 L j) x y = 0 := by
  simp only [nbP, xM4]; par_omega


/-- `Z̄` of the data part after the upper split: the row `b` across the right ancilla. -/
def zD1 (L : ℕ) : Region := zRow L (a L + 4 * L - 1) 0

/-- `Z̄` of the data part after the lower split: the row `b`. -/
def zD3 (L : ℕ) : Region := zRow L (a L + 2 * L - 3) 0

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem zD1_par (x y : ℕ) (h : D1 L x y = true) (hc : isCheck true x y = true) :
    nbP (zD1 L) x y = 0 := by
  simp only [zD1]; par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem xD2_par (x y : ℕ) (h : D2 L x y = true) (hc : isCheck false x y = true) :
    nbP (xD2 L) x y = 0 := by
  simp only [xD2]; par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem zD3_par (x y : ℕ) (h : D3 L x y = true) (hc : isCheck true x y = true) :
    nbP (zD3 L) x y = 0 := by
  simp only [zD3]; par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem xRot_par (x y : ℕ) (h : patchDRot L x y = true) (hc : isCheck false x y = true) :
    nbP (xRot L) x y = 0 := by
  simp only [xRot]; par_omega

/-! #### The strings lie in their regions -/

theorem zM1_sub (u v : ℕ) (h : zM1 L u v = true) : merged1 L u v = true := by
  simp only [zM1] at h; box_pick

theorem xD_sub (u v : ℕ) (h : xD L u v = true) : patchD L u v = true := by
  simp only [xD] at h; box_pick

theorem xM2_sub (hL : 2 ≤ L) (u v : ℕ) (h : xM2 L u v = true) : merged2 L u v = true := by
  simp only [xM2] at h; box_pick

theorem zM3_sub (hL : 2 ≤ L) (u v : ℕ) (h : zM3 L u v = true) : merged3 L u v = true := by
  simp only [zM3] at h; box_pick

theorem xM4_sub (j : ℕ) (hj : j < L) (u v : ℕ) (h : xM4 L j u v = true) :
    merged4 L u v = true := by
  simp only [xM4] at h; box_pick

theorem zD1_sub (u v : ℕ) (h : zD1 L u v = true) : D1 L u v = true := by
  simp only [zD1] at h; box_pick

theorem xD2_sub (u v : ℕ) (h : xD2 L u v = true) : D2 L u v = true := by
  simp only [xD2] at h; box_pick

theorem zD3_sub (u v : ℕ) (h : zD3 L u v = true) : D3 L u v = true := by
  simp only [zD3] at h; box_pick

theorem xRot_sub (u v : ℕ) (h : xRot L u v = true) : patchDRot L u v = true := by
  simp only [xRot] at h; box_pick


theorem patchD_le (x y : ℕ) (h : patchD L x y = true) : merged4 L x y = true := by
  simp [merged4, merged3, merged2, merged1, uni, h]

theorem merged1_le (x y : ℕ) (h : merged1 L x y = true) : merged4 L x y = true :=
  merged2_le x y (by simp [merged2, uni, h])

/-! ### The merges -/

variable (L T) in
/-- **The upper (rough) merge**, for the checks of type `t`: the new `X` checks on the seam
have no first-round detector; the `Z̄` frame string is that of the merged patch, the `X̄` frame
string the lowest row of the data patch. -/
noncomputable abbrev rotMerge1 (t : Bool) :=
  trProblem L T (merged1 L) (merged1 L) t (fun p => !t || !seamT L p.1 p.2)
    (bif t then xD L else zM1 L)

variable (L T) in
/-- **The right (smooth) merge**: the new `Z` checks on the seam have no first-round
detector. -/
noncomputable abbrev rotMerge2 (t : Bool) :=
  trProblem L T (merged2 L) (merged2 L) t (fun p => t || !seamR L p.1 p.2)
    (bif t then xM2 L else zM1 L)

variable (L T) in
/-- **The lower (rough) merge**: the new `X` checks on the seam have no first-round
detector. -/
noncomputable abbrev rotMerge3 (t : Bool) :=
  trProblem L T (merged3 L) (merged3 L) t (fun p => !t || !seamB L p.1 p.2)
    (bif t then xM2 L else zM3 L)

variable (L T) in
/-- **The left (smooth) merge**: the new `Z` checks on the seam have no first-round
detector. -/
noncomputable abbrev rotMerge4 (t : Bool) :=
  trProblem L T (merged4 L) (merged4 L) t (fun p => t || !seamL L p.1 p.2)
    (bif t then xM4 L 0 else zM3 L)

theorem rotMerge1_distGE (hL : 2 ≤ L) (t : Bool) : (rotMerge1 L T t).DistGE L := by
  cases t
  · exact trProblem_distGE_same merged1_le (merged1_encodesOne hL) zM1_sub zM1_par
      fun x y h _ => ⟨h, rfl, fun _ _ _ _ => rfl⟩
  · refine trProblem_distGE_same patchD_le (patchD_encodesOne hL) xD_sub xD_par
      fun x y h hc => ⟨by simp [merged1, uni, h], ?_, fun u v hq ha => ?_⟩
    · simp only [Bool.not_true, Bool.false_or]
      reg_simp; omega
    · rw [Bool.eq_iff_iff]; reg_simp; omega

theorem rotMerge2_distGE (hL : 2 ≤ L) (t : Bool) : (rotMerge2 L T t).DistGE L := by
  cases t
  · refine trProblem_distGE_same merged1_le (merged1_encodesOne hL) zM1_sub zM1_par
      fun x y h hc => ⟨by simp [merged2, uni, h], ?_, fun u v hq ha => ?_⟩
    · simp only [Bool.false_or]
      reg_simp; omega
    · rw [Bool.eq_iff_iff]; reg_simp; omega
  · exact trProblem_distGE_same merged2_le (merged2_encodesOne hL) (xM2_sub hL) xM2_par
      fun x y h _ => ⟨h, rfl, fun _ _ _ _ => rfl⟩

theorem rotMerge3_distGE (hL : 2 ≤ L) (t : Bool) : (rotMerge3 L T t).DistGE L := by
  cases t
  · exact trProblem_distGE_same merged3_le (merged3_encodesOne hL) (zM3_sub hL) zM3_par
      fun x y h _ => ⟨h, rfl, fun _ _ _ _ => rfl⟩
  · refine trProblem_distGE_same merged2_le (merged2_encodesOne hL) (xM2_sub hL) xM2_par
      fun x y h hc => ⟨by simp [merged3, uni, h], ?_, fun u v hq ha => ?_⟩
    · simp only [Bool.not_true, Bool.false_or]
      reg_simp; omega
    · rw [Bool.eq_iff_iff]; reg_simp; omega

set_option maxHeartbeats 1000000 in
-- `omega` over the boxes of the cross
theorem rotMerge4_distGE (hL : 2 ≤ L) (t : Bool) : (rotMerge4 L T t).DistGE L := by
  cases t
  · refine trProblem_distGE_same merged3_le (merged3_encodesOne hL) (zM3_sub hL) zM3_par
      fun x y h hc => ⟨by simp [merged4, uni, h], ?_, fun u v hq ha => ?_⟩
    · simp only [Bool.false_or]
      reg_simp; omega
    · rw [Bool.eq_iff_iff]; reg_simp; omega
  · exact trProblem_distGE_same (R := merged4 L) (S := merged4 L) (fun _ _ h => h)
      (merged4_encodesOne hL) (xM4_sub 0 (by omega)) (xM4_par 0 (by omega))
      fun x y h _ => ⟨h, rfl, fun _ _ _ _ => rfl⟩


/-! ### The splits -/

theorem D1_split (hL : 2 ≤ L) {x y : ℕ} (h : D1 L x y = true) : split1 L x y = true := by
  rw [← data1_eq hL] at h; simp only [data1, Bool.and_eq_true] at h; exact h.1

theorem D2_split (hL : 2 ≤ L) {x y : ℕ} (h : D2 L x y = true) : split2 L x y = true := by
  rw [← data2_eq hL] at h; simp only [data2, Bool.and_eq_true] at h; exact h.1.1

theorem D3_split (hL : 2 ≤ L) {x y : ℕ} (h : D3 L x y = true) : split3 L x y = true := by
  rw [← data3_eq hL] at h; simp only [data3, Bool.and_eq_true] at h; exact h.1.1.1

theorem rot_split (hL : 2 ≤ L) {x y : ℕ} (h : patchDRot L x y = true) :
    split4 L x y = true := by
  rw [← data4_eq_allL hL] at h; simp only [data4, Bool.and_eq_true] at h; exact h.1.1.1.1

theorem split1_eq (hL : 2 ≤ L) {u v : ℕ} (hT : remT L u v = false) :
    split1 L u v = D1 L u v := by
  rw [← data1_eq hL]; simp [data1, hT]

theorem split2_eq (hL : 2 ≤ L) {u v : ℕ} (hT : remT L u v = false) (hR : remR L u v = false) :
    split2 L u v = D2 L u v := by
  rw [← data2_eq hL]; simp [data2, hT, hR]

theorem split3_eq (hL : 2 ≤ L) {u v : ℕ} (hT : remT L u v = false) (hR : remR L u v = false)
    (hB : remB L u v = false) : split3 L u v = D3 L u v := by
  rw [← data3_eq hL]; simp [data3, hT, hR, hB]

theorem split4_eq (hL : 2 ≤ L) {u v : ℕ} (hT : remT L u v = false) (hR : remR L u v = false)
    (hB : remB L u v = false) (hL' : remL L u v = false) : split4 L u v = patchDRot L u v := by
  rw [← data4_eq_allL hL]; simp [data4, hT, hR, hB, hL']

theorem split1_le {x y : ℕ} (h : split1 L x y = true) : merged4 L x y = true := cut_le h

theorem split2_le {x y : ℕ} (h : split2 L x y = true) : merged4 L x y = true :=
  split1_le (cut_le h)

theorem split3_le {x y : ℕ} (h : split3 L x y = true) : merged4 L x y = true :=
  split2_le (cut_le h)

/-- Unfold the removed boxes and the regions into linear arithmetic, and call `omega`. -/
macro "rem_omega" : tactic => `(tactic| (
  simp only [remT, remR, remB, remL, hseg, vseg, xM4, zD1, zD3, xD2, xRot, Bool.cond_true,
    Bool.cond_false] at * <;> reg_simp <;> omega))

variable (L T) in
/-- **The upper (smooth) split**: `X` is measured on `cutT`. The `X` checks are the cut type,
read at the first round together with the measured qubits; the `Z` checks next to the cut are
dropped, the others keep their detectors. -/
noncomputable abbrev rotSplit1 (t : Bool) :=
  trProblem L T (split1 L) (bif t then merged4 L else split1 L) t (fun _ => true)
    (bif t then xM4 L 1 else zD1 L)

variable (L T) in
/-- **The right (rough) split**: `Z` is measured on `cutR`. -/
noncomputable abbrev rotSplit2 (t : Bool) :=
  trProblem L T (split2 L) (bif t then split2 L else split1 L) t (fun _ => true)
    (bif t then xD2 L else zD1 L)

variable (L T) in
/-- **The lower (smooth) split**: `X` is measured on `cutB`. -/
noncomputable abbrev rotSplit3 (t : Bool) :=
  trProblem L T (split3 L) (bif t then split2 L else split3 L) t (fun _ => true)
    (bif t then xD2 L else zD3 L)

variable (L T) in
/-- **The left (rough) split**: `Z` is measured on `cutL`. -/
noncomputable abbrev rotSplit4 (t : Bool) :=
  trProblem L T (split4 L) (bif t then split4 L else split3 L) t (fun _ => true)
    (bif t then xRot L else zD3 L)

set_option maxHeartbeats 2000000 in
-- `omega` over the boxes of the cross and the cut
theorem rotSplit1_distGE (hL : 2 ≤ L) (t : Bool) : (rotSplit1 L T t).DistGE L := by
  cases t
  · refine trProblem_distGE_same (fun _ _ h => split1_le (D1_split hL h)) (D1_encodesOne hL)
      zD1_sub zD1_par fun x y h hc => ⟨D1_split hL h, rfl, fun u v hq ha => ?_⟩
    exact split1_eq hL (by rem_omega)
  · refine trProblem_distGE_cut (R := merged4 L) (Q := cutT L) (fun _ _ h => h)
      (merged4_encodesOne hL) (xM4_sub 1 (by omega)) (xM4_par 1 (by omega))
      (fun x y h hc => ⟨?_, h, fun _ _ _ _ => rfl⟩) (fun u v h => ?_)
    · rw [contains_cutT]; rem_omega
    · rw [contains_cutT] at h; rem_omega

set_option maxHeartbeats 2000000 in
-- `omega` over the boxes of the data parts and the cut
theorem rotSplit2_distGE (hL : 2 ≤ L) (t : Bool) : (rotSplit2 L T t).DistGE L := by
  cases t
  · refine trProblem_distGE_cut (R := D1 L) (R0 := split1 L) (Q := cutR L)
      (fun _ _ h => split1_le (D1_split hL h)) (D1_encodesOne hL) zD1_sub zD1_par
      (fun x y h hc => ⟨?_, D1_split hL h, fun u v hq ha => split1_eq hL (by rem_omega)⟩)
      (fun u v h => ?_)
    · rw [contains_cutR]; rem_omega
    · rw [contains_cutR] at h; rem_omega
  · exact trProblem_distGE_same (fun _ _ h => split2_le (D2_split hL h)) (D2_encodesOne hL)
      xD2_sub xD2_par fun x y h hc => ⟨D2_split hL h, rfl, fun u v hq ha =>
        split2_eq hL (by rem_omega) (by rem_omega)⟩

set_option maxHeartbeats 2000000 in
-- `omega` over the boxes of the data parts and the cut
theorem rotSplit3_distGE (hL : 2 ≤ L) (t : Bool) : (rotSplit3 L T t).DistGE L := by
  cases t
  · exact trProblem_distGE_same (fun _ _ h => split3_le (D3_split hL h)) (D3_encodesOne hL)
      zD3_sub zD3_par fun x y h hc => ⟨D3_split hL h, rfl, fun u v hq ha =>
        split3_eq hL (by rem_omega) (by rem_omega) (by rem_omega)⟩
  · refine trProblem_distGE_cut (R := D2 L) (R0 := split2 L) (Q := cutB L)
      (fun _ _ h => split2_le (D2_split hL h)) (D2_encodesOne hL) xD2_sub xD2_par
      (fun x y h hc => ⟨?_, D2_split hL h, fun u v hq ha =>
        split2_eq hL (by rem_omega) (by rem_omega)⟩) (fun u v h => ?_)
    · rw [contains_cutB]; rem_omega
    · rw [contains_cutB] at h; rem_omega

set_option maxHeartbeats 2000000 in
-- `omega` over the boxes of the data parts and the cut
theorem rotSplit4_distGE (hL : 2 ≤ L) (t : Bool) : (rotSplit4 L T t).DistGE L := by
  cases t
  · refine trProblem_distGE_cut (R := D3 L) (R0 := split3 L) (Q := cutL L)
      (fun _ _ h => split3_le (D3_split hL h)) (D3_encodesOne hL) zD3_sub zD3_par
      (fun x y h hc => ⟨?_, D3_split hL h, fun u v hq ha =>
        split3_eq hL (by rem_omega) (by rem_omega) (by rem_omega)⟩) (fun u v h => ?_)
    · rw [contains_cutL]; rem_omega
    · rw [contains_cutL] at h; rem_omega
  · exact trProblem_distGE_same (fun _ _ h => split3_le (cut_le (rot_split hL h)))
      (patchDRot_encodesOne hL) xRot_sub xRot_par fun x y h hc => ⟨rot_split hL h, rfl,
        fun u v hq ha => split4_eq hL (by rem_omega) (by rem_omega) (by rem_omega)
          (by rem_omega)⟩

/-! ### All transitions -/

/-- **The sixteen transition problems of the patch rotation have distance `L`** (four merges
and four splits, each for both check types), for every `L ≥ 2` and any number `T + 1` of noisy
rounds. -/
theorem rotation_transitions_distGE (hL : 2 ≤ L) (t : Bool) :
    (rotMerge1 L T t).DistGE L ∧ (rotMerge2 L T t).DistGE L ∧ (rotMerge3 L T t).DistGE L ∧
      (rotMerge4 L T t).DistGE L ∧ (rotSplit1 L T t).DistGE L ∧ (rotSplit2 L T t).DistGE L ∧
      (rotSplit3 L T t).DistGE L ∧ (rotSplit4 L T t).DistGE L :=
  ⟨rotMerge1_distGE hL t, rotMerge2_distGE hL t, rotMerge3_distGE hL t, rotMerge4_distGE hL t,
    rotSplit1_distGE hL t, rotSplit2_distGE hL t, rotSplit3_distGE hL t, rotSplit4_distGE hL t⟩

/-- **A witnessed transition of the rotation**: the upper smooth split (the cut type, with the
`X` outcomes of `cutT` in the first detectors) has cluster witnesses at distance `L`; every
other transition is the same corollary of `rotation_transitions_distGE`. -/
theorem witnessed_rotation_transition (hL : 2 ≤ L) {Ω Loc : Type*} {path : Ω → Finset Loc}
    {dec : Decoder (rotSplit1 L T true)} (hdec : dec.IsClusterHalving)
    (emb : FrameDem.Fault (qs (W L) (H L) (merged4 L)) (cs (W L) (H L) (split1 L) true) T ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 40 * Real.sqrt p < 1)
    (loc : Ω → Finset (FrameDem.Fault (qs (W L) (H L) (merged4 L))
      (cs (W L) (H L) (split1 L) true) T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    SurfaceComputation.Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => (rotSplit1 L T true).L *ᵥ (F2.indicator (loc ω) +
        dec.decode ((rotSplit1 L T true).H *ᵥ F2.indicator (loc ω))) ≠ 0)
      (SurfaceComputation.clusterBound (Fintype.card (FrameDem.Fault
        (qs (W L) (H L) (merged4 L)) (cs (W L) (H L) (split1 L) true) T)) 40 L p) :=
  witnessed_transition (rotSplit1_distGE hL true) (by omega) hdec emb hp hr loc hloc

/-- An instance beyond the kernel-checked `L = 3`: the last split of a distance-`10` rotation,
with `6` noisy rounds, has distance `10` for the `Z` checks. -/
example : (rotSplit4 10 5 false).DistGE 10 := rotSplit4_distGE (by norm_num) false

end PatchRotation.RegionCode
