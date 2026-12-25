/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFactory
import FTQCLean.FT.LatticeSurgeryXXFaults

/-!
# Cluster witnesses for the `X̄ X̄` (rough) lattice-surgery merge

`FTQCLean.FT.SurfaceComputation` certifies a surface-code gadget when its failure event is
*witnessed*: every failing run contains a connected cluster of size at least the distance at
least half of whose locations are faulty (`SurfaceComputation.Witnessed.ofCluster`). The library
proves this for the `Z̄ Z̄` (smooth) merge (`SurfaceComputation.witnessed_mergeZZ`), for idle
memory and for circuit-level toric memory, and takes it as a hypothesis for the `X̄ X̄` (rough)
merge. This file proves it for the rough merge, in two models.

## The Hadamard-dual model

`LatticeSurgery.Seam.Time.roughFinished` is the noisy rough merge of §17.3.3 obtained by
conjugating every operation of the smooth one by the transversal Hadamard: bridges in `|0⟩`,
vertex seam checks, `Z` data faults, `Z` readout of the bridges at the split and an `X` frame.

* `SurfaceComputation.mergeXXFails`: the rough merge *fails* on a run if some nonzero branch of
  it, on a logical `X̄`-basis input of the two dual patches, announces a wrong `X̄ X̄`
  eigenvalue. This is a statement about the Hilbert-space branches.
* `SurfaceComputation.mergeXXFails_iff`: it is the failure event of the smooth merge on the same
  fault history (through `LatticeSurgery.Seam.Time.rough_bad_iff_branch`).
* `SurfaceComputation.witnessed_mergeXX`, `witnessed_mergeXX_uniform`: hence it is witnessed
  with the same weight `clusterBound |Slot m T| 10 (min (m + 1) (T + 1)) p`.
* `LatticeSurgery.Seam.Time.good_branch`, `LatticeSurgery.Seam.Time.rough_good_branch`: the
  **outgoing state of a merge that does not fail**: for every transcript and every encoded input,
  the branch is a scalar times the residual outgoing Pauli frame times the ideal projector onto
  the *decoded* eigenvalue (`Z̄ Z̄`, resp. `X̄ X̄`).

## The native rough geometry

The second model reads the rough merge directly on its own lattice: `RoughQubit m`, the
`2 m + 2` rows of the merged patch, with the vertex checks `roughHX m`, `Z` data errors before
every one of `T + 1` noisy rounds and a flip of every reported bit (the model of
`LatticeSurgery.RoughSeam.xx_decode`). It is an instance of a general construction:

* `LatticeSurgery.ReadoutDem.problem A seam T`: for any check matrix `A` measured `T + 1`
  times, of which the checks `seam` are new (their first value is random, but their product is
  the measured logical operator), the **spacetime decoding problem**: detectors are the old
  checks in the first round and the changes of every check between consecutive rounds, the
  observable is the error of the first-round parity of the new checks.
* `LatticeSurgery.ReadoutDem.detect_tape`: the detectors are computed from the classical record
  alone; `LatticeSurgery.ReadoutDem.estimate_tape`: the parity estimate of any decoder is right
  exactly when the residual of the decoder is not logical.
* `LatticeSurgery.ReadoutDem.distGE`: if `A` protects the parity to distance `d` (a data error
  invisible to the old checks and lighter than `d` does not flip the parity), the problem has
  distance `min d (T + 1)`.
* `LatticeSurgery.ReadoutDem.degree_le`: rows of weight `≤ w` and columns of weight `≤ c` give
  degree `≤ (w + 1) max c 2`.
* `LatticeSurgery.ReadoutDem.rough_distGE`, `rough_degree_le`: for the rough merge, distance
  `min (m + 1) (T + 1)` (from `LatticeSurgery.RoughSeam.protects`) and degree `≤ 10`.
* `SurfaceComputation.witnessed_roughMerge`, `witnessed_roughMerge_uniform`: the rough merge
  decoded by any cluster-halving (e.g. minimum-weight) decoder announces a wrong `X̄ X̄` parity
  with weight `clusterBound V 10 (min (m + 1) (T + 1)) p`, and `uniformBound c Δ p d` for
  `Δ ≥ 10`, `c ≥ 6` at `m = T = d - 1`.

## Not covered

Splits and the patch rotation of Fig. 17.24. Their failure (a wrong outgoing frame of the
*other* Pauli type) is decided by the syndrome history of the deformed code during and after
the split, which the library does not model: the `Seam` modules carry only the error type that
flips the measured parity, and `FTQCLean.FT.PatchRotation` is noiseless. A cluster witness for
them needs a spacetime decoding problem for a time-dependent code and its distance.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging", the paragraph on faults in the merge), §17.3.5.
-/

open Finset Matrix

/-! ### The spacetime decoding problem of a repeated readout -/

namespace LatticeSurgery.ReadoutDem

section Records

variable {P Q : Type*}

/-- Fault locations of a repeated readout over `T + 1` rounds: a data error on site `q` before
round `j` (`.inl (j, q)`) or a flip of the report of check `c` in round `j` (`.inr (j, c)`). -/
abbrev Fault (P Q : Type*) (T : ℕ) := (Fin (T + 1) × P) ⊕ (Fin (T + 1) × Q)

/-- The record: the reported value of every check in every round. -/
abbrev Tape (Q : Type*) (T : ℕ) := Fin (T + 1) → Q → F2

variable {T : ℕ}

/-- The data error inserted before round `j`. -/
def data (f : Fault P Q T → F2) (j : Fin (T + 1)) : P → F2 := fun q => f (.inl (j, q))

/-- The report flips of round `j`. -/
def flip (f : Fault P Q T → F2) (j : Fin (T + 1)) : Q → F2 := fun c => f (.inr (j, c))

/-- The data error accumulated up to round `i`. -/
def acc (f : Fault P Q T → F2) (i : Fin (T + 1)) : P → F2 :=
  ∑ j ∈ univ.filter (· ≤ i), data f j

theorem acc_zero (f : Fault P Q T → F2) : acc f 0 = data f 0 := by
  simp [acc, Finset.filter_eq']

theorem acc_pred (f : Fault P Q T → F2) (i : Fin (T + 1)) (hi : i ≠ 0) :
    acc f i = data f i + acc f ⟨i.val - 1, by omega⟩ := by
  have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have eq : univ.filter (· ≤ i) = insert i (univ.filter (· ≤ (⟨i.val - 1, by omega⟩ :
      Fin (T + 1)))) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  rw [acc, eq, sum_insert]
  · rfl
  · simp only [mem_filter, mem_univ, true_and, Fin.le_def, not_le]
    omega

variable [Fintype P] [Fintype Q]

/-- The weight of a fault history: one per data error and one per flipped report. -/
theorem hammingNorm_eq (f : Fault P Q T → F2) :
    hammingNorm f = ∑ j, hammingNorm (data f j) + ∑ j, hammingNorm (flip f j) := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

omit [Fintype Q] in
theorem norm_acc_le (f : Fault P Q T → F2) (i : Fin (T + 1)) :
    hammingNorm (acc f i) ≤ ∑ j, hammingNorm (data f j) := by
  have bound (S : Finset (Fin (T + 1))) :
      hammingNorm (∑ j ∈ S, data f j) ≤ ∑ j ∈ S, hammingNorm (data f j) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      simp only [sum_insert hj]
      exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
  exact (bound _).trans (sum_le_sum_of_subset (filter_subset _ _))

omit [Fintype P] in
/-- A history with fewer flipped reports than rounds has a round without flips. -/
theorem exists_clean (f : Fault P Q T → F2) (small : ∑ j, hammingNorm (flip f j) < T + 1) :
    ∃ i, flip f i = 0 := by
  by_contra hnone
  push Not at hnone
  have h : ∀ j ∈ (univ : Finset (Fin (T + 1))), 1 ≤ hammingNorm (flip f j) := fun j _ =>
    Nat.one_le_iff_ne_zero.mpr fun h => hnone j (hammingNorm_eq_zero.mp h)
  have := sum_le_sum h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

end Records

variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
variable (A : Matrix Q P F2) (seam : Q → Prop) [DecidablePred seam] (T : ℕ)

/-- The detector `(i, c)` exists unless `c` is a new check in the first round. -/
def Live (i : Fin (T + 1)) (c : Q) : Prop := i ≠ 0 ∨ ¬ seam c

instance (i : Fin (T + 1)) (c : Q) : Decidable (Live seam T i c) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The detector matrix: detector `(i, c)` is the change of check `c` between rounds `i - 1` and
`i` (for `i = 0`, the value of the old check `c` itself). -/
def detMat : Matrix (Fin (T + 1) × Q) (Fault P Q T) F2 := fun k f =>
  match f with
  | .inl (j, q) => if j = k.1 then (if Live seam T k.1 k.2 then A k.2 q else 0) else 0
  | .inr (j, c) => if c = k.2 then
      (if j = k.1 then (if Live seam T k.1 k.2 then 1 else 0) else 0) +
        (if j.val + 1 = k.1.val then 1 else 0)
    else 0

/-- The observable: the error of the first-round parity of the new checks. -/
def obsMat : Matrix Unit (Fault P Q T) F2 := fun _ f =>
  match f with
  | .inl (j, q) => if j = 0 then ∑ c with seam c, A c q else 0
  | .inr (j, c) => if j = 0 then (if seam c then 1 else 0) else 0

/-- **The spacetime decoding problem of a repeated readout.** -/
def problem : DistProblem (Fin (T + 1) × Q) Unit (Fault P Q T) where
  H := detMat A seam T
  L := obsMat A seam T

variable {A seam T}

variable (A seam) in
/-- The record of a fault history `f` when the first values of the new checks are `s`. -/
def tape (f : Fault P Q T → F2) (s : Q → F2) : Tape Q T :=
  fun i c => (if seam c then s c else 0) + (A *ᵥ acc f i) c + flip f i c

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
variable (seam) in
/-- The detectors computed from the record. -/
def detect (o : Tape Q T) : Fin (T + 1) × Q → F2 := fun k =>
  if h : k.1 = 0 then (if seam k.2 then 0 else o 0 k.2)
  else o k.1 k.2 + o ⟨k.1.val - 1, by omega⟩ k.2

omit [DecidableEq Q] in
variable (seam) in
/-- The parity announced by the values `s` of the new checks. -/
def bit (s : Q → F2) : F2 := ∑ c with seam c, s c

/-- The detector values of a fault history. -/
theorem detMat_mulVec (f : Fault P Q T → F2) (k : Fin (T + 1) × Q) :
    (detMat A seam T *ᵥ f) k =
      (if Live seam T k.1 k.2 then (A *ᵥ data f k.1) k.2 + flip f k.1 k.2 else 0) +
        if h : k.1 = 0 then 0 else flip f ⟨k.1.val - 1, by omega⟩ k.2 := by
  obtain ⟨i, c⟩ := k
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, detMat]
  have h1 : ∑ j : Fin (T + 1), ∑ q : P,
      (if j = i then (if Live seam T i c then A c q else 0) else 0) * f (.inl (j, q)) =
      if Live seam T i c then (A *ᵥ data f i) c else 0 := by
    rw [Fintype.sum_eq_single i (fun j hj => by simp [hj])]
    by_cases hl : Live seam T i c
    · simp [hl, Matrix.mulVec, dotProduct, data]
    · simp [hl]
  have h2 : ∑ j : Fin (T + 1), ∑ c' : Q,
      (if c' = c then (if j = i then (if Live seam T i c then (1 : F2) else 0) else 0) +
        (if j.val + 1 = i.val then 1 else 0) else 0) * f (.inr (j, c')) =
      (if Live seam T i c then flip f i c else 0) +
        if h : i = 0 then 0 else flip f ⟨i.val - 1, by omega⟩ c := by
    have inner : ∀ j : Fin (T + 1), ∑ c' : Q,
        (if c' = c then (if j = i then (if Live seam T i c then (1 : F2) else 0) else 0) +
          (if j.val + 1 = i.val then 1 else 0) else 0) * f (.inr (j, c')) =
        ((if j = i then (if Live seam T i c then (1 : F2) else 0) else 0) +
          (if j.val + 1 = i.val then 1 else 0)) * flip f j c := by
      intro j
      rw [Fintype.sum_eq_single c (fun c' hc' => by simp [hc'])]
      simp [flip]
    simp only [inner, add_mul, sum_add_distrib]
    congr 1
    · rw [Fintype.sum_eq_single i (fun j hj => by simp [hj])]
      by_cases hl : Live seam T i c <;> simp [hl]
    · by_cases hi : i = 0
      · subst hi
        simp
      · simp only [hi, ↓reduceDIte]
        rw [Fintype.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (T + 1))]
        · have : i.val - 1 + 1 = i.val := by
            have : i.val ≠ 0 := fun h => hi (Fin.ext h)
            omega
          simp [this]
        · intro j hj
          have : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by simp; omega))
          simp [this]
  rw [h1, h2]
  split_ifs <;> (try simp only [Matrix.mulVec, dotProduct]) <;> ring

private theorem f2_cancel (x a b y z : F2) : (x + (a + b) + y) + (x + b + z) = a + y + z := by
  revert x a b y z
  decide

/-- **The decoder sees only the record.** The detectors of a fault history are computed from
its record, whatever the first values `s` of the new checks. -/
theorem detect_tape (f : Fault P Q T → F2) (s : Q → F2) :
    detect seam (tape A seam f s) = detMat A seam T *ᵥ f := by
  funext ⟨i, c⟩
  rw [detMat_mulVec]
  by_cases hi : i = 0
  · subst hi
    by_cases hs : seam c
    · simp [detect, Live, hs]
    · simp [detect, Live, hs, tape, acc_zero]
  · have hl : Live seam T i c := Or.inl hi
    simp only [detect, hi, ↓reduceDIte, tape, hl, ↓reduceIte]
    rw [acc_pred f i hi, Matrix.mulVec_add]
    exact f2_cancel _ _ _ _ _

omit [DecidableEq Q] in
/-- The observable of a fault history: the first-round parity error of the new checks. -/
theorem obsMat_mulVec (f : Fault P Q T → F2) :
    (obsMat A seam T *ᵥ f) () = bit seam ((A *ᵥ data f 0) + flip f 0) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, obsMat,
    bit, Pi.add_apply, sum_add_distrib]
  congr 1
  · rw [Fintype.sum_eq_single 0 (fun j hj => by simp [hj])]
    simp only [ite_true, sum_mul]
    rw [sum_comm]
    rfl
  · rw [Fintype.sum_eq_single 0 (fun j hj => by simp [hj])]
    simp only [ite_true, ite_mul, one_mul, zero_mul]
    rw [sum_filter]
    rfl

variable (A seam) in
/-- The parity announced by a decoder from the record `o`: the first-round parity of the new
checks, corrected by the observable of the decoder's estimate from the detectors. -/
def estimate (dec : Decoder (problem A seam T)) (o : Tape Q T) : F2 :=
  bit seam (o 0) + (obsMat A seam T *ᵥ dec.decode (detect seam o)) ()

omit [DecidableEq Q] in
theorem bit_add (s u : Q → F2) : bit seam (s + u) = bit seam s + bit seam u := by
  simp [bit, sum_add_distrib]

/-- **The decoded parity.** On the record of a fault history `f`, the announced parity is the
true one `bit s` plus the observable of the residual `f + dec (H f)`. In particular the decoder
announces the right eigenvalue exactly when its residual is not logical. -/
theorem estimate_tape (dec : Decoder (problem A seam T)) (f : Fault P Q T → F2)
    (s : Q → F2) :
    estimate A seam dec (tape A seam f s) =
      bit seam s + ((problem A seam T).L *ᵥ (f + dec.decode ((problem A seam T).H *ᵥ f))) () := by
  have h0 : tape A seam f s 0 = (fun c => if seam c then s c else 0) +
      ((A *ᵥ data f 0) + flip f 0) := by
    funext c
    simp [tape, acc_zero, add_assoc]
  have hb : bit seam (fun c => if seam c then s c else 0) = bit seam s := by
    simp only [bit]
    exact sum_congr rfl fun c hc => by simp [(mem_filter.mp hc).2]
  rw [estimate, detect_tape, h0, bit_add, hb, ← obsMat_mulVec, Matrix.mulVec_add, Pi.add_apply]
  change _ = bit seam s + ((obsMat A seam T *ᵥ f) () + (obsMat A seam T *ᵥ _) ())
  rw [add_assoc]
  rfl

theorem estimate_tape_ne_iff (dec : Decoder (problem A seam T)) (f : Fault P Q T → F2)
    (s : Q → F2) :
    estimate A seam dec (tape A seam f s) ≠ bit seam s ↔
      (problem A seam T).L *ᵥ (f + dec.decode ((problem A seam T).H *ᵥ f)) ≠ 0 := by
  rw [estimate_tape]
  constructor
  · intro h h0
    apply h
    rw [h0]
    simp
  · intro h h0
    apply h
    funext u
    have := add_left_cancel (a := bit seam s) (h0.trans (add_zero _).symm)
    exact this

/-! #### Distance -/

omit [DecidableEq Q] in
variable (A seam) in
/-- The checks `A` **protect the parity of the new checks to distance `d`**: a data error that
no old check sees and that is lighter than `d` does not flip the product of the new checks. -/
def Protects (d : ℕ) : Prop :=
  ∀ v : P → F2, (∀ c, ¬ seam c → (A *ᵥ v) c = 0) → hammingNorm v < d →
    bit seam (A *ᵥ v) = 0

/-- The report of check `c` in round `i` without the random first value of a new check. -/
private def rep (f : Fault P Q T → F2) (i : Fin (T + 1)) : Q → F2 := A *ᵥ acc f i + flip f i

/-- On a history with no detection event, every old report vanishes and every new report keeps
its first-round value. -/
private theorem rep_eq (f : Fault P Q T → F2) (hf : detMat A seam T *ᵥ f = 0) :
    ∀ (n : ℕ) (hn : n < T + 1) (c : Q),
      rep (A := A) f ⟨n, hn⟩ c = if seam c then rep (A := A) f 0 c else 0 := by
  intro n
  induction n with
  | zero =>
    intro hn c
    by_cases hs : seam c
    · simp [hs]
    · have h := congrFun hf (0, c)
      rw [detMat_mulVec] at h
      simp only [Live, ne_eq, not_true_eq_false, hs, not_false_eq_true, or_true, ↓reduceIte,
        ↓reduceDIte, add_zero, Pi.zero_apply] at h
      simp only [hs, ↓reduceIte, rep, Pi.add_apply]
      rw [show (⟨0, hn⟩ : Fin (T + 1)) = 0 from rfl, acc_zero]
      exact h
  | succ n ih =>
    intro hn c
    have h := congrFun hf (⟨n + 1, hn⟩, c)
    have hne : (⟨n + 1, hn⟩ : Fin (T + 1)) ≠ 0 := fun e => by simp [Fin.ext_iff] at e
    rw [detMat_mulVec] at h
    simp only [Live, ne_eq, hne, not_false_eq_true, true_or, ↓reduceIte, ↓reduceDIte,
      Pi.zero_apply] at h
    rw [← ih (by omega) c]
    simp only [rep, Pi.add_apply]
    rw [acc_pred f _ hne, Matrix.mulVec_add, Pi.add_apply]
    simp only [add_tsub_cancel_right] at h ⊢
    have key : ∀ a b x y : F2, a + b + x = 0 → a + y + b = y + x := by decide
    exact key _ _ _ _ h

/-- **Distance of the repeated readout.** If the checks protect the parity to distance `d`,
every fault history that triggers no detector but changes the announced parity has weight at
least `min d (T + 1)`: a time-like flip of one new check in every round costs `T + 1`, a
space-like logical error costs `d`. -/
theorem distGE {d : ℕ} (hA : Protects A seam d) :
    (problem A seam T).DistGE (min d (T + 1)) := by
  intro f ⟨hH, hL⟩
  by_contra small
  push Not at small
  rw [hammingNorm_eq] at small
  obtain ⟨sd, st⟩ := lt_min_iff.mp small
  obtain ⟨i, hi⟩ := exists_clean f (by omega)
  have hrep := rep_eq (A := A) (seam := seam) f hH i.val i.isLt
  have hold : ∀ c, ¬ seam c → (A *ᵥ acc f i) c = 0 := by
    intro c hc
    have := hrep c
    simp only [hc, ↓reduceIte, rep, Pi.add_apply, hi, Pi.zero_apply, add_zero] at this
    exact this
  have hw : hammingNorm (acc f i) < d := (norm_acc_le f i).trans_lt (by omega)
  have h0 := hA _ hold hw
  apply hL
  funext u
  have hobs := obsMat_mulVec (A := A) (seam := seam) f
  change (obsMat A seam T *ᵥ f) u = 0
  rw [show u = () from rfl, hobs]
  have e : bit seam (A *ᵥ acc f i) = bit seam (rep (A := A) f 0) := by
    simp only [bit]
    refine sum_congr rfl fun c hc => ?_
    have hs := (mem_filter.mp hc).2
    have := hrep c
    simp only [hs, ↓reduceIte, rep, Pi.add_apply, hi, Pi.zero_apply, add_zero] at this
    exact this
  rw [← h0, e]
  simp [rep, acc_zero]

/-! #### Degree -/

omit [Fintype P] [Fintype Q] in
private theorem card_times_le (i : Fin (T + 1)) :
    #(univ.filter fun j : Fin (T + 1) => j = i ∨ j.val + 1 = i.val) ≤ 2 := by
  have hsub : (univ.filter fun j : Fin (T + 1) => j = i ∨ j.val + 1 = i.val) ⊆
      (univ.filter fun j : Fin (T + 1) => j = i) ∪
        univ.filter fun j : Fin (T + 1) => j.val + 1 = i.val := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    exact hj
  have h1 : #(univ.filter fun j : Fin (T + 1) => j = i) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      rw [ha, hb]
  have h2 : #(univ.filter fun j : Fin (T + 1) => j.val + 1 = i.val) ≤ 1 :=
    card_le_one.mpr fun a ha b hb => by
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- Every detector involves at most `w + 2` fault locations when every check has weight at
most `w`. -/
theorem row_le {w : ℕ} (hw : A.RowWeightLe w) (k : Fin (T + 1) × Q) :
    hammingNorm ((detMat A seam T).row k) ≤ w + 2 := by
  classical
  obtain ⟨i, c⟩ := k
  have hsub : (univ.filter fun f => (detMat A seam T).row (i, c) f ≠ 0) ⊆
      ((univ.filter fun q => A c q ≠ 0).image fun q => (Sum.inl (i, q) : Fault P Q T)) ∪
        (univ.filter fun j : Fin (T + 1) => j = i ∨ j.val + 1 = i.val).image
          fun j => (Sum.inr (j, c) : Fault P Q T) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, Matrix.row, detMat] at hf
    rcases f with ⟨j, q⟩ | ⟨j, c'⟩
    · refine mem_union_left _ (mem_image.mpr ⟨q, ?_, ?_⟩)
      · simp only [mem_filter, mem_univ, true_and]
        intro hq
        apply hf
        split_ifs <;> simp [hq]
      · by_cases hj : j = i
        · rw [hj]
        · simp [hj] at hf
    · refine mem_union_right _ (mem_image.mpr ⟨j, ?_, ?_⟩)
      · simp only [mem_filter, mem_univ, true_and]
        by_contra hn
        push Not at hn
        apply hf
        split_ifs <;> simp_all
      · by_cases hc : c' = c
        · rw [hc]
        · simp [hc] at hf
  calc hammingNorm ((detMat A seam T).row (i, c))
      ≤ #(((univ.filter fun q => A c q ≠ 0).image fun q => (Sum.inl (i, q) : Fault P Q T)) ∪
        (univ.filter fun j : Fin (T + 1) => j = i ∨ j.val + 1 = i.val).image
          fun j => (Sum.inr (j, c) : Fault P Q T)) := card_le_card hsub
    _ ≤ #(univ.filter fun q => A c q ≠ 0) +
        #(univ.filter fun j : Fin (T + 1) => j = i ∨ j.val + 1 = i.val) :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    _ ≤ w + 2 := add_le_add (hw c) (card_times_le i)

omit [Fintype P] in
/-- Every fault location triggers at most `max c 2` detectors when every site lies in at most
`c` checks. -/
theorem col_le {cw : ℕ} (hc : A.ColWeightLe cw) (f : Fault P Q T) :
    hammingNorm ((detMat A seam T).col f) ≤ max cw 2 := by
  classical
  rcases f with ⟨j, q⟩ | ⟨j, c⟩
  · have hsub : (univ.filter fun k => (detMat A seam T).col (.inl (j, q)) k ≠ 0) ⊆
        (univ.filter fun c => A c q ≠ 0).image fun c => (j, c) := by
      intro k hk
      have hk : detMat A seam T k (.inl (j, q)) ≠ 0 := (mem_filter.mp hk).2
      simp only [detMat] at hk
      refine mem_image.mpr ⟨k.2, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro h0
        apply hk
        split_ifs <;> simp [h0]
      · by_cases hj : j = k.1
        · rw [hj]
        · simp [hj] at hk
    exact (card_le_card hsub).trans (card_image_le.trans ((hc q).trans (le_max_left _ _)))
  · have hsub : (univ.filter fun k => (detMat A seam T).col (.inr (j, c)) k ≠ 0) ⊆
        (univ.filter fun i : Fin (T + 1) => i = j ∨ j.val + 1 = i.val).image fun i => (i, c) := by
      intro k hk
      have hk : detMat A seam T k (.inr (j, c)) ≠ 0 := (mem_filter.mp hk).2
      simp only [detMat] at hk
      refine mem_image.mpr ⟨k.1, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        by_contra hn
        push Not at hn
        apply hk
        split_ifs <;> simp_all [eq_comm]
      · by_cases hc' : c = k.2
        · rw [hc']
        · simp [hc'] at hk
    refine (card_le_card hsub).trans (card_image_le.trans ((?_ : _ ≤ 2).trans (le_max_right _ _)))
    have hsub2 : (univ.filter fun i : Fin (T + 1) => i = j ∨ j.val + 1 = i.val) ⊆
        (univ.filter fun i : Fin (T + 1) => i = j) ∪
          univ.filter fun i : Fin (T + 1) => j.val + 1 = i.val := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
      exact hi
    have h1 : #(univ.filter fun i : Fin (T + 1) => i = j) ≤ 1 :=
      card_le_one.mpr fun a ha b hb => by
        simp only [mem_filter, mem_univ, true_and] at ha hb
        rw [ha, hb]
    have h2 : #(univ.filter fun i : Fin (T + 1) => j.val + 1 = i.val) ≤ 1 :=
      card_le_one.mpr fun a ha b hb => by
        simp only [mem_filter, mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
    exact (card_le_card hsub2).trans ((card_union_le _ _).trans (by omega))

/-- **Degree of the spacetime graph.** Checks of weight `≤ w` with every site in `≤ c` checks
give a fault-adjacency graph of degree `≤ (w + 1) max c 2`. -/
theorem degree_le [DecidableEq P] {w cw : ℕ} (hw : A.RowWeightLe w) (hc : A.ColWeightLe cw)
    (f : Fault P Q T) :
    ((problem A seam T).adjGraph.neighborFinset f).card ≤ (w + 1) * max cw 2 := by
  have h := (problem A seam T).degree_adjGraph_le (r := w + 2) (c := max cw 2)
    (row_le hw) (col_le hc) f
  simpa using h

end LatticeSurgery.ReadoutDem

/-! ### The rough merge in its native geometry -/

namespace LatticeSurgery.ReadoutDem

open LatticeSurgery.RoughSeam

/-- The new checks of the rough merge: the row of vertex checks on the seam. -/
def roughSeam (m : ℕ) (k : Fin (2 * m + 1) × Fin (m + 1)) : Prop := k.1 = seamRow m

instance (m : ℕ) : DecidablePred (roughSeam m) := fun _ => inferInstanceAs (Decidable (_ = _))

/-- **The rough merge readout as a spacetime decoding problem**: the vertex checks `roughHX m`
of the merged patch measured in `T + 1` noisy rounds, the seam row being new. -/
abbrev roughProblem (m T : ℕ) :=
  problem (roughHX m) (roughSeam m) T

/-- The new seam checks of the rough merge measure `X̄_top X̄_bottom`: a `Z` error invisible to
the inherited vertex checks of both patches and lighter than `m + 1` does not flip it
(`LatticeSurgery.RoughSeam.protects`). -/
theorem rough_protects (m : ℕ) : Protects (roughHX m) (roughSeam m) (m + 1) := by
  intro v hold hw
  have ht : patchHX m *ᵥ top m v = 0 := by
    funext ⟨i, c⟩
    rw [← inherited_top]
    exact hold _ (by have := i.isLt; simp only [roughSeam, seamRow, Fin.ext_iff]; omega)
  have hb : patchHX m *ᵥ bot m v = 0 := by
    funext ⟨i, c⟩
    rw [← inherited_bottom]
    exact hold _ (by simp only [roughSeam, seamRow, Fin.ext_iff]; omega)
  have hmodel : (model m).old v = (model m).old 0 := by
    rw [map_zero]
    funext p
    rcases p with p | p
    · exact congrFun ht p
    · exact congrFun hb p
  have hmask := protects m v 0 hmodel (by simpa using hw)
  rw [map_zero] at hmask
  have hbit : bit (roughSeam m) (roughHX m *ᵥ v) = ∑ c, seamSyn m v c := by
    rw [bit, sum_filter, Fintype.sum_prod_type, Fintype.sum_eq_single (seamRow m)]
    · simp [roughSeam, seamSyn]
    · intro a ha
      simp [roughSeam, ha]
  rw [hbit, seam_parity]
  exact hmask

/-- **Distance of the noisy rough merge**: `min (m + 1) (T + 1)`. -/
theorem rough_distGE (m T : ℕ) : (roughProblem m T).DistGE (min (m + 1) (T + 1)) :=
  distGE (rough_protects m)

instance (m T : ℕ) : DecidableRel (roughProblem m T).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

/-- **Degree of the rough merge**: at most `10`. -/
theorem rough_degree_le (m T : ℕ) (f : Fault (RoughQubit m) (Fin (2 * m + 1) × Fin (m + 1)) T) :
    ((roughProblem m T).adjGraph.neighborFinset f).card ≤ 10 := by
  have hw : (roughHX m).RowWeightLe 4 :=
    rowWeightLe_hgpHX (rowWeightLe_openRepCheck (2 * m + 1)) (colWeightLe_openRepCheck m)
  have hc : (roughHX m).ColWeightLe 2 := by
    have := colWeightLe_hgpHX (colWeightLe_openRepCheck (2 * m + 1)) (rowWeightLe_openRepCheck m)
    rw [max_self] at this
    exact this
  simpa using degree_le (seam := roughSeam m) (T := T) hw hc f

/-- The number of fault locations of the rough merge. -/
theorem card_rough (m T : ℕ) :
    Fintype.card (Fault (RoughQubit m) (Fin (2 * m + 1) × Fin (m + 1)) T) =
      (T + 1) * ((2 * m + 2) * (m + 1) + (2 * m + 1) * m) + (T + 1) * ((2 * m + 1) * (m + 1)) := by
  simp [Fault, RoughQubit, Fintype.card_sum, Fintype.card_prod]

theorem card_rough_le (d : ℕ) (hd : 1 ≤ d) :
    (Fintype.card (Fault (RoughQubit (d - 1)) (Fin (2 * (d - 1) + 1) × Fin (d - 1 + 1)) (d - 1))
      : ℝ) ≤ 6 * (d : ℝ) ^ 3 := by
  rw [card_rough]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  push_cast
  nlinarith [sq_nonneg (m : ℝ), mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg (m : ℝ))]

end LatticeSurgery.ReadoutDem

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.ReadoutDem

variable {Loc : Type*} {Ω : Type*} {path : Ω → Finset Loc}

/-- The failure event of the noisy rough merge in its native geometry, decoded by `dec`: the
residual of the decoder flips the announced `X̄_top X̄_bottom` eigenvalue
(`LatticeSurgery.ReadoutDem.estimate_tape_ne_iff`). -/
def roughMergeFails {m T : ℕ} (dec : Decoder (roughProblem m T))
    (loc : Ω → Finset (Fault (RoughQubit m) (Fin (2 * m + 1) × Fin (m + 1)) T)) (ω : Ω) : Prop :=
  (roughProblem m T).L *ᵥ (F2.indicator (loc ω) +
    dec.decode ((roughProblem m T).H *ᵥ F2.indicator (loc ω))) ≠ 0

/-- **Meaning of the failure event.** The rough merge fails on a run exactly when, for any
(equivalently, every) value `s` of the new seam checks, the decoder announces from the record
of the run a parity different from the true eigenvalue `bit s` of `X̄_top X̄_bottom`. -/
theorem roughMergeFails_iff {m T : ℕ} (dec : Decoder (roughProblem m T))
    (loc : Ω → Finset (Fault (RoughQubit m) (Fin (2 * m + 1) × Fin (m + 1)) T)) (ω : Ω)
    (s : Fin (2 * m + 1) × Fin (m + 1) → F2) :
    roughMergeFails dec loc ω ↔
      estimate (roughHX m) (roughSeam m) dec (tape (roughHX m) (roughSeam m)
        (F2.indicator (loc ω)) s) ≠ bit (roughSeam m) s :=
  (estimate_tape_ne_iff dec _ s).symm

/-- **The rough merge has a cluster witness.** With `T + 1` noisy rounds of the vertex checks
of the merged patch, `Z` data errors and report flips at the locations `emb`, and any
cluster-halving (e.g. minimum-weight) decoder, the announced `X̄_top X̄_bottom` eigenvalue is
wrong with weight `clusterBound V 10 (min (m + 1) (T + 1)) p`, `V` the number of locations. -/
theorem witnessed_roughMerge (m T : ℕ) {dec : Decoder (roughProblem m T)}
    (hdec : dec.IsClusterHalving)
    (emb : Fault (RoughQubit m) (Fin (2 * m + 1) × Fin (m + 1)) T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1)
    (loc : Ω → Finset (Fault (RoughQubit m) (Fin (2 * m + 1) × Fin (m + 1)) T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (roughMergeFails dec loc)
      (clusterBound (Fintype.card (Fault (RoughQubit m) (Fin (2 * m + 1) × Fin (m + 1)) T)) 10
        (min (m + 1) (T + 1)) p) := by
  classical
  refine Witnessed.ofCluster (Δ := 10) emb (roughProblem m T).adjGraph (rough_degree_le m T)
    (by norm_num) (le_min (by omega) (by omega)) hp (by exact_mod_cast hr) loc hloc ?_
  intro ω hω
  obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail (rough_distGE m T) hω
  exact ⟨C, hdC, hconn, by rwa [F2.support_indicator] at hhalf⟩

/-- **The rough merge at distance `d` has the uniform bound.** Two distance-`d` patches merged
over `d` noisy rounds (`m = T = d - 1`) have at most `6 d³` locations, so the rough merge is
witnessed with weight `uniformBound c Δ p d` for every `Δ ≥ 10` and `c ≥ 6`. -/
theorem witnessed_roughMerge_uniform {d : ℕ} (hd : 1 ≤ d)
    {dec : Decoder (roughProblem (d - 1) (d - 1))} (hdec : dec.IsClusterHalving)
    (emb : Fault (RoughQubit (d - 1)) (Fin (2 * (d - 1) + 1) × Fin (d - 1 + 1)) (d - 1) ↪ Loc)
    {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 6 ≤ c) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (Fault (RoughQubit (d - 1)) (Fin (2 * (d - 1) + 1) × Fin (d - 1 + 1))
      (d - 1)))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (roughMergeFails dec loc)
      (uniformBound c Δ p d) := by
  have h := witnessed_roughMerge (path := path) (d - 1) (d - 1) hdec emb hp
    (by exact_mod_cast rate_le_of_le hΔ hr) loc hloc
  have hmin : min (d - 1 + 1) (d - 1 + 1) = d := by omega
  rw [hmin] at h
  exact h.mono subset_rfl (fun _ h => h) (clusterBound_le_uniform (by positivity)
    ((card_rough_le d hd).trans (by gcongr)) (by norm_num) hΔ hd hr)

end SurfaceComputation

/-! ### The rough merge as the Hadamard dual of the smooth one -/

namespace LatticeSurgery.Seam.Time

open LatticeSurgery.Seam.Persistent (shift)
open HierarchyTeleportation CodeDeformation

variable {m T : ℕ}

/-- **The outgoing state of a `Z̄ Z̄` merge that does not fail.** If no attainable seam word is
decoded with the wrong parity (`¬ Detector.Bad alg h`), then on every transcript `o`, bridge word
`t` and encoded input `ψ`, the merge-and-split branch is a scalar (zero off the transcripts the
history can produce) times the residual outgoing `X` frame times the ideal projector onto the
**decoded** eigenvalue `alg.label o` of `Z̄_L Z̄_R`. -/
theorem good_branch (alg : Detector.Selection) (h : History m T) (good : ¬ Detector.Bad alg h)
    (o : Tape m T) (t : Fin m → F2) {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    finished h o t *ᵥ ψ =
      (if o = tape h (seed h o) then Split.scalar (seed h o + syndrome (lastData h)) t else 0) •
        (shift (outgoing h) *ᵥ (Split.parityProj m (alg.label o) *ᵥ ψ)) := by
  rw [finished_apply h o t enc]
  split_ifs with fit
  · have hl : alg.label o = bit (seed h o) := by
      by_contra hne
      exact good ⟨seed h o, by rwa [← fit]⟩
    rw [hl]
  · simp

/-- **The outgoing state of an `X̄ X̄` (rough) merge that does not fail**: the Hadamard dual of
`good_branch`, with the outgoing `Z` frame and the projector onto the decoded eigenvalue of
`X̄_L X̄_R`, on every input of the dual patches. -/
theorem rough_good_branch (alg : Detector.Selection) (h : History m T)
    (good : ¬ Detector.Bad alg h) (o : Tape m T) (t : Fin m → F2) {ψ : Early.Word m → ℂ}
    (enc : hadP m *ᵥ ψ ∈ (incoming m).codeSpace) :
    roughFinished h o t *ᵥ ψ =
      (if o = tape h (seed h o) then Split.scalar (seed h o + syndrome (lastData h)) t else 0) •
        (Pauli.toMatrix (Pauli.ofZ (outgoing h)) *ᵥ (xxProj m (alg.label o) *ᵥ ψ)) := by
  have key (b : F2) : hadP m * shift (outgoing h) * Split.parityProj m b * hadP m =
      Pauli.toMatrix (Pauli.ofZ (outgoing h)) * xxProj m b := by
    rw [← had_parityProj]
    change hadamardAll * Pauli.toMatrix (Pauli.ofX (outgoing h)) * _ * _ = _
    rw [hadamardAll_mul_ofX]
    simp only [Matrix.mul_assoc]
  rw [roughFinished, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, good_branch alg h good o t enc,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, key]

end LatticeSurgery.Seam.Time

namespace SurfaceComputation

open LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

variable {Loc : Type*} {Ω : Type*} {path : Ω → Finset Loc}

open scoped Classical in
/-- **The failure event of the noisy `X̄ X̄` (rough) merge** whose local fault set on run `ω` is
`loc ω`: some branch of the rough merge (`LatticeSurgery.Seam.Time.roughFinished`) on a logical
`X̄`-basis input of the two dual patches is nonzero and announces, through the selector `alg`, a
wrong eigenvalue of `X̄_L X̄_R`. -/
def mergeXXFails (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T)) (ω : Ω) : Prop :=
  ∃ (o : Tape m T) (t : Fin m → F2) (a b : F2),
    roughFinished (history (F2.indicator (loc ω))) o t *ᵥ (hadP m *ᵥ basis m a b) ≠ 0 ∧
      alg.label o ≠ a + b

/-- The rough merge fails exactly when the smooth merge on the same fault history fails
(`LatticeSurgery.Seam.Time.rough_bad_iff_branch`). -/
theorem mergeXXFails_iff (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T)) (ω : Ω) :
    mergeXXFails alg loc ω ↔ mergeZZFails alg loc ω :=
  (rough_bad_iff_branch alg _).symm

/-- **The `X̄ X̄` merge has a cluster witness.** With `T + 1` noisy rounds and either exact
selector, the rough merge announces a wrong `X̄_L X̄_R` eigenvalue on some branch with weight
`clusterBound |Slot m T| 10 (min (m + 1) (T + 1)) p`. -/
theorem witnessed_mergeXX (alg : Selection) (m T : ℕ) (emb : Slot m T ↪ Loc) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p < 1) (loc : Ω → Finset (Slot m T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (mergeXXFails alg loc)
      (clusterBound (Fintype.card (Slot m T)) 10 (LatticeSurgery.Seam.Time.distance m T) p) :=
  (witnessed_mergeZZ alg m T emb hp hr loc hloc).mono subset_rfl
    (fun ω h => (mergeXXFails_iff alg loc ω).mp h) le_rfl

/-- **The `X̄ X̄` merge at distance `d` has the uniform bound** (`m = T = d - 1`, `Δ ≥ 10`,
`c ≥ 12`). -/
theorem witnessed_mergeXX_uniform (alg : Selection) {d : ℕ} (hd : 1 ≤ d)
    (emb : Slot (d - 1) (d - 1) ↪ Loc) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 12 ≤ c) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (loc : Ω → Finset (Slot (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (mergeXXFails alg loc) (uniformBound c Δ p d) :=
  (witnessed_mergeZZ_uniform alg hd emb hΔ hc hp hr loc hloc).mono subset_rfl
    (fun ω h => (mergeXXFails_iff alg loc ω).mp h) le_rfl

open scoped Classical in
/-- **Semantics of a rough merge that does not fail.** On a run on which `mergeXXFails` does not
occur, every branch of the rough merge on every input of the dual patches is a scalar times the
outgoing `Z` frame times the projector onto the decoded `X̄_L X̄_R` eigenvalue. -/
theorem mergeXX_outgoing (alg : Selection) {m T : ℕ} (loc : Ω → Finset (Slot m T)) {ω : Ω}
    (good : ¬ mergeXXFails alg loc ω) (o : Tape m T) (t : Fin m → F2) {ψ : Early.Word m → ℂ}
    (enc : hadP m *ᵥ ψ ∈ (incoming m).codeSpace) :
    ∃ c : ℂ, roughFinished (history (F2.indicator (loc ω))) o t *ᵥ ψ =
      c • (Pauli.toMatrix (Pauli.ofZ (outgoing (history (F2.indicator (loc ω))))) *ᵥ
        (xxProj m (alg.label o) *ᵥ ψ)) := by
  have hgood : ¬ Bad alg (history (F2.indicator (loc ω))) := fun hb =>
    good ((mergeXXFails_iff alg loc ω).mpr hb)
  exact ⟨_, rough_good_branch alg _ hgood o t enc⟩

end SurfaceComputation
