/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceBellMemory

/-!
# Live surgery across a noisy merge and split

The input frame can be charged at the entry to the actual seam
circuit. The final bridge read leaves the patch data available for
the same destructive Bell terminal used in memory.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## A frame at the input of a native merge

A nontrivial incoming Pauli at a patch qubit is equivalent to a mark
at that qubit's initial data wait. Ancillas and bridge qubits are
unchanged by this insertion.
-/

section Entry

open Noise (DataBits)

variable {m : ℕ}

def pad (v : Early.Word m) : DataBits m := Sum.elim v 0

def blank (v : Early.Word m) : Bits m := Sum.elim 0 (pad v)

def entry (q : Patches m) : Slot m := .inl (.inr (.inl q))

def active (a : Sheet m) := F2.support a.1 ∪ F2.support a.2

def put (a : Sheet m) (q : Patches m) : Mark m :=
  ⟨entry q, (⟨fun _ => a.1 q, fun _ => a.2 q, 0⟩ : Pauli Unit)⟩

noncomputable def marks (a : Sheet m) := (active a).toList.map (put a)

theorem mem_marks {a : Sheet m} {l : Mark m} (h : l ∈ marks a) :
    ∃ q ∈ active a, l = put a q := by
  obtain ⟨q, hq, eq⟩ := List.mem_map.mp h
  exact ⟨q, Finset.mem_toList.mp hq, eq.symm⟩

def point (q : Patches m) (x : F2) : Bits m := Pi.single (.inr (.inl q)) x

theorem at_prep (a : Sheet m) (l : List (Patches m)) :
    (atClock (.inl ()) (l.map (put a))).x = (l.map fun q => point q (a.1 q)).sum ∧
    (atClock (.inl ()) (l.map (put a))).z = (l.map fun q => point q (a.2 q)).sum := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons q l ih =>
    have e : atClock (.inl ()) ((q :: l).map (put a)) =
        atClock (.inl ()) (l.map (put a)) * inserted (entry q) (put a q).2 := by
      simp [atClock, put, entry, clock]
    rw [e, GenPauli.mul_x, GenPauli.mul_z, ih.1, ih.2]
    simp only [List.map_cons, List.sum_cons]
    constructor <;> rw [add_comm] <;> rfl

theorem sum_point (v : Early.Word m) (s : Finset (Patches m)) (h : F2.support v ⊆ s) :
    (∑ q ∈ s, point q (v q)) = blank v := by
  funext w
  rw [Finset.sum_apply]
  rcases w with _|q|_
  · simp [point, blank]
  · by_cases hq : q ∈ s
    · simp [point, blank, pad, Pi.single_apply, hq]
    · have hz : v q = 0 := Classical.byContradiction fun e => hq (h (F2.mem_support.mpr e))
      simp [point, blank, pad, Pi.single_apply, hq, hz]
  · simp [point, blank, pad]

theorem marks_prep (a : Sheet m) :
    (atClock (.inl ()) (marks a)).x = blank a.1 ∧ (atClock (.inl ()) (marks a)).z = blank a.2 := by
  have e := at_prep a (active a).toList
  rw [Finset.sum_map_toList, Finset.sum_map_toList, sum_point a.1 (active a) subset_union_left,
    sum_point a.2 (active a) subset_union_right] at e
  exact e

end Entry

/-!
## Passing an input mask through the physical seam scan

The first clock includes preparation idles on all incoming patch data.
Inserting the frame marks there leaves the couplings, all later marks
and the actual readout unchanged.
-/

section ScanInput

open Noise (DataBits)

variable {m : ℕ}

theorem at_prepend (k : Clock) (xs ys : List (Mark m)) :
    atClock k (xs ++ ys) = atClock k ys * atClock k xs := by
  simp [atClock]

theorem tail_same (a : Sheet m) (fs : List (Mark m)) (ks : List Clock)
    (hk : (.inl () : Clock) ∉ ks) : run (marks a ++ fs) ks = run fs ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ne : (.inl () : Clock) ≠ k := fun e => hk (List.mem_cons.mpr (.inl e))
    have e : atClock k (marks a) = 1 := by
      unfold marks
      induction (active a).toList with
      | nil => rfl
      | cons q l ih =>
        rw [List.map_cons, ← List.singleton_append, at_prepend, ih, one_mul]
        simp [atClock, put, entry, clock, ne]
    rw [run, run, ih (fun h => hk (List.mem_cons_of_mem _ h)), at_prepend, e, mul_one]

theorem scan_start (a : Sheet m) (fs : List (Mark m)) :
    run (marks a ++ fs) clocks =
      run fs clocks * Pauli.toMatrix (atClock (.inl ()) (marks a)) := by
  let rest := ticks.map (fun d => (Sum.inr (.inl d) : Clock)) ++
    [.inr (.inr false), .inr (.inr true)]
  have h : (.inl () : Clock) ∉ rest := by simp [rest]
  change run _ (.inl () :: rest) = run _ (.inl () :: rest) * _
  have g : gatesK (m := m) (enabled (.inl ())) = 1 := rfl
  rw [run, run, tail_same a fs rest h, at_prepend, map_mul, g, Matrix.mul_one, Matrix.mul_one,
    Matrix.mul_assoc]

theorem marks_flips (a : Sheet m) (fs : List (Mark m)) : flips (marks a ++ fs) = flips fs := by
  unfold flips marks
  rw [List.map_append, List.sum_append]
  suffices ((active a).toList.map (put a) |>.map fun f => reportFlip f.1 f.2).sum = 0 by
    rw [this, zero_add]
  induction (active a).toList <;> simp_all [put, entry, reportFlip]

theorem prep_pa (a : Sheet m) :
    Scales (pa (blank a.1, blank a.2)) (Pauli.toMatrix (atClock (.inl ()) (marks a))) := by
  let P := atClock (.inl ()) (marks a)
  have h : Complex.I ^ P.phase.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  refine ⟨(Complex.I ^ P.phase.val)⁻¹, ?_⟩
  ext y x
  rw [pa_apply, Matrix.smul_apply, smul_eq_mul, Pauli.toMatrix_apply, (marks_prep a).1,
    (marks_prep a).2]
  split
  · exact (inv_mul_cancel_left₀ h _).symm
  · rw [mul_zero]

end ScanInput

/-!
## The incoming frame at bridge preparation

Embedding an input Pauli on the old patches acts trivially on the
fresh bridge and on the independent measurement ancillas. This
allows a frame on a live input to pass into the first physical scan.
-/

section Coherence

open Noise (DataBits)

variable {m : ℕ}

def spread (a : Sheet m) : Mask (Data m) := (pad a.1, pad a.2)

theorem pass_attach (a : Sheet m) : attach m * pa a = pa (spread a) * attach m := by
  ext y x
  rw [pa_right, pa_left]
  have h : (y + pad a.1) ∘ Sum.inl = (y ∘ Sum.inl) + a.1 := rfl
  have k (z : DataBits m) : pad a.2 ⬝ᵥ z = a.2 ⬝ᵥ (z ∘ Sum.inl) := by
    simp [dotProduct, pad, Fintype.sum_sum_type]
  simp only [attach, spread, k, h, Memory.Extraction.move_flip (y ∘ Sum.inl) x a.1]
  by_cases e : x = (y ∘ Sum.inl) + a.1
  · rw [ite_eq_left e, ite_eq_left e.symm, e, mul_comm]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), zero_mul, mul_zero]

theorem capped_right (M : Matrix (Bits m) (Bits m) ℂ) (s : Word m) (a : Sheet m) :
    capped s M * pa (spread a) = capped s (M * pa (blank a.1, blank a.2)) := by
  ext y x
  rw [pa_right, capped_eq, capped_eq, Matrix.submatrix_apply, Matrix.submatrix_apply, pa_right]
  have eq : Sum.elim (0 : Word m) x + blank a.1 =
      Sum.elim (0 : Word m) (x + pad a.1) := by
    funext i
    cases i <;> simp [blank]
  have dot : blank a.2 ⬝ᵥ Sum.elim (0 : Word m) x = pad a.2 ⬝ᵥ x := by
    simp [dotProduct, Fintype.sum_sum_type, blank]
  rw [eq, dot]
  rfl

theorem measured_with (fs : List (Mark m)) (s : Word m) (a : Sheet m) :
    Scales (measured fs s * pa (spread a)) (measured (marks a ++ fs) s) := by
  rw [measured, measured, capped_right, marks_flips, scan_start]
  obtain ⟨c, eq⟩ := prep_pa a
  refine ⟨c, ?_⟩
  rw [eq, Matrix.mul_smul, capped_eq, capped_eq]
  rfl

end Coherence

/-!
## Carrying a live boundary through the merge history

The comparison draw changes only the first data waits and the patch
part of the last boundary. All native scan reports and noisy X records
are retained.
-/

section Scans

variable {m T : ℕ}

noncomputable def augmented (f : Faults m T) (a b : Sheet m) : Faults m T where
  scan i := if i = 0 then marks a ++ f.scan i else f.scan i
  extra := edges f.extra 0 (pad b.2)
  terminal := f.terminal + b.1

variable (f : Faults m T) (a b : Sheet m)

theorem extra_early (i : Fin (T + 1)) :
    FrameDem.data (augmented f a b).extra i.castSucc = FrameDem.data f.extra i.castSucc := by
  funext q
  simp [augmented, edges, FrameDem.data]

theorem extra_end :
    FrameDem.data (augmented f a b).extra (Fin.last (T + 1)) =
      FrameDem.data f.extra (Fin.last (T + 1)) + pad b.2 :=
  edges_last _ _ _

theorem first_round (r : Record m T) :
    Scales (f.roundOp r 0 * pa (spread a)) ((augmented f a b).roundOp r 0) := by
  rw [Faults.roundOp, Faults.roundOp, extra_early, Matrix.mul_assoc, Matrix.mul_assoc (zph _)]
  simp only [augmented, edges_flip, ↓reduceIte]
  exact ((measured_with _ _ _).left _).left _

theorem later_round (r : Record m T) (j : Fin T) :
    (augmented f a b).roundOp r j.succ = f.roundOp r j.succ := by
  rw [Faults.roundOp, Faults.roundOp, extra_early]
  simp [augmented, edges_flip]

theorem scans_with (r : Record m T) (i : Fin (T + 1)) :
    Scales (f.scans r i * pa a) ((augmented f a b).scans r i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [Faults.scans, Fin.induction_zero]
    rw [Matrix.mul_assoc, pass_attach, ← Matrix.mul_assoc]
    exact (first_round f a b r).right _
  | succ j ih =>
    change Scales (f.roundOp r j.succ * f.scans r j.castSucc * pa a)
      ((augmented f a b).roundOp r j.succ * (augmented f a b).scans r j.castSucc)
    rw [later_round, Matrix.mul_assoc]
    exact ih.left _

end Scans

/-!
## A patch-only fault at bridge readout

The post-split displacement does not alter the bridge outcome. Its Z
component can be inserted before the read on the patch part of the
last boundary. Its X component joins the original terminal shift.
-/

section Bridge

open Noise (bridgeRead DataBits)

variable {m T : ℕ}

theorem move_bridge (t : Fin m → F2) (z : Early.Word m) (v : DataBits m) :
    zph z * (Pauli.toMatrix (Split.frame t) * (bridgeRead t * zph v)) =
      Pauli.toMatrix (Split.frame t) * (bridgeRead t * zph (v + pad z)) := by
  have h : bridgeRead t * zph (pad z) = zph z * bridgeRead t := by
    rw [Time.bridgeRead_zph, show pad z ∘ Sum.inr = 0 from rfl, add_zero]
    rfl
  rw [Time.frame_toMatrix, ← Matrix.mul_assoc, ← zph_add, add_comm z, zph_add,
    add_comm v, zph_add, ← Matrix.mul_assoc (bridgeRead t), h]
  simp only [Matrix.mul_assoc]

theorem add_patch (b : Sheet m) (x : Early.Word m) :
    Scales (pa b * shift x) (shift (x + b.1) * zph b.2) := by
  have h := pa_mul b (x, 0)
  simpa only [pa, CodeGrowth.W, Prod.fst_add, Prod.snd_add, zph_zero,
    Matrix.mul_one, add_zero, add_comm x] using h

theorem split_with (f : Faults m T) (a b : Sheet m) (r : Record m T) :
    Scales (pa b * (f.split r * pa a)) ((augmented f a b).split r) := by
  rw [Faults.split, Faults.split, extra_end, Matrix.mul_assoc, ← Matrix.mul_assoc (pa _)]
  refine ((add_patch b f.terminal).right _).trans ?_
  rw [show (augmented f a b).terminal = f.terminal + b.1 from rfl,
    Matrix.mul_assoc (shift _), ← Matrix.mul_assoc (bridgeRead _) (zph (_ + _)),
    ← Matrix.mul_assoc (Pauli.toMatrix _) (bridgeRead _ * _), ← move_bridge r.t b.2]
  simp only [Matrix.mul_assoc]
  exact ((((scans_with f a b r _).left _).left _).left _).left _ |>.left _

end Bridge

/-!
## The recorded split before terminal recovery

Only the native Z scans, merged X checks with noisy reports and bridge
read are performed here. The merged X checks retain their original
projective semantics. No terminal syndrome is read.
-/

section Split

open Noise (DataBits bridgeRead)

variable {m T : ℕ}

abbrev SplitTape (m T : ℕ) := Reports m T × (Fin m → F2)

local instance scanPair : Fintype (Word m × (SurfaceMergeXCheck m → F2)) :=
  instFintypeProd _ _

noncomputable local instance scanTape : Fintype (Reports m T) := by
  unfold Reports
  infer_instance

noncomputable instance splitTapeFintype : Fintype (SplitTape m T) := instFintypeProd _ _

noncomputable def mergedRound (f : Faults m T) (i : Fin (T + 1))
    (s : Word m × (SurfaceMergeXCheck m → F2)) :=
  xMeas (surfaceMergeHX m) (s.2 + FrameDem.flip f.extra i) *
    (zph (FrameDem.data f.extra i.castSucc) * measured (f.scan i) s.1)

noncomputable def rawSplit (f : Faults m T) (r : SplitTape m T) :=
  shift f.terminal * (Pauli.toMatrix (Split.frame r.2) * (bridgeRead r.2 *
    (zph (FrameDem.data f.extra (Fin.last (T + 1))) *
      runPrefix (attach m) (mergedRound f) r.1 (Fin.last T))))

theorem rawSplit_tp (f : Faults m T) : Kraus.IsTP (rawSplit f) := by
  have tp (i : Fin (T + 1)) : Kraus.IsTP (mergedRound f i) := by
    have a := tp_correct (tp_measured (f.scan i))
      (A := fun _ => zph (FrameDem.data f.extra i.castSucc)) (fun _ =>
        (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
    have b := tp_relabel (tp_xMeas (surfaceMergeHX m)) (Equiv.addRight (FrameDem.flip f.extra i))
    exact tp_pair a (L := fun _ v => xMeas (surfaceMergeHX m) (v + FrameDem.flip f.extra i))
      (fun _ => b)
  have a := tp_runPrefix (attach m) (LatticeSurgery.Seam.attach_isometry m) (mergedRound f) tp
  have b := tp_correct a (A := fun _ => zph (FrameDem.data f.extra (Fin.last (T + 1))))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have c := tp_pair b (L := fun _ => @bridgeRead m) (fun _ => tp_bridgeRead m)
  have d := tp_correct c (A := fun v => Pauli.toMatrix (Split.frame v.2))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  exact tp_correct d (A := fun _ => shift f.terminal) (fun _ =>
    (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))

end Split

/-!
## The live smooth merge

The terminal consumes destructive Bell words, uses the same two
spacetime decoders as the original merge and releases an unmeasured
pair. The visible outcome still comes from the noisy seam reports.
-/

section Merge

open Time Time.Detector

variable {m T : ℕ}

abbrev MergeTape (m T : ℕ) := SplitTape m T × Sheet m

noncomputable instance mergeTapeFintype : Fintype (MergeTape m T) := instFintypeProd _ _

def mergeView (r : MergeTape m T) : Record m T :=
  ⟨fun i => (r.1.1 i).1, fun i => (r.1.1 i).2, r.1.2, sz r.2, sx r.2⟩

noncomputable def mergeDecode (o : SplitTape m T) (r : Sheet m) : Sheet m :=
  (frameCorrection (Frontier.inherited m T).decoder (fun i => (o.1 i).1) (sz r),
    zCorrection (Frontier.split m T).decoder (fun i => (o.1 i).2) (sx r))

noncomputable def merge (f : Faults m T) (d : EndDraw m) (r : MergeTape m T) :=
  d.terminal (mergeDecode r.1) r.2 * rawSplit f r.1

noncomputable def parity (r : MergeTape m T) := Frontier.label (fun i => (r.1.1 i).1)

theorem merge_tp (f : Faults m T) (d : EndDraw m) : Kraus.IsTP (merge f d) :=
  tp_pair (rawSplit_tp f) (L := fun o => d.terminal (mergeDecode o)) (fun _ => d.terminal_tp _)

theorem merge_scale (f : Faults m T) (d : EndDraw m) (a : Sheet m) (r : MergeTape m T) :
    Scales (merge f d r * pa a)
      (pa d.release * (augmented f a d.arrive).corrected (mergeView r)) := by
  have h := terminal_on d (mergeDecode r.1) r.2 a _ _
    (split_with f a d.arrive (mergeView r))
  unfold virtual at h
  rw [Matrix.mul_assoc (zph _ * xSynProj _)] at h
  exact h

end Merge

end LatticeSurgery.Seam.Parallel.Bell
