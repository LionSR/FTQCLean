/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamCircuitBranch
import FTQCLean.Codes.Quantum.SurfaceSeamDetectors

/-!
# Detector footprint of one physical inherited-row fault

The row ancilla is always a CNOT target. Its Z can hook onto later controls,
but a single location injects X on at most one surviving data wire. The
immediate row report may also change. Within a serial scan, the remaining
rows see that data displacement and the preceding rows did not see it.
-/

open Finset Matrix
open Toric.Extraction (bitSign)
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Bulk

variable {Q : Type} [Fintype Q] [DecidableEq Q] {u : Q → F2}

def Fault.owner : Fault u → Option Q
  | .prep w _ | .read w _ => w
  | .gate q _ => some q.val
  | .wait _ v _ _ => some v
  | .report => none

omit [Fintype Q] in
private theorem outside (f : Fault u) (v : Q) (away : some v ≠ f.owner) :
    f.prepared.x (some v) = 0 ∧ f.atRead.x (some v) = 0 ∧
    ∀ q, (f.after q).x (some v) = 0 := by
  cases f with
  | prep w P | read w P =>
    simp_all [Fault.owner,Fault.prepared,Fault.atRead,Fault.after,Pauli.atSite]
  | report => simp [Fault.prepared,Fault.atRead,Fault.after]
  | gate w P =>
    obtain ⟨w,hw⟩ := w
    simp only [Fault.owner,ne_eq,Option.some.injEq] at away
    refine ⟨rfl,rfl,fun q => ?_⟩
    by_cases eq : w = q
    · subst q
      simp [Fault.after,cell,pack,Pi.single_eq_of_ne away]
    · simp [Fault.after,eq]
  | wait w z ne P =>
    refine ⟨rfl,rfl,fun q => ?_⟩
    by_cases eq : w.val = q <;> simp_all [Fault.after,Fault.owner,Pauli.atSite]

/-- No data X spreads through a later CNOT. This tracks the actual surviving
Pauli even when its Z support has grown. -/
theorem single_data_outside (f : Fault u) (v : Q) (away : some v ≠ f.owner) :
    (dataPart (finalFrame u (collect [f]))).x v = 0 := by
  obtain ⟨prep,rd,gate⟩ := outside f v away
  have pass (qs : List Q) (E : Pauli (Option Q)) (clean : E.x (some v) = 0) :
      (evolve (collect [f]) qs E).x (some v) = 0 := by
    induction qs generalizing E with
    | nil => exact clean
    | cons q qs ih =>
      apply ih
      simp [collect,Pauli.cnotFun,gate,clean]
  change ((collect [f]).atRead * evolve (collect [f]) (supportOrder u) (collect [f]).prepared).x
    (some v) = 0
  rw [GenPauli.mul_x,Pi.add_apply,pass _ _ (by simpa [collect] using prep)]
  simpa [collect] using rd

theorem single_data_weight (f : Fault u) :
    hammingNorm (dataPart (finalFrame u (collect [f]))).x ≤ 1 := by
  cases own : f.owner with
  | none =>
    have z : (dataPart (finalFrame u (collect [f]))).x = 0 :=
      funext fun q => single_data_outside f q (by simp [own])
    simp [z]
  | some v =>
    apply (hammingNorm_le_card_of_forall_notMem (S := {v}) ?_).trans (by simp)
    intro q ne
    exact single_data_outside f q (by simpa [own] using ne)

end LatticeSurgery.Seam.Bulk

namespace LatticeSurgery.Seam.CircuitNoise

variable {m T : ℕ} {j : OldZ m}

noncomputable def rowFrame (f : RowFault j) := Bulk.finalFrame (oldMask j) (Bulk.collect [f])
noncomputable def rowFlip (f : RowFault j) := (Bulk.collect [f]).report + (rowFrame f).x none
noncomputable def stable (f : RowFault j) := surfaceMergeHZ m *ᵥ (Bulk.dataPart (rowFrame f)).x

/-- The old and seam labels affected by a surviving X belong to the
actual merged column, of weight at most two. -/
theorem stable_weight (f : RowFault j) : hammingNorm (stable f) ≤ 2 := by
  obtain h|⟨q,a,eq⟩ := eq_zero_or_exists_eq_single_of_hammingNorm_le_one (Bulk.single_data_weight f)
  · simp [stable,rowFrame,h]
  · rcases F2.eq_zero_or_eq_one a with rfl|rfl
    · simp [stable,rowFrame,eq]
    · rw [stable,rowFrame,eq,mulVec_single_one]
      exact surfaceMerge_colWeightLe_Z m q

/-- Record displacement during the affected slice. Seam checks are earlier.
Only old rows in the suffix see the outgoing X. The faulty row has its own
physical report displacement. -/
noncomputable def during (f : RowFault j) (later : Finset (OldZ m)) : Time.Rec m :=
  Sum.elim (fun k => if k = j then rowFlip f else if k ∈ later then stable f (.inl k) else 0)
    (fun _ => 0)

private theorem zero_read (k : OldZ m) (s : Rows m) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    Bulk.read (oldMask k) 0 *ᵥ (ideal s *ᵥ ψ) = ideal s *ᵥ ψ := by
  simpa [oldMask] using Persistent.clean_read s (.inl k) 0 enc

private theorem ideal_rows (js : List (OldZ m)) (w : Early.OldWord m) (s : Rows m)
    (P : Pauli (Data m)) {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace)
    (ok : ∀ k ∈ js, w k = oldMask k ⬝ᵥ P.x) :
    Early.scanRows js w *ᵥ (Pauli.toMatrix P *ᵥ (ideal s *ᵥ ψ)) =
      Pauli.toMatrix P *ᵥ (ideal s *ᵥ ψ) := by
  induction js with
  | nil => simp [Early.scanRows]
  | cons k ks ih =>
    have matchBit := ok k (by simp)
    have mask : Persistent.zMask (.inl k) = oldMask k := rfl
    rw [show Early.scanRows (k::ks) w = Early.scanRows ks w * Early.rowBranch k (w k) by
      simp [Early.scanRows],← Matrix.mulVec_mulVec,Early.rowBranch_eq,mask,
      Matrix.mulVec_mulVec _ (Bulk.read _ _),row_transport,← Matrix.mulVec_mulVec,
      matchBit,F2.add_self,zero_read k s enc]
    exact ih fun a ha => ok a (by simp [ha])

/-- Physical branch before and after the faulty row in its actual order.
This equation includes target phase and any surviving Z hook. -/
theorem one_row_scan (f : RowFault j) (pre post : List (OldZ m)) (s : Rows m)
    (order : (univ.toList : List (OldZ m)) = pre ++ j :: post)
    {ψ : Early.Word m → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    let w := during f post.toFinset ∘ Sum.inl
    let P := rowFrame f
    Early.scanRows post w *ᵥ (Bulk.faulty (oldMask j) (Bulk.collect [f]) (w j) *ᵥ
        (Early.scanRows pre w *ᵥ (ideal s *ᵥ ψ))) =
      Pauli.toMatrix (Bulk.dataPart P) *ᵥ (ideal s *ᵥ ψ) := by
  dsimp only
  let w := during f post.toFinset ∘ Sum.inl
  have nd := (univ : Finset (OldZ m)).nodup_toList
  rw [order,List.nodup_append] at nd
  have preOK (k : OldZ m) (hk : k ∈ pre) : w k = 0 := by
    have dis := nd.2.2 k hk
    simp [w,during,dis j (by simp),show k ∉ post from fun hp => dis k (by simp [hp]) rfl]
  have postOK (k : OldZ m) (hk : k ∈ post) : w k = oldMask k ⬝ᵥ (Bulk.dataPart (rowFrame f)).x := by
    have ne : k ≠ j := fun eq => (List.nodup_cons.mp nd.2.1).1 (eq ▸ hk)
    simp [w,during,ne,hk,stable,oldMask,mulVec]
    rfl
  have earlier := ideal_rows pre w s 1 enc (fun k hk => by simp [preOK k hk])
  simp only [map_one,one_mulVec] at earlier
  change Early.scanRows post w *ᵥ (Bulk.faulty _ _ (w j) *ᵥ (Early.scanRows pre w *ᵥ _)) = _
  rw [earlier,Bulk.faulty_eq,Matrix.smul_mulVec,← Matrix.mulVec_mulVec]
  have clean : w j + (Bulk.collect [f]).report + (rowFrame f).x none = 0 := by
    simp only [w,during,Function.comp_apply,Sum.elim_inl,ite_true,rowFlip]
    abel_nf
    simp [two_smul,CharTwo.add_self_eq_zero]
  change Early.scanRows post w *ᵥ (bitSign ((rowFrame f).z none * _) •
    (Pauli.toMatrix (Bulk.dataPart (rowFrame f)) *ᵥ (Bulk.read (oldMask j) _ *ᵥ _))) = _
  unfold rowFrame at clean
  rw [clean,mul_zero,show bitSign 0 = 1 by rfl,one_smul,
    zero_read j s enc]
  exact ideal_rows post w s _ enc postOK

/-- Every later noiseless full slice admits the shifted raw word. -/
theorem later_scan (f : RowFault j) (s : Rows m) {ψ : Early.Word m → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) :
    let P := Bulk.dataPart (rowFrame f)
    let z := Sum.elim (fun k => stable f (.inl k)) (s + syndrome P.x)
    Time.observe z *ᵥ (Pauli.toMatrix P *ᵥ (ideal s *ᵥ ψ)) =
      Pauli.toMatrix P *ᵥ (ideal s *ᵥ ψ) := by
  dsimp only
  let P := Bulk.dataPart (rowFrame f)
  change (Early.scanRows univ.toList (fun k => stable f (.inl k)) * reread (s + syndrome P.x)) *ᵥ
    (Pauli.toMatrix P *ᵥ (ideal s *ᵥ ψ)) = _
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (reread _),reread_transport,
    ← Matrix.mulVec_mulVec,add_assoc,F2.vec_add_self,add_zero,Matrix.mulVec_mulVec ψ (reread _),
    reread_ideal,ite_eq_left rfl]
  exact ideal_rows _ _ _ _ enc (fun _ _ => rfl)

/-- Add this displacement to the constant ideal raw record. There is no
slice after the last noisy read, and the initial seam gauge is free. -/
noncomputable def rawDelta (f : RowFault j) (later : Finset (OldZ m)) (t : Fin (T + 1)) :
    Time.Tape m T := fun i =>
  if i < t then 0 else if i = t then during f later else stable f

/-- The unknown constant seam gauge contributes no detector. Thus the
support computed below is also the support from the reported raw word. -/
theorem differences_record (s : Rows m) (o : Time.Tape m T) :
    Time.Detector.differences (fun i => Sum.elim (0 : Early.OldWord m) s + o i) =
      Time.Detector.differences o := by
  funext ⟨i,c⟩
  induction i using Fin.cases with
  | zero => cases c <;> simp [Time.Detector.differences]
  | succ i =>
    simp only [Time.Detector.differences,Fin.cases_succ,Pi.add_apply]
    abel_nf
    simp [two_smul,CharTwo.add_self_eq_zero]

private theorem silent (f : RowFault j) (later : Finset (OldZ m)) (c : SurfaceMergeZCheck m)
    (old : c ≠ .inl j) (nohit : stable f c = 0) : during f later c = 0 := by
  cases c with
  | inl k =>
    have ne : k ≠ j := by simpa using old
    simp [during,ne,nohit]
  | inr r => rfl

/-- At most the current and next slice, at the faulty row or rows
incident on the single surviving data wire. The modular successor below
is only a superset at the last slice; the actual difference never wraps. -/
theorem detector_cover (f : RowFault j) (later : Finset (OldZ m)) (t : Fin (T + 1)) :
    F2.support (Time.Detector.differences (rawDelta f later t)) ⊆
      ({t,t + 1} : Finset _ ) ×ˢ (insert (.inl j) (F2.support (stable f))) := by
  rintro ⟨i,c⟩ hit
  rw [F2.mem_support] at hit
  have spatial : c ∈ insert (.inl j) (F2.support (stable f)) := by
    by_contra miss
    simp only [mem_insert,F2.mem_support,not_or,not_not] at miss
    have off (k : Fin (T + 1)) : rawDelta f later t k c = 0 := by
      unfold rawDelta
      split_ifs <;> first | rfl | exact silent f later c miss.1 miss.2 | exact miss.2
    induction i using Fin.cases with
    | zero => cases c <;> simp_all [Time.Detector.differences]
    | succ a => simp_all [Time.Detector.differences]
  refine mem_product.mpr ⟨?_,spatial⟩
  by_contra miss
  simp only [mem_insert,mem_singleton,not_or] at miss
  induction i using Fin.cases with
  | zero =>
    have lt : (0 : Fin (T + 1)) < t := lt_of_le_of_ne (Fin.zero_le _) miss.1
    cases c <;> simp_all [Time.Detector.differences,rawDelta]
  | succ a =>
    have prev : a.castSucc ≠ t := fun eq => miss.2 (by rw [← eq,Fin.coeSucc_eq_succ])
    have same : a.castSucc < t ↔ a.succ < t := by
      have ne := mt Fin.ext miss.1
      change a.val + 1 ≠ t.val at ne
      change a.val < t.val ↔ a.val + 1 < t.val
      omega
    by_cases lt : a.succ < t <;>
      simp_all [Time.Detector.differences,rawDelta,F2.add_self]

theorem detector_weight (f : RowFault j) (later : Finset (OldZ m)) (t : Fin (T + 1)) :
    hammingNorm (Time.Detector.differences (rawDelta f later t)) ≤ 6 := by
  have h := card_le_card (detector_cover f later t)
  rw [card_product] at h
  have times : #({t,t + 1} : Finset _) ≤ 2 := (card_insert_le ..).trans (by simp)
  have rows : #(insert (.inl j) (F2.support (stable f))) ≤ 3 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (stable_weight f) 1)
  exact h.trans (Nat.mul_le_mul times rows)

end LatticeSurgery.Seam.CircuitNoise
