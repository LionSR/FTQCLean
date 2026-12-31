/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamTimeReadout
import FTQCLean.FT.Counting.Peierls

/-!
# Local difference detectors for the open ZZ surgery

At the first slice only the inherited checks have a known initial value.
Every later slice uses successive raw differences. There is no check after
the last noisy slice. Terminal patch flips are charged and have zero detector
and incoming-parity columns. Live bridge flips use the actual merged matrix.
-/

open Matrix Finset
open LatticeSurgery.Seam.Noise

namespace LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

abbrev Point (m T : ℕ) := Fin (T + 1) × SurfaceMergeZCheck m
abbrev Slot (m T : ℕ) := ((Fin (T + 1) × Data m) ⊕ Point m T) ⊕ Patches m

def pack (h : History m T) : Slot m T → F2 :=
  Sum.elim (Sum.elim (Function.uncurry h.data) (Function.uncurry h.flip)) h.terminal

def history (f : Slot m T → F2) : History m T :=
  ⟨fun i q => f (.inl (.inl (i,q))), fun i c => f (.inl (.inr (i,c))), fun q => f (.inr q)⟩

@[simp] theorem pack_history (f : Slot m T → F2) : pack (history f) = f := by
  funext x
  rcases x with (⟨i,q⟩|⟨i,c⟩)|q <;> rfl

@[simp] theorem history_pack (h : History m T) : history (pack h) = h := rfl

private theorem norm_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → F2) (g : β → F2) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm,card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

private theorem norm_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → β → F2) :
    hammingNorm (Function.uncurry f) = ∑ i, hammingNorm (f i) := by
  unfold hammingNorm
  rw [card_filter,Fintype.sum_prod_type]
  simp only [card_filter,Function.uncurry_apply_pair]
  rfl

theorem norm_pack (h : History m T) : hammingNorm (pack h) = h.cost := by
  unfold pack History.cost
  rw [norm_sum,norm_sum,norm_prod,norm_prod]

/-- The current report and data contributions to a raw difference. -/
def fresh (p : Point m T) : Slot m T → F2 :=
  Sum.elim (Sum.elim (fun q => if q.1 = p.1 then surfaceMergeHZ m p.2 q.2 else 0)
    (fun r => if r = p then 1 else 0)) (fun _ => 0)

/-- A read flip at the common endpoint of consecutive slices. -/
def report (p : Point m T) : Slot m T → F2 :=
  Sum.elim (Sum.elim (fun _ => 0) (fun r => if r = p then 1 else 0)) (fun _ => 0)

private theorem fresh_dot (i : Fin (T + 1)) (c : SurfaceMergeZCheck m) (h : History m T) :
    fresh (i,c) ⬝ᵥ pack h = ((surfaceMergeHZ m) *ᵥ h.data i) c + h.flip i c := by
  unfold fresh pack dotProduct
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero,ite_mul,one_mul,
    sum_ite_eq',mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp only [Function.uncurry_apply_pair,ite_true]
    rfl
  · intro j _ ne
    simp [ne]
  · simp

private theorem report_dot (p : Point m T) (h : History m T) :
    report p ⬝ᵥ pack h = h.flip p.1 p.2 := by
  unfold report dotProduct pack
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [ite_mul,Function.uncurry]

/-- First seam positions are identically zero. This rectangular indexing
also covers a single extraction slice. -/
def H (m T : ℕ) : Matrix (Point m T) (Slot m T) F2 :=
  fun p => Fin.cases (Sum.elim (fun j => fresh (0,.inl j)) (fun _ => 0))
    (fun i c => fresh (i.succ,c) + report (i.castSucc,c)) p.1 p.2

def differences (o : Tape m T) : Point m T → F2 := fun p =>
  Fin.cases (Sum.elim (fun j => o 0 (.inl j)) (fun _ => 0))
    (fun i c => o i.succ c + o i.castSucc c) p.1 p.2

/-- The detector check values are the seam readout check words (DKLP §5.2; Gottesman §17.3.3). -/
theorem expected_eq (s : Rows m) (v : DataBits m) (c : SurfaceMergeZCheck m) :
    expected s v c = Sum.elim (fun _ => 0) s c + (surfaceMergeHZ m *ᵥ v) c := by
  cases c with
  | inl j =>
    simp only [expected,Sum.elim_inl,zero_add]
    exact (Early.bulk_dot j v).symm
  | inr r => rfl

theorem differences_tape (h : History m T) (s : Rows m) :
    differences (tape h s) = H m T *ᵥ pack h := by
  funext ⟨i,c⟩
  induction i using Fin.cases with
  | zero =>
    cases c with
    | inl j =>
      change tape h s 0 (.inl j) = fresh (0,.inl j) ⬝ᵥ pack h
      simp [tape,accumulated_zero,expected_eq,fresh_dot]
    | inr r => simp [H,differences,mulVec]
  | succ i =>
    change tape h s i.succ c + tape h s i.castSucc c =
      (fresh (i.succ,c) + report (i.castSucc,c)) ⬝ᵥ pack h
    simp only [tape,Pi.add_apply,expected_eq,accumulated_succ,mulVec_add,add_dotProduct,
      fresh_dot,report_dot]
    abel_nf
    simp [two_smul,CharTwo.add_self_eq_zero]

/-- The first observed seam parity contains the latent parity and the current
first-slice data and report signature. -/
def L (m T : ℕ) : Matrix Unit (Slot m T) F2 := fun _ => ∑ r : Row m, fresh (0,.inr r)

theorem first_parity (h : History m T) (s : Rows m) :
    bit ((tape h s 0) ∘ Sum.inr) = bit s + (L m T *ᵥ pack h) () := by
  change (∑ r, tape h s 0 (.inr r)) = (∑ r, s r) + (∑ r : Row m, fresh (0,.inr r)) ⬝ᵥ pack h
  rw [sum_dotProduct,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  simp [tape,expected_eq,accumulated_zero,fresh_dot,add_assoc]

/-- Bridge data contribute to individual seam signs but cancel from the
first parity, by the actual open-patch seam product identity. -/
theorem logical_signature (h : History m T) :
    (L m T *ᵥ pack h) () = mask m ⬝ᵥ patch (h.data 0) + bit (h.flip 0 ∘ Sum.inr) := by
  change (∑ r : Row m, fresh (0,.inr r)) ⬝ᵥ pack h = _
  rw [sum_dotProduct]
  simp only [fresh_dot,sum_add_distrib]
  exact congrArg (· + bit (h.flip 0 ∘ Sum.inr)) (record_parity (h.data 0))

/-- A history fits the supplied raw tape for a unique initial seam word
exactly when its local detectors fit. In particular switching a null
component may require changing the latent seam word. -/
theorem fits_iff (h : History m T) (o : Tape m T) :
    tape h (seed h o) = o ↔ H m T *ᵥ pack h = differences o := by
  constructor
  · intro eq
    rw [← differences_tape h (seed h o),eq]
  · intro ok
    have eq := (differences_tape h (seed h o)).trans ok
    funext i
    induction i using Fin.induction with
    | zero =>
      funext c
      cases c with
      | inl j => exact congrFun eq (0,.inl j)
      | inr r =>
        simp [tape,accumulated_zero,expected,seed,Function.comp_def]
        abel_nf
        simp [two_smul,CharTwo.add_self_eq_zero]
    | succ i ih =>
      funext c
      have e := congrFun eq (i.succ,c)
      change tape h _ i.succ c + tape h _ i.castSucc c = o i.succ c + o i.castSucc c at e
      exact add_right_cancel (ih ▸ e)

def problem (m T : ℕ) : DistProblem (Point m T) Unit (Slot m T) := ⟨H m T,L m T⟩

private theorem norm_slice {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (i : α) (f : β → F2) :
    hammingNorm (fun p : α × β => if p.1 = i then f p.2 else 0) = hammingNorm f := by
  simp only [hammingNorm,card_filter,Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

private theorem norm_spike {α : Type*} [Fintype α] [DecidableEq α] (p : α) :
    hammingNorm (fun q : α => if q = p then (1 : F2) else 0) = 1 := by
  simp [hammingNorm,card_filter]

private theorem fresh_weight (p : Point m T) : hammingNorm (fresh p) ≤ 5 := by
  unfold fresh
  rw [norm_sum,norm_sum,norm_spike,norm_slice]
  have b := surfaceMerge_rowWeightLe_Z m p.2
  change hammingNorm ((surfaceMergeHZ m).row p.2) + 1 + hammingNorm (0 : Patches m → F2) ≤ 5
  rw [hammingNorm_zero]
  omega

private theorem report_weight (p : Point m T) : hammingNorm (report p) = 1 := by
  unfold report
  rw [norm_sum,norm_sum,norm_spike]
  change hammingNorm (0 : Fin (T + 1) × Data m → F2) + 1 + hammingNorm (0 : Patches m → F2) = 1
  simp

theorem row_weight (m T : ℕ) : (H m T).RowWeightLe 6 := by
  rintro ⟨i,c⟩
  induction i using Fin.cases with
  | zero =>
    cases c with
    | inl j => exact (fresh_weight (T := T) (0,.inl j)).trans (by decide)
    | inr r => exact (hammingNorm_zero.le.trans (by decide) : hammingNorm (0 : Slot m T → F2) ≤ 6)
  | succ i =>
    exact (hammingNorm_add_le _ _).trans
      ((Nat.add_le_add (fresh_weight (i.succ,c)) (report_weight (i.castSucc,c)).le))

private theorem support_bound {α : Type*} [Fintype α] (f : α → F2)
    (S : Finset α) (cover : ∀ x, f x ≠ 0 → x ∈ S) : hammingNorm f ≤ S.card :=
  Finset.card_le_card (fun x hx => cover x (F2.mem_support.mp hx))

/-- The first bridge increment is absorbed by the unobserved initial seam
word. A bridge increment at a later time uses the merged Z rows at that time. -/
theorem initial_bridge (b : Fin m) : (H m T).col (.inl (.inl (0,.inr b))) = 0 := by
  funext ⟨i,c⟩
  induction i using Fin.cases with
  | zero =>
    rcases c with (⟨r,j⟩|⟨r,j⟩)|r <;> rfl
  | succ i => simp [Matrix.col,H,fresh,report,Ne.symm (Fin.succ_ne_zero i)]

theorem terminal_column (q : Patches m) :
    (H m T).col (.inr q) = 0 ∧ (L m T).col (.inr q) = 0 := by
  constructor
  · funext ⟨i,c⟩
    induction i using Fin.cases with
    | zero => cases c <;> rfl
    | succ i => simp [Matrix.col,H,fresh,report]
  · funext u
    simp [Matrix.col,L,fresh]

/-- Data have at most two incident merged Z rows. A read flip reaches the
same and next slice only. The candidate successor may wrap in the finite
index type; it is used solely as a superset and creates no detector. -/
theorem col_weight (m T : ℕ) : (H m T).ColWeightLe 2 := by
  classical
  rintro ((⟨t,q⟩|⟨t,c⟩)|q)
  · let S := (F2.support ((surfaceMergeHZ m).col q)).image (fun j => (t,j))
    apply (support_bound _ S ?_).trans
      ((Finset.card_image_le).trans (surfaceMerge_colWeightLe_Z m q))
    rintro ⟨i,j⟩ hit
    suffices t = i ∧ surfaceMergeHZ m j q ≠ 0 by
      exact mem_image.mpr ⟨j,F2.mem_support.mpr this.2,by rw [this.1]⟩
    induction i using Fin.cases with
    | zero => cases j <;> simp_all [Matrix.col,H,fresh]
    | succ i => simpa [Matrix.col,H,fresh,report] using hit
  · apply (support_bound _ {(t,c),(t+1,c)} ?_).trans (card_insert_le .. |>.trans (by simp))
    rintro ⟨i,j⟩ hit
    induction i using Fin.cases with
    | zero =>
      cases j <;> simp_all [Matrix.col,H,fresh,Prod.mk.injEq]
    | succ i =>
      by_contra missing
      have now : (t,c) ≠ (i.succ,j) := fun e => missing (by simp [e])
      have prev : (t,c) ≠ (i.castSucc,j) := by
        rintro ⟨⟩
        exact missing (by simp [Fin.coeSucc_eq_succ])
      simp [Matrix.col,H,fresh,report,now,prev] at hit
  · simp [(terminal_column (T := T) q).1]

theorem degree_le [DecidableRel (problem m T).adjGraph.Adj] (v : Slot m T) :
    ((problem m T).adjGraph.neighborFinset v).card ≤ 10 :=
  (problem m T).degree_adjGraph_le (row_weight m T) (col_weight m T) v

end LatticeSurgery.Seam.Time.Detector
