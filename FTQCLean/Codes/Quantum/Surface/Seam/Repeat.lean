/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.MeasurementDistance

/-!
# Repeated readout of the open ZZ seam with report flips

After the first extraction the bridges are live. Each repetition prepares
only fresh |0⟩ check targets and rereads the same checks. The fault model
in this module allows flips of reported check bits only, including a
terminal X immediately before a target's Z read. All data and the final
bridge readout and feedback are ideal.
-/

open Finset Matrix ManyBody QuantumCircuit
open LatticeSurgery.Seam.Split (frame)

namespace LatticeSurgery.Seam.Noise

variable {m T : ℕ}

private def freshSite : (w : Wire m) → KrausFamily (OutSystem m w) F2
  | .inl _ => .single fun b _ => if b=0 then 1 else 0
  | .inr _ => .single (1 : Matrix F2 F2 ℂ)

def fresh (m : ℕ) : Layer (geometry m) KrausGate (OutSystem m) (System m) := .ofOnsite freshSite

private def freshIndex (m : ℕ) : (fresh m).Index :=
  ⟨fun c => False.elim (notMem_empty _ c.property),fun w => by rcases w with ⟨r|q,h⟩ <;> exact ()⟩

noncomputable abbrev freshK (m : ℕ) : Matrix (Bits m) (DataBits m) ℂ :=
  ((fresh m).kraus KrausGate.ev (freshIndex m)).submatrix id output

private theorem fresh_apply (u : Bits m) (x : DataBits m) :
    freshK m u x = if u = Sum.elim (0 : Rows m) x then 1 else 0 := by
  rw [freshK,Matrix.submatrix_apply]
  erw [Layer.kraus_ofOnsite (Γ := geometry m) (G := KrausGate) KrausGate.ev freshSite,
    piKronecker_apply,Fintype.prod_sum_type]
  change (∏ r, if u (.inl r) = 0 then (1 : ℂ) else 0) *
    (∏ q, (1 : Matrix F2 F2 ℂ) (u (.inr q)) (x q)) = _
  have h : (∀ r, u (.inl r) = 0) ∧ (∀ q, u (.inr q) = x q) ↔ u = Sum.elim (0 : Rows m) x := by
    constructor
    · rintro ⟨a,b⟩
      funext w
      cases w <;> solve | apply a | apply b
    · rintro rfl
      exact ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [Matrix.one_apply,Fintype.prod_boole,← h]
  split_ifs <;> simp_all

private def allGates (m : ℕ) : (interactions m).Index :=
  ⟨layerIndex .left,layerIndex .right,layerIndex .upper,layerIndex .lower,()⟩

/-- QICLean Kraus product for a new read on the same merged data. Only
the targets are reset. The bridge register is passed through. -/
noncomputable def reread (s : Rows m) :=
  (readK s * (interactions m).kraus KrausGate.ev (allGates m)) * freshK m

theorem reread_eq (s : Rows m) :
    reread s = diagonal (fun x => if syndrome x = s then (1 : ℂ) else 0) := by
  ext y x
  rw [reread,Matrix.mul_apply]
  simp only [fresh_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [Matrix.mul_apply]
  calc
    _ = ∑ w : Bits m, readK s y w * (if w = Sum.elim (0 + syndrome x) x then 1 else 0) :=
      sum_congr rfl fun w _ => congrArg (readK s y w * ·) (interactions_kraus (allGates m) 0 x w)
    _ = _ := by
      simp only [zero_add,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
      erw [readK_apply s _ y x,diagonal_apply]
      split_ifs <;> simp_all

theorem reread_ideal (r s : Rows m) : reread r * ideal s = if r=s then ideal s else 0 := by
  rw [reread_eq]
  ext y x
  rw [diagonal_mul]
  simp only [ideal,branch_apply,ideal_record]
  by_cases hr : syndrome y = r <;> by_cases hs : syndrome y = s <;> by_cases eq : r=s <;>
    simp_all [branch_apply,ideal_record]

/-- Ordered unnormalized branch on the merged data, before the final split. -/
noncomputable def rereads (rs : List (Rows m)) (A : Matrix (DataBits m) (Patches m → F2) ℂ) :=
  rs.foldl (fun B r => reread r * B) A

private theorem rereads_zero (rs : List (Rows m)) : rereads rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa [rereads] using ih

theorem rereads_ideal (rs : List (Rows m)) (s : Rows m) :
    rereads rs (ideal s) = if ∀ r ∈ rs, r=s then ideal s else 0 := by
  classical
  induction rs with
  | nil => simp [rereads]
  | cons r rs ih =>
    change rereads rs (reread r * ideal s) = _
    rw [reread_ideal]
    by_cases h : r=s <;> simp [h,ih,rereads_zero]

/-- Reported words for fixed true seam word s and rowwise flip masks e. -/
def reports (e : Fin (T + 1) → Rows m) (s : Rows m) (i : Fin (T + 1)) := s + e i

def vote (obs : Fin (T + 1) → Rows m) (r : Row m) : F2 :=
  if T + 1 < 2 * (univ.filter (fun i => obs i r = 1)).card then 1 else 0

/-- Strictly fewer than half the reports flipped in every row. Rows may
fail in different rounds and no stochastic independence is assumed. -/
def GoodReads (e : Fin (T + 1) → Rows m) : Prop :=
  ∀ r, 2 * (univ.filter (fun i => e i r = 1)).card < T + 1

theorem vote_reports (e : Fin (T + 1) → Rows m) (s : Rows m) (clean : GoodReads e) :
    vote (reports e s) = s := by
  funext r
  have bound := clean r
  rcases F2.eq_zero_or_eq_one (s r) with h|h
  · simp only [vote,reports,Pi.add_apply,h,zero_add]
    exact ite_eq_right (by omega)
  · have bit (i : Fin (T + 1)) : 1 + e i r = 1 ↔ ¬ e i r = 1 := by
      rcases F2.eq_zero_or_eq_one (e i r) with k|k <;> rw [k] <;> decide
    have count := (univ : Finset (Fin (T + 1))).card_filter_add_card_filter_not (fun i => e i r = 1)
    simp only [card_univ,Fintype.card_fin] at count
    simp only [vote,reports,Pi.add_apply,h,bit]
    exact ite_eq_left (by omega)

noncomputable def repeated (e obs : Fin (T + 1) → Rows m) (t : Fin m → F2) :=
  Pauli.toMatrix (frame t) * (bridgeRead t *
    rereads (List.ofFn fun i : Fin T => obs i.succ + e i.succ) (ideal (obs 0 + e 0)))

/-- Exhaustive fixed-record equality. Incompatible parity histories have
zero branch matrix even before choosing or normalizing an input state. -/
theorem repeated_eq (e obs : Fin (T + 1) → Rows m) (t : Fin m → F2) :
    repeated e obs t = if obs = reports e (obs 0 + e 0) then
      Split.scalar (obs 0 + e 0) t • Split.parityProj m (∑ r, (obs 0 + e 0) r) else 0 := by
  classical
  let s := obs 0 + e 0
  have eq : (∀ i : Fin T, obs i.succ + e i.succ = s) ↔ obs = reports e s := by
    constructor
    · intro h
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (show obs 0 = (obs 0 + e 0) + e 0 by rw [add_assoc,F2.vec_add_self,add_zero])
      · change obs j.succ = s + e j.succ
        rw [← h j,add_assoc,F2.vec_add_self,add_zero]
    · rintro h i
      rw [congrFun h i.succ]
      simp [reports,add_assoc,F2.vec_add_self]
  rw [repeated,rereads_ideal]
  simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  change Pauli.toMatrix (frame t) * (bridgeRead t * (if _ then ideal s else 0)) = _
  by_cases h : obs = reports e s
  · rw [ite_eq_left (eq.mpr h),ite_eq_left h,Split.raw_branch,ideal_record]
    have wt : Split.word ((Split.wordEquiv m).symm t) = t := (Split.wordEquiv m).apply_symm_apply t
    rw [wt,Matrix.mul_smul,← Matrix.mul_assoc,← map_mul]
    rw [frame_self,map_one,Matrix.one_mul]
  · rw [ite_eq_right (mt eq.mp h),ite_eq_right h,Matrix.mul_zero,Matrix.mul_zero]

private theorem recover_first (e : Fin (T + 1) → Rows m) (s : Rows m) :
    reports e s 0 + e 0 = s := by simp [reports,add_assoc,F2.vec_add_self]

theorem repeated_reports (e : Fin (T + 1) → Rows m) (s : Rows m) (t : Fin m → F2) :
    repeated e (reports e s) t = Split.scalar s t • Split.parityProj m (∑ r, s r) := by
  rw [repeated_eq,recover_first,ite_eq_left rfl]

abbrev Transcript (m T : ℕ) := (Fin (T + 1) → Rows m) × (Fin m → F2)

private noncomputable def transcript (e : Fin (T + 1) → Rows m) (j : (Split.protocol m).Index) :
    Transcript m T := (reports e (Split.seamBits j),Split.bridgeBits j)

private theorem injective_transcript (e : Fin (T + 1) → Rows m) :
    Function.Injective (transcript e) := by
  intro j k h
  apply (Split.recordsEquiv m).injective
  apply Prod.ext
  · have eq := congrArg (fun v : Transcript m T => v.1 0 + e 0) h
    exact (recover_first e _).symm.trans (eq.trans (recover_first e _))
  · exact congrArg (fun z : Transcript m T => z.2) h

open scoped Kronecker in
/-- For a fixed adversarial report-flip pattern within the per-row voting
radius, summing over all observed transcripts at the decoded parity gives
the ideal Lüders instrument, including an arbitrary finite reference. -/
theorem voted_channel {R : Type} [Fintype R] [DecidableEq R] (e : Fin (T + 1) → Rows m)
    (clean : GoodReads e) (b : F2)
    (ρ : Matrix ((Patches m → F2) × R) ((Patches m → F2) × R) ℂ) :
    let mass := fun (A : Matrix (Patches m → F2) (Patches m → F2) ℂ) =>
      (A ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ
    (∑ v : Transcript m T with ∑ r, vote v.1 r = b, mass (repeated e v.1 v.2)) =
      mass (Split.parityProj m b) := by
  classical
  intro mass
  let J := univ.filter fun j : (Split.protocol m).Index => ∑ r, Split.seamBits j r = b
  let V := univ.filter fun v : Transcript m T => ∑ r, vote v.1 r = b
  have subset : J.image (transcript e) ⊆ V := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(congrArg (fun s : Rows m => ∑ r, s r)
      (vote_reports e (Split.seamBits j) clean)).trans (mem_filter.mp hj).2⟩
  have outside (v : Transcript m T) (hv : v ∈ V) (miss : v ∉ J.image (transcript e)) :
      mass (repeated e v.1 v.2) = 0 := by
    rw [repeated_eq]
    split
    · rename_i h
      exfalso
      let s := v.1 0 + e 0
      let j := (Split.recordsEquiv m).symm (s,v.2)
      have eq := (Split.recordsEquiv m).apply_symm_apply (s,v.2)
      have hs : Split.seamBits j = s := congrArg Prod.fst eq
      have ht : Split.bridgeBits j = v.2 := congrArg (fun z : Rows m × (Fin m → F2) => z.2) eq
      apply miss
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · have hb := (mem_filter.mp hv).2
        change (∑ r, vote v.1 r) = b at hb
        rw [h,vote_reports e _ clean] at hb
        rwa [hs]
      · exact Prod.ext ((congrArg (reports e) hs).trans h.symm) ht
    · simp [mass]
  change (∑ v ∈ V, mass (repeated e v.1 v.2)) = _
  rw [← sum_subset subset outside,sum_image (injective_transcript e).injOn]
  calc
    _ = ∑ j ∈ J, mass (Split.protocolBranch j) := by
      apply sum_congr rfl
      intro j _
      change mass (repeated e (reports e (Split.seamBits j)) (Split.bridgeBits j)) = _
      rw [repeated_reports,Split.protocol_branch]
    _ = _ := Split.parity_channel b ρ

end LatticeSurgery.Seam.Noise
