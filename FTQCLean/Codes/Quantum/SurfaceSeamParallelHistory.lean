/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamParallelBranch

/-!
# Simultaneous faults in the physical bank

At each clock, multiply local Paulis after the matching and before the
next clock. Read-layer Paulis precede the destructive bra and the report
slot acts classically. The operator keeps all phases. Its nonzero basis
entries must follow the sum of the single-location bit displacements.
-/

open Finset Matrix QuantumCircuit
open LatticeSurgery.Seam.Noise (DataBits)

namespace LatticeSurgery.Seam.Parallel

variable {m T : ℕ}

abbrev Mark (m : ℕ) := (l : Slot m) × Label l

def clocks : List Clock :=
  [.inl ()] ++ ticks.map (fun d => Sum.inr (.inl d)) ++ [.inr (.inr false),.inr (.inr true)]

def enabled : Clock → List Tick
  | .inr (.inl d) => [d]
  | _ => []

def tailAt (c : Clock) : List Clock → Option (List Tick)
  | [] => none
  | k::ks => if k = c then some (ks.flatMap enabled) else tailAt c ks

private def offset : Clock → ℕ
  | .inl _ => 0
  | .inr (.inl d) => ticks.idxOf d + 1
  | .inr (.inr _) => ticks.length

private theorem offset_clock (l : Slot m) : offset (clock l) = cut l := by
  rcases l with w|⟨d,p⟩|w|r <;> rfl

private theorem timing : ∀ c : Clock, tailAt c clocks = some (ticks.drop (offset c)) := by decide

noncomputable def fly (ds : List Tick) (v : Bits m) : Bits m :=
  Sum.elim (v ∘ Sum.inl + delta ds (v ∘ Sum.inr)) (v ∘ Sum.inr)

private theorem fly_add (ds : List Tick) (v w : Bits m) : fly ds (v+w) = fly ds v + fly ds w := by
  funext u
  cases u with
  | inr => rfl
  | inl j =>
    change (v (.inl j) + w (.inl j)) + delta ds ((v ∘ Sum.inr) + (w ∘ Sum.inr)) j = _
    rw [delta_add]
    change _ = (v (.inl j) + delta ds _ j) + (w (.inl j) + delta ds _ j)
    simp only [Pi.add_apply]
    abel

private theorem fly_zero (ds : List Tick) : fly ds (0 : Bits m) = 0 := by
  have h := fly_add ds (0 : Bits m) 0
  simp only [add_zero] at h
  exact (add_left_cancel (show fly ds (0 : Bits m) + fly ds 0 = fly ds 0 + 0 by
    rw [← h,add_zero]))

private theorem fly_append (as bs : List Tick) (v : Bits m) :
    fly bs (fly as v) = fly (as ++ bs) v := by
  funext w
  cases w with
  | inr => rfl
  | inl j =>
    change (v (.inl j) + delta as (v ∘ Sum.inr) j) + delta bs (v ∘ Sum.inr) j = _
    simp [fly,delta,List.map_append,List.sum_append,add_assoc]

noncomputable def kick (ks : List Clock) (f : Mark m) : Bits m :=
  ((tailAt (clock f.1) ks).map (fun ds => fly ds (inserted f.1 f.2).x)).getD 0

noncomputable def atClock (k : Clock) (fs : List (Mark m)) : Pauli (Site m) :=
  (fs.map (fun f => if clock f.1 = k then inserted f.1 f.2 else 1)).reverse.prod

noncomputable def run (fs : List (Mark m)) : List Clock → Matrix (Bits m) (Bits m) ℂ
  | [] => 1
  | k::ks => run fs ks * (Pauli.toMatrix (atClock k fs) * gatesK (m := m) (enabled k))

def flips (fs : List (Mark m)) : Word m := (fs.map (fun f => reportFlip f.1 f.2)).sum
def dataSum (fs : List (Mark m)) : DataBits m := (fs.map (fun f => dataX f.1 f.2)).sum
def curSum (fs : List (Mark m)) : Word m := (fs.map (fun f => current f.1 f.2)).sum

noncomputable def measured (fs : List (Mark m)) (s : Word m) : Matrix (DataBits m) (DataBits m) ℂ :=
  capped (s + flips fs) (run fs clocks)

private theorem gate_entry (ds : List Tick) (v w : Bits m) :
    gatesK (m := m) ds w v = if w = fly ds v then 1 else 0 := by
  have eq : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext j; cases j <;> rfl
  have h := gates_apply ds w (v ∘ Sum.inl) (v ∘ Sum.inr)
  rw [eq] at h
  exact h

private theorem gate_append (as bs : List Tick) :
    gatesK (m := m) bs * gatesK as = gatesK (m := m) (as ++ bs) := by
  ext w v
  simp only [Matrix.mul_apply,gate_entry (m := m),mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true,fly_append]

private theorem absent_run (ks : List Clock) (fs : List (Mark m))
    (absent : ∀ k ∈ ks, ∀ f ∈ fs, clock f.1 ≠ k) :
    run fs ks = gatesK (m := m) (ks.flatMap enabled) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have idAt : atClock k fs = 1 := by
      have none : ∀ f ∈ fs, clock f.1 ≠ k := absent k (by simp)
      clear absent ih
      induction fs with
      | nil => rfl
      | cons f fs hf =>
        simpa only [atClock,List.map_cons,List.reverse_cons,List.prod_append,List.prod_cons,
          List.prod_nil,ite_eq_right (none f (by simp)),mul_one] using
          hf (fun g hg => none g (by simp [hg]))
    rw [run,idAt,map_one,Matrix.one_mul,ih (fun u hu => absent u (by simp [hu])),
      gate_append,List.flatMap_cons]

theorem measured_empty (s : Word m) : measured ([] : List (Mark m)) s = clean s := by
  rw [measured,absent_run clocks [] (by simp),show clocks.flatMap enabled = ticks by decide,
    clean_eq,serial_diag,capped_eq]
  ext y x
  change gatesK (m := m) ticks (Sum.elim (s + 0) y) (Sum.elim (0 : Word m) x) = _
  rw [gates_apply,delta_all,zero_add,add_zero,diagonal_apply]
  simp only [pack_inj]
  split_ifs <;> simp_all

private theorem missing {k : Clock} {ks : List Clock} (h : k ∉ ks) : tailAt k ks = none := by
  induction ks with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mem_cons,not_or] at h
    simp [tailAt,Ne.symm h.1,ih h.2]

private theorem kicks_cons (k : Clock) (ks : List Clock) (fresh : k ∉ ks) (fs : List (Mark m)) :
    fly (ks.flatMap enabled) (atClock k fs).x + (fs.map (kick ks)).sum =
      (fs.map (kick (k::ks))).sum := by
  induction fs with
  | nil => simp [atClock,GenPauli.one_x,fly_zero]
  | cons f fs ih =>
    have frame : atClock k (f::fs) =
        atClock k fs * (if clock f.1 = k then inserted f.1 f.2 else 1) := by
      simp [atClock]
    simp only [frame,List.map_cons,List.sum_cons,GenPauli.mul_x,fly_add]
    by_cases h : clock f.1 = k
    · simp only [ite_eq_left h]
      have quiet : kick ks f = 0 := by simp [kick,h,missing fresh]
      have here : kick (k::ks) f = fly (ks.flatMap enabled) (inserted f.1 f.2).x := by
        simp [kick,tailAt,h]
      rw [quiet,zero_add,here,← ih]
      abel
    · have eq : kick (k::ks) f = kick ks f := by simp [kick,tailAt,Ne.symm h]
      rw [ite_eq_right h,GenPauli.one_x,fly_zero,add_zero,eq,← ih]
      abel

/-- Nonzero entries of a product have a compatible pair of entries. -/
theorem exists_middle {A B C : Type} [Fintype B] {M : Matrix A B ℂ} {N : Matrix B C ℂ}
    {y : A} {x : C} (h : (M * N) y x ≠ 0) : ∃ z, M y z ≠ 0 ∧ N z x ≠ 0 := by
  classical
  by_contra! no
  apply h
  apply sum_eq_zero
  intro z _
  change M y z * N z x = 0
  by_cases hit : M y z = 0
  · rw [hit,zero_mul]
  · rw [no z hit,mul_zero]

private theorem flight (ds : List Tick) (y x : Bits m) (h : gatesK ds y x ≠ 0) : y = fly ds x := by
  have eq : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by funext w; cases w <;> rfl
  have v := gates_apply ds y (x ∘ Sum.inl) (x ∘ Sum.inr)
  rw [eq] at v
  by_contra miss
  exact h (v.trans (ite_eq_right miss))

private theorem follows (ks : List Clock) (unique : ks.Nodup) (fs : List (Mark m))
    (x y : Bits m) (hit : run fs ks y x ≠ 0) :
    y = fly (ks.flatMap enabled) x + (fs.map (kick ks)).sum := by
  induction ks generalizing x with
  | nil =>
    have eq : y = x := by
      by_contra miss
      exact hit (by simp [run,miss])
    rw [eq]
    have quiet : (fs.map (kick ([] : List Clock))).sum = (0 : Bits m) := by
      clear hit
      induction fs <;> simp_all [kick,tailAt]
    rw [quiet,add_zero]
    funext w
    cases w <;> simp [fly,delta]
  | cons k ks ih =>
    obtain ⟨u,hu,mid⟩ := exists_middle hit
    obtain ⟨v,hp,hv⟩ := exists_middle mid
    have basis := flight (enabled k) v x hv
    have flip : u = v + (atClock k fs).x := by
      by_contra miss
      exact hp (by simp [Pauli.toMatrix_apply,miss])
    rw [ih (List.nodup_cons.mp unique).2 _ hu,flip,basis,fly_add,fly_append,
      List.flatMap_cons,add_assoc,kicks_cons k ks (List.nodup_cons.mp unique).1]

theorem measured_support (fs : List (Mark m)) (s : Word m) (y x : DataBits m)
    (hit : measured fs s y x ≠ 0) :
    y = x + dataSum fs ∧ s = surfaceMergeHZ m *ᵥ x + curSum fs := by
  rw [measured,capped_eq,Matrix.submatrix_apply] at hit
  have act := follows clocks (by decide) fs _ _ hit
  have all : clocks.flatMap enabled = ticks := by decide
  have total (fs : List (Mark m)) :
      (fs.map (kick clocks)).sum =
        Sum.elim (curSum fs + flips fs) (dataSum fs) := by
    induction fs with
    | nil => funext w; cases w <;> rfl
    | cons f fs ih =>
      rw [List.map_cons,List.sum_cons,ih]
      simp only [kick,timing,offset_clock,Option.map_some,Option.getD_some]
      funext w
      cases w with
      | inr => rfl
      | inl j =>
        change ((inserted f.1 f.2).x (.inl j) + delta _ (dataX f.1 f.2) j) +
          (curSum fs j + flips fs j) = (current f.1 f.2 j + curSum fs j) +
            (reportFlip f.1 f.2 j + flips fs j)
        simp only [current,Pi.add_apply,Function.comp_apply]
        abel_nf
        simp [two_smul,F2.add_self]
  rw [all,total] at act
  have a := congrArg (fun v : Bits m => v ∘ Sum.inl) act
  have b := congrArg (fun v : Bits m => v ∘ Sum.inr) act
  refine ⟨b,?_⟩
  change s + flips fs = (0 + delta ticks x) + (curSum fs + flips fs) at a
  rw [zero_add,delta_all,← add_assoc] at a
  exact add_right_cancel a

end LatticeSurgery.Seam.Parallel
