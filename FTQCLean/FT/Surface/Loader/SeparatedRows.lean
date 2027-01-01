/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Open
import Mathlib.Data.Nat.BitIndices
import FTQCLean.FT.Surface.Rolling.Decoder.Fit
import FTQCLean.FT.Surface.Initialization.Square

/-!
# Projection bounds and the minimum on separated rows
-/

section

/-!
## A numerical description of the actual tie rule

The counter keeps the first feasible minimum. Its word number
is the sum of fixed powers of two over occupied coordinates.
Consequently ties decompose over separated parts of a solve.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

open SurfaceComputation.Window.Search

variable {V J : Type} [Fintype V] (order : V ≃ Fin (Fintype.card V))

def rank (x : V → F2) : ℕ := ∑ v, if x v = 0 then 0 else 2 ^ (order v).val

theorem word_rank (k : ℕ) (hk : k < 2 ^ Fintype.card V) : rank order (word order k) = k := by
  let e : V ↪ ℕ := order.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let S := univ.filter fun v => k.testBit (order v).val
  have h : S.map e = k.bitIndices.toFinset := by
    ext j
    rw [List.mem_toFinset,Nat.mem_bitIndices,mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (mem_filter.mp hv).2
    intro hit
    have b : j < Fintype.card V := by
      have := Nat.ge_two_pow_of_testBit hit
      exact lt_of_not_ge fun a => (this.trans_lt hk).not_ge (Nat.pow_le_pow_right (by decide) a)
    refine ⟨order.symm ⟨j,b⟩,?_,?_⟩
    · simp [S,hit]
    simp [e]
  have mass : ∑ j ∈ k.bitIndices.toFinset, 2 ^ j = k := by
    rw [List.sum_toFinset _ Nat.bitIndices_nodup]
    exact Nat.sum_map_two_pow_bitIndices k
  rw [← h,sum_map] at mass
  refine Eq.trans ?_ mass
  unfold S
  rw [rank,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases t : k.testBit (order v).val <;> simp [word,t,e]

theorem injective : Function.Injective (rank order) := by
  intro a b eq
  obtain ⟨j,hj,rfl⟩ := covers order a
  obtain ⟨k,hk,rfl⟩ := covers order b
  rw [word_rank order j hj,word_rank order k hk] at eq
  rw [eq]

variable [Fintype J] (H : Matrix J V F2) (y : J → F2)

theorem first_rank {x : V → F2} (hx : H *ᵥ x = y)
    (h : hammingNorm x ≤ hammingNorm (solve H order y)) :
    rank order (solve H order y) ≤ rank order x := by
  obtain ⟨k,hk,rfl⟩ := covers order x
  obtain ⟨j,hj,e⟩ := Search.first H order y hk hx
    (fun _ eq => h.trans (Search.optimal H order y eq).2)
  rw [← e,word_rank _ _ (hj.trans_lt hk),word_rank _ _ hk]
  exact hj

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Exchanging pieces of two minimum corrections

If swapping coordinates preserves both right hand sides then
the counter must already have selected the same bits there.
Weight alone would leave this undecided. The numerical tie rule
preserves total rank as well as total weight.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

open SurfaceComputation.Window.Search

variable {V J : Type} [Fintype V] (order : V ≃ Fin (Fintype.card V))

def switch (p : V → Prop) [DecidablePred p] (x z : V → F2) (v : V) :=
  if p v then z v else x v

variable (p : V → Prop) [DecidablePred p]

theorem conserved (x z : V → F2) (c : V → F2 → ℕ) :
    (∑ v, c v (switch p x z v)) + (∑ v, c v (switch p z x v)) =
      (∑ v, c v (x v)) + (∑ v, c v (z v)) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by by_cases h : p v <;> simp [switch,h,add_comm]

variable [Fintype J] (H : Matrix J V F2)

theorem tied {a b : J → F2} {x z : V → F2}
    (hx : solve H order a = x) (hz : solve H order b = z)
    (u : H *ᵥ switch p x z = a) (v : H *ᵥ switch p z x = b) :
    switch p x z = x := by
  have h₁ := (optimal H order a u).2
  have h₂ := (optimal H order b v).2
  rw [hx] at h₁
  rw [hz] at h₂
  have hw : hammingNorm (switch p x z) + hammingNorm (switch p z x) =
      hammingNorm x + hammingNorm z := by
    simp only [hammingNorm, card_filter]
    exact conserved p x z (fun _ a => if a ≠ 0 then 1 else 0)
  have ax := first_rank order H a u (by rw [hx]; omega)
  have az := first_rank order H b v (by rw [hz]; omega)
  rw [hx] at ax
  rw [hz] at az
  have hr : rank order (switch p x z) + rank order (switch p z x) =
      rank order x + rank order z :=
    conserved p x z (fun t a => if a = 0 then 0 else 2 ^ (order t).val)
  exact injective order (by omega)

variable (row : J → Prop) [DecidablePred row] (bad : V → Prop)

omit [Fintype J] [DecidablePred row] in
theorem keeps {x z : V → F2} (hx : ∀ v, bad v → x v = 0)
    (hz : ∀ v, bad v → z v = 0) (h : ∀ j v, H j v ≠ 0 → ¬ bad v → (row j ↔ p v))
    (eq : ∀ j, row j → (H *ᵥ x) j = (H *ᵥ z) j) :
    H *ᵥ switch p x z = H *ᵥ x := by
  classical
  funext j
  have e : (H *ᵥ switch p x z) j = if row j then (H *ᵥ z) j else (H *ᵥ x) j := by
    by_cases r : row j
    · rw [ite_eq_left r]
      refine sum_congr rfl fun v _ => ?_
      by_cases t : H j v = 0
      · simp only [t,zero_mul]
      by_cases d : bad v
      · simp [switch,hx v d,hz v d]
      rw [switch,ite_eq_left ((h j v t d).mp r)]
    rw [ite_eq_right r]
    refine sum_congr rfl fun v _ => ?_
    by_cases t : H j v = 0
    · simp only [t,zero_mul]
    by_cases d : bad v
    · simp [switch,hx v d,hz v d]
    rw [switch,ite_eq_right (mt (h j v t d).mpr r)]
  rw [e]
  split
  · next h => exact (eq j h).symm
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Sending detector values to a smaller set of rows

Several rows may contribute to the same target. They add modulo
two. A family of replacement columns gives a feasible comparison
whenever the detector values are fixed by this sum.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq J]

def send (f : J → J) : (J → F2) →+ (J → F2) where
  toFun y := ∑ j, Pi.single (f j) (y j)
  map_zero' := by simp
  map_add' _ _ := by simp only [Pi.add_apply, Pi.single_add, sum_add_distrib]

theorem sent (f : J → J) (j : J) (a : F2) :
    send f (Pi.single j a) = Pi.single (f j) a := by
  change ∑ k, (Pi.single (f k) ((Pi.single j a : J → F2) k) : J → F2) = _
  rw [sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  simp

theorem fixed (f : J → J) (y : J → F2) (h : ∀ j, y j ≠ 0 → f j = j) :
    send f y = y := by
  have e (j : J) : (Pi.single (f j) (y j) : J → F2) = Pi.single j (y j) := by
    by_cases a : y j = 0
    · simp [a]
    rw [h j a]
  change ∑ j, (Pi.single (f j) (y j) : J → F2) = y
  funext j
  simp only [e, Finset.sum_apply, Pi.single_apply]
  simp

omit [Fintype J] [DecidableEq J] in
theorem columns (H : Matrix J V F2) (x : V → F2) :
    H *ᵥ x = ∑ v ∈ F2.support x, H.col v := by
  funext j
  simp only [F2.support, Finset.sum_apply,sum_filter, mulVec,dotProduct]
  refine sum_congr rfl fun v _ => ?_
  rcases F2.eq_zero_or_eq_one (x v) with t|t <;> simp [t]

theorem compare (H : Matrix J V F2) (x : V → F2) (f : J → J) (g : V → V → F2)
    (h : ∀ v, H *ᵥ g v = send f (H.col v)) :
    H *ᵥ (∑ v ∈ F2.support x, g v) = send f (H *ᵥ x) := by
  rw [Matrix.mulVec_sum, columns H x, map_sum]
  exact sum_congr rfl fun v _ => h v

omit [Fintype V] in
theorem triangle {A : Type} [Fintype A] (g : V → A → F2) (s : Finset V) :
    hammingNorm (∑ v ∈ s, g v) ≤ ∑ v ∈ s, hammingNorm (g v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## An averaged comparison excludes individual faults

For every column, compare the sum of the costs of all its
replacements with the cost of that column repeated once per map.
A strict saving for a column rules it out of every minimum.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq J]
variable {I : Type} [Fintype I] (H : Matrix J V F2)
    (x : V → F2) (f : I → J → J) (g : I → V → V → F2)

theorem exclude (optimal : ∀ a, H *ᵥ a = H *ᵥ x → hammingNorm x ≤ hammingNorm a)
    (holds : ∀ i j, (H *ᵥ x) j ≠ 0 → f i j = j)
    (maps : ∀ i v, H *ᵥ g i v = send (f i) (H.col v))
    (bound : ∀ v, ∑ i, hammingNorm (g i v) ≤ Fintype.card I)
    (v : V) (strict : ∑ i, hammingNorm (g i v) < Fintype.card I) : x v = 0 := by
  by_contra used
  have le (i : I) (_ : i ∈ univ) :
      hammingNorm x ≤ ∑ j ∈ F2.support x, hammingNorm (g i j) := by
    apply le_trans _ (triangle _ _)
    exact optimal _ ((compare H x (f i) (g i) (maps i)).trans (fixed _ _ (holds i)))
  have hi : ∑ j ∈ F2.support x, ∑ i, hammingNorm (g i j) <
      ∑ _ ∈ F2.support x, Fintype.card I :=
    sum_lt_sum (fun j _ => bound j) ⟨v,F2.mem_support.mpr used,strict⟩
  have lo := sum_le_sum le
  rw [sum_comm, sum_const, F2.card_support, smul_eq_mul] at hi
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at lo
  exact hi.not_ge lo

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Detector rows of a square patch in a single window

A spatial row is indexed by the first coordinate of a Z check.
Horizontal data edges and time edges each lie on one such row.
Only vertical data edges can link two distinct rows.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

abbrev band (m T : ℕ) := chart (HZ m m) T

abbrev V (m T i b : ℕ) := (band m T).Sites i b

abbrev J (m T i b : ℕ) := (band m T).Rows i b

def matrix (m T i b : ℕ) : Matrix (J m T i b) (V m T i b) F2 :=
  (band m T).mat i b

def line (j : J m T i b) := j.val.2.1

def side (v : V m T i b) : Option (Fin (m + 1)) :=
  match v.val with
  | .inl (_,.inl (r,_)) => some r
  | .inl (_,.inr _) => none
  | .inr (_,(r,_)) => some r

def change (r : Fin (m + 1)) (j : J m T i b) : J m T i b :=
  ⟨(j.val.1,r,j.val.2.2),j.property⟩

def move (f : Fin (m + 1) → Fin (m + 1)) (j : J m T i b) := change (f (line j)) j

theorem block (j : J m T i b) (v : V m T i b) (h : matrix m T i b j v ≠ 0)
    (hd : side v ≠ none) : side v = some (line j) := by
  rcases j with ⟨⟨l,r,c⟩,hj⟩
  rcases v with ⟨⟨u,(a|d)⟩|⟨u,s,q⟩,hv⟩
  · obtain ⟨s,q⟩ := a
    change some s = some r
    apply congrArg some
    by_contra e
    simp [matrix,Band.mat,Detector.dem,detMat, HZ,Ne.symm e] at h
  · exact (hd rfl).elim
  change some s = some r
  apply congrArg some
  by_contra e
  simp [matrix,Band.mat,Detector.dem,detMat,e] at h

theorem moves (f : Fin (m + 1) → Fin (m + 1)) (y : J m T i b → F2) (r : Fin (m + 1))
    (h : ∀ j, line j ≠ r → y j = 0) (j : J m T i b) :
    send (move f) y j = if line j = f r then y (change r j) else 0 := by
  change (∑ k, (Pi.single (move f k) (y k) : J m T i b → F2)) j = _
  rw [Finset.sum_apply, sum_eq_single (change r j)]
  · rw [Pi.single_apply]
    have eq : j = move f (change r j) ↔ line j = f r :=
      ⟨fun a => congrArg line a, fun a => Subtype.ext (Prod.ext rfl (Prod.ext a rfl))⟩
    simp [eq]
  · intro k _ ne
    by_cases e : line k = r
    · have s : j ≠ move f k := by
        intro a
        apply ne
        rw [a]
        exact Subtype.ext (Prod.ext rfl (Prod.ext e rfl))
      rw [Pi.single_eq_of_ne s]
    simp [h k e]
  simp

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Routing an endpoint to the open time boundary

A temporal string starts at one check and lasts only to the
end of the visible band. This works at the last noisy round,
since the terminal time has no detector constraint.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open HGP.OpenPatch (Qubit)

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

def rope (i b : ℕ) (t : Fin (T + 2)) (c : RZ m m) : Fault (Qubit m m) (RZ m m) T → F2
  | .inl _ => 0
  | .inr (u,a) => if t.val ≤ u.val ∧ u.val < i + b + 1 ∧ a = c then 1 else 0

def thread (i b : ℕ) (t : Fin (T + 2)) (c : RZ m m) (v : V m T i b) :=
  rope i b t c v.val

variable (t : Fin (T + 2)) (c : RZ m m)

theorem short (i b : ℕ) : hammingNorm (thread i b t c) ≤ b + 1 := by
  let s := F2.support (thread i b t c)
  have one : ∀ v ∈ s, ∃ j, v.val = Sum.inr (j,c) := by
    rintro ⟨⟨_,_⟩|⟨u,a⟩,hv⟩ h
    · simp [s,thread,rope] at h
    by_cases e : a = c
    · subst a
      exact ⟨u,rfl⟩
    simp [s,thread,rope,e] at h
  have f : s.card ≤ (Ico i (i + b + 1)).card := by
    refine card_le_card_of_injOn (fun v => Window.time v.val) ?_ ?_
    · exact fun v _ => mem_Ico.mpr v.property
    intro v hv w hw e
    obtain ⟨j,u⟩ := one v hv
    obtain ⟨k,a⟩ := one w hw
    change Window.time v.val = Window.time w.val at e
    rw [u,a] at e
    have h : j = k := Fin.ext e
    exact Subtype.ext (u.trans (by rw [h,a]))
  rw [Nat.card_Ico] at f
  exact f.trans (by omega)

theorem inserted (h : i ≤ t.val) (b : ℕ) :
    (band m T).fill i b 0 (thread i b t c) = rope i b t c := by
  funext v
  rw [Band.fill]
  split
  · rfl
  next no =>
    have zero : (band m T).past i 0 v = 0 := by simp [Band.past]
    rw [zero]
    rcases v with ⟨u,q⟩|⟨u,q⟩
    · rfl
    change ¬(i ≤ u.val ∧ u.val < i + b + 1) at no
    rw [rope, ite_eq_right (fun g => no ⟨h.trans g.1,g.2.1⟩)]

theorem dot_value (j : J m T i b) (h : i ≤ t.val) :
    (matrix m T i b *ᵥ thread i b t c) j =
      if j.val.1.val ≤ T ∧ j.val.1 = t ∧ j.val.2 = c then 1 else 0 := by
  have none : (band m T).carry i 0 = 0 := by
    have z : (band m T).past i 0 = 0 := by funext v; simp [Band.past]
    funext q
    rw [Band.carry,z,Matrix.mulVec_zero]
    rfl
  have a := (band m T).row_fill (i := i) (b := b) 0 (thread i b t c) j
  rw [inserted t c h, none] at a
  simp only [Pi.zero_apply,dite_eq_ite,ite_self,add_zero] at a
  rw [matrix, ← a]
  change ((Detector.dem (HZ m m) true T).H *ᵥ _) j.val = _
  rw [Detector.row,detect_record,detMat_mulVec]
  obtain ⟨⟨l,q⟩,hl⟩ := j
  change i ≤ l.val ∧ l.val < i + b + 1 at hl
  have d : data (rope i b t c) l = 0 := rfl
  simp only [Detector.use, true_or, and_true, d, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
  by_cases s : l.val ≤ T
  · rw [ite_eq_left s, flipE, dite_eq_left (show l.val < T + 1 by omega),flipP]
    by_cases z : l.val = 0
    · rw [dite_eq_left z]
      simp only [FrameDem.flip, rope,Pi.zero_apply,add_zero, Fin.ext_iff]
      by_cases e : q = c
      · simp only [e,and_true]
        split_ifs <;> first | rfl | omega
      simp [e]
    rw [dite_eq_right z]
    simp only [FrameDem.flip, rope,Fin.ext_iff]
    by_cases r : q = c
    · simp only [r,and_true]
      split_ifs <;> first | rfl | omega
    simp [r]
  simp [s]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## A finite family of projections fixing the selected rows

For spacing g, shift the partition by every offset below g,
round down, and cap at the last row. An adjacent pair can cross
a cut for at most one offset, including near the two boundaries.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

def gap (b : ℕ) := 2 * (b + 1) + 1

def active (b : ℕ) (r : Fin (m + 1)) := gap b ∣ r.val

def project (s : Fin (gap b)) (r : Fin (m + 1)) : Fin (m + 1) :=
  ⟨min m ((r.val + s.val) / gap b * gap b),Nat.lt_succ_of_le (min_le_left ..)⟩

theorem anchored (s : Fin (gap b)) {r : Fin (m + 1)} (h : active b r) : project s r = r := by
  have e : (r.val + s.val) / gap b * gap b = r.val := by
    obtain ⟨k,hk⟩ := h
    rw [hk,add_comm,Nat.add_mul_div_left _ _ (by unfold gap; omega),
      Nat.div_eq_of_lt s.isLt,zero_add,mul_comm]
  exact Fin.ext ((congrArg (min m) e).trans (min_eq_right (Nat.le_of_lt_succ r.isLt)))

theorem crossing (r : Fin m) (s : Fin (gap b))
    (h : project s r.castSucc ≠ project s r.succ) : gap b ∣ r.val + s.val + 1 := by
  by_contra no
  apply h
  apply Fin.ext
  simp only [project,Fin.val_castSucc,Fin.val_succ,add_right_comm r.val 1 s.val,
    Nat.succ_div,ite_eq_right no,add_zero]

theorem unique (r : Fin m) {s t : Fin (gap b)}
    (hs : project s r.castSucc ≠ project s r.succ)
    (ht : project t r.castSucc ≠ project t r.succ) : s = t := by
  have a := crossing r s hs
  have z := crossing r t ht
  apply Fin.ext
  have one := Nat.dvd_sub a z
  have two := Nat.dvd_sub z a
  rcases lt_trichotomy s.val t.val with lt|eq|gt
  · have := Nat.le_of_dvd (by omega) two
    omega
  · exact eq
  have := Nat.le_of_dvd (by omega) one
  omega

theorem fixed_rows {y : J m T i b → F2}
    (h : ∀ j, y j ≠ 0 → active b (line j))
    (s : Fin (gap b)) (j : J m T i b) (hj : y j ≠ 0) : move (project s) j = j := by
  rw [move, anchored s (h j hj)]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Endpoint accounting for vertical data columns

The two endpoints lie in adjacent rows at the same detector
time. Projecting the rows together annihilates the column.
At a separation use two readout strings, with total weight
at most twice the number of visible rounds.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

variable (t : Fin (T + 2)) (ht : i ≤ t.val ∧ t.val < i + b + 1)

def point (ht : i ≤ t.val ∧ t.val < i + b + 1) (c : RZ m m) : J m T i b → F2 :=
  if t.val ≤ T then Pi.single ⟨(t,c),ht⟩ 1 else 0

theorem outcome (c : RZ m m) (j : J m T i b) :
    point t ht c j = if j.val.1.val ≤ T ∧ j.val.1 = t ∧ j.val.2 = c then 1 else 0 := by
  have eq : j = (⟨(t,c),ht⟩ : J m T i b) ↔ j.val.1 = t ∧ j.val.2 = c :=
    ⟨fun e => by rw [e]; exact ⟨rfl,rfl⟩,fun e => Subtype.ext (Prod.ext e.1 e.2)⟩
  rw [point]
  split
  · next h =>
      simp only [Pi.single_apply,eq]
      by_cases e : j.val.1 = t
      · simp [e,h]
      simp [e]
  next no =>
    by_cases e : j.val.1 = t
    · simp [e,no]
    simp [e]

theorem leads (c : RZ m m) : matrix m T i b *ᵥ thread i b t c = point t ht c := by
  funext j
  rw [dot_value t c j ht.1, outcome]

theorem points (f : Fin (m + 1) → Fin (m + 1)) (r : Fin (m + 1)) (c : Fin m) :
    send (move f) (point t ht (r,c)) = point t ht (f r,c) := by
  by_cases h : t.val ≤ T
  · simp only [point,ite_eq_left h,sent]
    rfl
  simp [point,h]

def vertical (ht : i ≤ t.val ∧ t.val < i + b + 1) (r c : Fin m) : V m T i b :=
  ⟨.inl (t,.inr (r,c)),ht⟩

theorem ends (r c : Fin m) :
    (matrix m T i b).col (vertical t ht r c) =
      point t ht (r.castSucc,c) + point t ht (r.succ,c) := by
  funext j
  rw [Pi.add_apply,outcome,outcome]
  obtain ⟨⟨l,a,u⟩,hj⟩ := j
  simp only [matrix,Band.mat,col_apply,vertical,Detector.dem,
    Detector.use,true_or,and_true,detMat,HZ,hgpHZ_apply_inr,openRepCheck_apply,
    Prod.mk.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> first | rfl | omega

def route (i b : ℕ) (f : Fin (m + 1) → Fin (m + 1)) (r c : Fin m) : V m T i b → F2 :=
  thread i b t (f r.castSucc,c) + thread i b t (f r.succ,c)

theorem routed (f : Fin (m + 1) → Fin (m + 1)) (r c : Fin m) :
    matrix m T i b *ᵥ route t i b f r c =
      send (move f) ((matrix m T i b).col (vertical t ht r c)) := by
  rw [ends, map_add, points, points, route, mulVec_add, leads t ht, leads t ht]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Strict total saving on a vertical data fault

A fixed vertical column needs a nonzero replacement at
most once. The two strings fit within g minus one sites
in total. No assumptions on the other columns are used.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

variable (t : Fin (T + 2)) (r c : Fin m)

theorem free {s : Fin (gap b)} (eq : project s r.castSucc = project s r.succ) :
    route t i b (project s) r c = 0 := by
  funext v
  rw [route,eq,Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]

theorem saving (i b : ℕ) :
    ∑ s : Fin (gap b), hammingNorm (route t i b (project s) r c) < gap b := by
  by_cases h : ∃ s : Fin (gap b), project s r.castSucc ≠ project s r.succ
  · obtain ⟨s,hs⟩ := h
    rw [sum_eq_single_of_mem s (mem_univ _)]
    · have a := (hammingNorm_add_le (thread i b t (project s r.castSucc,c))
        (thread i b t (project s r.succ,c))).trans (Nat.add_le_add (short _ _ _ _) (short _ _ _ _))
      exact a.trans_lt (by unfold gap; omega)
    intro u _ hu
    have e : project u r.castSucc = project u r.succ :=
      Classical.byContradiction fun no => hu (unique r no hs)
    rw [free t r c e, hammingNorm_zero]
  push Not at h
  rw [sum_eq_zero (fun s _ => by rw [free t r c (h s),hammingNorm_zero])]
  unfold gap
  omega

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Transport along a row

Horizontal data columns and temporal readout columns have
a single-row support. For these two cases the projected
column is again a single column of the restricted matrix.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

variable (f : Fin (m + 1) → Fin (m + 1))

theorem on_row {v : V m T i b} {r : Fin (m + 1)} (e : side v = some r)
    (j : J m T i b) :
    send (move f) ((matrix m T i b).col v) j =
      if line j = f r then matrix m T i b (change r j) v else 0 := by
  apply moves
  intro k ne
  by_contra hit
  have eq := block k v hit (by rw [e]; simp)
  exact ne (Option.some.inj (eq.symm.trans e))

theorem slide {v : V m T i b} (h : side v ≠ none) :
    ∃ u, (matrix m T i b).col u = send (move f) ((matrix m T i b).col v) := by
  rcases v with ⟨⟨t,⟨r,q⟩|a⟩|⟨t,r,c⟩,hv⟩
  · refine ⟨⟨.inl (t,.inl (f r,q)),hv⟩,?_⟩
    funext j
    rw [on_row f (r := r) rfl]
    obtain ⟨⟨l,a,c⟩,hj⟩ := j
    simp only [matrix,Band.mat,col_apply,Detector.dem,detMat,HZ,hgpHZ_apply_inl,change,line]
    split_ifs <;> rfl
  · exact (h rfl).elim
  refine ⟨⟨.inr (t,f r,c),hv⟩,?_⟩
  funext j
  rw [on_row f (r := r) rfl]
  obtain ⟨⟨l,a,q⟩,hj⟩ := j
  simp only [matrix,Band.mat,col_apply,Detector.dem,detMat,change,line,Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Independent comparisons for every site of a band

A vertical data edge saves strictly on average. Each other
site has one replacement per projection at unit cost.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

def Replacement (v : V m T i b) (g : Fin (gap b) → V m T i b → F2) : Prop :=
  (∀ s, matrix m T i b *ᵥ g s = send (move (project s)) ((matrix m T i b).col v)) ∧
    (∑ s, hammingNorm (g s) ≤ gap b) ∧
    (side v = none → ∑ s, hammingNorm (g s) < gap b)

theorem replacement (v : V m T i b) : ∃ g, Replacement v g := by
  by_cases h : side v = none
  · rcases v with ⟨⟨t,_|⟨r,c⟩⟩|⟨t,q⟩,hv⟩
    · cases h
    · refine ⟨fun s => route t i b (project s) r c, ?_,(saving t r c i b).le,?_⟩
      · exact fun s => routed t hv (project s) r c
      exact fun _ => saving t r c i b
    cases h
  choose u hu using fun s : Fin (gap b) => slide (project s) h
  refine ⟨fun s => Pi.single (u s) 1,?_,?_,fun no => (h no).elim⟩
  · intro s
    rw [mulVec_single_one,hu]
  simp [hammingNorm_single _ one_ne_zero]

theorem separate (x : V m T i b → F2)
    (opt : ∀ a, matrix m T i b *ᵥ a = matrix m T i b *ᵥ x → hammingNorm x ≤ hammingNorm a)
    (rows : ∀ j, (matrix m T i b *ᵥ x) j ≠ 0 → active b (line j))
    (v : V m T i b) (hv : side v = none) : x v = 0 := by
  choose g hg using fun z : V m T i b => replacement z
  refine exclude _ x (fun s => move (project s)) (fun s z => g z s) opt
    (fixed_rows rows) (fun s z => (hg z).1 s) (fun z => ?_) v ?_
  · rw [Fintype.card_fin]
    exact (hg z).2.1
  rw [Fintype.card_fin]
  exact (hg v).2.2 hv

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end
