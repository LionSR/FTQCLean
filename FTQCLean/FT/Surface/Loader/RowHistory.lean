/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.SeparatedRows
import FTQCLean.FT.Surface.Rolling.Decoder.Bound
import FTQCLean.FT.Surface.Rolling.Lookahead.Course
import FTQCLean.FT.Surface.Loader.Stationary

/-!
# Row independence through all rolling commits
-/

section

/-!
## The actual solve at a cut

Identify the committed column with the solve of its actual
band equation. No sparse-history hypothesis is needed for
feasibility in the open-boundary preparation problem.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

abbrev Tape (m T : ℕ) := Fin (T + 1) → RZ m m → F2

abbrev Edge (m T : ℕ) := Fault (Qubit m m) (RZ m m) T

noncomputable abbrev committed (b : ℕ) (u : Tape m T) := emitted (HZ m m) u b

noncomputable def target (i b : ℕ) (u : Tape m T) :=
  (band m T).rhs i b (committed b u) (Detector.changes true u)

noncomputable def fit (i b : ℕ) (u : Tape m T) :=
  Search.solve (matrix m T i b) (Fintype.equivFin _) (target i b u)

theorem valid (i b : ℕ) (u : Tape m T) :
    matrix m T i b *ᵥ fit i b u = target i b u := by
  have a := look_tracks (HZ m m) u b i (on_tape _ _ _ _)
  have h := (tracks_iff _ _ _ _).mp a
  have past : (band m T).Agrees i (committed b u) (look (HZ m m) u b i) :=
    fun v hv => cut _ _ _ _ v (Nat.lt_succ_of_lt hv)
  have e := (band m T).project past h
  exact (Search.optimal (matrix m T i b) (Fintype.equivFin _) (target i b u) e).1

theorem chosen (u : Tape m T) (v : V m T i b) (hv : Window.time v.val = i) :
    committed b u v.val = fit i b u v := by
  refine (cut (HZ m m) u b i v.val (show Window.time v.val < i + 1 by omega)).trans ?_
  rw [look,Band.candidate,Band.fill,dite_eq_left v.property]
  rfl

def Aligned (b : ℕ) (y : J m T i b → F2) := ∀ j, ¬active b (line j) → y j = 0

theorem parallel (u : Tape m T) (h : Aligned b (target i b u)) :
    ∀ v, side v = none → fit i b u v = 0 := by
  apply separate
  · intro a ha
    rw [valid] at ha
    exact (Search.optimal _ (Fintype.equivFin _) _ ha).2
  rw [valid]
  exact fun j ne => Classical.byContradiction fun no => ne (h j no)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## One minimum correction per occupied row

Two solves with equal data on a row agree on every bit there,
provided their right hand sides only use selected rows.
The comparison with the all-zero solve disposes of all
unoccupied rows, including those between selected rows.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

variable (r : Fin (m + 1))

theorem exchange {x z : V m T i b → F2}
    (hx : ∀ v, side v = none → x v = 0) (hz : ∀ v, side v = none → z v = 0)
    (h : ∀ j, line j = r → (matrix m T i b *ᵥ x) j = (matrix m T i b *ᵥ z) j) :
    matrix m T i b *ᵥ switch (fun v => side v = some r) x z = matrix m T i b *ᵥ x := by
  refine keeps _ _ (fun j => line j = r) _ hx hz ?_ h
  intro j v hv hne
  rw [block j v hv hne,Option.some.injEq]

theorem local_fit {u : Tape m T} (hu : Aligned b (target i b u))
    {z : V m T i b → F2} (hz : ∀ v, side v = none → z v = 0)
    (solve : Search.solve (matrix m T i b) (Fintype.equivFin _) (matrix m T i b *ᵥ z) = z)
    (h : ∀ j, line j = r → target i b u j = (matrix m T i b *ᵥ z) j)
    {v : V m T i b} (hv : side v = some r) : fit i b u v = z v := by
  have a := parallel u hu
  have e : ∀ j, line j = r → (matrix m T i b *ᵥ fit i b u) j = (matrix m T i b *ᵥ z) j := by
    rw [valid]
    exact h
  have q := tied (Fintype.equivFin _) (fun v => side v = some r) (matrix m T i b)
    (a := target i b u) (x := fit i b u) rfl solve
    ((exchange r a hz e).trans (valid i b u))
    (exchange r hz a fun j hj => (e j hj).symm)
  exact (congrFun q v).symm.trans (ite_eq_left hv)

theorem agree {u w : Tape m T} (hu : Aligned b (target i b u)) (hw : Aligned b (target i b w))
    (h : ∀ j, line j = r → target i b u j = target i b w j)
    {v : V m T i b} (hv : side v = some r) : fit i b u v = fit i b w v := by
  apply local_fit r hu (parallel w hw) _ _ hv
  · rw [valid]
    rfl
  rw [valid]
  exact h

theorem blank {u : Tape m T} (hu : Aligned b (target i b u)) (h : ¬active b r)
    {v : V m T i b} (hv : side v = some r) : fit i b u v = 0 := by
  have z : Search.solve (matrix m T i b) (Fintype.equivFin _) (matrix m T i b *ᵥ 0) = 0 :=
    hammingNorm_eq_zero.mp (Nat.eq_zero_of_le_zero ((Search.optimal _ _ _ rfl).2.trans_eq
      hammingNorm_zero))
  refine local_fit r hu (z := 0) (fun _ _ => rfl) z ?_ hv
  intro j hj
  rw [mulVec_zero,Pi.zero_apply]
  exact hu j (hj ▸ h)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## The temporal boundary on a selected row

The carry term comes from exactly the preceding committed
report flip on the same row. It survives a cut. No proof below
resets the temporal boundary or supplies the true syndrome.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}

variable {u w : Tape m T}

def Silent (u : Tape m T) (r : Fin (m + 1)) := ∀ t c, u t (r,c) = 0

def Spaced (b : ℕ) (u : Tape m T) := ∀ r, ¬active b r → Silent u r

def Match (u w : Tape m T) (r : Fin (m + 1)) := ∀ t c, u t (r,c) = w t (r,c)

theorem raw_eq (r : Fin (m + 1)) (h : Match u w r) (l : Fin (T + 2)) (c : Fin m) :
    Detector.changes true u (l,r,c) = Detector.changes true w (l,r,c) := by
  have e (t : Fin (T + 2)) : Detector.pad u t (r,c) = Detector.pad w t (r,c) := by
    rw [Detector.pad,Detector.pad]
    split
    · exact h _ _
    rfl
  simp only [Detector.changes,detect,e]

theorem raw_zero (r : Fin (m + 1)) (h : Silent u r) (l : Fin (T + 2)) (c : Fin m) :
    Detector.changes true u (l,r,c) = 0 := by
  have e (t : Fin (T + 2)) : Detector.pad u t (r,c) = 0 := by
    rw [Detector.pad]
    split
    · exact h _ _
    rfl
  simp [Detector.changes,detect,e]

theorem boundary (u : Tape m T) (j : J m T i b) :
    target i b u j = Detector.changes true u j.val +
      if j.val.1.val = i then
        (if Detector.use true j.val.1 then flipP (committed b u) j.val.1 j.val.2 else 0)
      else 0 := by
  obtain ⟨⟨l,c⟩,hj⟩ := j
  by_cases h : l.val = i
  · subst i
    rw [target,Band.rhs,Band.residual,
      dite_eq_left (show (band m T).row (l,c) = l.val from rfl),ite_eq_left (Eq.refl l.val)]
    exact congrArg (_ + ·) (Detector.cuts (HZ m m) true (committed b u) l c)
  rw [target,Band.rhs,Band.residual,
    dite_eq_right (show (band m T).row (l,c) ≠ i from h),ite_eq_right h]

theorem read (b : ℕ) (u : Tape m T) (t : Fin (T + 1)) (r : Fin (m + 1)) (c : Fin m) :
    FrameDem.flip (committed b u) t (r,c) =
      fit t.val b u ⟨.inr (t,r,c),le_rfl,Nat.lt_succ_of_le (Nat.le_add_right ..)⟩ :=
  chosen (i := t.val) (b := b) u ⟨.inr (t,r,c),le_rfl,
    Nat.lt_succ_of_le (Nat.le_add_right ..)⟩ rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Every preparation cut respects the row separation

Induct through the actual history of the committed readout
flips. No constraint is put on the number or positions of
reports within any selected row.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}
variable {u w : Tape m T}

theorem aligned (h : Spaced b u) (i : ℕ) : Aligned b (target i b u) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rintro ⟨⟨l,r,c⟩,hj⟩ hr
    rw [boundary]
    change ¬active b r at hr
    simp only [raw_zero r (h r hr), zero_add]
    by_cases eq : l.val = i
    · rw [ite_eq_left eq]
      split
      · rw [flipP]
        split
        · rfl
        rw [read]
        exact blank r (ih _ (by simp; omega)) hr rfl
      rfl
    rw [ite_eq_right eq]

theorem agreement (hu : Spaced b u) (hw : Spaced b w) (r : Fin (m + 1))
    (h : Match u w r) (i : ℕ) :
    ∀ j, line j = r → target i b u j = target i b w j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rintro ⟨⟨l,s,c⟩,hj⟩ he
    change s = r at he
    subst s
    rw [boundary,boundary]
    simp only [raw_eq r h]
    by_cases eq : l.val = i
    · rw [ite_eq_left eq,ite_eq_left eq]
      split
      · rw [flipP,flipP]
        split
        · rfl
        rw [read,read]
        exact congrArg (_ + ·) (agree r (aligned hu _) (aligned hw _)
          (ih _ (by simp; omega)) rfl)
      rfl
    rw [ite_eq_right eq,ite_eq_right eq]

theorem independent (hu : Spaced b u) (hw : Spaced b w) (r : Fin (m + 1))
    (h : Match u w r) (c : Fin (m + 1)) (t : Fin (T + 2)) :
    data (committed b u) t (.inl (r,c)) = data (committed b w) t (.inl (r,c)) := by
  let v : V m T t.val b := ⟨.inl (t,.inl (r,c)),le_rfl,Nat.lt_succ_of_le (Nat.le_add_right ..)⟩
  exact (chosen u v rfl).trans ((agree r (aligned hu _) (aligned hw _) (agreement hu hw r h _)
    (v := v) rfl).trans (chosen w v rfl).symm)

theorem vertical_zero (hu : Spaced b u) (r c : Fin m) (t : Fin (T + 2)) :
    data (committed b u) t (.inr (r,c)) = 0 := by
  let v : V m T t.val b := ⟨.inl (t,.inr (r,c)),le_rfl,Nat.lt_succ_of_le (Nat.le_add_right ..)⟩
  exact (chosen u v rfl).trans (parallel u (aligned hu _) v rfl)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Horizontal strings on an arbitrary row

A complete row has the same syndrome and logical action as
the standard row. A partial row has a single movable endpoint.
Reindex only the horizontal coordinates to count support.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open HGP.OpenPatch (Qubit)

open SurfaceComputation.Window FrameDem

variable {m b n a : ℕ} (r : Fin (m + 1))

def left (a : ℕ) : Qubit m m → F2 :=
  Sum.elim (fun q => if q.1 = r ∧ q.2.val < a then 1 else 0) 0

def total : Qubit m m → F2 := Sum.elim (fun q => if q.1 = r then 1 else 0) 0

def right (a : ℕ) := total r + left r a

def shift : Equiv.Perm (Qubit m m) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.swap r 0) (Equiv.refl _)) (Equiv.refl _)

theorem move_left (a : ℕ) (q : Qubit m m) : Row.left m a (shift r q) = left r a q := by
  rcases q with ⟨s,i⟩|q
  · simp [Row.left,left,shift,Fin.val_eq_zero_iff,Equiv.swap_apply_eq_iff]
  rfl

theorem move_total (q : Qubit m m) : xL m m (shift r q) = total r q := by
  rcases q with ⟨s,i⟩|q
  · simp [xL,total,shift,Fin.val_eq_zero_iff,Equiv.swap_apply_eq_iff]
  rfl

theorem size (a : ℕ) (ha : a ≤ m + 1) :
    hammingNorm (left r a) = a ∧ hammingNorm (right r a) = m + 1 - a := by
  have e (x y : Qubit m m → F2) (h : ∀ q, y (shift r q) = x q) :
      hammingNorm x = hammingNorm y := by
    simp only [hammingNorm, card_filter]
    apply Fintype.sum_equiv (shift r)
    intro q
    rw [h]
  rw [e _ _ (move_left r a), e (right r a) (Row.right m a) (by
    intro q
    rw [Row.right,right,Pi.add_apply,Pi.add_apply,move_total,move_left])]
  exact Row.lengths a ha

theorem cycle : HZ m m *ᵥ total r = 0 := by
  funext ⟨s,c⟩
  rw [HZ_mulVec_inl _ (fun _ => rfl),openRepCheck_mulVec_apply]
  simp only [total,Sum.elim_inl,CharTwo.add_self_eq_zero,Pi.zero_apply]

theorem odd : zL m m ⬝ᵥ total r = 1 := by
  rw [dotProduct_comm, ← xL_zL m m]
  apply Fintype.sum_equiv (shift r)
  intro q
  rw [move_total]
  rcases q with ⟨s,c⟩|q <;> rfl

theorem logical : (square m).x.state true (total r) = (square m).x.state true (xL m m) := by
  change (HZ m m *ᵥ total r, zL m m ⬝ᵥ total r) =
    (HZ m m *ᵥ xL m m,zL m m ⬝ᵥ xL m m)
  rw [cycle, HZ_xL,odd,dotProduct_comm, xL_zL]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## The interior of a translated horizontal string

Use the patch distance against both choices of spatial
boundary. The estimate includes vertical competitors on all
rows of the full patch.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

variable {m b n a : ℕ} (r : Fin (m + 1))

theorem endpoint (j : Fin m) :
    HZ m m *ᵥ left r (j.val + 1) = Pi.single (r,j) 1 := by
  funext ⟨s,c⟩
  rw [HZ_mulVec_inl _ (fun _ => rfl),openRepCheck_mulVec_apply]
  simp only [left, Sum.elim_inl, Fin.val_castSucc, Fin.val_succ, Pi.single_apply,
    Prod.mk.injEq, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem singleton (lo : 0 < a) (hi : a < m + 1) :
    HZ m m *ᵥ left r a = Pi.single (r,⟨a - 1, by omega⟩) 1 := by
  have e := endpoint r ⟨a - 1,by omega⟩
  rwa [show (⟨a - 1,by omega⟩ : Fin m).val + 1 = a by simp; omega] at e

theorem step (i : Fin (m + 1)) :
    left r i.val + left r (i.val + 1) = Pi.single (.inl (r,i)) 1 := by
  funext q
  rcases q with ⟨a,t⟩|v
  · simp only [Pi.add_apply,left,Sum.elim_inl,Pi.single_apply,Sum.inl.injEq,
      Prod.mk.injEq,Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  simp [left]

theorem far (lo : b + 1 < a) (hi : a + (b + 1) < m + 1) :
    Deep (HZ m m) b (HZ m m *ᵥ left r a) := by
  intro x hx h
  have eq : HZ m m *ᵥ (left r a + x) = 0 := by
    rw [Matrix.mulVec_add, h, F2.vec_add_self]
  have eq' : HZ m m *ᵥ (right r a + x) = 0 := by
    rw [right, add_assoc, Matrix.mulVec_add, eq, cycle, add_zero]
  obtain ⟨u,v⟩ := size r a (by omega)
  have s := protX m m _ eq (by have := hammingNorm_add_le (left r a) x; omega)
  have t := protX m m _ eq' (by have := hammingNorm_add_le (right r a) x; omega)
  rw [right,add_assoc,dotProduct_add,s,add_zero,odd] at t
  exact one_ne_zero t

theorem link (lo : b + 1 < a) (hi : a + 1 + (b + 1) < m + 1) :
    Link (square m).x b (left r a) (left r (a + 1)) := by
  have d : hammingNorm (left r a + left r (a + 1)) = 1 := by
    rw [step r ⟨a, by omega⟩,hammingNorm_single _ one_ne_zero]
  refine ⟨show 2 < m + 1 by omega,d,far r lo (by omega),far r (by omega) hi,?_⟩
  change Neighbor (HZ m m) (HZ m m *ᵥ left r a) (HZ m m *ᵥ left r (a + 1))
  refine ⟨?_,?_,?_,⟨_,d,Matrix.mulVec_add _ _ _⟩⟩
  · rw [singleton _ (by omega) (by omega),hammingNorm_single _ one_ne_zero]
  · rw [singleton _ (by omega) (by omega),hammingNorm_single _ one_ne_zero]
  rw [singleton _ (by omega) (by omega),singleton _ (by omega) (by omega)]
  apply Row.double
  simp [Fin.ext_iff]
  omega

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## The two records on a selected row

One record starts with a defect and the other starts with
a clean row. Both receive exactly the same noisy readout
pulses. The first advances once per stage, while the second
stays still at every cut.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Row (Hit rounds)

variable {m b n : ℕ} (r : Fin (m + 1))

def path (b k : ℕ) := left r (b + 2 + k)

def tail (b n : ℕ) := right r (b + 2 + n)

noncomputable def aimAt (b : ℕ) := aim (square m).x (path r b)

noncomputable def plain (b n : ℕ) (f : Hit m) := pulse b (m + 1) n (aimAt r b) f

noncomputable def word (b n : ℕ) (f : Hit m) :=
  recordAt (square m).x b (m + 1) n (path r b) f

def Full (b n : ℕ) (f : Hit m) := Covers b (m + 1) n (aimAt r b) f

theorem aim_eq (k : ℕ) (h : b + 2 + k < m) :
    aimAt r b k = Pi.single (r,⟨b + 2 + k,h⟩) 1 := by
  change HZ m m *ᵥ left r (b + 2 + (k + 1)) = _
  rw [← add_assoc]
  exact endpoint r ⟨b + 2 + k,h⟩

theorem travel {f : Hit m} (fit : n + 2 * (b + 2) = m + 1) (hits : Full r b n f) :
    (square m).x.state true
      (path r b 0 + final (committed b (word r b n f))) =
        (square m).x.state true (path r b n) := by
  refine traverse (square m).x b (m + 1) n (path r b) f (Row.room fit) ?_ ?_ hits
    (far r (a := b + 2 + n) (by omega) (by omega)) ?_
  · intro k hk
    exact link r (b := b) (a := b + 2 + k) (by omega) (by omega)
  · intro k hk
    exact ⟨_,aim_eq r (b := b) k (by omega)⟩
  change hammingNorm (HZ m m *ᵥ left r (b + 2 + n)) = 1
  rw [singleton r (by omega) (by omega),hammingNorm_single _ one_ne_zero]

theorem one_target (fit : n + 2 * (b + 2) = m + 1) (f : Hit m)
    (i : Fin (rounds m + 2)) :
    ∃ u, Deep (square m).x.H b u ∧ hammingNorm u = 1 ∧
      ∀ j ∈ visible (rounds m) i.val b, plain r b n f j = 0 ∨ plain r b n f j = u := by
  have check (l : ℕ) (hl : l ≤ n) :
      Deep (square m).x.H b ((square m).x.H *ᵥ path r b l) ∧
        hammingNorm ((square m).x.H *ᵥ path r b l) = 1 := by
    refine ⟨far r (a := b + 2 + l) (by omega) (by omega),?_⟩
    change hammingNorm (HZ m m *ᵥ left r (b + 2 + l)) = 1
    rw [singleton r (by omega) (by omega),hammingNorm_single _ one_ne_zero]
  by_cases h : i.val < tick b (m + 1) n
  · obtain ⟨k,hk,lo,hi⟩ := Row.block h
    exact ⟨_,(check (k + 1) hk).1,(check (k + 1) hk).2,fun _ hj =>
      signal _ _ _ _ f (i := i) hk ⟨_,aim_eq r k (by omega)⟩ lo hi hj⟩
  refine ⟨_, (check n le_rfl).1,(check n le_rfl).2,fun j hj => Or.inl ?_⟩
  exact off b (m + 1) n (aimAt r b) f j ((le_of_not_gt h).trans (mem_filter.mp hj).2.1)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Comparing the complete stream on four tapes

Two tapes can differ arbitrarily outside a selected row,
as long as their differences are compared in pairs. The
identity is a difference of two corrections. It requires
neither linearity of decoding nor uniqueness by weight.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open HGP.OpenPatch (Qubit)

open SurfaceComputation.Window FrameDem

variable {m T i b : ℕ}
variable {u v w z : Tape m T}

theorem final_eq (hu : Spaced b u) (hv : Spaced b v) (r : Fin (m + 1)) (h : Match u v r)
    (c : Fin (m + 1)) :
    final (committed b u) (.inl (r,c)) = final (committed b v) (.inl (r,c)) := by
  simp only [final, Finset.sum_apply,independent hu hv r h]

theorem final_zero (hu : Spaced b u) (r c : Fin m) : final (committed b u) (.inr (r,c)) = 0 := by
  simp only [final, Finset.sum_apply, vertical_zero hu, sum_const_zero]

theorem difference (hu : Spaced b u) (hv : Spaced b v) (hw : Spaced b w) (hz : Spaced b z)
    (r : Fin (m + 1)) (a : Match u w r) (d : Match v z r)
    (other : ∀ s, s ≠ r → Match u v s ∧ Match w z s) :
    final (committed b u) + final (committed b v) =
      final (committed b w) + final (committed b z) := by
  funext q
  rw [Pi.add_apply,Pi.add_apply]
  rcases q with ⟨s,c⟩|⟨s,c⟩
  · by_cases h : s = r
    · subst s
      rw [final_eq hu hw r a,final_eq hv hz r d]
    obtain ⟨e,f⟩ := other s h
    rw [final_eq hu hv s e,final_eq hw hz s f,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]
  rw [final_zero hu,final_zero hv,final_zero hw,final_zero hz]

theorem buffered (b : ℕ) (u : Tape m (Fintype.card (Qubit m m))) :
    (square m).x.buffered true b u = final (committed b u) := by
  rw [Checks.buffered_eq]
  simp only [Checks.gauge, ↓reduceIte, add_zero]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## Stationary and moving records at the final comparison

The same readout pulses can accompany either entry condition.
Relate the difference of the two emitted corrections to the
two endpoint strings and the logical X.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Row (Hit rounds)

variable {m b n : ℕ} (r : Fin (m + 1))

theorem stationary (size : n + 2 * (b + 2) = m + 1) (f : Hit m) :
    (square m).x.buffered true b (plain r b n f) = 0 := by
  let A := (square m).x
  let u := plain r b n f
  have run (t : ℕ) (ht : t ≤ rounds m + 2) : site A u b 0 t = 0 := by
    induction t with
    | zero => simp [site, prior_zero]
    | succ t ih =>
      let i : Fin (rounds m + 2) := ⟨t,ht⟩
      have eq : site A u b 0 i.val = 0 := ih (by omega)
      have here : At A u b 0 0 i.val := congrArg (A.state true) eq
      obtain ⟨_,d,w,v⟩ := one_target r size f i
      have e : jump A.H u b i = 0 := by
        apply still _ _ _ _ _ d w
        intro j hj
        rw [adjusted_eq _ _ _ _ _ here, Matrix.mulVec_zero, add_zero, add_zero]
        exact (v j hj).symm
      rw [show t + 1 = i.val + 1 from rfl, next_site, eq, e, zero_add]
  have h := run _ le_rfl
  rw [site, prior_last, zero_add] at h
  rw [Checks.buffered_eq]
  simp only [Checks.gauge, ↓reduceIte, add_zero]
  exact h

theorem away {s : Fin (m + 1)} (ne : s ≠ r) (fit : n + 2 * (b + 2) = m + 1)
    (f : Hit m) : Silent (plain r b n f) s ∧ Silent (word r b n f) s := by
  have e : Silent (plain r b n f) s := by
    intro j c
    apply ite_eq_right
    rintro ⟨⟨k,hk,_,z⟩,_⟩
    rw [aim_eq r k (by omega)] at z
    simp [ne] at z
  refine ⟨e,?_⟩
  intro j c
  change (HZ m m *ᵥ left r (b + 2 + 0)) (s,c) + plain r b n f j (s,c) = 0
  rw [e j c, add_zero,singleton _ (by omega) (by omega)]
  simp [ne]

theorem shifted {f : Hit m} (fit : n + 2 * (b + 2) = m + 1) (hits : Full r b n f) :
    (square m).x.state true
      ((final (committed b (word r b n f)) + final (committed b (plain r b n f))) +
        (path r b 0 + tail r b n)) = (square m).x.state true (xL m m) := by
  have a : path r b n + tail r b n = total r := by
    rw [tail,right,path,add_left_comm,F2.vec_add_self,add_zero]
  rw [← buffered,← buffered,stationary _ fit,add_zero,buffered,← add_assoc,
    add_comm _ (path r b 0),map_add,travel r fit hits,← map_add,a,logical]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end
