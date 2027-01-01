/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Parallel
import FTQCLean.FT.Surface.Factory.Expectation
import FTQCLean.FT.Surface.Timed.Factory.Batch
import FTQCLean.FT.Surface.Loader.Receiver
import FTQCLean.FT.Surface.Window.Controller.Source
import FTQCLean.FT.Surface.Window.Controller.Batch
import FTQCLean.FT.Surface.Window.Controller.Physical

/-!
# Preparation policies on the timed physical controller
-/

section

/-!
## Splitting a family of independent private tapes

Partition jobs into data and other jobs once, before any draw.
The retained information is the full product of the measurements
on each side. The types of the two families can be different.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
variable {I J A : Type} {P : A → Type} (e : I ⊕ J ≃ A)

def join (P : A → Type) :
    ((∀ i, P (e (.inl i))) × (∀ j, P (e (.inr j)))) ≃ (∀ a, P a) :=
  (Equiv.sumPiEquivProdPi (fun x => P (e x))).symm.trans (Equiv.piCongrLeft P e)

theorem left (u : ∀ i, P (e (.inl i))) (v : ∀ j, P (e (.inr j))) (i : I) :
    join e P (u,v) (e (.inl i)) = u i :=
  Equiv.piCongrLeft_sumInl P e u v i

theorem right (u : ∀ i, P (e (.inl i))) (v : ∀ j, P (e (.inr j))) (j : J) :
    join e P (u,v) (e (.inr j)) = v j :=
  Equiv.piCongrLeft_sumInr P e u v j

variable [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem separate (D : ∀ a, Draw (P a)) (f : (∀ a, P a) → ℝ) :
    (together D).expect f =
      (together (fun i => D (e (.inl i)))).expect fun u =>
        (together (fun j => D (e (.inr j)))).expect fun v => f (join e P (u,v)) := by
  let E := join e (fun a => (D a).Tape)
  simp only [Draw.expect,together]
  erw [← E.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (congrArg f ?_)
  · change ∏ a, (D a).weight (E (u,v) a) =
      (∏ i, (D (e (.inl i))).weight (u i)) * ∏ j, (D (e (.inr j))).weight (v j)
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp only [E,left,right]
  funext a
  obtain ⟨i|j,rfl⟩ := e.surjective a
  · simp only [E,left]
  simp only [E,right]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## The input jobs and the remaining physical stock

A job belongs to the input precisely when it has an address
reserved by the register embedding. The other jobs include
the work block, every factory supply and any spare addresses.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
variable (hk : 0 < k)

def address (K r n : ℕ) (hk : 0 < k) : Fin n ↪ Basis.Slot K r n k where
  toFun i := Basis.site (Basis.atData K r hk i)
  inj' _ _ h := (Basis.atData K r hk).injective (Basis.unique _ _ h)

abbrev Rest (K r n : ℕ) (hk : 0 < k) :=
  {j : Basis.Slot K r n k // ¬∃ i, address K r n hk i = j}

open scoped Classical in
noncomputable def splitJobs (K r n : ℕ) (hk : 0 < k) :
    Fin n ⊕ Rest K r n hk ≃ Basis.Slot K r n k :=
  let e := address K r n hk
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (.refl _)).trans
    (Equiv.sumCompl (fun j => ∃ i, e i = j))

abbrev Data (K n : ℕ) := Blocks (fun _ : Fin n => K + 1)

abbrev StockRest (K r n : ℕ) (hk : 0 < k) := (j : Rest K r n hk) → Block (Job.Shape j.val)

variable (u : Data K n) (v : StockRest K r n hk)

noncomputable def place : Stock K r n k :=
  join (splitJobs K r n hk) (fun j => Block (Job.Shape j)) (u,v)

theorem input_at (i : Fin n) : place hk u v (address K r n hk i) = u i :=
  left (splitJobs K r n hk) (P := fun j => Block (Job.Shape j)) u v i

theorem rest_at (j : Rest K r n hk) : place hk u v j.val = v j :=
  right (splitJobs K r n hk) (P := fun j => Block (Job.Shape j)) u v j

theorem outside (w : Data K n) (j : Basis.Slot K r n k) (h : ¬ ∃ i, j = Basis.site i) :
    place hk u v j = place hk w v j := by
  let a : Rest K r n hk := ⟨j, fun ⟨i,hi⟩ => h ⟨Basis.atData K r hk i,hi.symm⟩⟩
  exact (rest_at hk u v a).trans (rest_at hk w v a).symm

theorem substitute (w : Data K n) :
    Basis.replace (place hk u v) (fun i => place hk w v (Basis.site i)) = place hk w v := by
  funext j
  by_cases e : ∃ i, j = Basis.site i
  · obtain ⟨i,rfl⟩ := e
    rfl
  erw [Basis.replace, Basis.original (D := fun j => Block (Job.Shape j)) _ _ _ e]
  exact outside hk u v w j e

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## The actual adaptive controller is a receiver

Normalized replies hold even when factories or recovery fail.
Changing independent phases on the data changes only the phase
of the input register. Neither the implementation dispatched by
the controller nor the root process reads the replaced data jobs.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
open LatticeSurgery.Seam.Parallel.Register (Controller)
open Sweep.Latency (selectSite)

variable {Y : Type} [DecidableEq Y]
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (fit : Timed.Fits n) (hk : 0 < k)
    (G : Register.Logical.Circuit n Y k) (P : Register.Logical.Circuit n (Bits n) k)
    (ω : Ω)
variable (v : StockRest K r n hk) (u w : Data K n)

theorem register (h : ∀ i, Scanned.Phase (u i).ket (w i).ket) :
    Scanned.Phase (Basis.input hk (place hk u v)) (Basis.input hk (place hk w v)) := by
  apply Setup.phase
  intro i
  cases i using Fin.cases with
  | zero =>
    erw [Basis.blocks, Fin.cons_zero, Basis.blocks, Fin.cons_zero,
      outside hk u v w _ (fun ⟨_,e⟩ => Basis.separate _ _ e.symm)]
    exact Scanned.Phase.refl _
  | succ j =>
    erw [Basis.blocks, Fin.cons_succ, Basis.blocks, Fin.cons_succ]
    change Scanned.Phase (place hk u v (address K r n hk j)).ket
      (place hk w v (address K r n hk j)).ket
    rw [input_at, input_at]
    exact h j

theorem unchanged :
    Timed.roots path L ω (place hk w v) = Timed.roots path L ω (place hk u v) := by
  erw [← substitute hk u v w,Timed.same_roots]

noncomputable def reply (y : Y) :=
  let a := place hk u v
  (Timed.roots path L ω a).expect fun R => Timed.run path L fit hk G ω y (a,R)

theorem valid [Fintype Y] : IsProbDist (reply path L fit hk G ω v u) := by
  let a := place hk u v
  let M := Timed.roots path L ω a
  let C := G.compile selectSite
  refine ⟨fun y => sum_nonneg fun t _ =>
    mul_nonneg (M.nonneg t) (C.eval_nonneg _ (Basis.input hk a) y), ?_⟩
  simp only [reply, Draw.expect, Timed.run]
  rw [sum_comm]
  simp only [← mul_sum, Controller.sum_eval, Basis.input_mass, mul_one, Draw.total]

theorem invariant (h : ∀ i, Scanned.Phase (u i).ket (w i).ket) :
    reply path L fit hk G ω v u = reply path L fit hk G ω v w := by
  have e (R : Roots K k) : Timed.program path L fit ω (place hk w v) R =
      Timed.program path L fit ω (place hk u v) R := by
    erw [← substitute hk u v w,Timed.same_program]
  obtain ⟨c,hc,r⟩ := register hk v u w h
  funext y
  simp only [reply, unchanged path L hk ω v u w, Timed.run, e, r,
    Controller.eval_smul, hc, one_mul]

noncomputable def continuation : Receiver (fun _ : Fin n => K + 1) where
  answer := reply path L fit hk P ω v
  valid u := valid path L fit hk P ω v u
  phase := invariant path L fit hk P ω v

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## A second lookahead for the rest of the supply network

The same shift, correction and flush policy is used by every
job. The schedule can shorten all preparations to the same width
or vary the data roles individually while retaining any fixed
lookahead on the work patch, ancillary patches and factory strips.
The two values may coincide.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
open Memory.Extraction (Stamp)
open Job (wide tall circuit Shape)

structure Policy (n : ℕ) where
  data : Fin n → ℕ
  stock : ℕ

def uniform (n w : ℕ) : Policy n := ⟨fun _ => w,w⟩

variable {Ω A B : Type} (w : ℕ)

noncomputable def squareDraw (m : ℕ) : (x : Kind) → (Ω → Finset (x.prepare m).Event) →
    (Ω → (x.prepare m).Event → Stamp) → Ω → Draw (Square m)
  | .basis p, f, l, ω => (square m).buffered p w ((square m).draw f l ω)
  | .y, f, l, ω =>
    ((square m).buffered true w (Fold.input f l ω)).map (Fold.finish (Fold.after f l ω))

noncomputable def perform : (j : Job K A B) → (Ω → Finset (circuit j).Event) →
    (Ω → (circuit j).Event → Stamp) → Ω → Draw (Block (Shape j))
  | .inl (_,x) => squareDraw w (K + 1) (purpose x)
  | .inr (_,i,p,false) => fun f l ω => (wide i).buffered p w ((wide i).draw f l ω)
  | .inr (_,i,p,true) => fun f l ω => (tall i).buffered p w ((tall i).draw f l ω)

theorem square_agrees (m : ℕ) (x : Kind) :
    squareDraw (Ω := Ω) (m + 1) m x = Job.squareDraw m x := by
  rcases x with ⟨_|_⟩|_ <;> rfl

theorem agrees (j : Job K A B) :
    perform (Ω := Ω) (K + 2) j = Job.perform j := by
  rcases j with ⟨a,x⟩|⟨c,i,p,_|_⟩
  · exact square_agrees _ _
  · rfl
  · rfl

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k) (ω : Ω)

noncomputable def regular (j : Basis.Slot K r n k) :=
  perform w j (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω

theorem baseline : regular (K + 2) path L ω = Buffered.regular path L ω := by
  funext j
  rw [regular,agrees]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Varying the lookahead without changing the physical calendar

Spare roles use the stock window. Gates, elapsed rounds, hidden
measurement tapes and the set of jobs are unchanged.
At the original lookahead this is precisely the buffered sample.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
variable (hk : 0 < k)
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (b : Policy n) (x : Bits n) (ω : Ω)

def width (i : RowIndex K r n k) : ℕ := if h : i.val < n then b.data ⟨i.val,h⟩ else b.stock

noncomputable def jobs : ∀ j : Basis.Slot K r n k, Draw (Block (Job.Shape j)) :=
  Basis.fill (D := fun j => Draw (Block (Job.Shape j))) (regular b.stock path L ω)
    (fun i => draw (width b i) (Basis.pulses path L ω i) (Basis.value x i))

theorem supplied (i : Fin n) :
    jobs path L b x ω (address K r n hk i) =
      draw (b.data i) (Basis.pulses path L ω (Basis.atData K r hk i)) (x i) := by
  change draw (width b (Basis.atData K r hk i)) _ (Basis.value x (Basis.atData K r hk i)) = _
  rw [Basis.value_at]
  have e : width b (Basis.atData K r hk i) = b.data i := dite_eq_left i.isLt
  rw [e]

theorem spare (i : RowIndex K r n k) (h : ¬ i.val < n) (f : Basis.Fault (K + 1)) :
    draw (width b i) f (Basis.value x i) = draw b.stock f 0 := by
  rw [width, dite_eq_right h, Basis.value, dite_eq_right h]

theorem otherJobs {A : Basis.Slot K r n k → Type*} (base : ∀ j, A j)
    (D E : ∀ i, A (Basis.site i)) (he : ∀ i, ¬ i.val < n → D i = E i) (j : Rest K r n hk) :
    Basis.fill base D j.val = Basis.fill base E j.val := by
  obtain ⟨j,hj⟩ := j
  change Basis.fill base D j = Basis.fill base E j
  by_cases e : ∃ i, j = Basis.site i
  · obtain ⟨i,rfl⟩ := e
    exact he i fun h => hj ⟨⟨i.val,h⟩,congrArg Basis.site (Fin.ext rfl)⟩
  exact (Basis.original base D j e).trans (Basis.original base E j e).symm

noncomputable def reserve (w : ℕ) : ∀ j : Basis.Slot K r n k, Draw (Block (Job.Shape j)) :=
  Basis.fill (D := fun j => Draw (Block (Job.Shape j))) (regular w path L ω)
    (fun i => draw w (Basis.pulses path L ω i) 0)

theorem other (j : Rest K r n hk) :
    jobs path L b x ω j.val = reserve path L ω b.stock j.val :=
  otherJobs hk (A := fun j => Draw (Block (Job.Shape j))) (regular b.stock path L ω)
    (fun i => draw (width b i) (Basis.pulses path L ω i) (Basis.value x i))
    (fun i => draw b.stock (Basis.pulses path L ω i) 0)
    (fun i h => spare b x i h _) j

theorem canonical :
    jobs path L (uniform n (K + 2)) x ω = Buffered.source path L x ω := by
  have e (i : RowIndex K r n k) : width (uniform n (K + 2)) i = K + 2 := by
    simp [width,uniform]
  unfold jobs Buffered.source
  simp_rw [e]
  simp only [uniform,baseline]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Independent randomization of a receiver

The auxiliary draw can include arbitrary hidden systems and
measurement tapes. Its distribution does not depend on the word
or on the released input blocks.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
variable {A : Type} {n : ℕ} {m : Fin n → ℕ}

noncomputable def mix (D : Draw A) (R : A → Receiver m) : Receiver m where
  answer u y := D.expect fun a => (R a).answer u y
  valid u := by
    constructor
    · exact fun y => sum_nonneg fun t _ =>
        mul_nonneg (D.nonneg t) (((R _).valid u).nonneg y)
    unfold Draw.expect
    rw [sum_comm]
    simp only [← mul_sum, fun a => ((R a).valid u).sum_eq_one, mul_one, D.total]
  phase u w h := by
    funext y
    simp only [fun a => (R a).phase u w h]

theorem exchange {B : Type} (D : Draw A) (M : Draw B) (f : A → B → ℝ) :
    D.expect (fun a => M.expect (f a)) = M.expect (fun b => D.expect (fun a => f a b)) := by
  simp only [Draw.expect, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Disintegration at the input boundary of the timed computation

This is an identity on arbitrary fixed faults, with no success
event. The remainder of the computation is a single response on
the loaded blocks. It sees neither the bits nor the tapes of the
input jobs.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
open LatticeSurgery.Seam.Parallel.Register (Controller)
open Sweep.Latency (selectSite)

variable {Y : Type} [DecidableEq Y]
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (fit : Timed.Fits n) (hk : 0 < k)
    (G : Register.Logical.Circuit n Y k) (P : Register.Logical.Circuit n (Bits n) k)
    (ω : Ω)
variable (b : Policy n) (x : Bits n) (z : Y) (y : Bits n)

noncomputable def evaluate :=
  ((together (jobs path L b x ω)).bind fun v =>
    (Timed.roots path L ω v).map (v, ·)).expect (Timed.run path L fit hk G ω z)

theorem original :
    evaluate path L fit hk P ω (uniform n (K + 2)) x =
      Buffered.evaluate path L x fit hk P ω := by
  funext z
  rw [evaluate, canonical]
  rfl

open scoped Classical in
noncomputable def extras (w : ℕ) : Draw (StockRest K r n hk) :=
  together (fun j : Rest K r n hk => reserve path L ω w j.val)

noncomputable def target (w : ℕ) : Receiver (fun _ : Fin n => K + 1) :=
  mix (extras path L hk ω w) (continuation path L fit hk P ω)

noncomputable def suppliedDraw : Draw (Data K n) :=
  together (P := fun _ : Fin n => Square (K + 1)) fun i =>
    draw (b.data i) (Basis.pulses path L ω (Basis.atData K r hk i)) (x i)

noncomputable def effect (w : ℕ) (u : Data K n) (z : Y) :=
  (extras path L hk ω w).expect fun v => reply path L fit hk G ω v u z

theorem dispatch_output :
    evaluate path L fit hk G ω b x z =
      (suppliedDraw path L hk ω b x).expect fun u =>
        effect path L fit hk G ω b.stock u z := by
  classical
  let go (a : Stock K r n k) :=
    (Timed.roots path L ω a).expect fun R => Timed.run path L fit hk G ω z (a,R)
  have decompose : evaluate path L fit hk G ω b x z =
      (together (jobs path L b x ω)).expect go := by
    simp only [evaluate, Draw.bind, Draw.expect, Draw.map, Function.comp_apply,
      go, mul_sum, mul_assoc]
    exact Fintype.sum_sigma _
  rw [decompose, separate (splitJobs K r n hk)]
  have X : (fun i : Fin n => jobs path L b x ω (splitJobs K r n hk (.inl i))) =
      (fun i => draw (b.data i) (Basis.pulses path L ω (Basis.atData K r hk i)) (x i)) :=
    funext (supplied hk path L b x ω)
  have W : (fun j : Rest K r n hk => jobs path L b x ω (splitJobs K r n hk (.inr j))) =
      (fun j : Rest K r n hk => reserve path L ω b.stock j.val) :=
    funext (other hk path L b x ω)
  rw [X,W]
  rfl

theorem dispatch :
    evaluate path L fit hk P ω b x y =
      (suppliedDraw path L hk ω b x).expect fun u =>
        (target path L fit hk P ω b.stock).answer u y :=
  dispatch_output path L fit hk P ω b x y

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## From the on-demand physical clock to the batch law

The on-demand run is unchanged after loading. The private clock
law and the batch form agree on every seed and every source word.
Seed substitution commutes with this law, even for faulty tapes.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
open LatticeSurgery.Seam.Parallel.Register (Controller)
open Sweep.Latency (selectSite)

variable {Y : Type} [DecidableEq Y]
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (fit : Timed.Fits n) (hk : 0 < k) (P : Register.Logical.Circuit n Y k)
    (ω : Ω)
variable (b : Policy n) (x : Bits n)

noncomputable def physical (P : Register.Logical.Circuit n Y k)
    (ω : Ω) (b : Policy n) (x : Bits n) (y : Y) :=
  (together (jobs path (Timed.fuse L) b x ω)).expect fun v =>
    Timed.Clock.controllerRun path L fit P ω v (Basis.input hk v) y

theorem buffered (P : Register.Logical.Circuit n Y k) (ω : Ω) (x : Bits n) :
    physical path L fit hk P ω (uniform n (K + 2)) x =
      Buffered.physical path L x fit hk P ω := by
  funext z
  rw [physical, canonical]
  rfl

theorem batch :
    physical path L fit hk P ω b x = evaluate path (Timed.fuse L) fit hk P ω b x := by
  funext z
  let M := together (jobs path (Timed.fuse L) b x ω)
  let f (v : Stock K r n k) (R : Roots K k) :=
    Timed.run path (Timed.fuse L) fit hk P ω z (v,R)
  refine Eq.trans (b := M.expect fun v =>
    (Timed.roots path (Timed.fuse L) ω v).expect (f v)) ?_ ?_
  · exact congrArg M.expect
      (funext fun v => (Timed.Clock.all_steps path L fit P ω v (Basis.input hk v) z).symm)
  symm
  simp only [evaluate, Draw.expect, Draw.bind, Draw.map, Function.comp_apply,
    M, f, mul_sum, mul_assoc]
  exact Fintype.sum_sigma _

variable {Δ : Type} (g : Δ → Ω) (δ : Δ)

private theorem transfer_square (w m : ℕ) (u : Kind)
    (q : Ω → Finset (u.prepare m).Event)
    (l : Ω → (u.prepare m).Event → Memory.Extraction.Stamp) :
    squareDraw w m u q l (g δ) = squareDraw w m u (q ∘ g) (l ∘ g) δ := by
  rcases u with ⟨_|_⟩|_ <;> rfl

theorem natural :
    evaluate path L fit hk P (g δ) b x =
      evaluate (path ∘ g) (L ∘ g) fit hk P δ b x := by
  have aux : regular b.stock path L (g δ) = regular b.stock (path ∘ g) (L ∘ g) δ := by
    funext j
    rcases j with ⟨a,y⟩|⟨c,i,p,_|_⟩
    · unfold regular
      rw [perform, perform]
      exact transfer_square g δ _ _ _ _ _
    · rfl
    · rfl
  funext z
  unfold evaluate jobs
  rw [aux]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end
