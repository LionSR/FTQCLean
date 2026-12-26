/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisContrast
import FTQCLean.FT.SurfaceLoadRisk
import FTQCLean.FT.SurfaceBasisOutput
import FTQCLean.FT.SurfaceLoadSchedule
import FTQCLean.FT.SurfaceLoadNecessary

/-!
# An independent draw on the physical input addresses
-/

section

/-!
## Redrawing the disjoint input occurrences in one global IID draw

Only a fixed set of locations is refreshed. The outer draw still
ranges over all locations, with the original product mass.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open ToggleLaw
variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def flatten (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    (I → Finset J) ≃ Finset (I × J) where
  toFun v := univ.filter (fun z => z.2 ∈ v z.1)
  invFun W := fun i => univ.filter (fun j => (i,j) ∈ W)
  left_inv v := by funext i; ext j; simp
  right_inv W := by ext ⟨i,j⟩; simp

theorem present (S : I → Finset J) (i : I) (j : J) :
    (i,j) ∈ flatten I J S ↔ j ∈ S i := by
  simp [flatten]

theorem product_mass (p : ℝ) (S : I → Finset J) :
    weight p (flatten I J S) = ∏ i, weight p (S i) := by
  simp only [weight, expand, Fintype.prod_prod_type, factor, present]

variable [Fintype A] [DecidableEq A] (e : I × J ↪ A) (p : ℝ)

theorem identical (f : Finset A → ℝ) :
    ∑ S, weight p S * f S =
      ∑ S, weight p S * ∑ U : I → Finset J, (∏ i, weight p (U i)) *
        f (ToggleLaw.replace e S (flatten I J U)) := by
  rw [← ToggleLaw.stationary e p f]
  refine sum_congr rfl fun S _ => congrArg (weight p S * ·) ?_
  rw [refresh, ← (flatten I J).sum_comp]
  simp only [product_mass]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## A program which reads out an unknown input word

Read each bit once, return every outcome and reset the measured
bit according to the source semantics. The returned word is
determined by the measurement record. The program itself is
independent of the word.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open LatticeSurgery.Seam.Parallel.Register.Logical (Circuit ket linear readColumn)

variable {n : ℕ}

def scan : (is : List (Fin n)) → Bits n → Circuit n (Bits n) is.length
  | [], a => .output a
  | i :: is, a => .measure i fun b => scan is (Function.update a i b)

theorem vacuum (is : List (Fin n)) (a y : Bits n) : (scan is a).law 0 y = 0 := by
  induction is generalizing a with
  | nil => simp [scan,Circuit.law]
  | cons i is ih => simp [scan,Circuit.law,Register.Logical.read,linear,ih]

theorem bit (i : Fin n) (x : Bits n) (b : F2) :
    Register.Logical.read i b (ket x) = readColumn i b x := by
  rw [Register.Logical.read, linear, ket, sum_eq_single x]
  · simp
  · exact fun z _ h => by simp [Pi.single_eq_of_ne h]
  simp

theorem captured (is : List (Fin n)) (h : is.Nodup) (a x : Bits n) :
    (scan is a).law (ket x) = Receiver.ideal (fun i => if i ∈ is then x i else a i) := by
  induction is generalizing a x with
  | nil => funext y; simp [scan,Circuit.law,Receiver.ideal,Basis.unit]
  | cons i is ih =>
    obtain ⟨none,unique⟩ := List.nodup_cons.mp h
    funext y
    rw [scan, Circuit.law, sum_eq_single (x i)]
    · rw [bit,readColumn,ite_eq_left rfl,ih unique]
      apply congrArg (fun z => Receiver.ideal z y)
      funext j
      by_cases e : j = i
      · subst j
        simp [none]
      simp [e]
    · intro b _ ne
      rw [bit,readColumn,ite_eq_right ne.symm,vacuum]
    simp

def Reads {k : ℕ} (P : Circuit n (Bits n) k) := ∀ x, P.law (ket x) = Receiver.ideal x

theorem exists_reader (n : ℕ) : ∃ P : Circuit n (Bits n) n, Reads P := by
  have make (k : ℕ) (e : (List.finRange n).length = k) :
      ∃ P : Circuit n (Bits n) k, Reads P := by
    subst k
    refine ⟨scan (List.finRange n) 0, fun x => ?_⟩
    rw [captured _ (List.nodup_finRange n)]
    simp
  exact make _ List.length_finRange

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Where the input bits enter the actual physical fault ledger

Each scheduled occurrence belongs to a single job and is addressed
once, including two-wire gates. A single fixed assignment of
nonidentity marks works for both bit values and all fault supports.
Every mark outside these jobs may be chosen independently of the input.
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
open Relay.Ledger (mem_restrict)

variable (hk : 0 < k)

abbrev Local (K n : ℕ) := Fin n × Row.Site (K + 1)

abbrev Global (K r n k : ℕ) := Finset (Location K r n k)

def port (K r n : ℕ) (hk : 0 < k) : Local K n ↪ Location K r n k where
  toFun z := .inr ⟨address K r n hk z.1,z.2⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have eq : address K r n hk i = address K r n hk j :=
      (Sigma.mk.inj (Sum.inr.inj h)).1
    obtain rfl := (address K r n hk).injective eq
    exact congrArg (Prod.mk i) (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)

noncomputable def ink (K : ℕ) (b : Fin n → ℕ) (z : Local K n) : Stamp :=
  Wiring.label (square (K + 1)) (rule (K + 1) (b z.1)) z.2

variable (b : Fin n → ℕ) (Z : Location K r n k → Stamp)

noncomputable def paint : Location K r n k → Stamp :=
  Function.extend (port K r n hk) (ink K b) Z

theorem label (z : Local K n) : paint hk b Z (port K r n hk z) = ink K b z :=
  (port K r n hk).injective.extend_apply _ _ _

theorem active (fixed : ∀ i, (Z i).1 ≠ 0) (i : Location K r n k) :
    (paint hk b Z i).1 ≠ 0 := by
  by_cases h : ∃ z, port K r n hk z = i
  · obtain ⟨z,rfl⟩ := h
    rw [label]
    exact Wiring.active _
  rw [paint, Function.extend_apply' _ _ _ h]
  exact fixed i

abbrev FieldOf (K n : ℕ) := Field (fun _ : Fin n => K + 1)

noncomputable def refresh (r : ℕ) (U : FieldOf K n) (S : Global K r n k) : Global K r n k :=
  ToggleLaw.replace (port K r n hk) S (flatten _ _ U)

theorem occupied (S : Global K r n k) (U : FieldOf K n) (z : Local K n) :
    port K r n hk z ∈ refresh hk r U S ↔ z.2 ∈ U z.1 := by
  rw [refresh, ToggleLaw.at_entry, present]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## The marginal faults of every refreshed input job

The support at the site of the input pulse is exactly its refreshed
coordinate. Marks address the original pulse table directly. No
fault occurred at two independent labels for the two outputs of a
single two-port gate.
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
open Relay.Ledger (mem_restrict)

variable (hk : 0 < k)
variable (b : Fin n → ℕ) (Z : Location K r n k → Stamp)
    (U : FieldOf K n)

noncomputable def labels : FaultLabels (Global K r n k) K r n k :=
  fun _ => paint hk b Z

theorem at_input (i : Fin n) :
    Lots.sub Job.circuit (Route.fresh (refresh hk r U)) (address K r n hk i) =
      fun _ => U i := by
  funext S
  ext e
  simp only [Lots.sub, Route.fresh, mem_restrict]
  exact occupied hk S U (i,e)

theorem at_mark (i : Fin n) :
    Lots.marks Job.circuit (Route.freshMarks (Timed.fuse (labels hk b Z)))
      (address K r n hk i) =
      fun _ => Wiring.label (square (K + 1)) (rule (K + 1) (b i)) := by
  funext S e
  exact label hk b Z (i,e)

theorem signals (S : Global K r n k) (i : Fin n) :
    Basis.pulses (refresh hk r U) (Timed.fuse (labels hk b Z)) S (Basis.atData K r hk i) =
      pulse (b i) (U i) := by
  unfold Basis.pulses
  have h := at_input hk (r := r) U i
  have g := at_mark hk b Z i
  change Lots.sub Job.circuit (Route.fresh (refresh hk r U)) (Basis.site (Basis.atData K r hk i)) =
    fun _ => U i at h
  change Lots.marks Job.circuit (Route.freshMarks (Timed.fuse (labels hk b Z)))
    (Basis.site (Basis.atData K r hk i)) = _ at g
  rw [h,g]
  rfl

theorem apart (j : Rest K r n hk) (e : (Job.circuit j.val).Event) :
    Sum.inr ⟨j.val,e⟩ ∉ ToggleLaw.region (port K r n hk) := by
  intro h
  obtain ⟨z,_,eq⟩ := mem_map.mp h
  exact j.property ⟨z.1,(Sigma.mk.inj (Sum.inr.inj eq)).1⟩

theorem at_rest (j : Rest K r n hk) :
    Lots.sub Job.circuit (Route.fresh (refresh hk r U)) j.val =
      Lots.sub Job.circuit (Route.fresh id) j.val := by
  funext S
  ext e
  simp only [Lots.sub, Route.fresh, mem_restrict, id_eq]
  exact ToggleLaw.off _ _ _ (apart hk j e)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Independence at the other ports

A change to the selected input supports cannot reach the work
block, a replacement block, another supply or a factory leaf.
The statement is pointwise and includes every choice of the
hidden history, even a rejected supply.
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
open Relay.Ledger (mem_restrict)

variable (hk : 0 < k)
variable (U : FieldOf K n) (L : FaultLabels (Global K r n k) K r n k)

theorem at_direct : Route.direct (refresh hk (K := K) r U) = Route.direct id := by
  funext S
  ext i
  simp only [Route.direct, mem_restrict, id_eq]
  refine ToggleLaw.off _ _ _ ?_
  intro h
  obtain ⟨_,_,eq⟩ := mem_map.mp h
  exact Sum.inr_ne_inl eq

theorem same_base : Route.base (refresh hk r U) = Route.base id := by
  unfold Route.base
  rw [at_direct]

theorem stamps :
    Route.stamps (refresh hk r U) L = Route.stamps id L := by
  unfold Route.stamps
  rw [same_base]

theorem same_port : Route.port (refresh hk r U) L = Route.port id L := by
  unfold Route.port Route.device
  rw [stamps,same_base]

theorem same_leaf : Route.leaf (refresh hk r U) L = Route.leaf id L := by
  unfold Route.leaf Route.stage Route.native Route.encoder Route.leafLabels
  rw [stamps,same_base]

theorem roots : Timed.roots (refresh hk r U) L = Timed.roots id L := by
  unfold Timed.roots Timed.root leaves panel
  rw [same_leaf,same_port]

theorem program : Timed.program (refresh hk r U) L = Timed.program id L := by
  unfold Timed.program Timed.bank Prepared.row
  rw [same_port]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## The downstream response has no input fault side channel

This holds at a fixed environmental draw, before either the
input or its fault support is averaged. In particular, comments
about phase blindness describe the actual clock response.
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
open Relay.Ledger (mem_restrict)

variable (hk : 0 < k)
variable (U : FieldOf K n) (L : FaultLabels (Global K r n k) K r n k)
variable (S : Global K r n k) (w : ℕ)

theorem local_job {A D : Basis.Slot K r n k → Type*}
    (base : ∀ j, A j → D j) (data : ∀ i, A (Basis.site i) → D (Basis.site i))
    (f g : ∀ j, A j) (j : Basis.Slot K r n k) (h : f j = g j) :
    Basis.fill (fun j => base j (f j)) (fun i => data i (f (Basis.site i))) j =
      Basis.fill (fun j => base j (g j)) (fun i => data i (g (Basis.site i))) j := by
  by_cases e : ∃ i, j = Basis.site i
  · obtain ⟨i,rfl⟩ := e
    exact congrArg (data i) h
  rw [Basis.original _ _ _ e,Basis.original _ _ _ e,h]

theorem same_source (j : Rest K r n hk) :
    reserve (refresh hk r U) L S w j.val = reserve id L S w j.val :=
  local_job (D := fun t => Draw (Block (Job.Shape t)))
    (A := fun t => Global K r n k → Finset (Job.circuit t).Event)
    (fun t a => perform w t a (Lots.marks Job.circuit (Route.freshMarks L) t) S)
    (fun i a => draw w ((square (K + 1)).draw a
      (Lots.marks Job.circuit (Route.freshMarks L) (Basis.site i)) S) 0)
    (Lots.sub Job.circuit (Route.fresh (refresh hk r U)))
    (Lots.sub Job.circuit (Route.fresh id)) j.val (at_rest hk U j)

theorem same_extras : extras (refresh hk r U) L hk S w = extras id L hk S w := by
  unfold extras
  exact congrArg together (funext (same_source hk U L S w))

variable (fit : Timed.Fits n) (P : Register.Logical.Circuit n (Bits n) k)

theorem hidden (u : Data K n) (y : Bits n) :
    (target (refresh hk r U) L fit hk P S w).answer u y =
      (target id L fit hk P S w).answer u y := by
  simp only [target, mix, continuation, reply, Timed.run, same_extras, roots, program]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## Identifying the response at a replaced support

Replace only input occurrences by a word of local supports.
Root sampling, work and all subsequent actions can be evaluated
on the shared remainder. Average over every input tape.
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
open Relay.Ledger (mem_restrict)

variable (hk : 0 < k)
variable (fit : Timed.Fits n) (P : Register.Logical.Circuit n (Bits n) k)
    (b : Policy n) (Z : Location K r n k → Stamp)
    (p : ℝ) (x : Bits n)

noncomputable def downstream (S : Global K r n k) :=
  target id (Timed.fuse (labels hk b.data Z)) fit hk P S b.stock

theorem input_draw (S : Global K r n k) (U : FieldOf K n) :
    suppliedDraw (refresh hk r U) (Timed.fuse (labels hk b.data Z)) hk S b x =
      inputs (fun _ => K + 1) b.data x U := by
  unfold suppliedDraw inputs
  simp_rw [signals]

theorem realized (S : Global K r n k) (U : FieldOf K n) (y : Bits n) :
    physical id (labels hk b.data Z) fit hk P (refresh hk r U S) b x y =
      (downstream hk fit P b Z S).response b.data x U y := by
  rw [batch, natural id (Timed.fuse (labels hk b.data Z)) fit hk P b x (refresh hk r U) S]
  change evaluate (refresh hk r U) (Timed.fuse (labels hk b.data Z)) fit hk P S b x y = _
  rw [dispatch, input_draw]
  unfold Receiver.response downstream
  exact congrArg (inputs (fun _ => K + 1) b.data x U).expect
    (funext fun u => hidden hk U (Timed.fuse (labels hk b.data Z)) S b.stock fit P u y)

noncomputable def law (y : Bits n) :=
  ∑ S : Global K r n k, ToggleLaw.weight p S * physical id (labels hk b.data Z) fit hk P S b x y

theorem split (y : Bits n) :
    law hk fit P b Z p x y =
      ∑ S, ToggleLaw.weight p S * ∑ U, probability (fun _ => K + 1) p U *
        (downstream hk fit P b Z S).response b.data x U y := by
  rw [law, identical (port K r n hk)]
  simp only [← realized, probability, refresh]

theorem previous :
    law hk fit P (uniform n (K + 2)) Z p x =
      Buffered.distribution id (labels hk (fun _ => K + 2) Z) x fit hk P (ToggleLaw.weight p) := by
  funext y
  simp only [law, buffered, Buffered.distribution]
  rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end

section

/-!
## The physical law is an instance of the joint receiver bound

The refresh identity averages the complete physical ledger at
rate p. The independent receiver draw includes failures and all
the unused slots. Summing over physical faults, input tapes and
the remaining random choices can be done in any order.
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
open Relay.Ledger (mem_restrict)

variable (hk : 0 < k)
variable (fit : Timed.Fits n) (P : Register.Logical.Circuit n (Bits n) k)
    (b : Policy n) (Z : Location K r n k → Stamp)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)

noncomputable def noise (I : Type) [Fintype I] [DecidableEq I] (a : 0 ≤ p) (c : p ≤ 1) :
    Draw (Finset I) where
  Tape := Finset I
  weight := ToggleLaw.weight p
  value := id
  nonneg := faultWeight_nonneg (fun _ => a) (fun _ => c)
  total := sum_faultWeight _

noncomputable def environment : Receiver (fun _ : Fin n => K + 1) :=
  mix (noise (Location K r n k) hp hu) (downstream hk fit P b Z)

include hp hu in
theorem represented (x : Bits n) :
    law hk fit P b Z p x = (environment hk fit P b Z hp hu).law b.data p x := by
  funext y
  rw [split]
  let D := noise (Location K r n k) hp hu
  let R := downstream hk fit P b Z
  have eq (U : FieldOf K n) : D.expect (fun S => (R S).response b.data x U y) =
      (mix D R).response b.data x U y :=
    exchange D (inputs (fun _ => K + 1) b.data x U) (fun S u => (R S).answer u y)
  change _ = ∑ U, probability (fun _ => K + 1) p U * (mix D R).response b.data x U y
  simp_rw [← eq]
  simp only [D,R,Draw.expect,noise,id_eq,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hp hu in
theorem normalized (x : Bits n) : IsProbDist (law hk fit P b Z p x) := by
  rw [represented hk fit P b Z hp hu]
  exact Receiver.law_prob _ _ hp hu x

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end
