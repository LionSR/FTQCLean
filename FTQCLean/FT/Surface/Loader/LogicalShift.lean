/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.SameHistory
import FTQCLean.FT.Surface.Loader.Content
import FTQCLean.FT.Surface.Loader.RowHistory
import FTQCLean.FT.Surface.Rolling.Lookahead.Mandatory
import FTQCLean.FT.Surface.Trellis.RowContrast.Odds
import FTQCLean.FT.Surface.Loader.Collision

/-!
# A physical pair differing by one logical bit
-/

section

/-!
## The actual endpoint faults on an arbitrary support

Restrict the marked endpoints to the faults that occurred.
The draw and all its private amplitudes are unchanged.
This allows every other row to have arbitrary partial strings,
without conditioning away any faults.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

noncomputable def masked : PatternOf P Z where
  entry q := if startAt B 0 q ∈ S then M.entry q else 0
  exit q := if Patch.last B q ∈ S then M.exit q else 0
  spot := M.spot

theorem present : Ends B (masked B M S) S := by
  constructor <;> intro q n <;> by_contra h <;> simp [masked,h] at n

theorem at_site (v t) (h : (v, t) ∈ S.map B.table.place) :
    bit (masked B M S) v t = bit M v t := by
  rcases v with ⟨i,q⟩|k
  · rcases t with ⟨⟩|(_|_) <;> try rfl
    by_cases a : i = 0
    · subst i
      have e : startAt B 0 q ∈ S := (mem_map' _).mp h
      simp [bit,masked,e]
    by_cases l : i = Fin.last _
    · subst i
      have e : Patch.last B q ∈ S := (mem_map' _).mp h
      simp [bit,masked,e]
    simp [bit,a,l]
  rcases k with _|_ <;> rcases t with _|((_ | _ | _) | _) <;> rfl

theorem realized : physical B (masked B M S) S = physical B M S := by
  funext v t
  by_cases h : (v, t) ∈ S.map B.table.place
  · obtain ⟨e,he,p⟩ := mem_map.mp h
    have a := located B M S e
    have c := located B (masked B M S) S e
    rw [ite_eq_left he,label,p] at a c
    rw [c,a,at_site B M S v t h]
  exact (ite_eq_right h).trans (ite_eq_right h).symm

noncomputable def tape (j : Fin (Fintype.card P + 1)) :=
  B.x.H *ᵥ (masked B M S).entry + spikes B M S j

noncomputable def result (b : ℕ) :=
  B.x.buffered true b (tape B M S) + ((masked B M S).entry + (masked B M S).exit)

theorem actual (b : ℕ) : Content B b (physical B M S) (result B M S b) := by
  rw [← realized]
  intro s r h
  have a : r = tape B M S := observed B (masked B M S) S (present B M S) h
  rw [a,output _ _ _ (present B M S)]
  rfl

theorem same_mask {R : Finset B.Location} (h : R \ tips B M = S \ tips B M) (b : ℕ) :
    phaseMask B b (physical B M R) = phaseMask B b (physical B M S) := by
  apply congrArg (remainder B.z b)
  rw [← same_z B M R,← same_z B M S,omitEnds,omitEnds,h]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

end

section

/-!
## One static assignment of marks for all selected rows

The assignment depends only on patch dimensions, lookahead and
the address of the physical site. The schedule and elapsed time
are unchanged. Every site still has a nonidentity first-port
mark. The other rows need no quiet event.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open HGP.OpenPatch (Qubit)

open SurfaceComputation.Window FrameDem

open Row (rounds)
open Wiring

variable {m b n : ℕ} (r : Fin (m + 1))

open Classical in
noncomputable def pattern (m b n : ℕ) : PatternOf (Qubit m m) (RZ m m) where
  entry := Sum.elim (fun q => if active b q.1 then path q.1 b 0 (.inl q) else 0) 0
  exit := Sum.elim (fun q => if active b q.1 then tail q.1 b n (.inl q) else 0) 0
  spot j c := active b c.1 ∧ Selected b (m + 1) n (aimAt c.1 b) j c

variable (S : Finset (Row.Site m))

noncomputable abbrev faults (b n : ℕ) := Wiring.physical (square m) (pattern m b n) S
noncomputable abbrev actual (b n : ℕ) := masked (square m) (pattern m b n) S
noncomputable abbrev stream (b n : ℕ) := tape (square m) (pattern m b n) S
noncomputable abbrev residual (b n : ℕ) := result (square m) (pattern m b n) S b
noncomputable abbrev hits := reported (square m) S

theorem vertical (q : Fin m × Fin m) :
    (actual S b n).entry (.inr q) = 0 ∧ (actual S b n).exit (.inr q) = 0 := by
  simp [actual,masked,pattern]

theorem entry (h : active b r) (c : Fin (m + 1)) :
    (actual S b n).entry (.inl (r,c)) =
      if Row.firstMap m (.inl (r,c)) ∈ S then path r b 0 (.inl (r,c)) else 0 := by
  simp [actual,masked,pattern,h]
  rfl

theorem exit_value (h : active b r) (c : Fin (m + 1)) :
    (actual S b n).exit (.inl (r,c)) =
      if Row.finalMap m (.inl (r,c)) ∈ S then tail r b n (.inl (r,c)) else 0 := by
  simp [actual,masked,pattern,h]
  rfl

theorem spike (h : active b r) (j : Fin (rounds m + 1)) (c : Fin m) :
    spikes (square m) (pattern m b n) S j (r,c) = plain r b n (hits S) j (r,c) := by
  classical
  unfold spikes plain pulse
  refine if_congr ?_ rfl rfl
  change (active b r ∧ _) ∧ _ ↔ _
  exact and_congr_left' (and_iff_right h)

theorem value (i : Fin (rounds m + 1)) (c : Fin m) :
    stream S b n i (r,c) =
      ((actual S b n).entry (.inl (r,c.castSucc)) + (actual S b n).entry (.inl (r,c.succ))) +
        spikes (square m) (pattern m b n) S i (r,c) := by
  change ((HZ m m *ᵥ (actual S b n).entry) + _) _ = _
  rw [Pi.add_apply,HZ_mulVec_inl _ (fun q => (vertical S q).1),openRepCheck_mulVec_apply]

theorem spacing (b n : ℕ) : Spaced b (stream S b n) := by
  intro r h i c
  rw [value]
  simp [actual,masked,pattern,spikes,h]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Toggling a single row in a simultaneous preparation

Complement the entry and exit sites of that row, retaining
every report fault, including all report faults on that row.
Clearing all marked tips after this operation is the same as
clearing them before it, so phase histories agree exactly.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open HGP.OpenPatch (Qubit)

open SurfaceComputation.Window FrameDem

open Row (rounds)
open Wiring

variable {m b n : ℕ} (r : Fin (m + 1))

noncomputable def first (b : ℕ) :=
  (F2.support (path r b 0)).map (Row.firstMap m)

noncomputable def last (b n : ℕ) :=
  (F2.support (tail r b n)).map (Row.finalMap m)

noncomputable def pins (b n : ℕ) := first r b ∪ last r b n

noncomputable abbrev turn (b n : ℕ) := ToggleLaw.change (pins r b n)

theorem first_mem (q : Qubit m m) :
    Row.firstMap m q ∈ pins r b n ↔ path r b 0 q ≠ 0 := by
  have a : Row.firstMap m q ∉ last r b n := by
    intro h
    obtain ⟨_,_,eq⟩ := mem_map.mp h
    exact Sum.inr_ne_inl eq
  rw [pins,mem_union,or_iff_left a,first,mem_map',F2.mem_support]

theorem last_mem (q : Qubit m m) :
    Row.finalMap m q ∈ pins r b n ↔ tail r b n q ≠ 0 := by
  have a : Row.finalMap m q ∉ first r b := by
    intro h
    obtain ⟨_,_,eq⟩ := mem_map.mp h
    exact Sum.inl_ne_inr eq
  rw [pins,mem_union,or_iff_right a,last,mem_map',F2.mem_support]

theorem read_clear (i : Fin (rounds m + 1)) (c : RZ m m) :
    (square m).readAt i c ∉ pins r b n := by
  intro h
  rcases mem_union.mp h with h|h
  · obtain ⟨_,_,a⟩ := mem_map.mp h
    exact Sum.inl_ne_inr (Prod.mk.inj (Sigma.mk.inj (Sum.inl.inj a)).1).2
  obtain ⟨_,_,a⟩ := mem_map.mp h
  exact Sum.inr_ne_inl a

theorem includes (h : active b r) : pins r b n ⊆ tips (square m) (pattern m b n) := by
  intro v hv
  rcases mem_union.mp hv with a|a
  · obtain ⟨q,hq,rfl⟩ := mem_map.mp a
    apply mem_union_left
    refine mem_map.mpr ⟨q,?_,rfl⟩
    rcases q with ⟨s,c⟩|q
    · by_cases eq : s = r
      · subst s
        simpa [pattern,h] using hq
      simp [path,left,eq] at hq
    simp [path,left] at hq
  obtain ⟨q,hq,rfl⟩ := mem_map.mp a
  apply mem_union_right
  refine mem_map.mpr ⟨q,?_,rfl⟩
  rcases q with ⟨s,c⟩|q
  · by_cases eq : s = r
    · subst s
      simpa [pattern,h] using hq
    simp [tail,right,total,left,eq] at hq
  simp [tail,right,total,left] at hq

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Exact effect of the paired support

The entry and exit differences are full even when the original
exit is only partially occupied. All other marked rows, all
reported spikes, and the entire phase history are unchanged.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Row (rounds)
open Wiring

variable {m b n : ℕ} (r : Fin (m + 1))
variable (S : Finset (Row.Site m))

theorem erased (h : active b r) :
    turn r b n S \ tips (square m) (pattern m b n) = S \ tips (square m) (pattern m b n) := by
  ext v
  by_cases e : v ∈ tips (square m) (pattern m b n)
  · simp [e]
  rw [mem_sdiff,mem_sdiff,turn,
    ToggleLaw.away _ _ (show v ∉ pins r b n from fun a => e (includes r h a))]

theorem phase (h : active b r) :
    phaseMask (square m) b (faults (turn r b n S) b n) =
      phaseMask (square m) b (faults S b n) :=
  same_mask _ _ _ (erased r S h) b

theorem unchanged (j : Fin (rounds m + 1)) (c : RZ m m) :
    spikes (square m) (pattern m b n) (turn r b n S) j c =
      spikes (square m) (pattern m b n) S j c := by
  classical
  unfold spikes
  refine if_congr (and_congr_right' ?_) rfl rfl
  exact ToggleLaw.away _ _ (read_clear r j c)

theorem bit_sum {I : Type} [DecidableEq I] (U : Finset I) (v : I) (a : F2) :
    (if v ∈ U then a else 0) + (if v ∉ U then a else 0) = a := by
  by_cases h : v ∈ U <;> simp [h]

theorem entry_sum (h : active b r) :
    (actual S b n).entry + (actual (turn r b n S) b n).entry = path r b 0 := by
  funext q
  rw [Pi.add_apply]
  by_cases a : path r b 0 q = 0
  · have eq := ToggleLaw.away (pins r b n) S (mt (first_mem r q).mp (not_not.mpr a))
    change startAt (square m) 0 q ∈ turn r b n S ↔ startAt (square m) 0 q ∈ S at eq
    simp only [actual,masked,eq,CharTwo.add_self_eq_zero,a]
  rcases q with ⟨s,c⟩|q
  · have e : s = r := by by_contra ne; simp [path,left,ne] at a
    subst s
    rw [entry r _ h,entry r _ h]
    simp only [turn,ToggleLaw.here _ _ ((first_mem r _).mpr a)]
    exact bit_sum _ _ _
  exact (a rfl).elim

theorem exit_sum (h : active b r) :
    (actual S b n).exit + (actual (turn r b n S) b n).exit = tail r b n := by
  funext q
  rw [Pi.add_apply]
  by_cases a : tail r b n q = 0
  · have eq := ToggleLaw.away (pins r b n) S (mt (last_mem r q).mp (not_not.mpr a))
    change Patch.last (square m) q ∈ turn r b n S ↔ Patch.last (square m) q ∈ S at eq
    simp only [actual,masked,eq,CharTwo.add_self_eq_zero,a]
  rcases q with ⟨s,c⟩|q
  · have e : s = r := by by_contra ne; simp [tail,right,total,left,ne] at a
    subst s
    rw [exit_value r _ h,exit_value r _ h]
    simp only [turn,ToggleLaw.here _ _ ((last_mem r _).mpr a)]
    exact bit_sum _ _ _
  simp [tail,right,total,left] at a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## The paired records of a row with all its entry faults

After the toggle, all entry errors in the selected row vanish.
Its observed pulses are unchanged. Every other row sees the
same raw tape before and after the toggle, including any
partially occupied entry strings.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Row (rounds)
open Wiring

variable {m b n : ℕ} (r : Fin (m + 1))
variable (S : Finset (Row.Site m))

theorem started (h : active b r) (full : first r b ⊆ S) (c : Fin (m + 1)) :
    (actual S b n).entry (.inl (r,c)) = path r b 0 (.inl (r,c)) := by
  rw [entry r _ h]
  by_cases a : path r b 0 (.inl (r,c)) = 0
  · simp [a]
  exact ite_eq_left (full (mem_map.mpr ⟨_,F2.mem_support.mpr a,rfl⟩))

theorem cleared (h : active b r) (full : first r b ⊆ S) (c : Fin (m + 1)) :
    (actual (turn r b n S) b n).entry (.inl (r,c)) = 0 := by
  have e := congrFun (entry_sum (n := n) r S h) (.inl (r,c))
  rw [Pi.add_apply,started r S h full] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem moving (h : active b r) (full : first r b ⊆ S) :
    Match (stream S b n) (word r b n (hits S)) r := by
  intro i c
  rw [value,started r S h full,started r S h full,spike r S h]
  change _ = (HZ m m *ᵥ path r b 0) (r,c) + _
  rw [HZ_mulVec_inl _ (fun _ => rfl),openRepCheck_mulVec_apply]
  rfl

theorem halted (h : active b r) (full : first r b ⊆ S) :
    Match (stream (turn r b n S) b n) (plain r b n (hits S)) r := by
  intro i c
  rw [value,cleared r S h full,cleared r S h full,zero_add,zero_add,unchanged,spike r S h]

theorem unaffected (h : active b r) {s : Fin (m + 1)} (ne : s ≠ r) :
    Match (stream S b n) (stream (turn r b n S) b n) s := by
  have e (c : Fin (m + 1)) :
      (actual S b n).entry (.inl (s,c)) = (actual (turn r b n S) b n).entry (.inl (s,c)) := by
    have a := congrFun (entry_sum (n := n) r S h) (.inl (s,c))
    rw [Pi.add_apply,show path r b 0 (.inl (s,c)) = 0 by simp [path,left,ne]] at a
    exact add_right_cancel (a.trans (CharTwo.add_self_eq_zero _).symm)
  intro i c
  rw [value,value,e,e,unchanged]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Logical action of a single paired support

A completed trajectory on just one selected row changes the
released data by logical X, modulo the syndrome and stabilizer
equivalence used in actual preparation. No success condition
is imposed on the other rows or on the final physical faults.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Row (rounds)
open Wiring

variable {m b n : ℕ} (r : Fin (m + 1))
variable (S : Finset (Row.Site m))

def Trigger (b n : ℕ) := first r b ⊆ S ∧ Full r b n (hits S)

theorem emissions (fit : n + 2 * (b + 2) = m + 1) (h : active b r) (a : first r b ⊆ S) :
    (square m).x.buffered true b (stream S b n) +
        (square m).x.buffered true b (stream (turn r b n S) b n) =
      final (committed b (word r b n (hits S))) + final (committed b (plain r b n (hits S))) := by
  rw [buffered,buffered]
  refine difference (spacing S b n) (spacing _ b n) ?_ ?_ r (moving r S h a) (halted r S h a) ?_
  · intro s no
    exact (away r (s := s) (fun e => no (e.symm ▸ h)) fit _).2
  · intro s no
    exact (away r (s := s) (fun e => no (e.symm ▸ h)) fit _).1
  intro s ne
  have e := away r ne fit (hits S)
  exact ⟨unaffected r S h ne,fun t c => (e.2 t c).trans (e.1 t c).symm⟩

theorem displaced (fit : n + 2 * (b + 2) = m + 1) (h : active b r) (a : Trigger r S b n) :
    (square m).x.state true (residual S b n + residual (turn r b n S) b n) =
      (square m).x.state true (xL m m) := by
  change (square m).x.state true
    (((square m).x.buffered true b (stream S b n) +
      ((actual S b n).entry + (actual S b n).exit)) +
      ((square m).x.buffered true b (stream (turn r b n S) b n) +
        ((actual (turn r b n S) b n).entry + (actual (turn r b n S) b n).exit))) = _
  rw [add_add_add_comm,add_add_add_comm (actual S b n).entry,
    emissions r S fit h a.1,entry_sum r S h,exit_sum r S h]
  exact shifted r fit a.2

theorem representative (fit : n + 2 * (b + 2) = m + 1) (h : active b r) (a : Trigger r S b n) :
    Content (square m) b (faults S b n) (xL m m + residual (turn r b n S) b n) := by
  intro s u matched
  rw [Wiring.actual (square m) (pattern m b n) S b s u matched,map_add,
    ← displaced r S fit h a,← map_add,add_assoc,F2.vec_add_self,add_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Opposite inputs at the same released ray

For each eligible row, the input bit and its logical correction
can be toggled together. Every positive private tape yields the
same ray on both sides. This includes arbitrary faults on other
rows under the fixed circuit-level assignment of marks.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared

variable {m b n : ℕ} (r : Fin (m + 1)) (S : Finset (Row.Site m))

noncomputable abbrev draw (S : Finset (Row.Site m)) (b n : ℕ) (x : F2) :=
  Loader.draw b (faults S b n) x

theorem collision (fit : n + 2 * (b + 2) = m + 1) (h : active b r) (a : Trigger r S b n)
    (x : F2) :
    ∃ u : Square m, (draw S b n x).Ensures (fun v => Scanned.Phase v.ket u.ket) ∧
      (draw (turn r b n S) b n (x + 1)).Ensures (fun v => Scanned.Phase v.ket u.ket) := by
  let U := turn r b n S
  let j := residual U b n
  let z := phaseMask (square m) b (faults U b n)
  refine ⟨Loader.output (Basis.kick m (x + 1) + (j,z)),?_,
    Loader.landed _ _ _ (Wiring.actual _ _ _ _)⟩
  have e : Basis.kick m x + (xL m m + j,phaseMask (square m) b (faults S b n)) =
      Basis.kick m (x + 1) + (j,z) := by
    rw [← Loader.toggled,add_assoc]
    apply congrArg (Basis.kick m x + ·)
    rw [Prod.mk_add_mk,zero_add]
    exact congrArg (Prod.mk (xL m m + j)) (phase r S h).symm
  rw [← e]
  exact Loader.landed b _ x (representative r S fit h a)

theorem indistinguishable {Y : Type} (f : Square m → Y → ℝ) (hf : Loader.Blind f)
    (fit : n + 2 * (b + 2) = m + 1) (h : active b r) (a : Trigger r S b n)
    (x : F2) (y : Y) :
    (draw S b n x).expect (fun u => f u y) =
      (draw (turn r b n S) b n (x + 1)).expect (fun u => f u y) := by
  obtain ⟨u,g,w⟩ := collision r S fit h a x
  exact (Loader.collapse _ hf _ g _).trans (Loader.collapse _ hf _ w _).symm

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end
