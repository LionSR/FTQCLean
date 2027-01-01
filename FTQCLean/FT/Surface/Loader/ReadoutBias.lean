/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.LogicalShift
import FTQCLean.FT.Surface.Rolling.Lookahead.Columns
import FTQCLean.FT.Surface.Loader.PairedMass
import FTQCLean.FT.Surface.Rolling.Lookahead.Logical
import FTQCLean.FT.Surface.Rolling.Lookahead.Joint

/-!
# The output bias of a single prepared patch
-/

section

/-!
## Exact trigger probability on one row

There are d independent opportunities in each stage and
b plus two required entry faults. There is no requirement
on the exit support. Distinct stages use distinct checks
and all are disjoint from the marked tips.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Row (rounds)
open Wiring

variable {m b n : ℕ} (r : Fin (m + 1))
variable (fit : n + 2 * (b + 2) = m + 1)

def anchor (k : Fin n) : RZ m m := (r,⟨b + 2 + k.val,by omega⟩)

theorem address (k : Fin n) : aimAt r b k.val = Pi.single (anchor r fit k) 1 :=
  aim_eq _ _ (by omega)

noncomputable def column (k : Fin n) : Fin (m + 1) ↪ Row.Site m where
  toFun j := (square m).readAt (Row.clock fit k j).val (anchor r fit k)
  inj' := fun _ _ h => (Row.clock fit k).injective
    (Subtype.ext (distinct (square m) (anchor r fit k) h))

theorem fixed (k : Fin n) : Disjoint (ToggleLaw.region (column r fit k)) (first r b) := by
  apply disjoint_left.mpr
  intro e h g
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  exact read_clear r (b := b) (n := n) _ _ (mem_union_left _ g)

theorem apart (i j : Fin n) (ne : i ≠ j) :
    Disjoint (ToggleLaw.region (column r fit i)) (ToggleLaw.region (column r fit j)) := by
  apply disjoint_left.mpr
  intro e h g
  obtain ⟨u,_,rfl⟩ := mem_map.mp h
  obtain ⟨v,_,q⟩ := mem_map.mp g
  have a : anchor r fit j = anchor r fit i :=
    Sum.inl.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj q)).2)
  exact ne (Fin.ext (Nat.add_left_cancel (congrArg (fun z => z.2.val) a.symm)))

theorem full_iff (S : Finset (Row.Site m)) :
    Full r b n (hits S) ↔ ∀ i ∈ (univ : Finset (Fin n)), ∃ j, column r fit i j ∈ S := by
  constructor
  · intro h i _
    obtain ⟨t,ht,c,hc,hf⟩ := h i.val i.isLt
    have e : c = anchor r fit i := by
      rw [address r fit i] at hc
      by_contra ne
      simp [Pi.single_eq_of_ne ne] at hc
    subst c
    obtain ⟨j,hj⟩ := (Row.clock fit i).surjective ⟨t,ht⟩
    refine ⟨j,?_⟩
    change (square m).readAt (Row.clock fit i j).val _ ∈ S
    rw [hj]
    exact hf
  intro h k hk
  let i : Fin n := ⟨k,hk⟩
  obtain ⟨j,hj⟩ := h i (mem_univ _)
  refine ⟨_,(Row.clock fit i j).property,anchor r fit i,?_,hj⟩
  change aimAt r b i.val _ = 1
  rw [address r fit i, Pi.single_eq_same]

include fit

theorem counts : (first r b).card = b + 2 ∧ (last r b n).card = b + 2 := by
  rw [first,last,card_map,card_map,F2.card_support,F2.card_support,path,tail,
    (size r (b + 2 + 0) (by omega)).1,(size r (b + 2 + n) (by omega)).2]
  omega

noncomputable def chance (p : ℝ) (m b n : ℕ) := (1 - (1 - p) ^ (m + 1)) ^ n * p ^ (b + 2)

theorem exact_chance (p : ℝ) :
    Odds.chance p (fun S => Trigger r S b n) = chance p m b n := by
  have e : (fun S => Trigger r S b n) = Odds.Event (first r b) (column r fit) univ := by
    funext S
    exact propext (and_congr_right' (full_iff r fit S))
  rw [e, Odds.chance_eq _ _ p _ (fixed r fit) (apart r fit), card_univ, Fintype.card_fin,
    Fintype.card_fin, (counts r fit).1, chance]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Disjoint regions of the physical occurrence space

Assign each relevant location to a unique spatial row using
the table of physical reservations. Triggers and toggles are
local in these regions. None of the decoder or receiver
calculations has to be probabilistically independent.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open Row (rounds)
open Wiring

variable {m b n : ℕ} (r : Fin (m + 1))
variable (fit : n + 2 * (b + 2) = m + 1)

noncomputable def owner (i : Row.Site m) : Option (Fin (m + 1)) :=
  match ((square m).table.place i).1 with
  | .inl (_,.inl (s,_)) => some s
  | .inr (.inl (_,(s,_))) => some s
  | _ => none

noncomputable def sites := univ.filter fun i : Row.Site m => owner i = some r

theorem disjoint {s : Fin (m + 1)} (ne : r ≠ s) : Disjoint (sites r) (sites s) := by
  apply disjoint_left.mpr
  exact fun _ a d => ne (Option.some.inj ((mem_filter.mp a).2.symm.trans (mem_filter.mp d).2))

theorem contained : pins r b n ⊆ sites r := by
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases mem_union.mp hi with h|h
  · obtain ⟨⟨s,c⟩|q,hq,rfl⟩ := mem_map.mp h
    · have e : s = r := by by_contra ne; simp [path,left,ne] at hq
      exact congrArg some e
    simp [path,left] at hq
  obtain ⟨⟨s,c⟩|q,hq,rfl⟩ := mem_map.mp h
  · have e : s = r := by by_contra ne; simp [tail,right,total,left,ne] at hq
    exact congrArg some e
  simp [tail,right,total,left] at hq

include fit

theorem local_event : Pairing.Confined (sites r) (pins r b n) (fun S => Trigger r S b n) := by
  refine ⟨contained r,?_⟩
  intro S U h
  rw [Trigger,Trigger,full_iff r fit,full_iff r fit]
  have h₁ : first r b ⊆ S ↔ first r b ⊆ U := by
    have e (v) (hv : v ∈ first r b) := h v (contained r (n := n) (mem_union_left _ hv))
    exact ⟨fun a v hv => (e v hv).mp (a hv),fun a v hv => (e v hv).mpr (a hv)⟩
  rw [h₁]
  refine and_congr_right' (forall_congr' fun k => forall_congr' fun _ => exists_congr fun j => ?_)
  exact h _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem pair {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1 / 2) :
    Pairing.Pair p (pins r b n) (fun S => Trigger r S b n) := by
  obtain ⟨a,z⟩ := counts r fit
  refine ⟨fun S => faultWeight_nonneg (fun _ => hp) (fun _ => by linarith) S,?_,?_⟩
  · intro S hs g
    exact Pairing.emptied hs.1 (card_pos.mp (by omega)) g.1
  intro S hs
  exact Pairing.lighter hp hu (Pairing.count hs.1 (by omega))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## A finite description of the released state

Disclose the syndrome and logical parity of the data mask and
even the entire phase mask. These values are a mathematical
upper bound on the information available to the receiver.
They determine the output ray on every positive-weight tape.
They are not used to prepare, correct or measure the patch.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open HGP.OpenPatch (Qubit)

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared

variable {m b n : ℕ}

abbrev Syndrome (m : ℕ) := (RZ m m → F2) × F2
abbrev Packet (m : ℕ) := Syndrome m × (Qubit m m → F2)

noncomputable def offset (m : ℕ) (x : F2) := (Basis.kick m x).1

theorem add_bit (x : F2) : offset m (x + 1) = offset m x + xL m m :=
  (congrArg Prod.fst (Loader.toggled m x)).symm

noncomputable def packet (b n : ℕ) (x : F2) (S : Finset (Row.Site m)) : Packet m :=
  ((square m).x.state true (offset m x + residual S b n),
    phaseMask (square m) b (faults S b n))

open Classical in
noncomputable def lift (a : Syndrome m) : Qubit m m → F2 :=
  if h : ∃ v, (square m).x.state true v = a then h.choose else 0

theorem picks (v : Qubit m m → F2) :
    (square m).x.state true (lift ((square m).x.state true v)) = (square m).x.state true v := by
  have h : ∃ w, (square m).x.state true w = (square m).x.state true v := ⟨_,rfl⟩
  rw [lift,dite_eq_left h]
  exact h.choose_spec

noncomputable def release (a : Packet m) := Loader.output (m := m) (lift a.1,a.2)

theorem sufficient (S : Finset (Row.Site m)) (b n : ℕ) (x : F2) :
    (draw S b n x).Ensures (fun u => Scanned.Phase u.ket (release (packet b n x S)).ket) := by
  let v := residual S b n
  let t := offset m x
  let j := lift ((square m).x.state true (t + v))
  have e : Content (square m) b (faults S b n) (t + j) := by
    intro s u matched
    rw [Wiring.actual (square m) (pattern m b n) S b s u matched,map_add]
    unfold j
    rw [picks,← map_add,← add_assoc,F2.vec_add_self,zero_add]
  have eq (z : Qubit m m → F2) : Basis.kick m x + (t + j,z) = (j,z) := by
    have k : Basis.kick m x = (t,0) := by
      unfold t offset Basis.kick
      split <;> rfl
    rw [k,Prod.mk_add_mk,← add_assoc,F2.vec_add_self,zero_add,zero_add]
  have a := Loader.landed b _ x e
  simp_rw [eq] at a
  exact a

theorem invariant (r : Fin (m + 1)) (S : Finset (Row.Site m)) (fit : n + 2 * (b + 2) = m + 1)
    (h : active b r) (a : Trigger r S b n) (x : F2) :
    packet b n (x + 1) (turn r b n S) = packet b n x S := by
  rw [packet,packet,phase r S h,add_bit,add_assoc,
    map_add,map_add ((square m).x.state true) (xL m m)]
  rw [← displaced r S fit h a,← map_add,add_assoc,F2.vec_add_self,add_zero,
    map_add]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## The number of separated trajectories in a square patch

The active rows have indices 0, g, 2g and so on, including
the last multiple no larger than m. No extra rounds are
required when the number of rows grows.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ} {p : ℝ}

def population (m b : ℕ) := m / gap b + 1

def embedding (m b : ℕ) : Fin (population m b) ↪ Fin (m + 1) where
  toFun i := ⟨i.val * gap b, Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le (show 0 < gap b by unfold gap;omega)).mp
      (Nat.le_of_lt_succ i.isLt))⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right (show 0 < gap b by unfold gap;omega) (congrArg Fin.val h)

def rows (m b : ℕ) := univ.map (embedding m b)

theorem populated : (rows m b).card = population m b := by
  rw [rows,card_map,card_univ,Fintype.card_fin]

theorem used (r : Fin (m + 1)) (h : r ∈ rows m b) : active b r := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact dvd_mul_left _ _

theorem breadth (m b : ℕ) : m + 1 ≤ population m b * gap b := by
  have h := Nat.mod_lt m (show 0 < gap b by unfold gap; omega)
  have e := Nat.mod_add_div m (gap b)
  rw [population,add_mul,one_mul,mul_comm (m / gap b)]
  omega

noncomputable def factor (p : ℝ) (m b n : ℕ) := (1 - 2 * chance p m b n) ^ population m b

theorem bias (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1)
    (f : Finset (Row.Site m) → ℝ) (bound : ∀ S, |f S| ≤ 1)
    (anti : ∀ r : Fin (m + 1), active b r → ∀ S, Trigger r S b n → f (turn r b n S) = -f S) :
    |∑ S, ToggleLaw.weight p S * f S| ≤ factor p m b n := by
  have e := Pairing.many hp (by linarith) (chance p m b n) sites (fun r => pins r b n)
    (fun r S => Trigger r S b n) (rows m b)
    (fun i _ _ _ ne => disjoint i ne) (fun r _ => pair r fit hp hu)
    (fun r _ => local_event r fit) (fun r _ => exact_chance r fit p)
    1 f bound (fun r hr => anti r (used r hr))
  rwa [populated,mul_one] at e

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Exact destructive readout for an arbitrary residual X mask

Every computational basis word in a tape's support is a
translate of a logical-zero word. The decoder output is
therefore deterministic at fixed physical faults, including
arbitrary faults on the final destructive readout.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
variable {m b n : ℕ} {p : ℝ} (S : Finset (Row.Site m)) (e : PatchWord m)

theorem translate (j y : PatchWord m) (h : (square m).goal false (y + j) ≠ 0) :
    Readout.decoded (y + e) = Readout.decoded (j + e) := by
  obtain ⟨hz,raw⟩ := Read.goal_zero (m := m) (y + j) h
  have hs : (readProblem m).H *ᵥ (y + j) = 0 := (mem_surfaceCode_C_Z_dual_iff _).mp hz
  have u : y + e = (y + j) + (j + e) := by rw [add_assoc,← add_assoc j,F2.vec_add_self,zero_add]
  rw [u, Readout.decoded,Readout.decoded,readOutcome,readOutcome,
    Matrix.mulVec_add,hs,zero_add,add_assoc (y + j),dotProduct_add]
  exact (congrArg (· + _) raw).trans (zero_add _)

theorem fixed_bit (j z : PatchWord m) (c : ℂ) (a : F2) :
    let v := c • (Bell.pa (j,z) *ᵥ (square m).goal false)
    Read.measure e v a = if Readout.decoded (j + e) = a then mass v else 0 := by
  intro v
  unfold Read.measure mass
  rw [show (0 : ℝ) = ∑ _ : PatchWord m, (0 : ℝ) by simp, ← sum_ite_irrel]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : (square m).goal false (y + j) = 0
  · simp [v,Register.Factory.Prepared.Input.one,h]
  rw [translate e j y h,sum_const_zero]

noncomputable def output (b n : ℕ) (a : F2) :=
  ∑ v, Read.measure e ((square m).vector false b (faults S b n) v) a

theorem value_of {j : PatchWord m} (h : Content (square m) b (faults S b n) j) (a : F2) :
    output S e b n a = if Readout.decoded (j + e) = a then 1 else 0 := by
  have q (v) : Read.measure e ((square m).vector false b (faults S b n) v) a =
      if Readout.decoded (j + e) = a then mass ((square m).vector false b (faults S b n) v)
      else 0 := by
    obtain ⟨c,r⟩ := fixed_ray _ _ _ h v
    rw [r]
    exact fixed_bit _ _ _ _ _
  unfold output
  simp_rw [q, Patch.vector_weight]
  by_cases eq : Readout.decoded (j + e) = a
  · simp only [ite_eq_left eq]
    exact Patch.total _ false _
  simp [eq]

theorem certain (b n : ℕ) (a : F2) :
    output S e b n a = if Readout.decoded (residual S b n + e) = a then 1 else 0 :=
  value_of S e (Wiring.actual _ _ _ _) a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## Suppression of the actual output bias

The data contribution of each traversed row complements the
destructive answer even for a fixed, arbitrary readout mask.
This is an error statement about the quantum output law.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
variable {m b n : ℕ} {p : ℝ} (S : Finset (Row.Site m)) (e : PatchWord m)

theorem complemented (r : Fin (m + 1)) (fit : n + 2 * (b + 2) = m + 1)
    (h : active b r) (z : Trigger r S b n) :
    output S e b n 1 + output (turn r b n S) e b n 1 = 1 := by
  let v := residual (turn r b n S) b n + e
  have eq : xL m m = Read.line (m := m) 0 := by
    funext q
    rcases q with ⟨a,c⟩|q
    · simp [xL,Read.line,Fin.val_eq_zero_iff]
    rfl
  rw [value_of S e (representative r S fit h z),certain,eq,add_assoc,add_comm (Read.line _),
    Read.report]
  change (if Readout.decoded v + 1 = 1 then (1 : ℝ) else 0) +
    (if Readout.decoded v = 1 then 1 else 0) = 1
  rcases F2.eq_zero_or_eq_one (Readout.decoded v) with a|a <;>
    simp [a,CharTwo.add_self_eq_zero]

theorem prob (b n : ℕ) : IsProbDist (output S e b n) := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ => Read.nonneg _ _ _
  unfold output
  rw [sum_comm]
  simp_rw [Read.total, Patch.vector_weight]
  exact Patch.total _ false _

theorem conditional (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1) :
    |1 - 2 * mix p (fun S => output S e b n) 1| ≤ factor p m b n := by
  let f := fun S => 1 - 2 * output S e b n 1
  have le (S : Finset (Row.Site m)) : |f S| ≤ 1 := by
    unfold f
    rw [certain]
    split <;> norm_num
  have odd (r : Fin (m + 1)) (h : active b r) (S : Finset (Row.Site m)) (z : Trigger r S b n) :
      f (turn r b n S) = -f S := by
    unfold f
    linarith only [complemented S e r fit h z]
  have a := bias hp hu fit f le odd
  have eq : ∑ S, ToggleLaw.weight p S * f S = 1 - 2 * mix p (fun S => output S e b n) 1 := by
    simp only [f, mul_sub, mul_one, mul_left_comm (ToggleLaw.weight p _) 2, sum_sub_distrib,
      ← mul_sum, mix,
      show ∑ S : Finset (Row.Site m), ToggleLaw.weight p S = 1 from sum_faultWeight _]
  rwa [eq] at a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end

section

/-!
## One native patch with noisy destructive readout

Use one support law over the disjoint sum of preparation and
readout locations. Every site has the specified fault rate.
The bias contracts even before averaging over readout noise.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ} {p : ℝ}
open ToggleLaw

noncomputable def raw (b n : ℕ) (T : Finset (Joint.Scene m)) :=
  output T.toLeft (Joint.mask T) b n

noncomputable def law (p : ℝ) (m b n : ℕ) := mix p (raw (m := m) b n)

theorem law_prob (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbDist (law p m b n) :=
  mix_prob _ hp hu fun _ => prob _ _ _ _

theorem factorize (p : ℝ) (m b n : ℕ) :
    law p m b n = mix p (fun L : Finset (SurfaceQubit m) =>
      mix p (fun S => output S (F2.indicator L) b n)) := by
  refine Eq.trans (Joint.double p (fun S L => output S (F2.indicator L) b n)) ?_
  funext a
  simp only [mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem native (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (fit : n + 2 * (b + 2) = m + 1) :
    |1 - 2 * statDist (law p m b n) (Read.ideal m)| ≤ factor p m b n := by
  have u : p ≤ 1 := by linarith
  rw [bit_tv (law_prob hp u),factorize]
  let g := fun L : Finset (SurfaceQubit m) => mix p (fun S => output S (F2.indicator L) b n)
  have t : ∑ L : Finset (SurfaceQubit m), weight p L = 1 := sum_faultWeight _
  have eq : 1 - 2 * mix p g 1 = ∑ L, weight p L * (1 - 2 * g L 1) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,t,mul_left_comm (weight p _) 2,← mul_sum,mix]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ L : Finset (SurfaceQubit m), weight p L * factor p m b n := by
      refine sum_le_sum fun L _ => ?_
      have a : 0 ≤ weight p L := faultWeight_nonneg (fun _ => hp) (fun _ => u) L
      rw [abs_mul,abs_of_nonneg a]
      exact mul_le_mul_of_nonneg_left (conditional (F2.indicator L) hp hu fit) a
    _ = _ := by rw [← sum_mul,t,one_mul]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Track

end
