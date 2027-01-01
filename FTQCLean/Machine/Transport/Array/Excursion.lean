/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Rigid
import FTQCLean.Machine.Transport.Array.Readout

/-!
# Synchronized transport to a gate or detector

Keep the full trajectory together up to a bay, with separate
accounting for any short local translation at the bay.
-/

open Finset

namespace AtomArray.Transport

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {u t : ℕ} {F ticks : ℕ → ℕ} {W : Finset Point}
  {p q : A → Point} {R : A → A → Prop} {m n : FlatCircuit A}

def Implementation.relabel (x : Implementation params u F W p q m) (h : m = n) :
    Implementation params u F W p q n :=
  ⟨x.ops, x.trace, x.run, x.final, x.emits.trans h, x.moves, x.confined, x.translations⟩

theorem Implementation.start (x : Implementation params u F W p q m) : ∀ i, p i ∈ W := by
  have h := x.confined 0
  generalize x.ops = os at h
  cases os <;> exact h

/-- A single stationary pulse after a long synchronized trip and a
possibly empty local approach. Either trip can be inverted exactly. -/
structure Excursion (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point) (R : A → A → Prop)
    (p : A → Point) (m : FlatCircuit A) where
  bay : A → Point
  site : A → Point
  path : Trip params u F W p bay
  approach : Trip params u F W bay site
  outward : Together params R (layout params p) path.out.ops
  inward : Together params R (layout params bay) path.back.ops
  pulse : Op A
  valid : (Machine params A).valid (layout params site) pulse = true
  still : ∀ r d, pulse ≠ .move r d
  emits : (Machine params A).emit (layout params site) pulse = m

namespace Excursion

variable (x : Excursion params u F W R p m)

def fire : Implementation params u F W x.site x.site m :=
  have hp := x.approach.back.start
  (Implementation.single (u := u) (F := F) hp hp x.valid
    (by have h := x.still; cases he : x.pulse <;> first | rfl | exact (h _ _ he).elim)
    (by have h := x.still; cases he : x.pulse <;> first | trivial | exact (h _ _ he).elim)
    (by have h := x.still; cases he : x.pulse <;> first | trivial | exact (h _ _ he).elim)).relabel
      x.emits

def implement : Implementation params u F W p p m :=
  let v := x.path.append x.approach
  ((v.out.append x.fire).append v.back).relabel (List.append_nil m)

def steps := 2 * (x.path.out.ops.length + x.approach.out.ops.length) + 1

def time := 2 * (x.path.out.trace.totalDur + x.approach.out.trace.totalDur) +
  (Machine params A).dur (layout params x.site) x.pulse

/-- One cut per primitive move plus one per unit of elapsed time. -/
def long := x.path.out.ops.length + x.path.out.trace.totalDur

def short := x.approach.out.ops.length + x.approach.out.trace.totalDur

theorem physical :
    x.implement.ops = x.path.out.ops ++ x.approach.out.ops ++ [x.pulse] ++
      (x.approach.back.ops ++ x.path.back.ops) := rfl

theorem length : x.implement.ops.length = x.steps := by
  rw [physical]
  simp only [List.length_append, List.length_singleton, steps, x.path.paired.cost.1,
    x.approach.paired.cost.1]
  omega

theorem duration : x.implement.trace.totalDur = x.time := by
  change x.path.out.trace.totalDur + x.approach.out.trace.totalDur +
    (Machine params A).dur (layout params x.site) x.pulse +
    (x.approach.back.trace.totalDur + x.path.back.trace.totalDur) = _
  rw [time, x.path.paired.cost.2, x.approach.paired.cost.2]
  omega

theorem charge : 2 * (x.long + x.short) + 1 ≤ x.steps + x.time := by
  unfold long short steps time
  omega

end Excursion

/-- Local visits used in a CNOT encoder need no correlated-field
assumption. The entire time on the approach is charged. -/
theorem Visit.bare_cost (v : Visit params u F W p m) :
    v.bare.ops = v.trip.out.ops ++ v.gate.ops ++ v.trip.back.ops ∧
    v.bare.ops.length = v.steps ∧ v.bare.trace.totalDur = v.time := by
  have he {m n : FlatCircuit A} (h : m = n) (a : Implementation params u F W p p m) :
      (h ▸ a : Implementation params u F W p p n).ops = a.ops ∧
      (h ▸ a : Implementation params u F W p p n).trace = a.trace := by
    subst n
    exact ⟨rfl,rfl⟩
  obtain ⟨ha,hb⟩ := he (List.append_nil m) ((v.trip.out.append v.gate).append v.trip.back)
  unfold Visit.bare
  rw [ha, hb]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [Implementation.append, Visit.steps, List.length_append, v.trip.paired.cost.1]
    omega
  · simp only [Implementation.append, Visit.time, v.trip.paired.cost.2]
    omega

/-- A single vertical translation carries an entire array to the
detector. The measurement addresses only `qs`. The premise on the
apparatus is that the remaining atoms can be present in that zone. -/
theorem ArraySpec.translate_readout (h : ArraySpec params t u F ticks)
    (p : A ↪ Slot (t + 1)) (R : A → A → Prop) {qs : List A} (hd : qs.Nodup) :
    ∃ x : Excursion params u F (footprint t) R (centre p) (Transport.readoutLayer qs),
      x.steps = 3 ∧ x.time = 2 * ticks (t + 1) + params.tMeasure ∧ x.short = 0 := by
  let L := 3 * 2 ^ (t + 1)
  let z (i : A) : Point := ((centre p i).1, (centre p i).2 - (L : ℤ))
  have hz (i) : z i ∈ square (0, -(L : ℤ)) L := by
    have := (p i).1.isLt
    have := (p i).2.isLt
    simp only [square, mem_product, mem_Ico, z, L, centre]
    omega
  have hp (i) := square_subset_footprint t (centre_mem p i)
  have hw (i) : z i ∈ footprint t := mem_union_right _ (hz i)
  let a : Leg params u F (footprint t) (centre p) z :=
    ⟨ticks (t + 1), hp, hw, h.travel.1, by
      intro i j hij
      have hn : centre p i ≠ centre p j := fun he => hij (centre_injective p he)
      simp only [Ne, Prod.ext_iff] at hn
      simp only [nonCrossingPairB, h.minSep, z, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      omega, by
      intro i
      refine (Nat.mul_le_mul_left _ ?_).trans h.travel.2
      simp only [span, z, L]
      omega, by
      exact ⟨(0, -(L : ℤ)), Or.inl rfl,
        fun i => Or.inr (by simp [z, Prod.ext_iff, sub_eq_add_neg])⟩⟩
  have hv : (Machine params A).valid (layout params z) (.measure qs) = true := by
    change (nodupB qs && qs.all _) = true
    rw [Bool.and_eq_true, nodupB_iff, List.all_eq_true]
    exact ⟨hd, fun i _ => decide_eq_true (h.readout _ (hz i))⟩
  have he : Together params R (layout params (centre p)) a.drive.ops := by
    intro k
    change Fin 1 at k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    intro i j _
    change centre p i - z i = centre p j - z j
    ext <;> simp [z]
  have he' : Together params R (layout params z) a.reverse.drive.ops := by
    intro k
    change Fin 1 at k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    intro i j _
    change z i - centre p i = z j - centre p j
    ext <;> simp [z]
  exact ⟨⟨z,z,⟨_,_,.leg a⟩,Trip.stay hw,he,he',.measure qs,hv,by simp,rfl⟩,rfl,rfl,rfl⟩

end

end AtomArray.Transport
