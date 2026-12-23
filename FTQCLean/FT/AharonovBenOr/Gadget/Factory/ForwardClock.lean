/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InverseClock

/-!
# The forward clock on the four active factory words

The physical register already holds five prepared words. The two SUMs
and two forward Fourier layers are expanded in the native layer order.
The active gate occurs before the idle at a tick. The fault is charged
on its own wire, and its replacement retains the precise gate ports.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryForwardClock

open PreparedFactory
open PreparedFactory.Schedule (HeadGate)
open ElementaryReplacement (coordinates)
open AddressedOnsiteClock (project runLocal runLabelled)

variable {I R : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Dit" => ZMod p
local notation "Pair" => Dit × Dit
local notation "Cell" => Pair × Pair
local notation "DitOp" => Matrix Dit Dit ℂ
local notation "CellOp" => Matrix Cell Cell ℂ

/-- The four gate kinds in the exact order of the native head. -/
def gates : List HeadGate := [.sum12, .sum34, .firstFourier, .thirdFourier]

/-- Native layer-major occurrence list, with one visit per coordinate
in each of the four layers. -/
noncomputable def schedule (I : Type) [Fintype I] : List (I × HeadGate) :=
  gates.flatMap fun g => (coordinates I).map (·, g)

theorem schedule_labels :
    (schedule I).map (fun x => Schedule.Step.head (p := p) x.2 x.1) =
      gates.flatMap fun g => (coordinates I).map (Schedule.Step.head (p := p) g) := by
  simp [schedule, List.map_flatMap, List.map_map, Function.comp_def]

private theorem project_layers (ls : List HeadGate) (j : I) :
    project j (ls.flatMap fun g => (coordinates I).map (·, g)) = ls := by
  have hone (g : HeadGate) (xs : List I) (hn : xs.Nodup) :
      project j (xs.map (·, g)) = if j ∈ xs then [g] else [] := by
    induction xs with
    | nil => simp [project]
    | cons k xs ih =>
      obtain ⟨hk, hs⟩ := List.nodup_cons.mp hn
      rw [List.map_cons]
      by_cases h : k = j
      · subst k
        have hx := ih hs
        rw [ite_eq_right hk] at hx
        simp only [project, List.filterMap_cons, ite_true,
          List.mem_cons, true_or]
        exact congrArg (g :: ·) hx
      · simpa [project, h, Ne.symm h] using ih hs
  induction ls with
  | nil => rfl
  | cons g ls ih =>
    rw [List.flatMap_cons, AddressedOnsiteClock.project_append, ih,
      hone g (coordinates I) (Finset.nodup_toList _)]
    simp [coordinates]

private theorem project_schedule (j : I) : project j (schedule I) = gates :=
  project_layers gates j

/-- Each WAIT is either on another lane or on a different physical
dit of the active lane. The spare clock has its own long lifetime. -/
inductive Wire where
  | first
  | second
  | third
  | fourth
  deriving DecidableEq

def Wire.touches (s : Wire) (g : HeadGate) : Prop :=
  match s, g with
  | .first, .sum12 | .second, .sum12 | .third, .sum34 | .fourth, .sum34 => True
  | .first, .firstFourier | .third, .thirdFourier => True
  | _, _ => False

/-- The chronological occurrence and idle slot on an active word. -/
structure Slot (I : Type) [Fintype I] where
  tick : Fin (schedule I).length
  lane : I
  wire : Wire
  idle : lane ≠ (schedule I)[tick.val].1 ∨ ¬ wire.touches (schedule I)[tick.val].2

/-- Native beforeTick is inclusive of the active gate at the tick. -/
noncomputable def beforeTick (t : Fin (schedule I).length) : List (I × HeadGate) :=
  (schedule I).take (t.val + 1)

/-- Suffix excludes that same active occurrence. -/
noncomputable def afterTick (t : Fin (schedule I).length) : List (I × HeadGate) :=
  (schedule I).drop (t.val + 1)

omit [DecidableEq I] in
private theorem split (t : Fin (schedule I).length) : beforeTick t ++ afterTick t = schedule I :=
  List.take_append_drop _ _

private noncomputable def gateOp (c : Ditˣ) : HeadGate → CellOp
  | .sum12 => sum12Cell p
  | .sum34 => sum34Cell p
  | .firstFourier => (weightedFourier p c ⊗ₖ (1 : DitOp)) ⊗ₖ (1 : Matrix Pair Pair ℂ)
  | .thirdFourier => (1 : Matrix Pair Pair ℂ) ⊗ₖ (weightedFourier p c ⊗ₖ (1 : DitOp))

private noncomputable def waitOp (s : Wire) (K : DitOp) : CellOp :=
  match s with
  | .first => (K ⊗ₖ (1 : DitOp)) ⊗ₖ (1 : Matrix Pair Pair ℂ)
  | .second => ((1 : DitOp) ⊗ₖ K) ⊗ₖ (1 : Matrix Pair Pair ℂ)
  | .third => (1 : Matrix Pair Pair ℂ) ⊗ₖ (K ⊗ₖ (1 : DitOp))
  | .fourth => (1 : Matrix Pair Pair ℂ) ⊗ₖ ((1 : DitOp) ⊗ₖ K)

-- Number of already completed gates in this idle's own lane. The
-- table chooses the next touch, or the last touch after it has passed.
noncomputable def resolved (c : Ditˣ) (n : ℕ) (s : Wire) (K : DitOp) : HeadGateFault p :=
  match s with
  | .first =>
    if n = 0 then .sum12 (ditSUM p * (K ⊗ₖ (1 : DitOp)))
    else if n ≤ 2 then .firstFourier (weightedFourier p c * K)
    else .firstFourier (K * weightedFourier p c)
  | .second =>
    if n = 0 then .sum12 (ditSUM p * ((1 : DitOp) ⊗ₖ K))
    else .sum12 (((1 : DitOp) ⊗ₖ K) * ditSUM p)
  | .third =>
    if n ≤ 1 then .sum34 (ditSUM p * (K ⊗ₖ (1 : DitOp)))
    else if n ≤ 3 then .thirdFourier (weightedFourier p c * K)
    else .thirdFourier (K * weightedFourier p c)
  | .fourth =>
    if n ≤ 1 then .sum34 (ditSUM p * ((1 : DitOp) ⊗ₖ K))
    else .sum34 (((1 : DitOp) ⊗ₖ K) * ditSUM p)

private theorem runLocal_ideal (c : Ditˣ) :
    runLocal (gateOp p c) gates = idealHeadCell p c := by
  simp only [gates, runLocal, gateOp, idealHeadCell, rotateCell, Matrix.one_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc]

private theorem runLocal_idle (c : Ditˣ) (n : Fin 5) (s : Wire) (K : DitOp) :
    runLocal (gateOp p c) (gates.drop n.val) * waitOp p s K *
        runLocal (gateOp p c) (gates.take n.val) =
      (resolved p c n.val s K).cell p c := by
  fin_cases n <;> cases s <;>
    simp [gates, runLocal, gateOp, waitOp, resolved, HeadGateFault.cell, rotateCell,
      sum12Cell, sum34Cell, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc] <;>
    simp [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

private theorem run_idle (w : I → Ditˣ) (z : Slot I) (K : DitOp) :
    runLabelled (fun j => gateOp p (w j)) (afterTick z.tick) *
        ManyBody.placeAt (X := fun _ : I => Cell) z.lane (waitOp p z.wire K) *
        runLabelled (fun j => gateOp p (w j)) (beforeTick z.tick) =
      Matrix.piKronecker (Function.update (fun j => idealHeadCell p (w j)) z.lane
        ((resolved p (w z.lane) (project z.lane (beforeTick z.tick)).length z.wire K).cell
          p (w z.lane))) := by
  rw [AddressedOnsiteClock.runLabelled_eq, AddressedOnsiteClock.runLabelled_eq,
    ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1
  funext j
  have h : project j (beforeTick z.tick) ++ project j (afterTick z.tick) = gates := by
    rw [← AddressedOnsiteClock.project_append, split, project_schedule]
  by_cases hj : j = z.lane
  · subst j
    simp only [Function.update_self]
    have hn : (project z.lane (beforeTick z.tick)).length < 5 := by
      have hl := congrArg List.length h
      simp only [List.length_append] at hl
      change _ + _ = 4 at hl
      omega
    have hp := congrArg (List.take (project z.lane (beforeTick z.tick)).length) h
    have hs := congrArg (List.drop (project z.lane (beforeTick z.tick)).length) h
    simp only [List.take_left] at hp
    simp only [List.drop_left] at hs
    rw [← runLocal_idle p (w z.lane) ⟨_, hn⟩ z.wire K]
    exact congrArg₂ (fun a b => runLocal (gateOp p (w z.lane)) a * waitOp p z.wire K *
      runLocal (gateOp p (w z.lane)) b) hs hp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, Matrix.mul_one,
      ← AddressedOnsiteClock.runLocal_append, h, runLocal_ideal]

variable [Fintype R] [DecidableEq R]

/-- Prefix and suffix of the actual forward program in the head basis. -/
noncomputable def headPart (w : I → Ditˣ) (t : Fin (schedule I).length)
    (before : Bool) : Matrix (Head R I p) (Head R I p) ℂ :=
  headCoordinateOp p (runLabelled (fun j => gateOp p (w j))
    (if before then beforeTick t else afterTick t))

private theorem headPart_product (w : I → Ditˣ) (t : Fin (schedule I).length) :
    headPart (R := R) p w t false * headPart p w t true =
      headCoordinateOp p (Matrix.piKronecker fun j => idealHeadCell p (w j)) := by
  simp only [headPart, Bool.false_eq_true, ite_false, ite_true]
  rw [← headCoordinateOp_mul, AddressedOnsiteClock.runLabelled_eq,
    AddressedOnsiteClock.runLabelled_eq, Matrix.piKronecker_mul]
  congr 2
  funext j
  rw [← AddressedOnsiteClock.runLocal_append, ← AddressedOnsiteClock.project_append,
    split, project_schedule, runLocal_ideal]

/-- The physical head of the clock agrees with the established native
head without any insertion, even across the two forward rotations. -/
theorem headPart_native (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (t : Fin (schedule I).length) :
    (headPart p (polynomialFourierWeights p α ha h₀) t false *
      headPart p (polynomialFourierWeights p α ha h₀) t true) * attachHead p R α ha h₀ e 0 =
      nativeHead p R α ha h₀ e 0 := by
  rw [headPart_product, nativeHead_coordinate]

/-- The fifth word and reference lie outside every forward gate,
including in the middle of each serial layer. -/
noncomputable def onHeadSpare (E : Matrix (R × W) (R × W) ℂ) :
    Matrix (Head R I p) (Head R I p) ℂ :=
  ((1 : Matrix (I → Cell) (I → Cell) ℂ) ⊗ₖ E).submatrix
    (headByCoordinate p) (headByCoordinate p)

theorem headPart_commutes_spare (w : I → Ditˣ) (t : Fin (schedule I).length)
    (b : Bool) (E : Matrix (R × W) (R × W) ℂ) :
    Commute (headPart p w t b) (onHeadSpare p E) := by
  change headPart p w t b * onHeadSpare p E = onHeadSpare p E * headPart p w t b
  simp only [headPart, onHeadSpare, headCoordinateOp, FactoryProbes.lift,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The actual idle insertion between the physical head beforeTick and
afterTick, lifted over the reference and the already-prepared spare. -/
noncomputable def Slot.operator (w : I → Ditˣ) (z : Slot I) (K : DitOp) :
    Matrix (Head R I p) (Head R I p) ℂ :=
  headCoordinateOp p (runLabelled (fun j => gateOp p (w j)) (afterTick z.tick)) *
    headCoordinateOp p (ManyBody.placeAt (X := fun _ : I => Cell) z.lane (waitOp p z.wire K)) *
    headCoordinateOp p (runLabelled (fun j => gateOp p (w j)) (beforeTick z.tick))

theorem Slot.head_eq (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : Slot I) (K : DitOp) :
    z.operator p (polynomialFourierWeights p α ha h₀) K * attachHead p R α ha h₀ e 0 =
      nativeHeadWithFault p R α ha h₀ e z.lane
        (resolved p (polynomialFourierWeights p α ha h₀ z.lane)
          (project z.lane (beforeTick z.tick)).length z.wire K) := by
  rw [Slot.operator, ← headCoordinateOp_mul, ← headCoordinateOp_mul,
    run_idle, nativeHeadWithFault_coordinate]

/-- Exact final branch for any declared idle on one of the four
active words. Both private banks and the live reference are retained. -/
noncomputable def Slot.branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : Slot I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (undoFirst p (polynomialFourierWeights p α ha h₀) *
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (zeroLabelCode α h₀ d) 1 *
      (z.operator p (polynomialFourierWeights p α ha h₀) K * attachHead p R α ha h₀ e 0)))

theorem Slot.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (z : Slot I) (K : DitOp) :
    ∃ g : HeadGateFault p, ∀ f : W,
      z.branch (R := R) p α ha h₀ e K f =
        (LocatedFault.initialGate z.lane g : LocatedFault p α ha h₀ e).branch p f := by
  refine ⟨resolved p (polynomialFourierWeights p α ha h₀ z.lane)
    (project z.lane (beforeTick z.tick)).length z.wire K, fun f => ?_⟩
  rw [Slot.branch, Slot.head_eq]
  rfl

end FTQCLean.AharonovBenOr.FactoryForwardClock
