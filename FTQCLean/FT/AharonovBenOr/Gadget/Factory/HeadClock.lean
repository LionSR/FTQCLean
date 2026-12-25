/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TailClock

/-!
# The forward clock of the active words

Waits of the words that enter the forward layer and of the words held until the inverse layer.
-/

open Matrix
open scoped Kronecker

/-!
## The forward clock on the four active factory words

The physical register already holds five prepared words. The two SUMs
and two forward Fourier layers are expanded in the native layer order.
The active gate occurs before the idle at a tick. The fault is charged
on its own wire, and its replacement retains the precise gate ports.
-/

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

/-!
## Long-lived second and fifth words before the inverse layer

The fifth word is held by the forward head. After the head, both
words are held by the preliminary copy/allocator/compiler and the
three-port coupling. Their next active gates are different: the
second word is a paired copy source and the fifth enters selection.
-/

namespace FTQCLean.AharonovBenOr.FactoryEarlyLifetimes

open PreparedFactory
open FactoryFrontierClock (HeldCut CouplingTick onHeldInput onHeldOutput)
open PrivateRejectionFlags (LiveData SpareBank splitFlags flags)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "S" => Spectators R I p
local notation "Held" => LiveData S I p
local notation "CellHeld" => PrivateRejectionFlags.Spectator S I p
local notation "B" => PreBank I p

local instance : DecidableEq S := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq B := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance
local instance : Fintype CellHeld := inferInstance

/-- The two wires held across the preliminary and coupling stages.
Only the fifth is held throughout the forward head. -/
inductive Word where
  | second
  | spare

private noncomputable def spectatorWord (s : Word) (i : I) (K : DitOp) : Matrix S S ℂ :=
  let P := ManyBody.placeAt (X := fun _ : I => ZMod p) i K
  match s with
  | .second => ((1 : Matrix R R ℂ) ⊗ₖ P) ⊗ₖ (1 : Matrix W W ℂ)
  | .spare => (1 : Matrix (R × W) (R × W) ℂ) ⊗ₖ P

private def heldBasis : Held ≃ (W × W) × S where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def duringPreliminary (E : Matrix S S ℂ) : Matrix Held Held ℂ :=
  ((1 : Matrix (W × W) (W × W) ℂ) ⊗ₖ E).submatrix (heldBasis p) (heldBasis p)

private def couplingBasis : CellHeld ≃ (W × SpareBank I p) × S where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun x := ((x.2, x.1.1), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def duringCoupling (E : Matrix S S ℂ) : Matrix CellHeld CellHeld ℂ :=
  ((1 : Matrix (W × SpareBank I p) (W × SpareBank I p) ℂ) ⊗ₖ E).submatrix
    (couplingBasis p) (couplingBasis p)

omit [Fintype R] [DecidableEq R] in
private theorem preliminary_eq_coupling (E : Matrix S S ℂ) :
    onHeldOutput p (duringPreliminary p E) = couplingHeld p (duringCoupling p E) := by
  ext ⟨⟨⟨⟨s, a⟩, c⟩, d⟩, bank⟩ ⟨⟨⟨⟨t, a'⟩, c'⟩, d'⟩, bank'⟩
  let A := a = a' ∧ c = c'
  let D := d = d'
  let K := bank = bank'
  let F := flags p bank = flags p bank'
  let V := (splitFlags p bank).1 = (splitFlags p bank').1
  have hK : K ↔ V ∧ F := by
    change bank = bank' ↔ _
    rw [← (splitFlags p).apply_eq_iff_eq]
    exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
  change (1 : Matrix (W × B) (W × B) ℂ) (d, bank) (d', bank') *
    ((1 : Matrix (W × W) (W × W) ℂ) (a, c) (a', c') * E s t) =
    (1 : Matrix ((W × W) × W) ((W × W) × W) ℂ)
      ((flags p bank, a), c) ((flags p bank', a'), c') *
      ((1 : Matrix (W × SpareBank I p) (W × SpareBank I p) ℂ)
        (d, (splitFlags p bank).1) (d', (splitFlags p bank').1) * E s t)
  simp only [Matrix.one_apply, Prod.mk.injEq]
  change (if D ∧ K then 1 else 0) * ((if A then 1 else 0) * E s t) =
    (if (F ∧ a = a') ∧ c = c' then 1 else 0) * ((if D ∧ V then 1 else 0) * E s t)
  simp only [hK, and_assoc]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> by_cases hd : D <;>
    by_cases hf : F <;> by_cases hv : V <;> simp [A, ha, hc, hd, hf, hv]

private theorem couplingPart_commutes (t : CouplingTick (I := I) p) (b : Bool)
    (E : Matrix S S ℂ) :
    Commute (t.part p b) (onHeldOutput p (duringPreliminary p E)) := by
  rw [preliminary_eq_coupling, CouplingTick.part]
  exact couplingHeld_commute p _ _

private theorem nativeControl_commutes (E : Matrix S S ℂ) :
    Commute (PrivateRejectionFlags.nativeControl p S 1)
      (onHeldOutput p (duringPreliminary p E)) := by
  rw [preliminary_eq_coupling, ← couplingOp_ideal]
  exact couplingHeld_commute p _ _

/-- A chronological wait on a physically held second or fifth word.
The spare also has an idle at every forward gate occurrence. -/
inductive Slot (C : Set W)
  | headSpare (tick : Fin (FactoryForwardClock.schedule I).length)
  | preliminary (cut : HeldCut p C) (wire : Word)
  | coupling (tick : CouplingTick (I := I) p) (wire : Word)

def Slot.wire {C : Set W} (s : Slot p C) : Word :=
  match s with
  | .headSpare _ => .spare
  | .preliminary _ w | .coupling _ w => w

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] [Fact p.Prime] in
private theorem headGrid_eq (a b c d a' b' c' d' : W) :
    (fun j => ((a j, b j), (c j, d j))) = (fun j => ((a' j, b' j), (c' j, d' j))) ↔
      (a = a' ∧ b = b') ∧ c = c' ∧ d = d' := by
  simp only [funext_iff, Prod.mk.injEq, forall_and]

omit [Fintype R] [Fact p.Prime] in
private theorem headSpare_reindex (i : I) (K : DitOp) :
    FactoryForwardClock.onHeadSpare (R := R) p
        ((1 : Matrix R R ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => ZMod p) i K) =
      onHeldInput p (duringPreliminary p (spectatorWord p .spare i K)) := by
  ext ⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, c⟩, d⟩ ⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, c'⟩, d'⟩
  let P := ManyBody.placeAt (X := fun _ : I => ZMod p) i K e e'
  change (1 : Matrix (I → (ZMod p × ZMod p) × (ZMod p × ZMod p)) _ ℂ)
      (fun j => ((a j, b j), (c j, d j))) (fun j => ((a' j, b' j), (c' j, d' j))) *
      ((1 : Matrix R R ℂ) r r' * P) =
    (1 : Matrix W W ℂ) d d' * ((1 : Matrix (W × W) (W × W) ℂ) (a, c) (a', c') *
      ((1 : Matrix (R × W) (R × W) ℂ) (r, b) (r', b') * P))
  simp only [Matrix.one_apply, headGrid_eq, Prod.mk.injEq]
  let A := a = a'
  let B' := b = b'
  let C := c = c'
  let D := d = d'
  let RR := r = r'
  change (if (A ∧ B') ∧ C ∧ D then 1 else 0) * ((if RR then 1 else 0) * P) =
    (if D then 1 else 0) *
      ((if A ∧ C then 1 else 0) * ((if RR ∧ B' then 1 else 0) * P))
  by_cases ha : A <;> by_cases hb : B' <;> by_cases hc : C <;> by_cases hd : D <;>
    by_cases hr : RR <;> simp [ha, hb, hc, hd, hr]

private noncomputable def beforeInverse (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (z : Slot p (zeroLabelCode α h₀ d : Set W)) (i : I) (K : DitOp) :
    Matrix (WithPreBank R I p) R ℂ :=
  let C : Set W := zeroLabelCode α h₀ d
  let E := duringPreliminary p (spectatorWord (R := R) p (z.wire p) i K)
  let P := PrivateRejectionFlags.prepare p Held C
  let U := PrivateRejectionFlags.nativeControl p S 1
  let H := nativeHead p R α ha h₀ e 0
  match z with
  | .headSpare tick =>
    let layer := FactoryForwardClock.headPart p (polynomialFourierWeights p α ha h₀) tick
    let Ehead := FactoryForwardClock.onHeadSpare p
      ((1 : Matrix R R ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => ZMod p) i K)
    U * (P * (layer false * Ehead * layer true * attachHead p R α ha h₀ e 0))
  | .preliminary cut _ => U * (cut.columnsWithHeld p C E * H)
  | .coupling tick _ => tick.part p false * onHeldOutput p E * tick.part p true * (P * H)

/-- The complete amplitude at the input to the inverse layer. The
postponed operator changes the same physical word and nothing in the
active or workspace records at that boundary. -/
theorem beforeInverse_eq (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : Slot p (zeroLabelCode α h₀ d : Set W))
    (i : I) (K : DitOp) :
    beforeInverse (R := R) p α ha h₀ e z i K =
      onHeldOutput p (duringPreliminary p (spectatorWord p (z.wire p) i K)) *
        FactoryInverseClock.inverseInput p α ha h₀ e := by
  cases z with
  | headSpare tick =>
    simp only [beforeInverse, Slot.wire]
    rw [(FactoryForwardClock.headPart_commutes_spare p _ _ _ _).eq,
      Matrix.mul_assoc (FactoryForwardClock.onHeadSpare p _) (FactoryForwardClock.headPart p _ _ _),
      Matrix.mul_assoc (FactoryForwardClock.onHeadSpare p _) (_ * _),
      FactoryForwardClock.headPart_native, headSpare_reindex,
      ← Matrix.mul_assoc (PrivateRejectionFlags.prepare p Held _),
      FactoryFrontierClock.prepare_transport,
      Matrix.mul_assoc, ← Matrix.mul_assoc (PrivateRejectionFlags.nativeControl p S 1),
      (nativeControl_commutes p _).eq, Matrix.mul_assoc]
    simp only [FactoryInverseClock.inverseInput, PrivateRejectionFlags.prepareAndControl,
      Matrix.mul_assoc]
  | preliminary cut s =>
    simp only [beforeInverse, Slot.wire]
    rw [cut.push, Matrix.mul_assoc, ← Matrix.mul_assoc,
      (nativeControl_commutes p _).eq, Matrix.mul_assoc]
    simp only [FactoryInverseClock.inverseInput, PrivateRejectionFlags.prepareAndControl,
      Matrix.mul_assoc]
  | coupling tick s =>
    simp only [beforeInverse, Slot.wire]
    rw [(couplingPart_commutes p tick false _).eq, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (tick.part p false), tick.compose]
    simp only [FactoryInverseClock.inverseInput, PrivateRejectionFlags.prepareAndControl,
      Matrix.mul_assoc]

private theorem one_prod_apply {A D : Type} [DecidableEq A] [DecidableEq D]
    (a b : A) (c d : D) :
    (1 : Matrix (A × D) (A × D) ℂ) (a, c) (b, d) =
      (1 : Matrix A A ℂ) a b * (1 : Matrix D D ℂ) c d := by
  rw [← Matrix.one_kronecker_one, Matrix.kronecker_apply]

open PairedReplacement (Probe packProbe)

omit [Fintype I] [DecidableEq I] [Fintype R] [Fact p.Prime] in
private theorem packProbe_eq (b c b' c' : W) :
    packProbe p b c = packProbe p b' c' ↔ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (false, i), funext fun i => congrFun h (true, i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype R] [DecidableEq R] [Fact p.Prime] in
private theorem secondProbe_apply (i : I) (K : DitOp) (b c b' c' : W) :
    ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) (false, i) K
        (packProbe p b c) (packProbe p b' c') =
      ManyBody.placeAt (X := fun _ : I => ZMod p) i K b b' * (1 : Matrix W W ℂ) c c' := by
  simp only [ManyBody.placeAt_apply, Matrix.one_apply]
  let P := ∀ k ≠ i, b k = b' k
  let Q := c = c'
  have hp : (∀ t : Bool × I, t ≠ (false, i) →
      packProbe p b c t = packProbe p b' c' t) ↔ P ∧ Q := by
    constructor
    · intro h
      exact ⟨fun k hk => h (false, k) (fun he => hk (congrArg Prod.snd he)),
        funext fun k => h (true, k) (by simp)⟩
    · rintro ⟨h, hc⟩ ⟨port, k⟩ ht
      cases port
      · exact h k (fun e => ht (congrArg (false, ·) e))
      · exact congrFun hc k
  simp only [hp]
  change (if P ∧ Q then K (b i) (b' i) else 0) =
    (if P then K (b i) (b' i) else 0) * (if Q then 1 else 0)
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private noncomputable def inInverse (s : Word) (i : I) (K : DitOp) :
    Matrix (FirstRest R I p) (FirstRest R I p) ℂ :=
  match s with
  | .second => FactoryInverseClock.probeWait p (false, i) K
  | .spare => FactoryInverseClock.spareWait p i K

omit [Fintype R] in
private theorem inverse_reindex (s : Word) (i : I) (K : DitOp) :
    onHeldOutput (R := R) p (duringPreliminary p (spectatorWord p s i K)) =
      FactoryInverseClock.restOp p (inInverse p s i K) := by
  ext ⟨⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, c⟩, d⟩, bank⟩ ⟨⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, c'⟩, d'⟩, bank'⟩
  let E := (1 : Matrix (TailReference R I p) (TailReference R I p) ℂ)
      ((r, d), bank) ((r', d'), bank')
  let Q := (1 : Matrix (Probe I p) (Probe I p) ℂ) (packProbe p b c) (packProbe p b' c')
  have hQ : Q = (1 : Matrix W W ℂ) b b' * (1 : Matrix W W ℂ) c c' := by
    simp only [Q, Matrix.one_apply, packProbe_eq]
    by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [hb, hc]
  cases s with
  | second =>
    let M := ManyBody.placeAt (X := fun _ : I => ZMod p) i K b b'
    let P := ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) (false, i) K
      (packProbe p b c) (packProbe p b' c')
    change (1 : Matrix (W × B) (W × B) ℂ) (d, bank) (d', bank') *
      ((1 : Matrix (W × W) (W × W) ℂ) (a, c) (a', c') *
        (((1 : Matrix R R ℂ) r r' * M) * (1 : Matrix W W ℂ) e e')) =
      (1 : Matrix W W ℂ) a a' * (((1 : Matrix W W ℂ) e e' * P) * E)
    rw [show P = M * (1 : Matrix W W ℂ) c c' from secondProbe_apply p i K b c b' c']
    simp only [E, one_prod_apply]
    ring
  | spare =>
    let M := ManyBody.placeAt (X := fun _ : I => ZMod p) i K e e'
    change (1 : Matrix (W × B) (W × B) ℂ) (d, bank) (d', bank') *
      ((1 : Matrix (W × W) (W × W) ℂ) (a, c) (a', c') *
        ((1 : Matrix (R × W) (R × W) ℂ) (r, b) (r', b') * M)) =
      (1 : Matrix W W ℂ) a a' * ((M * Q) * E)
    rw [hQ]
    simp only [E, one_prod_apply]
    ring

/-- A single long-lived wait in the actual forward, preliminary, or
coupling stage, followed by the original inverse and paired tail. -/
noncomputable def Slot.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : Slot p (zeroLabelCode α h₀ d : Set W))
    (i : I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (undoFirst p (polynomialFourierWeights p α ha h₀) *
    beforeInverse p α ha h₀ e z i K)

/-- Same unnormalized branch as an idle on the unchanged physical wire
at entry to the inverse layer. The suffix still includes the wire's
next active touch. -/
theorem Slot.branch_eq (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : Slot p (zeroLabelCode α h₀ d : Set W))
    (i : I) (K : DitOp) (f : W) :
    z.branch (R := R) p α ha h₀ e i K f =
      match z.wire p with
      | .second => FactoryInverseClock.probeBranch p α ha h₀ e ⟨0, by omega⟩ (false, i) K f
      | .spare => FactoryInverseClock.spareBranch p α ha h₀ e ⟨0, by omega⟩ i K f := by
  rw [Slot.branch, beforeInverse_eq, inverse_reindex, ← Matrix.mul_assoc]
  cases h : z.wire p <;>
    simp only [inInverse, FactoryInverseClock.probeBranch, FactoryInverseClock.spareBranch,
      FactoryInverseClock.heldWait_pull]

theorem Slot.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (z : Slot p (zeroLabelCode α h₀ d : Set W)) (i : I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      z.branch (R := R) p α ha h₀ e i K f = r.branch p f := by
  cases h : z.wire p with
  | second =>
    obtain ⟨r, hr⟩ := FactoryInverseClock.probeBranch_resolve (R := R) p α ha h₀ e
      ⟨0, by omega⟩ (false, i) K
    exact ⟨r, fun f => by simpa only [z.branch_eq p α ha h₀ e i K f, h] using hr f⟩
  | spare =>
    obtain ⟨r, hr⟩ := FactoryInverseClock.spareBranch_resolve (R := R) p α ha h₀ e
      ⟨0, by omega⟩ i K
    exact ⟨r, fun f => by simpa only [z.branch_eq p α ha h₀ e i K f, h] using hr f⟩

/-- One declared idle in the early serial stages. It is either on an
active forward word, a long-lived held word, or one of the previously
certified preliminary-bank and coupling ports. -/
inductive Idle (C : Set W)
  | forward (slot : FactoryForwardClock.Slot I)
  | held (slot : Slot p C) (i : I)
  | frontier (slot : FactoryFrontierClock.Idle p C)

/-- The native branch after the single local replacement. -/
noncomputable def Idle.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (idle : Idle p (zeroLabelCode α h₀ d : Set W))
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  match idle with
  | .forward slot => slot.branch p α ha h₀ e K f
  | .held slot i => slot.branch p α ha h₀ e i K f
  | .frontier slot => slot.branch p α ha h₀ e K f

/-- One actual gate replacement preserves all final reports for any
idle in this declared index, regardless of its stage. -/
theorem Idle.resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (idle : Idle p (zeroLabelCode α h₀ d : Set W)) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W,
      idle.branch (R := R) p α ha h₀ e K f = r.branch p f := by
  cases idle with
  | forward slot =>
    obtain ⟨g, h⟩ := slot.resolve (R := R) p α ha h₀ e K
    exact ⟨.initialGate slot.lane g, h⟩
  | held slot i => exact slot.resolve p α ha h₀ e i K
  | frontier slot => exact slot.resolve p α ha h₀ e K

/-- Under the existing supplied correction hypotheses, the selected
logical zero factor survives a single declared early idle. The
coherent registers remain part of the joint residual amplitude. -/
theorem Idle.logicalZero [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (idle : Idle p (zeroLabelCode α h₀ d : Set W)) (K : DitOp) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x v y, correctSlice p α ha h₀ d
        (fun a => (idle.branch p α ha h₀ e K t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a)) ((x, v), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (v, y) := by
  obtain ⟨r, hr⟩ := idle.resolve (R := R) p α ha h₀ e K
  simpa only [hr] using locatedFault_logicalZero p α ha h₀ e hm hd r ψ

end FTQCLean.AharonovBenOr.FactoryEarlyLifetimes
