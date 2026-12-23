/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ForwardClock

/-!
# Long-lived second and fifth words before the inverse layer

The fifth word is held by the forward head. After the head, both
words are held by the preliminary copy/allocator/compiler and the
three-port coupling. Their next active gates are different: the
second word is a paired copy source and the fifth enters selection.
-/

open Matrix
open scoped Kronecker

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
