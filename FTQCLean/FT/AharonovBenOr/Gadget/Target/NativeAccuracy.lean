/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataRotation
import FTQCLean.FT.AharonovBenOr.Gadget.Target.ActiveCompleteness

/-!
# Accuracy and count of the native locations

The number of native locations, reserve blocks for each rectangle, and examples of adaptive
computations at thirteen and seventeen sites.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Four separately prepared replacement blocks per native SUM

Each initial state is prepared by the five-block complementary factory
at the degree of the data in the current frame. The slots used for
the target's Fourier transformations are waits for the reserve. Faults
are selected from the very same draw as the syndrome copies and tails.
-/

section

open PreparedFactory RecoveryFaultSets NativeSource

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool) (d : Parts I p)

def spareAt : Port I p → Source I p
  | .inl a => birth () f.points f.inj f.nz (f.seeds (!b))
      (allocation (f.seeds (!b)) a) (d.init a) (d.init_tp a)
  | .inr (.inl q) => NativeSource.swap () f.points f.inj f.nz (f.seeds (!b)) q
      (d.atSwap q) (d.atSwap_tp q)
  | .inr (.inr (.inl q)) => NativeSource.last () f.points f.inj f.nz (f.seeds (!b))
      (terminalTick q) (d.detector q) (d.detector_tp q)
  | .inr (.inr (.inr i)) =>
    proceed (f.start (!b)) ⟨(d.rotation i).Index, fun j => place i ((d.rotation i).op j)⟩
      (place_gram i _ (d.rotation_tp i))

def spare (S : Finset (Port I p)) : Source I p :=
  if h : S.Nonempty then
    if S.card = 1 then f.spareAt b d h.choose else d.damaged S
  else f.start (!b)

theorem spare_clean (a : (f.spare b d ∅).Label) :
    ∃ c : ℂ, (f.spare b d ∅).ket a =
      c • syndromeTarget (zeroLabelCode f.points f.nz
        (if b then 2 * f.degree else f.degree)).toAddSubgroup := by
  have he : f.spare b d ∅ = f.start (!b) := by simp [spare]
  have h (s : Source I p) (hs : s = f.start (!b)) (i : s.Label) :
      ∃ c : ℂ, s.ket i = c • f.precursor (!b) := by
    subst s
    exact fresh_ideal () f.points f.inj f.nz (f.seeds (!b)) (f.sourceDegree_lt (!b)) i
  have hb : f.sourceDegree (!b) = if b then 2 * f.degree else f.degree := by
    cases b <;> rfl
  rw [← hb]
  exact h _ he a

theorem spare_single (l : Port I p) : f.spare b d {l} = f.spareAt b d l := by
  have hn := singleton_nonempty l
  rw [spare, dite_eq_left hn, ite_eq_left (card_singleton l), mem_singleton.mp hn.choose_spec]

variable {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

abbrev StockClock (w : Waits I p) :=
  f.PhysicalClock w ⊕ (Bool × Bool × Port I p)

abbrev StockLedger (w : Waits I p) (t : ℕ) :=
  (Fin t × f.StockClock w) ⊕ Sensor I p ⊕ I

def stockClock (w : Waits I p) (t : ℕ) (u : Fin t) :
    f.StockClock w ↪ f.StockLedger w t :=
  ⟨fun v => .inl (u, v), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

def stockRead (w : Waits I p) (t : ℕ) :
    ReadClock I p (f.StockLedger w t) where
  quantum := ⟨fun u => .inr (.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun u => .inr (.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

theorem stock_card (w : Waits I p) (t : ℕ) :
    Fintype.card (f.StockLedger w t) =
      Fintype.card (f.PhysicalLedger w t) + t * (4 * Fintype.card (Port I p)) := by
  have hh : Fintype.card (f.StockClock w) =
      Fintype.card (f.PhysicalClock w) + 4 * Fintype.card (Port I p) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hh, work_card,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  ring

def core (c : f.StockClock w ↪ A) : f.PhysicalClock w ↪ A :=
  ⟨fun v => c (.inl v), fun _ _ h => Sum.inl.inj (c.injective h)⟩

def reservePart (c : f.StockClock w ↪ A) (j b : Bool) : Port I p ↪ A :=
  ⟨fun v => c (.inr (j, b, v)), fun _ _ h =>
    (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (c.injective h))).2).2⟩

/-- All device choices are local. Arbitrary complete multi-mark sources
are included for both the syndrome and the reserve blocks. -/
structure Station (w : Waits I p) where
  sources : Bool → Bool → I → Parts I p
  reserves : Bool → Bool → Parts I p
  remaining : f.Devices w

def activate (c : f.StockClock w ↪ A) (F : Finset A) (d : f.Station w) : f.Apparatus w where
  parts := d.sources
  reserves j b := f.spare b (d.reserves j b) (hits (f.reservePart c j b) F)
  rest := d.remaining

end

end

section

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

/-!
## Measured adaptive native computation with real reserve sources

A failed reserve can affect only a data position whose private swap
is already charged. Thus the loss windows omit the reserve locations.
Their outcomes and Kraus indices remain in the physical computation.
No good-path event or rate bound is needed for a reserve by itself.
-/

section

def Strategy (hp : 0 < f.degree) : (t : ℕ) → (Fin t → f.StockClock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ a : f.Station w,
      (f.issued (f.core (c 0)) F (f.assemble hp (f.activate (c 0) F a))).Index →
        Strategy hp t (fun i => c i.succ) F

def control (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.StockClock w ↪ A) →
    (F : Finset A) → f.Strategy hp t c F → f.Control hp t (fun i => f.core (c i)) F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨f.activate (c 0) F a.1, fun l =>
      control hp (fun i => c i.succ) F (a.2 l)⟩

def static (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.StockClock w ↪ A) →
    (F : Finset A) → (Fin t → f.Station w) → f.Strategy hp t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨a 0, fun _ =>
      static hp (fun i => c i.succ) F (fun i => a i.succ)⟩

variable (c : Fin t → f.StockClock (withTurns w) ↪ A) (s : ReadClock I p A) (hp : 0 < f.degree)

def tested (i : Fin t) := f.core (c i)

structure StockRun (F : Finset A) where
  program : f.Strategy hp t c F
  read : ReadDevices s F

def issuedProgram (F : Finset A) (d : f.StockRun c s hp F) : f.Program t (f.tested c) F :=
  f.compileControl hp (f.tested c) F (f.control hp c F d.program)

local notation "Q" => (ZMod p × ZMod p)

variable {Ω R : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

def stockOutput (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (d : ∀ x : Finset A × Ω, f.StockRun c s hp x.1) (ψ : R × Q → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ x : Finset A × Ω, (law.pairWeight x : ℂ) • readoutCQ i
    (f.observedCircuit s x.1 (d x).read (f.realSequence (f.tested c) x.1
      (f.issuedProgram c s hp x.1 (d x))) ψ)

def expected (i : Fin n ≃ R × Q) (ψ : R × Q → ℂ) (t : ℕ) :=
  readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))

/-- Every temporal window is tested on the same physical draw.
Only the rates on the checked locations are needed. -/
theorem stocked_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.StockRun c s hp x.1) (ψ : R × Q → ℂ)
    (hr : ∀ l a, a ∈ f.checks (f.tested c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.stockOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * f.loss (f.tested c) s η := by
  simp only [stockOutput, observedCircuit_eq]
  exact f.checked_accuracy (f.tested c) s i law η hr
    (fun x => ⟨f.issuedProgram c s hp x.1 (d x), (d x).read⟩) ψ hψ

theorem stocked_quadratic (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.StockRun c s hp x.1) (ψ : R × Q → ℂ)
    (hk : f.budget = 1)
    (hr : ∀ l a, a ∈ f.checks (f.tested c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.stockOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * ((t * ((Fintype.card (f.PhysicalClock (withTurns w))).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2) := by
  rw [← f.loss_one (f.tested c) s hk η]
  exact f.stocked_accuracy c s hp i law η d ψ hr hψ

end

/-!
## A stocked thirteen-site instance

The checked subledger embeds the two detector banks and all periods
except their reserve factories. Even a draw hitting every reserve
port does not use up any of the single-fault allowances.
-/

def omissionsStock (hp : 0 < f.degree) (c : Fin t → f.StockClock (withTurns w) ↪ A)
    (s : ReadClock I p A) (F : Finset A) : f.StockRun c s hp F where
  program := f.static hp c F fun _ =>
    ⟨fun _ _ _ => omissions, fun _ _ => omissions, f.skip _⟩
  read := readSkip s F

def nonreserve (w : Waits I p) (t : ℕ) : f.PhysicalLedger w t ↪ f.StockLedger w t where
  toFun := Sum.map (Prod.map id Sum.inl) id
  inj' := by
    rintro (⟨u, v⟩ | b) (⟨u', v'⟩ | b') h <;> simp_all

open scoped _root_.Classical in
theorem checked_in_image (l : Tests I t) (a : f.StockLedger (withTurns w) t)
    (ha : a ∈ f.checks (f.tested (f.stockClock (withTurns w) t))
      (f.stockRead (withTurns w) t) l) : a ∈ Set.range (f.nonreserve (withTurns w) t) := by
  rcases l with ((u | (_ | _)) | ⟨u, j, b, i⟩)
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inl (u, v), rfl⟩
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inr (.inl v), rfl⟩
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inr (.inr v), rfl⟩
  · rw [checks] at ha
    split at ha
    · exact (notMem_empty _ ha).elim
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact ⟨.inl (u, .inl (j, ⟨b, i, v⟩)), rfl⟩

namespace Thirteen

attribute [local instance] prime

abbrev Stocked (t : ℕ) := frame.StockLedger (withTurns waits) t

open scoped _root_.Classical in
def stocked (t : ℕ) (F : Finset (Stocked t)) :
    frame.StockRun (frame.stockClock (withTurns waits) t)
      (frame.stockRead (withTurns waits) t) positive F :=
  frame.omissionsStock positive _ _ F

theorem stocked_count (t : ℕ) :
    Fintype.card (Stocked t) = Fintype.card (Occurrences t) +
      t * (52 + 4 * Fintype.card (Port (Fin 13) 17)) := by
  rw [frame.stock_card, live_count, Nat.mul_add, add_assoc]

end Thirteen

end

end

/-!
## A native rectangle supplied by fully clocked complementary factories

Each syndrome resource includes all active gates, waits in the live
interval, the terminal flag readouts, and one rotation per output dit.
Each encoded reserve is drawn from a separate unrotated factory.
All marks come from the same occurrence set.
-/

section

open PreparedFactory NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

/-- Reserve blocks enter directly in the current data basis.
The amplitude at each hidden outcome is retained coherently. -/
structure ReserveComponents {L : Type} (channel : L → Type 1) (I : Type)
    [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] where
  cuts : ∀ i, channel i
  damaged : Finset L → Source I p

abbrev ReserveDevice := ReserveComponents (f.LocalDevice (!b)) I p

variable [Nonempty I] (hp : 0 < f.degree)

def reserveTable (d : f.ReserveDevice b) :
    SourceTable (zeroLabelCode f.points f.nz (f.sourceDegree (!b))) (f.Internal (!b)) where
  clean := f.start (!b)
  single i := f.dispatch (!b) hp i (f.localChannel (!b) hp i (d.cuts i))
  multiple := d.damaged
  ideal := fresh_ideal () f.points f.inj f.nz (f.seeds (!b)) (f.sourceDegree_lt (!b))
  support i := f.dispatch_support (!b) hp i (f.localChannel (!b) hp i (d.cuts i))

variable {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

abbrev NativeClock (w : Waits I p) :=
  f.CompleteClock w ⊕ (Bool × (Σ b, f.Internal (!b)))

abbrev NativeLedger (w : Waits I p) (t : ℕ) :=
  (Fin t × f.NativeClock w) ⊕ Sensor I p ⊕ I

def nativeClock (w : Waits I p) (t : ℕ) (u : Fin t) :
    f.NativeClock w ↪ f.NativeLedger w t :=
  ⟨fun v => .inl (u, v), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

def nativeRead (w : Waits I p) (t : ℕ) : ReadClock I p (f.NativeLedger w t) where
  quantum := ⟨fun u => .inr (.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun u => .inr (.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

def testedClock (c : f.NativeClock w ↪ A) : f.CompleteClock w ↪ A :=
  ⟨fun v => c (.inl v), fun _ _ h => Sum.inl.inj (c.injective h)⟩

def reserveClock (c : f.NativeClock w ↪ A) (j b : Bool) : f.Internal (!b) ↪ A :=
  ⟨fun v => c (.inr (j, ⟨b, v⟩)), fun _ _ h =>
    eq_of_heq (Sigma.mk.inj (Prod.mk.inj (Sum.inr.inj (c.injective h))).2).2⟩

/-- Only physical port channels and complete replacements on multiply
damaged fresh sources are supplied. The good-path amplitude identities
are derived from their local supports and the scheduled gates. -/
structure StationComponents (Target Reserve : Bool → Type 1) (I : Type) (Rest : Type 1) where
  targets : Bool → (z : Bool) → I → Target z
  reserves : Bool → (z : Bool) → Reserve z
  rest : Rest

abbrev NativeStation (w : Waits I p) :=
  StationComponents f.Hardware f.ReserveDevice I (f.Devices w)

def runStation (c : f.NativeClock w ↪ A) (F : Finset A) (d : f.NativeStation w) :
    f.Workshop w f.FullPort where
  sources j z i := f.hardwareTable z hp (d.targets j z i)
  reserves j z := (f.reserveTable z hp (d.reserves j z)).select (hits (f.reserveClock c j z) F)
  rest := d.rest

end

end

section

open NativeSource RecoveryFaultSets

/-!
## Fully clocked adaptive polynomial SUM sequences

This single-level estimate concerns the complete measured output with
a retained reference, on an arbitrary initially encoded input. The
positive noise model is a joint law on physical marks and records.
Every hardware choice may depend on the draw, the side record, and
all earlier actual environment and work outcomes.
-/

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

def NativeStrategy (hp : 0 < f.degree) :
    (t : ℕ) → (Fin t → f.NativeClock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ a : f.NativeStation w,
      (f.issued (f.testedClock (c 0)) F (f.runStation hp (c 0) F a)).Index →
        NativeStrategy hp t (fun i => c i.succ) F

def nativeProgram (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.NativeClock w ↪ A) →
    (F : Finset A) → f.NativeStrategy hp t c F → f.Program t (fun i => f.testedClock (c i)) F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨f.runStation hp (c 0) F a.1, fun l =>
      nativeProgram hp (fun i => c i.succ) F (a.2 l)⟩

def nativeStatic (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.NativeClock w ↪ A) →
    (F : Finset A) → (Fin t → f.NativeStation w) → f.NativeStrategy hp t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨a 0, fun _ =>
      nativeStatic hp (fun i => c i.succ) F (fun i => a i.succ)⟩

variable (c : Fin t → f.NativeClock (withTurns w) ↪ A) (s : ReadClock I p A) (hp : 0 < f.degree)

def monitored (i : Fin t) := f.testedClock (c i)

def programAt (F : Finset A) (d : f.NativeStrategy hp t c F) : f.Program t (f.monitored c) F :=
  f.nativeProgram hp c F d

theorem nativeProgram_tp (F : Finset A) (d : f.NativeStrategy hp t c F) :
    (f.realSequence (f.monitored c) F (f.programAt c hp F d)).IsTP := by
  rw [f.realSequence_eq (f.monitored c) F (f.programAt c hp F d)]
  exact f.execute_tp (f.monitored c) F (f.programAt c hp F d)

structure NativeRun (F : Finset A) where
  program : f.NativeStrategy hp t c F
  read : ReadDevices s F

local notation "Q" => (ZMod p × ZMod p)

variable {Ω R : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

def nativeOutput (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (d : ∀ x : Finset A × Ω, f.NativeRun c s hp x.1) (ψ : R × Q → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ x : Finset A × Ω, (law.pairWeight x : ℂ) • readoutCQ i
    (f.observedCircuit s x.1 (d x).read (f.realSequence (f.monitored c) x.1
      (f.programAt c hp x.1 (d x).program)) ψ)

/-- Noise at every active location and live factory delay is selected
by a single physical draw. The rate bound is needed only at addresses
used in the tested windows. In particular reserve faults are free. -/
theorem native_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.NativeRun c s hp x.1) (ψ : R × Q → ℂ)
    (hr : ∀ l a, a ∈ f.checks (f.monitored c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.nativeOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * f.loss (f.monitored c) s η := by
  simp only [nativeOutput, observedCircuit_eq]
  exact f.checked_accuracy (f.monitored c) s i law η hr
    (fun x => ⟨f.programAt c hp x.1 (d x).program, (d x).read⟩) ψ hψ

theorem native_quadratic (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω) (η : ℝ)
    (d : ∀ x : Finset A × Ω, f.NativeRun c s hp x.1) (ψ : R × Q → ℂ)
    (hk : f.budget = 1)
    (hr : ∀ l a, a ∈ f.checks (f.monitored c) s l → law.rates a ≤ η)
    (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    traceNorm (f.nativeOutput c s hp i law d ψ - expected i ψ t) ≤
      2 * ((t * ((Fintype.card (f.CompleteClock (withTurns w))).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2) := by
  rw [← f.loss_one (f.monitored c) s hk η]
  exact f.native_accuracy c s hp i law η d ψ hr hψ

end

/-!
## Counting the native locations from live wire sets

Every clocked gate contributes one active occurrence. At that tick,
every live wire outside the gate's ports contributes another occurrence.
No idle on a retired wire or on a not-yet-allocated wire is counted.
-/

section

open FactoryWireClock (live through operation ports IsWait)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool) {w : Waits I p} {t : ℕ}

def waitingWires (i : f.Active b) : Finset (FactoryWireClock.Wire p I) :=
  live p (through p i) \ ports p (operation p i)

theorem waitingWires_iff (i : f.Active b) (x : FactoryWireClock.Wire p I) :
    x ∈ f.waitingWires b i ↔ IsWait p i x :=
  mem_sdiff

private def groupByTick {T X : Type} (P : T → X → Prop) (L : T → Finset X)
    (h : ∀ i x, x ∈ L i ↔ P i x) :
    {v : T × X // P v.1 v.2} ≃ Σ i, ↥(L i) where
  toFun x := ⟨x.val.1, x.val.2, (h _ _).mpr x.property⟩
  invFun x := ⟨(x.1, x.2.val), (h _ _).mp x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def waitEquiv : f.Idle b ≃ Σ i : f.Active b, ↥(f.waitingWires b i) :=
  groupByTick (IsWait p) (f.waitingWires b) (f.waitingWires_iff b)

def sourceSize : ℕ :=
  (f.FactorySteps b).length + ∑ i : f.Active b, (f.waitingWires b i).card

theorem internal_card : Fintype.card (f.Internal b) = f.sourceSize b := by
  rw [Fintype.card_sum, Fintype.card_congr (f.waitEquiv b), Fintype.card_sigma]
  simp only [sourceSize, Active, FactoryWireClock.Occurrence, Fintype.card_fin,
    Fintype.card_coe]

theorem complete_card (w : Waits I p) :
    Fintype.card (f.CompleteClock w) =
      2 * Fintype.card I * (f.sourceSize false + f.sourceSize true + 2 * Fintype.card I) +
        Fintype.card (f.Clock w) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
    Fintype.sum_bool, Fintype.card_prod, Fintype.card_prod,
    show Fintype.card (f.FullPort true) = f.sourceSize true + Fintype.card I by
      rw [Fintype.card_sum, internal_card],
    show Fintype.card (f.FullPort false) = f.sourceSize false + Fintype.card I by
      rw [Fintype.card_sum, internal_card]]
  ring

theorem native_card (w : Waits I p) (t : ℕ) :
    Fintype.card (f.NativeLedger w t) =
      t * (Fintype.card (f.CompleteClock w) + 2 * (f.sourceSize false + f.sourceSize true)) +
        3 * Fintype.card I := by
  have hh : Fintype.card (f.NativeClock w) =
      Fintype.card (f.CompleteClock w) + 2 * (f.sourceSize false + f.sourceSize true) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
      Fintype.sum_bool]
    simp only [internal_card, Bool.not_true, Bool.not_false]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hh,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  ring

def essential (w : Waits I p) (t : ℕ) : f.CompleteLedger w t ↪ f.NativeLedger w t where
  toFun := Sum.map (Prod.map id Sum.inl) id
  inj' := by
    rintro (⟨u, v⟩ | b) (⟨u', v'⟩ | b') h <;> simp_all

theorem checks_property {G : Bool → Type} [∀ b, Fintype (G b)] {A : Type}
    (c : Fin t → f.SuppliedClock w G ↪ A) (s : ReadClock I p A) (P : A → Prop)
    (hc : ∀ i v, P (c i v)) (hq : ∀ v, P (s.quantum v)) (hl : ∀ v, P (s.classical v))
    (l : Tests I t) (a : A) (ha : a ∈ f.checks c s l) : P a := by
  rcases l with ((u | (_ | _)) | ⟨u, j, b, i⟩)
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hc _ _
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hq _
  · rw [checks] at ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hl _
  · rw [checks] at ha
    split at ha
    · exact (notMem_empty _ ha).elim
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact hc u (.inl (j, ⟨b, i, v⟩))

open scoped _root_.Classical in
theorem monitored_in_image (l : Tests I t) (a : f.NativeLedger (withTurns w) t)
    (ha : a ∈ f.checks (f.monitored (f.nativeClock (withTurns w) t))
      (f.nativeRead (withTurns w) t) l) : a ∈ Set.range (f.essential (withTurns w) t) :=
  f.checks_property (f.monitored (f.nativeClock (withTurns w) t))
    (f.nativeRead (withTurns w) t) (fun x => x ∈ Set.range (f.essential (withTurns w) t))
    (fun i v => ⟨.inl (i, v), rfl⟩)
    (fun v => ⟨.inr (.inl v), rfl⟩) (fun v => ⟨.inr (.inr v), rfl⟩) l a ha

end

end

/-!
## Inhabited hardware and an explicit field of order 17

These replacements use identity operations on occupied gate ports
and allow a failed initializer to emit any fixed field symbol.
The theorem for general hardware also includes arbitrary coherent
one-dit channels and arbitrary local Kraus environments.
-/

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

def omitDevice (a : ZMod p) : (i : f.Internal b) → f.LocalDevice b i
  | .inl i => f.omitActive b i a
  | .inr _ => ⟨Unit, fun _ => 1, FactoryMass.MatrixTP.singleton⟩

def omitHardware (a : ZMod p) : f.Hardware b where
  cuts := f.omitDevice b a
  rotation _ := KrausFamily.single 1
  complete _ := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  damaged _ := Source.uniform ⊥

def omitReserve (a : ZMod p) : f.ReserveDevice b where
  cuts := f.omitDevice (!b) a
  damaged _ := Source.uniform ⊥

variable [Nonempty I] {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}

def omitted (hp : 0 < f.degree) (c : Fin t → f.NativeClock (withTurns w) ↪ A)
    (s : ReadClock I p A) (F : Finset A) (a : ZMod p) : f.NativeRun c s hp F where
  program := f.nativeStatic hp c F fun _ =>
    ⟨fun _ z _ => f.omitHardware z a, fun _ z => f.omitReserve z a, f.skip _⟩
  read := readSkip s F

namespace Thirteen

attribute [local instance] prime

abbrev AllLocations (t : ℕ) := frame.NativeLedger (withTurns waits) t

open scoped _root_.Classical in
def allLocations (t : ℕ) (F : Finset (AllLocations t)) (a : ZMod 17) :
    frame.NativeRun (frame.nativeClock (withTurns waits) t)
      (frame.nativeRead (withTurns waits) t) positive F :=
  frame.omitted positive _ _ F a

theorem total_count (t : ℕ) :
    Fintype.card (AllLocations t) =
      t * (Fintype.card (frame.Clock (withTurns waits)) +
        28 * (frame.sourceSize false + frame.sourceSize true) + 676) + 39 := by
  rw [frame.native_card, frame.complete_card, Fintype.card_fin]
  ring

end Thirteen

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
