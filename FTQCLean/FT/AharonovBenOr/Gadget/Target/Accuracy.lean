/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.FactoryRecovery

/-!
# Accuracy of rectangles with their own factories

The wiring of the factories for a two-block rectangle, the measured reference instrument, and error
bounds that include the factory clocks.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Complementary factory dimensions for the two syndrome extractions

The first target requires a zero-label degree-2d word, the rotated
target a degree-d word. Both are changed into the appropriate
syndrome superposition by the same physical Fourier layer.
-/

section

open PreparedFactory RecoveryFaultSets NativeSource RecoveryVerifiedTarget RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

def sourceDegree (b : Bool) : ℕ := if b then f.degree else 2 * f.degree

omit [DecidableEq I] in
theorem sourceDegree_lt (b : Bool) : f.sourceDegree b < Fintype.card I := by
  rw [sourceDegree, f.length]
  split <;> omega

omit [DecidableEq I] in
theorem sourceDegree_pos (hp : 0 < f.degree) (b : Bool) : 1 ≤ f.sourceDegree b := by
  unfold sourceDegree
  split <;> omega

/-- Each complementary factory is born at the actual coefficient ports. -/
def seeds (b : Bool) : Fin (f.sourceDegree b) ↪ I :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact (f.sourceDegree_lt b).le))

def precursor (b : Bool) : (I → ZMod p) → ℂ :=
  syndromeTarget (zeroLabelCode f.points f.nz (f.sourceDegree b)).toAddSubgroup

theorem rotate_precursor (b : Bool) :
    (weightedFourierCircuit p f.weights).op *ᵥ f.precursor b =
      syndromeTarget (f.targetCode b).toAddSubgroup := by
  rw [precursor, ← FactoryProbes.labelZero_eq]
  cases b
  · exact polynomialFourier_zeroLabel_twiceDegree_eq_target f.points f.inj f.nz f.length
  · exact polynomialFourier_zeroLabel_eq_twiceDegree_target f.points f.inj f.nz f.length

theorem source_clean (b : Bool) (s : Source I p)
    (h : ∀ a, ∃ t : ℂ, s.ket a = t • f.precursor b) :
    ∀ a, ∃ t : ℂ, (rotate f.weights s).ket a =
      t • syndromeTarget (f.targetCode b).toAddSubgroup := by
  intro a
  obtain ⟨t, ht⟩ := h a
  change ∃ _, (weightedFourierCircuit p f.weights).op *ᵥ s.ket a = _
  rw [ht, Matrix.mulVec_smul, f.rotate_precursor]
  exact ⟨t, rfl⟩

theorem source_local (b : Bool) (s : Source I p)
    (h : ∀ a, SelectedSupport p (f.precursor b) (s.ket a)) :
    ∀ a, SelectedSupport p (syndromeTarget (f.targetCode b).toAddSubgroup)
      ((rotate f.weights s).ket a) := by
  intro a
  have hh := rotate_support p .forward f.weights (h a)
  rw [fourierLayer_forward, f.rotate_precursor] at hh
  exact hh

end

end

/-!
## Physical factory wiring for the two-block leading rectangle

There are four separately clocked banks. The cut for a mark is
selected internally by its physical address. Only local Kraus devices
are supplied to the compiler. Every clean and single-mark support
claim is derived for all actual flag and workspace labels.
-/

section

open PreparedFactory RecoveryFaultSets NativeSource

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

def start : Source I p := fresh () f.points f.inj f.nz (f.seeds b)

theorem started :
    ∀ a, ∃ t : ℂ, (rotate f.weights (f.start b)).ket a =
      t • syndromeTarget (f.targetCode b).toAddSubgroup :=
  f.source_clean b _ (fresh_ideal () f.points f.inj f.nz (f.seeds b) (f.sourceDegree_lt b))

variable (d : Parts I p)

def atPort : Port I p → Source I p
  | .inl l => rotate f.weights
    (birth () f.points f.inj f.nz (f.seeds b) (allocation (f.seeds b) l) (d.init l) (d.init_tp l))
  | .inr (.inl q) => rotate f.weights
    (NativeSource.swap () f.points f.inj f.nz (f.seeds b) q (d.atSwap q) (d.atSwap_tp q))
  | .inr (.inr (.inl q)) => rotate f.weights
    (NativeSource.last () f.points f.inj f.nz (f.seeds b) (terminalTick q)
      (d.detector q) (d.detector_tp q))
  | .inr (.inr (.inr i)) =>
    badRotation f.weights (f.start b) i (d.rotation i) (d.rotation_tp i)

theorem atPort_support (hp : 0 < f.degree) (u : Port I p) :
    ∀ a, SelectedSupport p (syndromeTarget (f.targetCode b).toAddSubgroup)
      ((f.atPort b d u).ket a) := by
  rcases u with l | (q | (q | i))
  · exact f.source_local b _ (birth_support () f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) (allocation (f.seeds b) l)
      (d.init l) (d.init_tp l))
  · exact f.source_local b _ (swap_support () f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_lt b) q (d.atSwap q) (d.atSwap_tp q) (d.select.supported q))
  · exact f.source_local b _ (last_support () f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_lt b) (terminalTick q) (d.detector q) (d.detector_tp q))
  · exact rotation_support f.weights (f.start b) i (d.rotation i) (d.rotation_tp i) (f.started b)

def factory (hp : 0 < f.degree) : SourceTable (f.targetCode b) (Port I p) where
  clean := rotate f.weights (f.start b)
  single := f.atPort b d
  multiple := d.damaged
  ideal := f.started b
  support := f.atPort_support b d hp

/-- Raw fault devices for one pair of physical leading corrections
and the following transversal SUM. -/
structure Apparatus (w : Waits I p) where
  parts : Bool → Bool → I → Parts I p
  reserves : Bool → Bool → Source I p
  rest : f.Devices w

def assemble (hp : 0 < f.degree) {w : Waits I p} (a : f.Apparatus w) :
    f.Workshop w (fun _ => Port I p) where
  sources j b i := f.factory b (a.parts j b i) hp
  reserves := a.reserves
  rest := a.rest

end

end

/-!
## Repeated supplied SUMs, without intermediate ideal resets

Each branch of the controller receives the full physical record.
The amplitudes can change their error supports between terms and
between rounds. Previous marks never enter the fresh error count.
-/

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]
  {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

def Program : (t : ℕ) → (Fin t → f.SuppliedClock w G ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ d : f.Workshop w G, (f.issued (c 0) F d).Index →
      Program t (fun i => c i.succ) F

def program : {t : ℕ} → (c : Fin t → f.SuppliedClock w G ↪ A) → (F : Finset A) →
    (Fin t → f.Workshop w G) → f.Program t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, d =>
    ⟨d 0, fun _ => program (fun i => c i.succ) F (fun i => d i.succ)⟩

def execute : {t : ℕ} → (c : Fin t → f.SuppliedClock w G ↪ A) → (F : Finset A) →
    f.Program t c F → KrausFamily W W
  | 0, _, _, _ => KrausFamily.single 1
  | _ + 1, c, F, d => follow (f.issued (c 0) F d.1)
      (fun a => execute (fun i => c i.succ) F (d.2 a))

variable (c : Fin t → f.SuppliedClock w G ↪ A) (F : Finset A) (d : f.Program t c F)

theorem execute_tp : (f.execute c F d).IsTP := by
  induction t with
  | zero =>
    rw [execute, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  | succ t ih =>
    rw [execute]
    exact follow_tp _ _ (f.issued_tp _ _ _) (fun _ => ih _ _)

def Within : Prop := ∀ i, (hits (c i) F).card ≤ f.budget ∧ f.NoDouble (c i) F

theorem execute_tier [Finite R] (a : (f.execute c F d).Index) (h : f.Within c F)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ tier f.budget (f.code ψ)) :
    onPair ((f.execute c F d).op a) u ∈
      tier f.budget (f.code (sumLabels^[t] ψ)) := by
  induction t generalizing ψ u with
  | zero =>
    have he : onPair ((f.execute c F d).op a) u = u := by
      funext y
      change ((1 : Matrix W W ℂ).mulVec (fun x => u (y.1, x))) y.2 = _
      rw [one_mulVec]
    rw [he]
    exact hu
  | succ t ih =>
    let K := f.issued (c 0) F d.1
    let L := fun a : K.Index => f.execute (fun i => c i.succ) F (d.2 a)
    change onPair ((L a.1).op a.2 * K.op a.1) u ∈ _
    rw [onPair_mul, Function.iterate_succ_apply]
    apply ih (fun i => c i.succ) (d.2 a.1) a.2 (fun i => h i.succ)
    have hv := f.issued_tier (c 0) F d.1 a.1 (h 0).1 (h 0).2 ψ hu
    have hm : tier (hits (c 0) F).card (f.code (sumLabels ψ)) ≤
        tier f.budget (f.code (sumLabels ψ)) := by
      unfold tier
      refine iSup_le ?_
      intro D u hu
      exact mem_tier (D.property.trans (h 0).1) hu
    exact hm hv

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Measured reference instrument with live verified factories

Decoding annihilates each wrong column on the entire linear span of
bounded-weight outputs, even if different summands have no common
support. Completeness, including the factory and detector outcomes,
then fixes each absolute reference block.
-/

section

open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]
  {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

variable (s : ReadClock I p A) (F : Finset A) (l : ReadDevices s F)

theorem read_tier (hq : (hits s.quantum F).card ≤ f.budget)
    (hc : (hits s.classical F).card ≤ f.budget)
    (u : (terminal s F l).Outcome) {v : Q × W → ℂ}
    (hv : v ∈ tier f.budget (f.code (identityProbe p)))
    {raw report : W} (hk : l.transfer.weight raw report ≠ 0)
    (q : Q) (hne : q ≠ reportedPairLabel f.points f.degree report) :
    onPair ((terminal s F l).operator u) v (q, raw) = 0 := by
  let L : (Q × W → ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.proj (q, raw)).comp (onPair ((terminal s F l).operator u))
  have hs : tier f.budget (f.code (identityProbe p)) ≤ LinearMap.ker L := by
    unfold tier
    refine iSup_le ?_
    intro D y hy
    have hh := terminalHistory_copy_of_faultPorts ((terminal s F l).steps u)
      (by rw [NativeKrausPattern.steps_schedule]; exact sensor_clean)
      (terminal_faults s F l u)
    exact readoutCopyOutside_afterSpan f.points f.inj f.nz f.degree_lt
      (read_distance s F l f D.property hq hc) l.transfer _ hh hy hk q hne
  exact hs hv

variable (c : Fin t → f.SuppliedClock w G ↪ A) (d : f.Program t c F)

/-- Encode first, then execute the whole adaptive sequence. -/
def loadedCode (a : (f.execute c F d).Index) : Matrix W Q ℂ :=
  (f.execute c F d).op a * readoutCode f.points f.nz f.degree

theorem loadedCode_complete :
    ∑ a, (f.loadedCode F c d a)ᴴ * f.loadedCode F c d a = 1 := by
  let V := readoutCode f.points f.nz f.degree
  let K := f.execute c F d
  have ht : ∑ a, (K.op a)ᴴ * K.op a = 1 := f.execute_tp c F d
  calc
    _ = Vᴴ * (∑ a, (K.op a)ᴴ * K.op a) * V := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      simp only [loadedCode, K, V, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [ht, Matrix.mul_one]; exact readoutCode_isometry _ f.inj _ f.degree_lt

def shiftedResponse (a : (f.execute c F d).Index) : Matrix W Q ℂ :=
  (f.loadedCode F c d a).submatrix id (origin p t)

theorem shiftedResponse_complete :
    ∑ a, (f.shiftedResponse F c d a)ᴴ * f.shiftedResponse F c d a = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix Q Q ℂ => M (origin p t i) (origin p t j))
    (f.loadedCode_complete F c d)
  simpa only [shiftedResponse, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, (origin p t).injective.eq_iff] using h

/-- A simultaneous probe of all input columns. This rules out
different unobserved scalar choices for different logical inputs. -/
theorem shiftedResponse_tier (h : f.Within c F) :
    ∀ a : (f.execute c F d).Index, (fun y : Q × W => f.shiftedResponse F c d a y.2 y.1) ∈
      tier f.budget (f.code (identityProbe p)) := by
  intro a
  let ψ := fun y : Q × Q => identityProbe p (origin p t y.1, y.2)
  have he : (fun y : Q × W => f.shiftedResponse F c d a y.2 y.1) =
      onPair ((f.execute c F d).op a) (f.code ψ) := by
    funext ⟨j, x⟩
    change (f.loadedCode F c d a) x (origin p t j) =
      ((f.execute c F d).op a).mulVec (fun y => f.code ψ (j, y)) x
    have hc (y : W) : f.code ψ (j, y) =
        readoutCode f.points f.nz f.degree y (origin p t j) :=
      encodedPair_probe_eq_readoutCode f.points f.nz f.degree (origin p t j) y
    simp only [hc, loadedCode, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hs := f.execute_tier c F d a h ψ (tier_ideal _ _)
  have hl : sumLabels^[t] ψ = identityProbe p := logical_probe t
  rw [hl] at hs
  rw [he]
  exact hs

/-- Actual response including the final quantum measurement ports. -/
def physicalRead (a : (f.execute c F d).Index × (terminal s F l).Outcome) : Matrix W Q ℂ :=
  (terminal s F l).operator a.2 * f.loadedCode F c d a.1

theorem physicalRead_complete :
    ∑ a, (f.physicalRead s F l c d a)ᴴ * f.physicalRead s F l c d a = 1 :=
  kraus_conditional_gram (f.loadedCode F c d) (fun _ => (terminal s F l).operator)
    (f.loadedCode_complete F c d) (fun _ => (terminal s F l).operator_complete)

theorem origin_change (ψ : R × Q → ℂ) :
    applyReadoutResponse (fun a => f.physicalRead s F l c d a) ψ =
      applyReadoutResponse (fun a : (f.execute c F d).Index × (terminal s F l).Outcome =>
        (terminal s F l).operator a.2 * f.shiftedResponse F c d a.1) (sumLabels^[t] ψ) := by
  funext y
  unfold applyReadoutResponse
  rw [← Equiv.sum_comp (origin p t)]
  apply sum_congr rfl
  intro q _
  rw [logical_apply]
  rfl

/-- One measured subnormalized reference block per reported label.
Neither the recovery records nor failed draws are filtered out. -/
def outputBlocks (ψ : R × Q → ℂ) : Q → Matrix R R ℂ :=
  decodedReferenceBlock f.points f.degree l.transfer
    (applyReadoutResponse (fun a => f.physicalRead s F l c d a) ψ)

theorem outputBlocks_positive (ψ : R × Q → ℂ) (q : Q) :
    (f.outputBlocks s F l c d ψ q).PosSemidef :=
  decodedReferenceBlock_posSemidef _ _ _ _ _

theorem outputBlocks_trace [Fintype R] (ψ : R × Q → ℂ) :
    (∑ q, (f.outputBlocks s F l c d ψ q).trace) =
      ∑ r, ∑ q, ψ (r, q) * star (ψ (r, q)) :=
  decodedReferenceBlock_totalTrace f.points f.degree l.transfer (f.physicalRead s F l c d)
    (f.physicalRead_complete s F l c d) ψ

/-- Exact, unnormalized logical/reference readout on every good
physical draw. This includes all possible intermediate Kraus records. -/
theorem outputBlocks_good (h : f.Within c F) (hq : (hits s.quantum F).card ≤ f.budget)
    (hc : (hits s.classical F).card ≤ f.budget) (ψ : R × Q → ℂ) (q : Q) :
    f.outputBlocks s F l c d ψ q = idealOutput (fun r => (sumLabels^[t] ψ) (r, q)) := by
  rw [outputBlocks, f.origin_change]
  apply decodedReferenceBlock_eq_ideal_of_support
  · intro a raw report hk j hj
    have hz := f.read_tier s F l hq hc a.2 (f.shiftedResponse_tier F c d h a.1) hk j hj
    exact hz
  · exact readoutBasisComplete_appendNative (terminal s F l) (f.shiftedResponse F c d)
      (f.shiftedResponse_complete F c d)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

section

open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Absolute error with the factory clocks included

Each rectangle has a joint marks test, each actual source a double-hit
test and each detector bank its own marks test. The windows are read on
one law and can overlap. A union bound suffices. For radius one the
extra source tests are redundant, and a smaller bound is available.
-/

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]
  {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local notation "Q" => (ZMod p × ZMod p)

/-- A canonical distinct occurrence for every charged location,
including the separately prepared sources and both readout stages. -/
abbrev SuppliedLedger (w : Waits I p) (G : Bool → Type) (t : ℕ) :=
  (Fin t × f.SuppliedClock w G) ⊕ Sensor I p ⊕ I

def workClock (w : Waits I p) (G : Bool → Type) (t : ℕ) (i : Fin t) :
    f.SuppliedClock w G ↪ f.SuppliedLedger w G t :=
  ⟨fun u => .inl (i, u), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

def workRead (w : Waits I p) (G : Bool → Type) (t : ℕ) :
    ReadClock I p (f.SuppliedLedger w G t) where
  quantum := ⟨fun u => .inr (.inl u), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun u => .inr (.inr u), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

theorem work_card (w : Waits I p) (G : Bool → Type) [∀ b, Fintype (G b)] (t : ℕ) :
    Fintype.card (f.SuppliedLedger w G t) =
      t * Fintype.card (f.SuppliedClock w G) + 3 * Fintype.card I := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  omega

variable (c : Fin t → f.SuppliedClock w G ↪ A) (s : ReadClock I p A)

def Certified (F : Finset A) : Prop :=
  f.Within c F ∧ (hits s.quantum F).card ≤ f.budget ∧ (hits s.classical F).card ≤ f.budget

/-- Include source windows only at budgets where two marks can fit
inside the same otherwise admissible rectangle. -/
abbrev Tests (I : Type) (t : ℕ) :=
  (Fin t ⊕ Bool) ⊕ (Fin t × Bool × Bool × I)

def checks : Tests I t → Finset A
  | .inl (.inl u) => univ.map (c u)
  | .inl (.inr false) => univ.map s.quantum
  | .inl (.inr true) => univ.map s.classical
  | .inr (u, j, b, i) => if f.budget ≤ 1 then ∅ else univ.map (sourcePart (c u) j b i)

def allowance : Tests I t → ℕ
  | .inl _ => f.budget
  | .inr _ => 1

theorem certified_of_windows (F : Finset A)
    (h : ∀ i, (F ∩ f.checks c s i).card ≤ f.allowance i) : f.Certified c s F := by
  have ha (u : Fin t) : (hits (c u) F).card ≤ f.budget :=
    (hits_card _ _).le.trans (h (.inl (.inl u)))
  refine ⟨fun u => ⟨ha u, ?_⟩, (hits_card _ _).le.trans (h (.inl (.inr false))),
    (hits_card _ _).le.trans (h (.inl (.inr true)))⟩
  intro j b i
  by_cases hk : f.budget ≤ 1
  · exact (source_le _ _ _ _ _).trans ((ha u).trans hk)
  · have hb := h (.inr (u, j, b, i))
    rw [checks, ite_eq_right hk] at hb
    exact (hits_card _ _).le.trans hb

/-- At one level these are explicit finite sums of binomial bounds. -/
def loss (η : ℝ) : ℝ :=
  ∑ i, ((f.checks c s i).card.choose (f.allowance i + 1) : ℝ) * η ^ (f.allowance i + 1)

omit [DecidableEq A] in
theorem loss_one (hk : f.budget = 1) (η : ℝ) :
    f.loss c s η =
      (t * ((Fintype.card (f.SuppliedClock w G)).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2 := by
  rw [loss, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [checks, allowance, hk, le_refl, ↓reduceIte, card_empty, Nat.choose_zero_succ,
    Nat.cast_zero, zero_mul, sum_const_zero, add_zero, card_map, card_univ,
    sensor_count, sum_const, Fintype.card_fin t, nsmul_eq_mul]
  ring

variable {Ω : Type} [Fintype A] [Fintype Ω]

theorem checked_bad_mass (law : FaultRecordLaw A Ω) (η : ℝ)
    (hr : ∀ l a, a ∈ f.checks c s l → law.rates a ≤ η) :
    law.jointEventMass (fun F _ => ¬ f.Certified c s F) ≤ f.loss c s η := by
  classical
  let P (i : Tests I t) (F : Finset A) := f.allowance i < (F ∩ f.checks c s i).card
  let v (F : Finset A) := ∑ o, law.joint F o
  have he : ∀ F, ¬ f.Certified c s F → ∃ i, P i F := by
    intro F h
    by_contra hn
    exact h (f.certified_of_windows c s F fun i => le_of_not_gt (fun hi => hn ⟨i, hi⟩))
  apply (law.jointEventMass_le_marginal _ (fun F => ∃ i, P i F)
    (fun F _ _ h => he F h)).trans
  apply (sum_filter_exists_le (M := ℝ) univ P v law.stochastic.nonneg).trans
  exact sum_le_sum fun i _ =>
    law.stochastic.sum_card_inter_le (f.checks c s i) (f.allowance i) (hr i)

theorem supplied_bad_mass (law : FaultRecordLaw A Ω) (η : ℝ) (hr : ∀ a, law.rates a ≤ η) :
    law.jointEventMass (fun F _ => ¬ f.Certified c s F) ≤ f.loss c s η :=
  f.checked_bad_mass c s law η (fun _ a _ => hr a)

structure TestRun (F : Finset A) where
  physical : f.Program t c F
  read : ReadDevices s F

variable [Fintype R] {n : ℕ}

/-- A single encoding, t adaptive issued SUMs on the same pair of
blocks, both physical detector stages and reference-sensitive readout.
All fault records, including failed verifications, enter the average. -/
theorem checked_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ l a, a ∈ f.checks c s l → law.rates a ≤ η)
    (d : ∀ x : Finset A × Ω, f.TestRun c s x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c (d x).physical ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η := by
  intro actual ideal
  have ht (x : Finset A × Ω) : (actual x).trace = 1 := by
    dsimp only [actual]
    rw [readoutCQ_trace, outputBlocks_trace, hψ]
  have hp (x : Finset A × Ω) : (actual x).PosSemidef :=
    readoutCQ_posSemidef i _ (f.outputBlocks_positive s x.1 (d x).read c (d x).physical ψ)
  have hi : ideal.PosSemidef := readoutCQ_posSemidef _ _ fun _ =>
    posSemidef_vecMulVec_self_star _
  have hi' : ideal.trace = 1 := by
    dsimp only [ideal]
    rw [idealReadoutCQ_trace, logical_mass, hψ]
  refine (readoutCQ_traceNorm_le_event law actual ideal hp ht hi hi'
    (fun F _ => f.Certified c s F) ?_).trans
      (mul_le_mul_of_nonneg_left (f.checked_bad_mass c s law η hr) (by norm_num))
  intro x hx
  exact congrArg (readoutCQ i) (funext fun q => f.outputBlocks_good s x.1 (d x).read
    c (d x).physical hx.1 hx.2.1 hx.2.2 ψ q)

theorem supplied_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.TestRun c s x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c (d x).physical ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η :=
  f.checked_accuracy c s i law η (fun _ a _ => hr a) d ψ hψ

end

/-!
## From marked physical source operations to measured block accuracy

The controller can choose all next devices after the previous Kraus
and workspace records have been generated. Its inputs are complete
one-port preparations, supported gate replacements and detectors.
Clock windows may overlap. The unconditional bound concerns the
joint state of the reference and the two decoded classical digits.
-/

section

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  {w : Waits I p} {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

local instance workspace₁ : Fintype (FactoryInitialization.WorkspaceSite I p) :=
  inferInstance

local instance workspace₂ : Fintype (FactoryInitialization.WorkspaceSite (Bool × I) p) :=
  inferInstance

local instance birthFinite : Fintype (Birth I p) := inferInstance

instance portFinite : Fintype (Port I p) := inferInstance

local notation "Q" => (ZMod p × ZMod p)

abbrev PhysicalClock (w : Waits I p) := f.SuppliedClock w (fun _ => Port I p)

abbrev PhysicalLedger (w : Waits I p) (t : ℕ) := f.SuppliedLedger w (fun _ => Port I p) t

/-- A device choice for every actual internal record. -/
def Control (hp : 0 < f.degree) : (t : ℕ) → (Fin t → f.PhysicalClock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ a : f.Apparatus w, (f.issued (c 0) F (f.assemble hp a)).Index →
      Control hp t (fun i => c i.succ) F

def compileControl (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.PhysicalClock w ↪ A) →
    (F : Finset A) → f.Control hp t c F → f.Program t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a => ⟨f.assemble hp a.1, fun l =>
      compileControl hp (fun i => c i.succ) F (a.2 l)⟩

def fixedControl (hp : 0 < f.degree) : {t : ℕ} → (c : Fin t → f.PhysicalClock w ↪ A) →
    (F : Finset A) → (Fin t → f.Apparatus w) → f.Control hp t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, a =>
    ⟨a 0, fun _ => fixedControl hp (fun i => c i.succ) F fun i => a i.succ⟩

variable (c : Fin t → f.PhysicalClock w ↪ A) (s : ReadClock I p A) (hp : 0 < f.degree)

structure Machine (F : Finset A) where
  control : f.Control hp t c F
  read : ReadDevices s F

def run {F : Finset A} (d : f.Machine c s hp F) : f.TestRun c s F :=
  ⟨f.compileControl hp c F d.control, d.read⟩

variable {Ω : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

/-- The aggregate trace-norm bound, with choices of fault
device conditional on the entire record. No statistical independence
is used. The encoded input and the frame changes of the data are ideal. -/
theorem factory_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Machine c s hp x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c
        (f.compileControl hp c x.1 (d x).control) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η :=
  f.supplied_accuracy c s i law η hr (fun x => f.run c s hp (d x)) ψ hψ

/-- With one correctable fault per round, no separate source tests
are needed. Every term is quadratic in the physical local rate. -/
theorem factory_quadratic (hk : f.budget = 1) (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Machine c s hp x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c
        (f.compileControl hp c x.1 (d x).control) ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤
      2 * ((t * ((Fintype.card (f.PhysicalClock w)).choose 2 : ℝ) +
        (((Fintype.card I).choose 2 : ℝ) + ((2 * Fintype.card I).choose 2 : ℝ))) * η ^ 2) := by
  rw [← f.loss_one c s hk η]
  exact f.factory_accuracy c s hp i law η hr d ψ hψ

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

/-!
## An inhabited single-fault instance over the prime field of size 17

Use all thirteen nonzero evaluation points 1 through 13. At every
marked operation, omit the gate or replace the birth by a zero dit.
An arbitrary number of marked ports is allowed by the simulator.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

def omissions : Parts I p where
  init _ := KrausFamily.prepare 0
  init_tp _ := KrausFamily.isTP_prepare 0
  select := .omitAll _
  detector _ := KrausFamily.single 1
  detector_tp _ := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]; simp
  rotation _ := KrausFamily.single 1
  rotation_tp _ := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]; simp
  damaged _ := Source.uniform ⊥

def omissionsMachine (hp : 0 < f.degree) {w : Waits I p} {A : Type} [DecidableEq A] {t : ℕ}
    (c : Fin t → f.PhysicalClock w ↪ A) (s : ReadClock I p A) (F : Finset A) :
    f.Machine c s hp F where
  control := f.fixedControl hp c F fun _ =>
    ⟨fun _ _ _ => omissions, fun _ b => f.start (!b), f.skip w⟩
  read := readSkip s F

namespace Thirteen

local instance prime : Fact (Nat.Prime 17) := ⟨by decide⟩

def coordinate (i : Fin 13) : ZMod 17 := ((i.val + 1 : ℕ) : ZMod 17)

theorem coordinate_val (i : Fin 13) : (coordinate i).val = i.val + 1 :=
  ZMod.val_natCast_of_lt (by omega)

def frame : PolynomialFrame (Fin 13) 17 where
  points := coordinate
  inj := by
    intro i j h
    have he := congrArg ZMod.val h
    rw [coordinate_val, coordinate_val] at he
    omega
  nz := by
    intro i h
    have he := congrArg ZMod.val h
    rw [coordinate_val, ZMod.val_zero] at he
    omega
  degree := 4
  length := by simp
  budget := 1
  room := le_rfl

theorem single : frame.budget = 1 := rfl

theorem positive : 0 < frame.degree := by change 0 < 4; decide

def waits : Waits (Fin 13) 17 := fun _ _ => []

abbrev Occurrences (t : ℕ) := frame.PhysicalLedger waits t

open scoped _root_.Classical in
def machine (t : ℕ) (F : Finset (Occurrences t)) :
    frame.Machine (frame.workClock waits _ t) (frame.workRead waits _ t) positive F :=
  frame.omissionsMachine positive _ _ F

theorem count (t : ℕ) :
    Fintype.card (Occurrences t) = t * Fintype.card (frame.PhysicalClock waits) + 39 := by
  simpa only [Fintype.card_fin] using frame.work_card waits (fun _ => Port (Fin 13) 17) t

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
