/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BirthInstrument
import FTQCLean.Circuit.RecordedContinuation

/-!
# Recorded recovery factory with a single replaced initializer

The input location is a member of the literal hardware schedule.
The supplied one-dit preparation is used exactly once, with its own
environment type. A report-dependent continuation is applied to the
joint selected word and reference, not to a newly prepared target.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryInitializerInstrument

open PreparedFactory FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactoryScratchInstrument (fourierWithReference fourierWithReference_column)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "Work" => TailOutput R I p
local notation "TRef" => TailReference R I p
local notation "J" => Junk I p
local notation "readFactory" => terminal (I := I) (R := R) p
local notation "readFlag" => report (I := I) (R := R) p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : Fintype J := inferInstance

theorem schedule_mem (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) :
    l.step p ∈ Schedule.nativeSchedule p α ha h₀ e :=
  Initializer.step_mem p α ha h₀ e l

/-- All seven classes of physical births return the same output layout
and keep the exact Kraus label of the initialized dit. -/
noncomputable def prefixOp (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D)
    (t : K.Index) : Matrix Work R ℂ :=
  match l with
  | .seed b j =>
    (FactoryResourceInstrument.resourcePrefix p α ha h₀ e b (e j) K).op t
  | .nonseed b i _ =>
    (FactoryResourceInstrument.resourcePrefix p α ha h₀ e b i K).op t
  | .preliminaryCopy i j =>
    (FactoryPreliminaryInstrument.birthPrefix p α ha h₀ e (.copy i j) K).op t
  | .preliminaryWorkspace i s =>
    (FactoryPreliminaryInstrument.birthPrefix p α ha h₀ e (.workspace i s) K).op t
  | .finalCopy i j =>
    (FactoryBirthInstrument.birthPrefix p α ha h₀ e (.finalCopy i j) K).op t
  | .finalWorkspace i s =>
    (FactoryBirthInstrument.birthPrefix p α ha h₀ e (.finalWorkspace i s) K).op t
  | .scratch i =>
    (FactoryBirthInstrument.birthPrefix p α ha h₀ e (.scratch i) K).op t

noncomputable def initializerPrefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D) :
    KrausFamily R Work :=
  ⟨K.Index, prefixOp p α ha h₀ e l K⟩

theorem prefix_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (initializerPrefix (R := R) p α ha h₀ e l K).IsTP := by
  cases l with
  | seed b j => exact FactoryResourceInstrument.resourcePrefix_isTP (R := R) p α ha h₀ e b (e j) hK
  | nonseed b i _ =>
    exact FactoryResourceInstrument.resourcePrefix_isTP (R := R) p α ha h₀ e b i hK
  | preliminaryCopy i j =>
    exact FactoryPreliminaryInstrument.birthPrefix_isTP (R := R) p α ha h₀ e (.copy i j) hK
  | preliminaryWorkspace i s =>
    exact FactoryPreliminaryInstrument.birthPrefix_isTP (R := R) p α ha h₀ e (.workspace i s) hK
  | finalCopy i j =>
    exact FactoryBirthInstrument.birthPrefix_isTP (R := R) p α ha h₀ e (.finalCopy i j) hK
  | finalWorkspace i s =>
    exact FactoryBirthInstrument.birthPrefix_isTP (R := R) p α ha h₀ e (.finalWorkspace i s) hK
  | scratch i => exact FactoryBirthInstrument.birthPrefix_isTP (R := R) p α ha h₀ e (.scratch i) hK

theorem prefix_clean (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) (t : (KrausFamily.prepare (0 : D)).Index) :
    (initializerPrefix p α ha h₀ e l (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e := by
  cases l with
  | seed b j => exact FactoryResourceInstrument.resourcePrefix_clean p α ha h₀ e b (e j) t
  | nonseed b i _ => exact FactoryResourceInstrument.resourcePrefix_clean p α ha h₀ e b i t
  | preliminaryCopy i j =>
    exact FactoryPreliminaryInstrument.birthPrefix_clean p α ha h₀ e (.copy i j) t
  | preliminaryWorkspace i s =>
    exact FactoryPreliminaryInstrument.birthPrefix_clean p α ha h₀ e (.workspace i s) t
  | finalCopy i j => exact FactoryBirthInstrument.birthPrefix_clean p α ha h₀ e (.finalCopy i j) t
  | finalWorkspace i s =>
    exact FactoryBirthInstrument.birthPrefix_clean p α ha h₀ e (.finalWorkspace i s) t
  | scratch i => exact FactoryBirthInstrument.birthPrefix_clean p α ha h₀ e (.scratch i) t

/-- Final allocations use the complementary checks in the compiled
suffix. This does not substitute the original degree-independent
predicate into the dit-half circuit. -/
noncomputable def finalBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : RecoveryComplementaryBirth.Location I p)
    (a : D → ℂ) (f : W) : Matrix Work R ℂ :=
  RecoveryComplementaryBirth.tailBranch p (zeroLabelCode α h₀ d)
    (reedSolomon α (Fintype.card I - d)) l a f *
  (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The pre-existing native branch indexed by a physical initializer and
an arbitrary, unnormalized replacement column. -/
noncomputable def nativeBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) (a : D → ℂ) (f : W) :
    Matrix Work R ℂ :=
  match l with
  | .seed b j => RecoveryComplementaryEarly.resourceInitializerBranch p α ha h₀ e b (e j) a f
  | .nonseed b i _ => RecoveryComplementaryEarly.resourceInitializerBranch p α ha h₀ e b i a f
  | .preliminaryCopy i j => RecoveryComplementaryEarly.Fault.branch p α ha h₀ e
      (FactoryPreliminaryInstrument.Location.fault p α ha h₀ e (.copy i j) a) f
  | .preliminaryWorkspace i s => RecoveryComplementaryEarly.Fault.branch p α ha h₀ e
      (FactoryPreliminaryInstrument.Location.fault p α ha h₀ e (.workspace i s) a) f
  | .finalCopy i j => finalBranch p α ha h₀ e (.finalCopy i j) a f
  | .finalWorkspace i s => finalBranch p α ha h₀ e (.finalWorkspace i s) a f
  | .scratch i => finalBranch p α ha h₀ e (.scratch i) a f

theorem prefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D)
    (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (initializerPrefix p α ha h₀ e l K).op t =
      nativeBranch p α ha h₀ e l (fun x => K.op t x PUnit.unit) f := by
  cases l with
  | seed b j =>
    exact FactoryResourceInstrument.resourcePrefix_branch (R := R) p α ha h₀ e b (e j) K t f
  | nonseed b i _ =>
    exact FactoryResourceInstrument.resourcePrefix_branch (R := R) p α ha h₀ e b i K t f
  | preliminaryCopy i j =>
    exact FactoryPreliminaryInstrument.birthPrefix_branch (R := R) p α ha h₀ e (.copy i j) K t f
  | preliminaryWorkspace i s =>
    exact FactoryPreliminaryInstrument.birthPrefix_branch (R := R) p α ha h₀ e
      (.workspace i s) K t f
  | finalCopy i j =>
    exact FactoryBirthInstrument.birthPrefix_branch (R := R) p α ha h₀ e (.finalCopy i j) K t f
  | finalWorkspace i s =>
    exact FactoryBirthInstrument.birthPrefix_branch (R := R) p α ha h₀ e (.finalWorkspace i s) K t f
  | scratch i =>
    exact FactoryBirthInstrument.birthPrefix_branch (R := R) p α ha h₀ e (.scratch i) K t f

theorem slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hpos : 1 ≤ d) (hd : d < Fintype.card I)
    (l : Initializer p e) (K : KrausFamily PUnit D) :
    let T := readFactory (initializerPrefix (R := R) p α ha h₀ e l K)
    ∀ j a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  cases l with
  | seed b j =>
    exact FactoryResourceInstrument.slice_support (R := R) p α ha h₀ e hpos hd b (e j) K
  | nonseed b i _ =>
    exact FactoryResourceInstrument.slice_support (R := R) p α ha h₀ e hpos hd b i K
  | preliminaryCopy i j =>
    exact FactoryPreliminaryInstrument.slice_support (R := R) p α ha h₀ e hd (.copy i j) K
  | preliminaryWorkspace i s =>
    exact FactoryPreliminaryInstrument.slice_support (R := R) p α ha h₀ e hd (.workspace i s) K
  | finalCopy i j =>
    exact FactoryBirthInstrument.slice_support (R := R) p α ha h₀ e hd (.finalCopy i j) K
  | finalWorkspace i s =>
    exact FactoryBirthInstrument.slice_support (R := R) p α ha h₀ e hd (.finalWorkspace i s) K
  | scratch i => exact FactoryBirthInstrument.slice_support (R := R) p α ha h₀ e hd (.scratch i) K

/-- The exact matrix-unit entries are determined by the two native
amplitudes of the same physical alternative and discarded work. -/
theorem outcome_matrixUnit (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D)
    (f : W) (a a' : R) (u v : W × R) :
    let P := initializerPrefix p α ha h₀ e l K
    outcome (readFactory P) (readFlag P) (Matrix.single a a' (1 : ℂ)) f u v =
      ∑ t : K.Index, ∑ j : J,
        (nativeBranch p α ha h₀ e l (fun x => K.op t x PUnit.unit) f)
            (layout p (u, j)) a *
          star ((nativeBranch p α ha h₀ e l (fun x => K.op t x PUnit.unit) f)
            (layout p (v, j)) a') := by
  rcases u with ⟨x, r⟩
  rcases v with ⟨x', r'⟩
  dsimp only
  rw [terminal_record_matrixUnit]
  apply Finset.sum_congr rfl
  intro t _
  rw [prefix_branch p α ha h₀ e l K t f]

/-- The selected word from a complementary source block enters the
dit half after the ideal weighted Fourier. Its decoded interpretation
is not part of this statement. -/
theorem dit_slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 1 ≤ d)
    (e : Fin (2 * d) ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D) :
    let P := initializerPrefix (R := R) p α ha h₀ e l K
    let T := readFactory P
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x =>
        (fourierWithReference (R := R) p α ha h₀ * T.op j : Matrix (W × R) R ℂ) (x, r) a) := by
  dsimp only
  intro j a r
  rw [fourierWithReference_column]
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact slice_support (R := R) p α ha h₀ e (by omega) (by omega) l K j a r

section Handoff

variable {Y : Type} [Fintype Y]

/-- Consume the actual measured flag together with its joint selected
word and reference. No new resource state or flag is sampled here. -/
noncomputable abbrev handoff (P : KrausFamily R Work) (next : W → KrausFamily (W × R) Y) :
    KrausFamily R Y :=
  onOutcome (readFactory P) (readFlag P) next

omit [Fintype Y] in
theorem handoff_entry (P : KrausFamily R Work) (next : W → KrausFamily (W × R) Y)
    (t : P.Index) (f : W) (j : J) (s : (next f).Index) (y : Y) (a : R) :
    (handoff p P next).op ⟨⟨⟨t, f⟩, j⟩, s⟩ y a =
      ∑ u : W × R, (next f).op s y u *
        (FinalFactoryFault.projectReport (R := TRef) p f * P.op t) (layout p (u, j)) a := by
  change ((next f).op s * (readFactory P).op ⟨⟨t, f⟩, j⟩) y a = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨x, r⟩ _
  rw [terminal_entry]

omit [Fintype Y] in
/-- Substitute the exact native initializer amplitudes into a matched
continuation alternative. This is a fixed physical environment and
report, not a reconstruction from a normalized conditional state. -/
theorem initializerHandoff_entry (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Initializer p e) (K : KrausFamily PUnit D)
    (next : W → KrausFamily (W × R) Y)
    (t : K.Index) (f : W) (j : J) (s : (next f).Index) (y : Y) (a : R) :
    let P := initializerPrefix (R := R) p α ha h₀ e l K
    (handoff p P next).op ⟨⟨⟨t, f⟩, j⟩, s⟩ y a =
      ∑ u : W × R, (next f).op s y u *
        (nativeBranch p α ha h₀ e l (fun x => K.op t x PUnit.unit) f) (layout p (u, j)) a := by
  let P := initializerPrefix (R := R) p α ha h₀ e l K
  exact (handoff_entry p P next t f j s y a).trans
    (congrArg (fun M : Matrix Work R ℂ =>
      ∑ u : W × R, (next f).op s y u * M (layout p (u, j)) a)
      (prefix_branch p α ha h₀ e l K t f))

theorem handoff_isTP (P : KrausFamily R Work) (next : W → KrausFamily (W × R) Y)
    (hP : P.IsTP) (hn : ∀ f, (next f).IsTP) : (handoff p P next).IsTP :=
  onOutcome_isTP _ _ next (terminal_isTP p P hP) hn

omit [Fintype Y] in
theorem handoff_outcome (P : KrausFamily R Work) (next : W → KrausFamily (W × R) Y)
    (ρ : Matrix R R ℂ) (f : W) :
    outcome (handoff p P next) (fun ks => readFlag P ks.1) ρ f =
      (next f).map (outcome (readFactory P) (readFlag P) ρ f) :=
  onOutcome_eq _ _ next ρ f

/-- After a report-dependent filter, the new effect is a pullback on
the actual retained joint state. No scalar acceptance-rate assumption
is needed. -/
theorem handoff_reportEffect (P : KrausFamily R Work) (next : W → KrausFamily (W × R) Y)
    (f : W) :
    reportEffect (handoff p P next) (fun ks => readFlag P ks.1) f =
      ∑ k with readFlag P k = f, ((readFactory P).op k)ᴴ * (next f).effect *
        (readFactory P).op k :=
  onOutcome_reportEffect _ _ next f

theorem handoff_reportEffect_of_isTP (P : KrausFamily R Work)
    (next : W → KrausFamily (W × R) Y) (f : W) (hn : (next f).IsTP) :
    reportEffect (handoff p P next) (fun ks => readFlag P ks.1) f =
      reportEffect (readFactory P) (readFlag P) f :=
  onOutcome_reportEffect_of_isTP _ _ next f hn

theorem handoff_report_trace (P : KrausFamily R Work) (next : W → KrausFamily (W × R) Y)
    (ρ : Matrix R R ℂ) (f : W) (hn : (next f).IsTP) :
    (outcome (handoff p P next) (fun ks => readFlag P ks.1) ρ f).trace =
      (outcome (readFactory P) (readFlag P) ρ f).trace := by
  rw [handoff_outcome, KrausFamily.trace_map hn]

end Handoff

end FTQCLean.AharonovBenOr.FactoryInitializerInstrument
