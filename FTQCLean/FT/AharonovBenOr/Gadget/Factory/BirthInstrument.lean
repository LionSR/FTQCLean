/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CopyInstrument

/-!
# The three final physical births as one recorded instrument

The location chooses a single physical preparation site. The Kraus
index is the actual alternative of that preparation, with no
reindexing or normalization conditioned on the reported flag.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryBirthInstrument

open PreparedFactory FactoryDecodedInstrument FactoryInstrumentBoundary
open FactoryScratchInstrument (fourierWithReference fourierWithReference_isometry
  fourierWithReference_column)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open RecoveryComplementaryBirth (Location)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "In" => PairedReplacement.Input TRef I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- The chosen preparation's alternatives are indexed by the original
environment type at every physical location. -/
noncomputable def prefixOp (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (K : KrausFamily PUnit D) (t : K.Index) :
    Matrix Work R ℂ :=
  match l with
  | .finalCopy lane source =>
    (FactoryCopyInstrument.copyPrefix p α ha h₀ e (lane, source) K).op t
  | .finalWorkspace lane s =>
    (FactoryWorkspaceInstrument.workspacePrefix p α ha h₀ e lane s K).op t
  | .scratch i =>
    (FactoryScratchInstrument.scratchPrefix p α ha h₀ e i K).op t

noncomputable abbrev birthPrefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (K : KrausFamily PUnit D) :
    KrausFamily R Work :=
  ⟨K.Index, prefixOp p α ha h₀ e l K⟩

theorem birthPrefix_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (birthPrefix (R := R) p α ha h₀ e l K).IsTP := by
  cases l with
  | finalCopy lane source =>
    exact FactoryCopyInstrument.copyPrefix_isTP p α ha h₀ e (lane, source) hK
  | finalWorkspace lane s =>
    exact FactoryWorkspaceInstrument.workspacePrefix_isTP p α ha h₀ e lane s hK
  | scratch i =>
    exact FactoryScratchInstrument.scratchPrefix_isTP p α ha h₀ e i hK

theorem birthPrefix_clean (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (t : (KrausFamily.prepare (0 : D)).Index) :
    (birthPrefix p α ha h₀ e l (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e := by
  cases l with
  | finalCopy lane source =>
    exact FactoryCopyInstrument.copyPrefix_clean p α ha h₀ e (lane, source) t
  | finalWorkspace lane s =>
    exact FactoryWorkspaceInstrument.workspacePrefix_clean p α ha h₀ e lane s t
  | scratch i =>
    exact FactoryScratchInstrument.scratchPrefix_clean p α ha h₀ e i t

theorem birthPrefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (K : KrausFamily PUnit D)
    (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (birthPrefix p α ha h₀ e l K).op t =
      RecoveryComplementaryBirth.tailBranch p (zeroLabelCode α h₀ d)
        (reedSolomon α (Fintype.card I - d)) l (fun a => K.op t a PUnit.unit) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
  cases l with
  | finalCopy lane source =>
    exact FactoryCopyInstrument.copyPrefix_branch p α ha h₀ e (lane, source) K t f
  | finalWorkspace lane s =>
    exact FactoryWorkspaceInstrument.workspacePrefix_branch p α ha h₀ e lane s K t f
  | scratch i =>
    exact FactoryScratchInstrument.scratchPrefix_branch p α ha h₀ e i K t f

theorem slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hd : d < Fintype.card I) (l : Location I p)
    (K : KrausFamily PUnit D) :
    let T := terminal p (birthPrefix (R := R) p α ha h₀ e l K)
    ∀ j a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro t ψ b
  rw [funext fun f => birthPrefix_branch p α ha h₀ e l K t f]
  exact RecoveryComplementaryBirth.support p α ha h₀ e hd l
    (fun x => K.op t x PUnit.unit) ψ b

theorem decoded_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : Location I p) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (decode p α ha h₀ d (terminal p (birthPrefix (R := R) p α ha h₀ e l K))).IsTP :=
  (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (slice_support p α ha h₀ e (by omega) l K)).mpr (birthPrefix_isTP p α ha h₀ e l hK)

theorem report_trace (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : Location I p) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := birthPrefix p α ha h₀ e l K
    let T := terminal p P
    (outcome (decode p α ha h₀ d T) (report p P) ρ f).trace =
      (outcome T (report p P) ρ f).trace :=
  decode_outcome_trace p α ha h₀ hm hd _ _ ρ f fun j _ =>
    slice_support p α ha h₀ e (by omega) l K j

theorem outcome_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : Location I p) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := birthPrefix p α ha h₀ e l K
    let Q := decode p α ha h₀ d (terminal p P)
    outcome Q (report p P) ρ f =
      Matrix.single 0 0 (1 : ℂ) ⊗ₖ outcome (restrictLabel Q 0) (report p P) ρ f := by
  apply FactoryDecodedInstrument.outcome_zero p α ha h₀ hm hd
  exact fun j _ => slice_support p α ha h₀ e (by omega) l K j

/-- The final weighted Fourier acts on the selected qudits only. The
environment and the complete original flag report remain available. -/
noncomputable abbrev ditInstrument (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Location I p) (K : KrausFamily PUnit D) :
    KrausFamily R (W × R) :=
  followMatrix (terminal p (birthPrefix p α ha h₀ e l K)) (fourierWithReference p α ha h₀)

theorem ditInstrument_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Location I p) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (ditInstrument (R := R) p α ha h₀ e l K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ditInstrument,
    followMatrix_effect _ (fourierWithReference_isometry p α ha h₀), terminal_effect]
  exact KrausFamily.isTP_iff_effect_eq_one.mp (birthPrefix_isTP p α ha h₀ e l hK)

theorem ditInstrument_reportEffect (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Location I p)
    (K : KrausFamily PUnit D) (f : W) :
    let P := birthPrefix (R := R) p α ha h₀ e l K
    reportEffect (ditInstrument p α ha h₀ e l K) (report p P) f =
      reportEffect (terminal p P) (report p P) f := by
  dsimp only
  let P := birthPrefix (R := R) p α ha h₀ e l K
  apply reportEffect_of_gram (terminal p P) (fun j => fourierWithReference p α ha h₀ *
    (terminal p P).op j)
  intro j _
  rw [gram_mul, fourierWithReference_isometry, Matrix.mul_one]

theorem ditInstrument_slice_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e : Fin (2 * d) ↪ I) (l : Location I p) (K : KrausFamily PUnit D) :
    let T := ditInstrument (R := R) p α ha h₀ e l K
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  intro j a r
  let P := birthPrefix (R := R) p α ha h₀ e l K
  change SelectedSupport p _ (fun x =>
    (fourierWithReference (R := R) p α ha h₀ * (terminal p P).op j : Matrix (W × R) R ℂ) (x, r) a)
  rw [fourierWithReference_column]
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact slice_support p α ha h₀ e (by omega) l K j a r

end FTQCLean.AharonovBenOr.FactoryBirthInstrument
