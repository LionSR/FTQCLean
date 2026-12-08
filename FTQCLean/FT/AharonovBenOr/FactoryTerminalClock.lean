/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactorySelectionLifetime

/-!
# Nonflag waits in the terminal factory clock

After elementary selection, the native suffix contains the selected
word's identity delays and individual computational flag readouts.
Splitting the readout instrument at one tick keeps the already recorded
outcomes fixed. The nonflag wires remain in the output basis throughout.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryTerminalClock

open PreparedFactory
open ElementaryReplacement (coordinates)
open FactoryClockedIdle (heldOutputOp heldOutput_offFlag)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Site" => ElementarySwap.Site I
local notation "Grid" => ElementarySwap.Basis I p

local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype (PairedReplacement.LaneSite I p) := inferInstance
local instance : Fintype {s : PairedReplacement.LaneSite I p //
    s ≠ PrivateRejectionFlags.flagSite p} := inferInstance
local instance : Fintype (PairedReplacement.SpareBank I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

private def flags (y : Work) : W := PairedReplacement.flags p y.1.2

/-- A fixed-record amplitude projector for the flags measured in a
particular part of the native readout. Other flags remain live. -/
noncomputable def readPart (is : List I) (f : W) : Matrix Work Work ℂ :=
  Matrix.diagonal fun y => if ∀ i ∈ is, flags p y i = f i then 1 else 0

omit [Fintype R] in
theorem readPart_nil (f : W) : readPart (R := R) p [] f = 1 := by
  simp [readPart, Matrix.diagonal_one]

/-- The sequential fixed-record projectors implement the readout of
the combined port list. This also identifies each singleton gate cut. -/
theorem readPart_append (pre post : List I) (f : W) :
    readPart (R := R) p post f * readPart p pre f = readPart p (pre ++ post) f := by
  rw [readPart, readPart, readPart, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  have h : (∀ i ∈ pre ++ post, flags p y i = f i) ↔
      (∀ i ∈ pre, flags p y i = f i) ∧ (∀ i ∈ post, flags p y i = f i) := by
    simp only [List.mem_append, or_imp, forall_and]
  change (if ∀ i ∈ post, flags p y i = f i then (1 : ℂ) else 0) *
    (if ∀ i ∈ pre, flags p y i = f i then 1 else 0) =
    (if ∀ i ∈ pre ++ post, flags p y i = f i then 1 else 0)
  simp only [h, mul_ite, mul_one, mul_zero, ite_and]

omit [Fintype R] in
/-- Measuring all the native flags agrees with the factory's existing
fixed-report instrument. -/
theorem readPart_complete (f : W) :
    readPart (R := R) p (coordinates I) f = FinalFactoryFault.projectReport p f := by
  unfold readPart FinalFactoryFault.projectReport
  congr 1
  funext y
  have h : (∀ i ∈ coordinates I, flags p y i = f i) ↔ flags p y = f := by
    simp only [coordinates, Finset.mem_toList, Finset.mem_univ, true_implies]
    exact ⟨funext, congrFun⟩
  exact if_congr h rfl rfl

/-- Retained sites after selection. The flags have their separate
readout model. The first and spare data labels refer to physical
output ports, after the possible elementary swap. -/
inductive Wire (I : Type) [Fintype I] where
  | record (w : FactorySelectionLifetime.Wire p I)
  | selected (i : I)
  | spare (i : I)
  | scratch (i : I)

private noncomputable def portOp (s : Site) (K : DitOp) : Matrix Work Work ℂ :=
  FinalFactoryFault.workOp p (ManyBody.placeAt (X := fun _ : Site => ZMod p) s K)

/-- The physical one-dit operator on the named retained wire. -/
noncomputable def Wire.op (w : Wire p I) (K : DitOp) : Matrix Work Work ℂ :=
  match w with
  | .record t => heldOutputOp p (t.op p K)
  | .selected i => portOp p (i, some .data) K
  | .spare i => portOp p (i, some .target) K
  | .scratch i => portOp p (i, none) K

omit [Fintype R] in
private theorem portOp_offFlag (s : Site) (hs : s.2 ≠ some .reject) (K : DitOp)
    (y x : Work) (h : flags p y ≠ flags p x) : portOp p s K y x = 0 := by
  unfold portOp
  rw [FinalFactoryFault.workOp_apply, ManyBody.placeAt_apply]
  have hg : ¬ ∀ t : Site, t ≠ s →
      ElementarySwap.withScratch p (PairedReplacement.layout p y.1).2 y.2 t =
        ElementarySwap.withScratch p (PairedReplacement.layout p x.1).2 x.2 t := by
    intro he
    apply h
    funext i
    exact he (i, some .reject) (fun eq => hs (congrArg Prod.snd eq).symm)
  rw [ite_eq_right hg, zero_mul]

omit [Fintype R] in
private theorem Wire.offFlag (w : Wire p I) (K : DitOp) (y x : Work)
    (h : flags p y ≠ flags p x) : w.op p K y x = 0 := by
  cases w with
  | record w => exact heldOutput_offFlag p (w.op p K) y x h
  | selected i => exact portOp_offFlag p (i, some .data) (by simp) K y x h
  | spare i => exact portOp_offFlag p (i, some .target) (by simp) K y x h
  | scratch i => exact portOp_offFlag p (i, none) (by simp) K y x h

private theorem commutes_readPart_of_preserves (E : Matrix Work Work ℂ) (is : List I) (f : W)
    (hE : ∀ y x, E y x ≠ 0 → ∀ i ∈ is, flags p y i = flags p x i) :
    Commute (readPart p is f) E := by
  apply Matrix.ext
  intro y x
  rw [readPart, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : E y x = 0
  · rw [he, mul_zero, zero_mul]
  · have h : (∀ i ∈ is, flags p y i = f i) ↔ (∀ i ∈ is, flags p x i = f i) :=
      ⟨fun hy i hi => (hE y x he i hi).symm.trans (hy i hi),
        fun hx i hi => (hE y x he i hi).trans (hx i hi)⟩
    rw [if_congr h rfl rfl, mul_comm]

/-- Every retained-wire operation commutes with even a partial readout
because its nonzero entries preserve every physical flag value. -/
theorem Wire.commutes_readPart (w : Wire p I) (K : DitOp) (is : List I) (f : W) :
    Commute (readPart (R := R) p is f) (w.op p K) :=
  commutes_readPart_of_preserves p (w.op p K) is f fun y x he i _ =>
    congrFun (not_ne_iff.mp fun h => he (w.offFlag p K y x h)) i

/-- A flag operation also commutes with the readouts of other flags. -/
private theorem flag_commutes_readPart (j : I) (K : DitOp) (is : List I) (f : W) (hj : j ∉ is) :
    Commute (readPart (R := R) p is f) (portOp p (j, some .reject) K) := by
  apply commutes_readPart_of_preserves
  intro y x he i hi
  have he' : ∀ t : Site, t ≠ (j, some .reject) →
      ElementarySwap.withScratch p (PairedReplacement.layout p y.1).2 y.2 t =
        ElementarySwap.withScratch p (PairedReplacement.layout p x.1).2 x.2 t := by
    by_contra h
    apply he
    rw [portOp, FinalFactoryFault.workOp_apply, ManyBody.placeAt_apply, ite_eq_right h, zero_mul]
  exact he' (i, some .reject) fun h => by
    have hij : i = j := congrArg Prod.fst h
    exact hj (hij ▸ hi)

/-- An occurrence of either native selected delay or native flag readout. -/
inductive Tick (I : Type) [Fintype I] where
  | selectedIdle (j : Fin (coordinates I).length)
  | flagReadout (j : Fin (coordinates I).length)

/-- The active native operation at the tick. -/
noncomputable def Tick.step : Tick I → Schedule.Step I p
  | .selectedIdle j => .selectedIdle (coordinates I)[j.val]
  | .flagReadout j => .flagReadout (coordinates I)[j.val]

/-- Both timed families are the literal suffix of the native factory. -/
theorem Tick.step_mem (t : Tick I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    t.step p ∈ Schedule.nativeSchedule p α ha h₀ e := by
  obtain ⟨pre, hp⟩ := Schedule.nativeSchedule_suffix p α ha h₀ e
  rw [hp]
  cases t with
  | selectedIdle j =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩))
  | flagReadout j =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩)

/-- The flag readout prefix through the active operation. Every selected
idle occurs before the first flag is measured. -/
noncomputable def Tick.before : Tick I → List I
  | .selectedIdle _ => []
  | .flagReadout j => (coordinates I).take (j.val + 1)

/-- The still unread flags when the timed idle acts. -/
noncomputable def Tick.after : Tick I → List I
  | .selectedIdle _ => coordinates I
  | .flagReadout j => (coordinates I).drop (j.val + 1)

omit [DecidableEq I] in
theorem Tick.split (t : Tick I) : t.before ++ t.after = coordinates I := by
  cases t with
  | selectedIdle _ => rfl
  | flagReadout j => exact List.take_append_drop _ _

/-- The spectator idles exclude the active selected site during its
own delay. All declared wires are disjoint from active flag ports. -/
noncomputable def touches (t : Tick I) (w : Wire p I) : Prop :=
  match t, w with
  | .selectedIdle j, .selected i => i = (coordinates I)[j.val]
  | _, _ => False

structure Slot (I : Type) [Fintype I] where
  tick : Tick I
  wire : Wire p I
  disjoint : ¬ touches p tick wire

/-- The physical fixed-report columns with an idle at this cut, after
any readout at the active tick and before the remaining flag checks. -/
noncomputable def Slot.columns (s : Slot p I) (K : DitOp) (f : W) : Matrix Work Work ℂ :=
  readPart p s.tick.after f * s.wire.op p K * readPart p s.tick.before f

/-- An arbitrary local wait on a retained wire acts on that same wire
at the terminal boundary in every unnormalized report branch. -/
theorem Slot.columns_terminal (s : Slot p I) (K : DitOp) (f : W) :
    s.columns (R := R) p K f = s.wire.op p K * FinalFactoryFault.projectReport p f := by
  rw [Slot.columns, (s.wire.commutes_readPart p K s.tick.after f).eq, Matrix.mul_assoc,
    readPart_append, s.tick.split, readPart_complete]

/-- A flag idle at a tick before its own readout. Labels already
reported are kept in the record, outside this quantum wait index. -/
structure UnreadFlagSlot (I : Type) [Fintype I] where
  tick : Tick I
  site : I
  unread : site ∉ tick.before

/-- A physical local flag fault when the flag is still unmeasured. -/
noncomputable def UnreadFlagSlot.columns (s : UnreadFlagSlot I) (K : DitOp) (f : W) :
    Matrix Work Work ℂ :=
  readPart p s.tick.after f * portOp p (s.site, some .reject) K * readPart p s.tick.before f

/-- Other flags have their original outcomes. The faulty operator acts
before the projector on the same flag, independent of the earlier cut. -/
theorem UnreadFlagSlot.columns_terminal (s : UnreadFlagSlot I) (K : DitOp) (f : W) :
    s.columns (R := R) p K f =
      FinalFactoryFault.projectReport p f * portOp p (s.site, some .reject) K := by
  rw [UnreadFlagSlot.columns, Matrix.mul_assoc, (flag_commutes_readPart p s.site K
    s.tick.before f s.unread).eq.symm, ← Matrix.mul_assoc, readPart_append,
    s.tick.split, readPart_complete]

/-- The resolved flag operation is immediately before that flag's own
projector in the native list. All other report steps are the originals. -/
theorem UnreadFlagSlot.columns_at_readout (s : UnreadFlagSlot I) (K : DitOp) (f : W) :
    ∃ pre post : List I, coordinates I = pre ++ s.site :: post ∧
      s.columns (R := R) p K f = readPart p post f *
        (readPart p [s.site] f * portOp p (s.site, some .reject) K) * readPart p pre f := by
  have hm : s.site ∈ coordinates I := by simp [coordinates]
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  have hp : s.site ∉ pre := by
    have hn : (coordinates I).Nodup := Finset.nodup_toList _
    rw [hsplit] at hn
    intro ht
    exact (List.nodup_append.mp hn).2.2 s.site ht s.site (by simp) rfl
  refine ⟨pre, post, hsplit, ?_⟩
  rw [UnreadFlagSlot.columns_terminal, Matrix.mul_assoc (readPart p post f),
    Matrix.mul_assoc (readPart p [s.site] f),
    (flag_commutes_readPart p s.site K pre f hp).eq.symm,
    ← Matrix.mul_assoc (readPart p [s.site] f), readPart_append,
    ← Matrix.mul_assoc (readPart p post f), readPart_append]
  have hc : (pre ++ [s.site]) ++ post = coordinates I := by simpa using hsplit.symm
  rw [hc, readPart_complete]

/-- The native factory through elementary selection, with the paired
flags still in the physical bank awaiting individual readout. -/
noncomputable def beforeReadout (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : Matrix Work R ℂ :=
  ElementaryReplacement.prepareAndReplace p TRef (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The explicit individual-slot branch for an arbitrary reference. -/
noncomputable def Slot.branch (s : Slot p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  s.columns p K f * beforeReadout p α ha h₀ e

/-- The resolved operator is independent of the measured flag word.
The terminal branch retains all original records and scratch. -/
theorem Slot.branch_terminal (s : Slot p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    s.branch (R := R) p α ha h₀ e K f =
      s.wire.op p K * nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [Slot.branch, Slot.columns_terminal, beforeReadout, nativeFactoryBranch, afterTail,
    ElementaryReplacement.publishedBranch, ElementaryReplacement.replacementBranch]
  simp only [FinalFactoryFault.projectReport, Matrix.mul_assoc]

/-- Compose a wait on an unread flag with the actual factory output.
The later read is represented on the flag after its local replacement. -/
noncomputable def UnreadFlagSlot.branch (s : UnreadFlagSlot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  s.columns p K f * beforeReadout p α ha h₀ e

/-- One intervening flag wait has the same actual branch as a readout
replacement at the named flag, with selection already performed. -/
theorem UnreadFlagSlot.branch_terminal (s : UnreadFlagSlot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    s.branch (R := R) p α ha h₀ e K f = FinalFactoryFault.projectReport p f *
      (portOp p (s.site, some .reject) K * beforeReadout p α ha h₀ e) := by
  rw [UnreadFlagSlot.branch, UnreadFlagSlot.columns_terminal, Matrix.mul_assoc]

end FTQCLean.AharonovBenOr.FactoryTerminalClock
