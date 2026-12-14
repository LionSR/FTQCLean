/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.RecoveryComplementaryFactory

/-!
# The complementary factory before final pairing

Keep each fault at its physical cut through the first inverse Fourier
layer. The final paired compiler and replacement are ideal here. Their
complete joint record can be used to evaluate, or to change, just that
ideal suffix, without discarding an intermediate flag.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryEarly

open PreparedFactory FactoryProbes FactoryOutputRecovery
open RepeatedExtraction (Site Basis extractionGate)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "TRef" => TailReference R I p
local notation "Pre" => WithPreBank R I p
local notation "Work" => TailOutput R I p

local instance : Fintype TRef := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : Fintype Pre := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- Recover the exact incoming column from the complete, unnormalized
family of output branches of an ideal paired compiler. The report of
each row is read from the ideal bank image of that input. -/
noncomputable def inputColumns (C D : Set W) (A : W → Matrix Work R ℂ) : Matrix Pre R ℂ :=
  fun x r =>
    let u := tailLayout p x
    A (fun _ => PairedReplacement.reject p C D u.2) (coherentImage p C D u) r

theorem inputColumns_elementaryTail (C D : Set W) (M : Matrix Pre R ℂ) :
    inputColumns p C D (fun f => elementaryTail p C D f M) = M := by
  classical
  ext x r
  have h := elementaryTail_at_image p C D M (Pi.single r 1)
    (fun _ => PairedReplacement.reject p C D (tailLayout p x).2) (tailLayout p x)
  rw [ite_eq_left rfl, Equiv.symm_apply_apply, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at h
  exact h

/-- Substitute the complementary paired compiler for the old ideal
tail. When the input is a native branch with an ideal tail this is
exactly the same earlier circuit at every fixed report. -/
noncomputable def recompile (C D D' : Set W) (A : W → Matrix Work R ℂ) (f : W) :
    Matrix Work R ℂ :=
  elementaryTail p C D' f (inputColumns p C D A)

theorem recompile_elementaryTail (C D D' : Set W) (M : Matrix Pre R ℂ) (f : W) :
    recompile p C D D' (fun u => elementaryTail p C D u M) f =
      elementaryTail p C D' f M := by
  rw [recompile, inputColumns_elementaryTail]

variable {k : ℕ}

/-- One native gate replacement before final paired copying. Each
constructor identifies its original data ports and physical cut. -/
inductive Fault (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) where
  | preparation (block : SourceResource ⊕ ProbeResource)
      (loc : NativePreparationLocation p α ha h₀ e)
      (K : Matrix (loc.Local p) (loc.Local p) ℂ)
  | forward (i : I) (g : HeadGateFault p)
  | preliminaryCopy (cut : PreliminaryCopyCut (I := I) p)
  | preliminaryPredicate (i : I) (cut : PredicateLocation p (zeroLabelCode α h₀ k : Set W))
  | weightedCell (i : I) (K : FlaggedCoupling.CellMatrix p i)
  | late (g : LateGateFault I p)

/-- Attach the four ideal resource words and the actual faulty fifth,
in the specified resource position. This is used for native resource
gate faults and for a local initializer ket. -/
noncomputable def resourceInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (block : SourceResource ⊕ ProbeResource) (β : W → ℂ) :
    Matrix Pre R ℂ :=
  match block with
  | .inl b =>
    let clean : W → ℂ := fun x => FifthPreparation.preparationOp p α ha h₀ e x 0
    let a := b.kets p clean β
    beforeTail p α ha h₀ k (attachSources p R α ha h₀ e a.1 a.2.1 a.2.2)
  | .inr b => beforeTailWithProbe p α ha h₀ e b β

/-- Evaluate the circuit at the entrance of the paired compiler. -/
noncomputable def Fault.columns (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : Fault p α ha h₀ e) : Matrix Pre R ℂ :=
  match g with
  | .preparation b l K => resourceInput p α ha h₀ e b (locatedPreparation p α ha h₀ e l K)
  | .forward i g => beforeTailWithHeadFault p α ha h₀ e i g
  | .preliminaryCopy cut => beforeTailWithCopyFault p α ha h₀ e cut.before cut.after cut.replacement
  | .preliminaryPredicate i cut => predicateLocationBeforeTail p α ha h₀ e i cut
  | .weightedCell i K => couplingCellBeforeTail p α ha h₀ e i K
  | .late g => lateGateBeforeTail p α ha h₀ e g

/-- Actual fixed-report branch after compiling the complementary tail. -/
noncomputable def Fault.branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : Fault p α ha h₀ e) (f : W) : Matrix Work R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) f
    (Fault.columns p α ha h₀ e g)

/-- Decode the prepaired part of the original active witness. The later
gates have no such prepaired witness since they run inside the suffix. -/
noncomputable def ofOriginal (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) : LocatedFault p α ha h₀ e → Option (Fault p α ha h₀ e)
  | .sourcePreparation b l K => .some (.preparation (.inl b) l K)
  | .probePreparation b l K => .some (.preparation (.inr b) l K)
  | .initialGate i g => .some (.forward i g)
  | .preliminaryCopy cut => .some (.preliminaryCopy cut)
  | .preliminaryPredicate i cut => .some (.preliminaryPredicate i cut)
  | .weightedCell i K => .some (.weightedCell i K)
  | .lateGate g => .some (.late g)
  | .finalCopy _ | .finalTail _ => .none

theorem ofOriginal_branch [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : LocatedFault p α ha h₀ e)
    (v : Fault p α ha h₀ e) (hv : ofOriginal p α ha h₀ e g = some v) (f : W) :
    g.branch (R := R) p f =
      elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (2 * k + 1)) f
        (Fault.columns p α ha h₀ e v) := by
  cases g <;> simp only [ofOriginal, Option.some.injEq, reduceCtorEq] at hv
  all_goals subst v
  case probePreparation b l K => cases b <;> rfl
  all_goals rfl

/-- The whole early fault family uses the same corrected tail as
a native early branch expressed using the original measurement basis. -/
theorem ofOriginal_recompile [Nonempty I] (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (g : LocatedFault p α ha h₀ e)
    (v : Fault p α ha h₀ e) (hv : ofOriginal p α ha h₀ e g = some v) (f : W) :
    recompile p (zeroLabelCode α h₀ k) (reedSolomon α (2 * k + 1))
      (reedSolomon α (Fintype.card I - k)) (g.branch (R := R) p) f =
      Fault.branch p α ha h₀ e v f := by
  rw [funext (ofOriginal_branch p α ha h₀ e g v hv), recompile_elementaryTail]
  rfl

/-- The two conditions required of each early recorded slice. If the
first-word slice is nonzero, the same raw probe pair must pass the
paired predicate. A changed preliminary report can change the
operator coefficient and still satisfy this condition. -/
def PassingSlices (C D : Set W) (S : W → ℂ) (a : Pre → ℂ) : Prop :=
  ∀ (s : Spectators R I p) (y w : W) (bank : PreBank I p),
    SelectedSupport p S (firstSlice p a s y w bank) ∧
      (firstSlice p a s y w bank ≠ 0 →
        PairedReplacement.reject p C D (PairedReplacement.packProbe p s.1.2 y) = 0)

private theorem passing_support_image (C D : Set W) (S : W → ℂ)
    (M : Matrix Pre R ℂ) (ψ : R → ℂ) (f : W)
    (h : PassingSlices p C D S (M *ᵥ ψ))
    (s : TRef) (q y v : W) :
    SelectedSupport p S (fun x => (elementaryTail p C D f M *ᵥ ψ)
        (selectedSourceRecord p C D s q y v x)) := by
  let z := PairedReplacement.reject p C D (PairedReplacement.packProbe p q y)
  let a : Spectators R I p := ((s.1.1, q), v)
  let fiber := firstSlice p (M *ᵥ ψ) a y s.1.2 s.2
  have hfiber (u : W) (hzero : z ≠ 0) :
      firstSlice p (M *ᵥ ψ) ((s.1.1, q), u) y s.1.2 s.2 = 0 :=
    not_not.mp fun hne => hzero ((h _ _ _ _).2 hne)
  by_cases hf : (fun _ : I => z) = f
  · by_cases hzero : z = 0
    · have hn : z ≠ 1 := hzero.trans_ne zero_ne_one
      have he : (fun x => (elementaryTail p C D f M *ᵥ ψ)
          (selectedSourceRecord p C D s q y v x)) = fiber := by
        funext x
        rw [elementaryTail_record, ite_eq_left hf, selectedInput, ite_eq_right hn]
        rcases s with ⟨⟨r, w⟩, bank⟩
        rfl
      rw [he]
      exact (h a y s.1.2 s.2).1
    · have he : (fun x => (elementaryTail p C D f M *ᵥ ψ)
          (selectedSourceRecord p C D s q y v x)) = 0 := by
        funext x
        rw [elementaryTail_record, ite_eq_left hf, selectedInput]
        by_cases hz : z = 1
        · rw [ite_eq_left hz]
          exact congrFun (hfiber x hzero) v
        · rw [ite_eq_right hz]
          exact congrFun (hfiber v hzero) x
      rw [he]
      exact SelectedSupport.zero p _
  · have he : (fun x => (elementaryTail p C D f M *ᵥ ψ)
        (selectedSourceRecord p C D s q y v x)) = 0 := by
      funext x
      rw [elementaryTail_record, ite_eq_right hf]
      rfl
    rw [he]
    exact SelectedSupport.zero p _

/-- Promote the raw compiler-image proof to every complete hardware
record, including inconsistent reports and rows outside that image. -/
theorem passing_support (C D : Set W) (S : W → ℂ)
    (M : Matrix Pre R ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p)
    (h : PassingSlices p C D S (M *ᵥ ψ)) :
    SelectedSupport p S (branchSlice p (fun f => elementaryTail p C D f M) ψ t) := by
  unfold branchSlice
  exact selectedProperty_of_ideal_image p C D (SelectedSupport p S) (SelectedSupport.zero p S)
    (elementaryTail p C D t.report M *ᵥ ψ) (elementaryTail_off_image p C D M ψ t.report)
    (passing_support_image p C D S M ψ t.report h) t.reference t.other t.probes t.bank t.scratch

private theorem slice_contract {S : W → ℂ} {q : Prop} {a : W → ℂ} {j : I}
    {E : Matrix W W ℂ} (hs : ManyBody.IsSupportedOn E {j}) (he : a = E *ᵥ S)
    (hq : E ≠ 0 → q) : SelectedSupport p S a ∧ (a ≠ 0 → q) := by
  refine ⟨SelectedSupport.of_site p hs he, fun hn => hq ?_⟩
  intro h
  exact hn (by rw [he, h, Matrix.zero_mulVec])

/-- Forward SUM or Fourier replacement at the actual coordinate. -/
theorem forward_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (j : I) (g : HeadGateFault p)
    (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (beforeTailWithHeadFault p α ha h₀ e j g *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he⟩ := beforeTailWithHeadFault_firstSlice_of_lt p α ha h₀ e hk j g ψ s y w bank
  refine ⟨SelectedSupport.of_site p hE he, ?_⟩
  intro hn
  obtain ⟨x, hx⟩ : ∃ x : W, firstSlice p
      (beforeTailWithHeadFault p α ha h₀ e j g *ᵥ ψ) s y w bank x ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  have hpass := beforeTailWithHeadFault_probes_pass_of_lt p α ha h₀ e hk j g ψ
    ((((s, x), y), w), bank) hx
  exact hpass

/-- The preliminary predicate is evaluated with the actual corrupted
lane and bank. Its changed report remains in the first-word slice. -/
theorem preliminaryPredicate_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (j : I)
    (cut : PredicateLocation (I := I) p (zeroLabelCode α h₀ k)) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (predicateLocationBeforeTail p α ha h₀ e j cut *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he, hp⟩ := predicateLocation_beforeTail_with_pass_of_lt
    p α ha h₀ e hk j cut ψ s y w bank
  exact slice_contract p hE he hp

/-- A physical weighted cell can affect its data, third-probe and
preliminary-flag ports. The passing proof uses one shared paired edit. -/
theorem coupling_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (j : I)
    (K : FlaggedCoupling.CellMatrix p j) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (couplingCellBeforeTail p α ha h₀ e j K *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he, hp⟩ := couplingCell_beforeTail_of_lt p α ha h₀ e hk j K ψ s y w bank
  exact slice_contract p hE he fun hn => (hp hn).2

/-- The elementary coupling gates and native inverse rotation each
retain their actual location and the same paired passing property. -/
theorem late_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (g : LateGateFault I p) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (lateGateBeforeTail p α ha h₀ e g *ᵥ ψ) := by
  intro s y w bank
  obtain ⟨E, hE, he, hp⟩ := lateGate_beforeTail_of_lt p α ha h₀ e hk g ψ s y w bank
  exact slice_contract p hE he fun hn => (hp hn).2

/-- One preliminary copy replacement can alter the fourth word and
bank amplitudes coherently. The selected data and both paired probe
factors keep their clean support. -/
theorem preliminaryCopy_passing (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I)
    (g : PreliminaryCopyCut (I := I) p) (ψ : R → ℂ) :
    PassingSlices p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (beforeTailWithCopyFault p α ha h₀ e g.before g.after g.replacement *ᵥ ψ) := by
  intro s y w bank
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let g₀ := ψ s.1.1 * S s.1.2 * T y *
    copiedFourth p C g.before g.after g.replacement S w bank * S s.2
  rw [beforeTailWithCopyFault_mulVec_of_lt p α ha h₀ e hk g.before g.after
    g.visit.1 g.visit.2 g.cut g.replacement g.support ψ]
  have he : firstSlice p
      (liveTensor p ψ S S T (copiedFourth p C g.before g.after g.replacement S) S) s y w bank =
      g₀ • S := by
    funext x
    change ψ s.1.1 * S x * S s.1.2 * T y *
      copiedFourth p C g.before g.after g.replacement S w bank * S s.2 = g₀ * S x
    dsimp only [g₀]
    ring
  change SelectedSupport p S _ ∧ (_ ≠ 0 → _)
  rw [he]
  refine ⟨SelectedSupport.clean p S g₀, fun hn => ?_⟩
  have hg : g₀ ≠ 0 := fun h => hn (by rw [h, zero_smul])
  have hq : s.1.2 ∈ C := by
    by_contra hh
    exact hg (by simp [g₀, show S s.1.2 = 0 from ite_eq_right hh])
  have hy : y ∈ D := by
    by_contra hh
    exact hg (by simp [g₀, show T y = 0 from ite_eq_right hh])
  exact (PairedReplacement.reject_pack p _ _ _ _).mpr
    ⟨PairedProbe.zip s.1.2 y, ⟨hq, hy⟩, by simp⟩

private theorem preparation_image_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (b : SourceResource ⊕ ProbeResource) (l : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (l.Local p) (l.Local p) ℂ) (ψ : R → ℂ) (f : W)
    (s : TRef) (q y v : W) :
    let C := zeroLabelCode α h₀ k
    let D := reedSolomon α (Fintype.card I - k)
    SelectedSupport p (syndromeTarget C.toAddSubgroup)
      (fun x => (elementaryTail p C D f
          (resourceInput p α ha h₀ e b (locatedPreparation p α ha h₀ e l K)) *ᵥ ψ)
        (selectedSourceRecord p C D s q y v x)) := by
  intro C D
  cases b with
  | inl b =>
    rcases s with ⟨⟨r, w⟩, bank⟩
    change SelectedSupport p (syndromeTarget C.toAddSubgroup) (fun x =>
      (nativeSourceBranchWithPredicate p R α ha h₀ e D b l K f *ᵥ ψ)
        (selectedSourceRecord p C D ((r, w), bank) q y v x))
    obtain ⟨J, E, hJ, hE, he⟩ := nativeSource_complement_selected_supported p α ha h₀ e hk
      b l K f r q y w v bank
    refine ⟨ψ r • E, (hE.smul _).mem_weightAtMostOperators hJ, ?_⟩
    rw [Matrix.smul_mulVec]
    simpa only [Submodule.coe_toAddSubgroup] using he ψ
  | inr b =>
    exact probeTail_selectedSupport p α ha h₀ e hk D b
      (locatedPreparation p α ha h₀ e l K) ψ f s q y v

private theorem preparation_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (b : SourceResource ⊕ ProbeResource) (l : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (l.Local p) (l.Local p) ℂ) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (Fault.branch p α ha h₀ e (.preparation b l K)) ψ t) := by
  unfold branchSlice Fault.branch Fault.columns
  let C : Set W := zeroLabelCode α h₀ k
  let D : Set W := reedSolomon α (Fintype.card I - k)
  let S := syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup
  let M : Matrix Pre R ℂ := resourceInput p α ha h₀ e b (locatedPreparation p α ha h₀ e l K)
  exact selectedProperty_of_ideal_image p C D (SelectedSupport p S)
    (SelectedSupport.zero p S) (elementaryTail p C D t.report M *ᵥ ψ)
    (elementaryTail_off_image p C D M ψ t.report)
    (preparation_image_support p α ha h₀ e hk b l K ψ t.report)
    t.reference t.other t.probes t.bank t.scratch

/-- Full-record output support for each native gate before the paired
copying stage. All these alternatives charge exactly one location. -/
theorem Fault.support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : k < Fintype.card I) (g : Fault p α ha h₀ e) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (Fault.branch p α ha h₀ e g) ψ t) := by
  cases g with
  | preparation b l K => exact preparation_support p α ha h₀ e hk b l K ψ t
  | forward i g => exact passing_support p _ _ _ _ ψ t (forward_passing p α ha h₀ e hk i g ψ)
  | preliminaryCopy g =>
    exact passing_support p _ _ _ _ ψ t (preliminaryCopy_passing p α ha h₀ e hk g ψ)
  | preliminaryPredicate i g =>
    exact passing_support p _ _ _ _ ψ t (preliminaryPredicate_passing p α ha h₀ e hk i g ψ)
  | weightedCell i K =>
    exact passing_support p _ _ _ _ ψ t (coupling_passing p α ha h₀ e hk i K ψ)
  | late g => exact passing_support p _ _ _ _ ψ t (late_passing p α ha h₀ e hk g ψ)

open FactoryInitialization in
/-- The physical resource initializer is applied before any gate of
its block. The ket contains the chosen local amplitudes at the born
wire and computational zero on the other initializers. -/
noncomputable def resourceInitializerBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (b : SourceResource ⊕ ProbeResource) (i : I) (a : ZMod p → ℂ) (f : W) :
    Matrix Work R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) f
    (resourceInput p α ha h₀ e b
      (FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p i a))

/-- Seed and nonseed initialization both resolve to the first actual
touch on that wire. The nonseed case needs positive source degree. -/
theorem resourceInitializer_resolve (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I)
    (hk : 1 ≤ k)
    (b : SourceResource ⊕ ProbeResource) (i : I) (a : ZMod p → ℂ) :
    ∃ g : Fault p α ha h₀ e, ∀ f, resourceInitializerBranch (R := R) p α ha h₀ e b i a f =
      Fault.branch p α ha h₀ e g f := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨.preparation b (.seed j)
      (weightedFourier p 1 * Matrix.of (fun a' b' : ZMod p => if b' = 0 then a a' else 0)), ?_⟩
    intro f
    rw [resourceInitializerBranch, PreparedFactory.seedInitialization_eq]
    rfl
  · obtain ⟨l, K, he⟩ := FactoryInitialization.nonseed_location p α ha h₀ e hk i hi a
    refine ⟨.preparation b l K, fun f => ?_⟩
    rw [resourceInitializerBranch, he]
    rfl

end FTQCLean.AharonovBenOr.RecoveryComplementaryEarly
