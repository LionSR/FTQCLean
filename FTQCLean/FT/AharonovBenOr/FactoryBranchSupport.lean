/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryBoundaryFaults

/-!
# Logical recovery on selected factory records

The physical first output is used both when the paired test keeps
block one and when it selects the fifth block. The actual recorded
branch supplies a ket in the one-site error space before ideal
correction, with all other outputs held in the slice label.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes (Word shifted)
open FinalFactoryFault (outputSlice)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local notation "W" => Word I p

local instance branchDecEqBank : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance branchDecEqReference : DecidableEq (TailReference R I p) := inferInstance
local instance branchDecEqProbe : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance branchDecEqLive :
    DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance branchDecEqInput : DecidableEq (TailInput R I p) := inferInstance
local instance branchDecEqOutput : DecidableEq (TailOutput R I p) := inferInstance

/-- A fixed-record selected ket is in the linear one-site error space. -/
def SelectedSupport (S a : W → ℂ) : Prop :=
  ∃ E : Matrix W W ℂ, E ∈ ManyBody.weightAtMostOperators (fun _ : I => ZMod p) 1 ∧ a = E *ᵥ S

theorem SelectedSupport.of_site {S a : W → ℂ} {j : I} {E : Matrix W W ℂ}
    (hE : ManyBody.IsSupportedOn E {j}) (ha : a = E *ᵥ S) : SelectedSupport p S a :=
  ⟨E, hE.mem_weightAtMostOperators (by simp), ha⟩

theorem SelectedSupport.clean (S : W → ℂ) (c : ℂ) : SelectedSupport p S (c • S) := by
  refine ⟨c • (1 : Matrix W W ℂ), Submodule.smul_mem _ _ (ManyBody.one_mem_weightAtMostOperators
      1), ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

theorem SelectedSupport.zero (S : W → ℂ) : SelectedSupport p S 0 := by
  simpa only [zero_smul] using SelectedSupport.clean p S 0

theorem SelectedSupport.shifted (C : AddSubgroup W) (u : W) (hu : hammingNorm u ≤ 1) (c : ℂ) :
    SelectedSupport p (syndromeTarget C) (c • shifted p C u) := by
  classical
  let P : QuditPauli p I := GenPauli.ofX u
  have hw : P.support.card ≤ 1 := by
    have hs : P.support = Finset.univ.filter (u · ≠ 0) := by
      ext i
      simp [P, GenPauli.ofX]
    rw [hs]
    exact hu
  refine ⟨c • QuditPauli.toMatrix P, ?_, ?_⟩
  · apply Submodule.smul_mem
    exact (GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar p) P).mem_weightAtMostOperators hw
  · rw [Matrix.smul_mulVec]
    congr 1
    funext x
    simp only [Matrix.mulVec, dotProduct, QuditPauli.toMatrix_apply, P, GenPauli.ofX,
      AddChar.map_zero_eq_one, ite_mul, one_mul, zero_mul,
      show ∀ y : W, x = y + u ↔ y = x - u by
        intro y; rw [eq_comm, eq_sub_iff_add_eq],
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [FactoryProbes.shifted]

/-- Apply #74's ideal coherent decoder to arbitrary records for which a
physical slice contract has been supplied. The single joint junk ket
keeps the record, reference and both correction targets. -/
theorem corrected_records {T : Type} (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (a : T → W → ℂ)
    (hs : ∀ t, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup) (a t)) :
    ∃ junk : T → W × W → ℂ, ∀ t x z y,
      correctSlice p α ha h₀ d (a t) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (z, y) := by
  classical
  have h (t : T) : ∃ η : W × W → ℂ, ∀ x z y,
      correctSlice p α ha h₀ d (a t) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * η (z, y) := by
    obtain ⟨E, hE, hslice⟩ := hs t
    obtain ⟨η, hη⟩ := correctSlice_siteErrors p α ha h₀ hm hd E hE
    rw [hslice, hη, ← FactoryProbes.labelZero_eq p α h₀ d]
    exact ⟨η, fun (_ _ _ : W) => rfl⟩
  choose junk hjunk using h
  exact ⟨junk, hjunk⟩

/-- Source preparation covers the actual first or fifth output selected
by the private paired verdict, including rejection and zero branches. -/
theorem sourcePreparation_selectedSupport (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (f : W) (ψ : R → ℂ)
    (r : R) (q y w other : W) (bank : PreBank I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (nativeSourceBranch p R α ha h₀ e source loc K f *ᵥ ψ)
        (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          ((r, w), bank) q y other x)) := by
  obtain ⟨J, E, hJ, hE, hslice⟩ :=
    nativeSource_selected_supported p α ha h₀ e hm source loc K f r q y w other bank
  refine ⟨ψ r • E, (hE.smul _).mem_weightAtMostOperators hJ, ?_⟩
  simpa only [Matrix.smul_mulVec, Submodule.coe_toAddSubgroup] using hslice ψ

/-- The final predicate and replacement contracts hold on the full
hardware output, including nonbinary faulty reports and dirty scratch. -/
theorem finalTail_selectedSupport (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (fault : FinalFactoryFault.Fault p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W))
    (ψ : R → ℂ) (f : W) (out : (W × W) × W)
    (s : PairedReplacement.Spectator (TailReference R I p) I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (outputSlice p (FinalFactoryFault.factoryBranch p α ha h₀ e fault f *ᵥ ψ) out s) := by
  obtain ⟨j, _, hj⟩ := FinalFactoryFault.factoryBranch_outputSlice p α ha h₀ e hm fault ψ
  obtain ⟨E, hE, hs, _⟩ := hj f out s
  exact SelectedSupport.of_site p hE hs


private theorem basisInclusion_eval {A B : Type} [Fintype A] [DecidableEq B]
    (J : A ↪ B) (φ : A → ℂ) (x : A) : (Matrix.basisInclusion J *ᵥ φ) (J x) = φ x := by
  classical
  rw [Matrix.mulVec, dotProduct]
  change (∑ y, (if J x = J y then (1 : ℂ) else 0) * φ y) = φ x
  simp only [J.injective.eq_iff, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A complete native compiler row, paired with its own report, retains
the exact input amplitude in the physical input layout. -/
theorem elementaryTail_at_image (C D : Set W)
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (f : W) (x : TailInput R I p) :
    (elementaryTail p C D f M *ᵥ ψ) (coherentImage p C D x) =
      if (fun _ : I => PairedReplacement.reject p C D x.2) = f then
        (M *ᵥ ψ) ((tailLayout p).symm x) else 0 := by
  let φ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by simp [φ, Function.comp_assoc]
  rw [elementaryTail_mulVec p C D M ψ φ hφ, basisInclusion_eval]
  rfl

noncomputable def selectedInput (C D : Set W) (s : TailReference R I p) (q y other x : W) :
    TailInput R I p :=
  let raw := PairedReplacement.packProbe p q y
  if PairedReplacement.reject p C D raw = 1 then (((s, other), x), raw)
  else (((s, x), other), raw)

omit [Fintype R] [DecidableEq R] in
private theorem selectedInput_image (C D : Set W) (s : TailReference R I p) (q y other x : W) :
    coherentImage p C D (selectedInput p C D s q y other x) =
      selectedSourceRecord p C D s q y other x := by
  dsimp only [selectedInput, selectedSourceRecord]
  split_ifs <;> rfl

omit [Fintype R] [DecidableEq R] [DecidableEq I] in
private theorem selectedInput_probe (C D : Set W) (s : TailReference R I p) (q y other x : W) :
    (selectedInput p C D s q y other x).2 = PairedReplacement.packProbe p q y := by
  dsimp only [selectedInput]
  split_ifs <;> rfl

theorem elementaryTail_record (C D : Set W)
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (q y other x : W) :
    (elementaryTail p C D f M *ᵥ ψ) (selectedSourceRecord p C D s q y other x) =
      if (fun _ : I => PairedReplacement.reject p C D (PairedReplacement.packProbe p q y)) = f
      then (M *ᵥ ψ) ((tailLayout p).symm (selectedInput p C D s q y other x)) else 0 := by
  let φ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by simp [φ, Function.comp_assoc]
  rw [elementaryTail_mulVec p C D M ψ φ hφ, ← selectedInput_image p C D,
    basisInclusion_eval, selectedInput_probe p C D]
  rfl

theorem afterTail_record (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (q y other x : W) :
    let C : Set W := zeroLabelCode α h₀ d
    let D : Set W := reedSolomon α (2 * d + 1)
    (afterTail p α h₀ d f M *ᵥ ψ) (selectedSourceRecord p C D s q y other x) =
      if (fun _ : I => PairedReplacement.reject p C D (PairedReplacement.packProbe p q y)) = f
      then (M *ᵥ ψ) ((tailLayout p).symm (selectedInput p C D s q y other x)) else 0 :=
  elementaryTail_record p _ _ M ψ f s q y other x

private theorem acceptOnly_selectedSupport [Nonempty I]
    (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (f : W)
    (s : Spectators R I p) (y w : W) (bank : PreBank I p)
    (hzero : f ≠ 0 → afterTail p α h₀ d f M *ᵥ ψ = 0)
    (hkeep : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (firstSlice p (M *ᵥ ψ) s y w bank)) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (afterTail p α h₀ d f M *ᵥ ψ)
        (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          ((s.1.1, w), bank) s.1.2 y s.2 x)) := by
  let C : Set W := zeroLabelCode α h₀ d
  let D : Set W := reedSolomon α (2 * d + 1)
  let z := PairedReplacement.reject p C D (PairedReplacement.packProbe p s.1.2 y)
  by_cases hf : f = 0
  · subst f
    by_cases hz : z = 0
    · have hv : z ≠ 1 := hz.trans_ne zero_ne_one
      have he : (fun x => (afterTail p α h₀ d 0 M *ᵥ ψ)
          (selectedSourceRecord p C D ((s.1.1, w), bank) s.1.2 y s.2 x)) =
          firstSlice p (M *ᵥ ψ) s y w bank := by
        funext x
        rw [afterTail_record]
        change (if (fun _ : I => z) = 0 then _ else 0) = _
        rw [ite_eq_left (by rw [hz]; rfl), selectedInput, ite_eq_right hv]
        rcases s with ⟨⟨r, q⟩, v⟩
        rfl
      exact he ▸ hkeep
    · have hflag : (fun _ : I => z) ≠ 0 := fun h => hz (congrFun h (Classical.choice inferInstance))
      have he : (fun x => (afterTail p α h₀ d 0 M *ᵥ ψ)
          (selectedSourceRecord p C D ((s.1.1, w), bank) s.1.2 y s.2 x)) = 0 := by
        funext x
        rw [afterTail_record]
        exact ite_eq_right hflag
      rw [he]
      exact SelectedSupport.zero p _
  · rw [hzero hf]
    exact SelectedSupport.zero p _

/-- The forward head, addressed coupling, and elementary late gates all
pass the actual paired test and satisfy the selected-block contract. -/
theorem acceptOnly_gate_selectedSupport [Nonempty I]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (fault : (I × HeadGateFault p) ⊕ ((j : I) × FlaggedCoupling.CellMatrix p j) ⊕ LateGateFault I p)
    (ψ : R → ℂ) (f : W) (s : Spectators R I p) (y w : W) (bank : PreBank I p) :
    let loc : LocatedFault p α ha h₀ e := match fault with
      | .inl (i, h) => .initialGate i h
      | .inr (.inl ⟨i, K⟩) => .weightedCell i K
      | .inr (.inr h) => .lateGate h
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (loc.branch p f *ᵥ ψ)
        (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          ((s.1.1, w), bank) s.1.2 y s.2 x)) := by
  cases fault with
  | inl h =>
    obtain ⟨i, g⟩ := h
    apply acceptOnly_selectedSupport p α h₀ d _ ψ f s y w bank
    · intro hf
      change factoryWithHeadFault p α ha h₀ e i g f *ᵥ ψ = 0
      rw [factoryWithHeadFault_mulVec p α ha h₀ e hm, ite_eq_right hf]
    · obtain ⟨E, hs, he⟩ := beforeTailWithHeadFault_firstSlice p α ha h₀ e hm i g ψ s y w bank
      exact SelectedSupport.of_site p hs he
  | inr h =>
    cases h with
    | inl h =>
      obtain ⟨i, K⟩ := h
      apply acceptOnly_selectedSupport p α h₀ d _ ψ f s y w bank
      · intro hf
        change factoryWithCouplingCell p α ha h₀ e i K f *ᵥ ψ = 0
        rw [factoryWithCouplingCell_mulVec p α ha h₀ e hm, ite_eq_right hf]
      · obtain ⟨E, hs, he, _⟩ := couplingCell_beforeTail p α ha h₀ e hm i K ψ s y w bank
        exact SelectedSupport.of_site p hs he
    | inr h =>
      apply acceptOnly_selectedSupport p α h₀ d _ ψ f s y w bank
      · intro hf
        change factoryWithLateGateFault p α ha h₀ e h f *ᵥ ψ = 0
        rw [factoryWithLateGateFault_mulVec p α ha h₀ e hm, ite_eq_right hf]
      · obtain ⟨E, hs, he, _⟩ := lateGate_beforeTail p α ha h₀ e hm h ψ s y w bank
        exact SelectedSupport.of_site p hs he


/-- The actual probe circuit with one supplied third or fourth resource.
The other four blocks are prepared by the same native program. -/
noncomputable def beforeTailWithProbe (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (probe : ProbeResource) (β : W → ℂ) :
    Matrix (WithPreBank R I p) R ℂ :=
  beforeTail p α ha h₀ d (match probe with
    | .third => attachHeadWithThird p R α ha h₀ e β
    | .fourth => attachHeadWithFourth p R α ha h₀ e β)

/-- The physical replacement of a seed or fill gate in one probe,
with an explicit code for the final Fourier-side membership test. -/
noncomputable def probePreparationWithPredicate (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (D : Set W) (probe : ProbeResource)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (f : W) : Matrix (TailOutput R I p) R ℂ :=
  elementaryTail p (zeroLabelCode α h₀ d) D f
    (beforeTailWithProbe p α ha h₀ e probe (locatedPreparation p α ha h₀ e loc K))

/-- Exact raw-record amplitude after the addressed preliminary control,
inverse Fourier, paired arithmetic, and physical fallback swap. -/
theorem probeTail_record (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (D : Set W) (probe : ProbeResource) (β : W → ℂ) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (q y other x : W) :
    let C : Set W := zeroLabelCode α h₀ d
    let raw := PairedReplacement.packProbe p q y
    let v := selectedInput p C D s q y other x
    (elementaryTail p C D f (beforeTailWithProbe p α ha h₀ e probe β) *ᵥ ψ)
      (selectedSourceRecord p C D s q y other x) =
      if (fun _ : I => PairedReplacement.reject p C D raw) = f then
        match probe with
        | .third => thirdTailKet p α ha h₀ d β ψ v
        | .fourth => coherentTailKet p α ha h₀ d β ψ v
      else 0 := by
  dsimp only
  rw [elementaryTail_record]
  cases probe
  · rw [beforeTailWithProbe, beforeTail_third_mulVec_of_lt p α ha h₀ e hd]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  · rw [beforeTailWithProbe, beforeTail_coherentFourth_mulVec_of_lt p α ha h₀ e hd]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- A bad fourth resource changes only the coefficient after either
setting of the final paired selector. -/
theorem fourthProbe_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (D : Set W) (β : W → ℂ) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (q y other : W) :
    let C := zeroLabelCode α h₀ d
    let S := syndromeTarget C.toAddSubgroup
    let raw := PairedReplacement.packProbe p q y
    let z := PairedReplacement.reject p C D raw
    let a := if (fun _ : I => z) = f then
      ψ s.1.1 * coherentProbeAmplitude p α ha h₀ d β raw s.1.2 s.2 * S other
      else 0
    (fun x => (elementaryTail p (C : Set W) D f
      (beforeTailWithProbe p α ha h₀ e .fourth β) *ᵥ ψ)
      (selectedSourceRecord p (C : Set W) D s q y other x)) = a • S := by
  intro C S raw z a
  funext x
  rw [probeTail_record p α ha h₀ e hd D .fourth β ψ f s q y other x]
  change (if (fun _ : I => z) = f then coherentTailKet p α ha h₀ d β ψ
    (selectedInput p C D s q y other x) else 0) = a * S x
  by_cases hf : (fun _ : I => z) = f
  · simp only [a, hf, ite_true, selectedInput]
    split_ifs <;> dsimp [coherentTailKet, S, C, raw] <;> ring
  · simp [a, hf]

/-- Probe preparation with either selected resource. A third preparation
replacement can cause a radius-one shift in a kept branch. On rejection
the fifth resource is clean. A fourth replacement leaves both factors clean. -/
theorem probeTail_selectedSupport (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I) (D : Set W)
    (probe : ProbeResource) (β : W → ℂ) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (q y other : W) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (elementaryTail p (zeroLabelCode α h₀ d) D f
        (beforeTailWithProbe p α ha h₀ e probe β) *ᵥ ψ)
        (selectedSourceRecord p (zeroLabelCode α h₀ d) D s q y other x)) := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let z := PairedReplacement.reject p (C : Set W) (D : Set W) (PairedReplacement.packProbe p q y)
  let S := syndromeTarget C
  let t : W → TailInput R I p := selectedInput p (C : Set W) (D : Set W) s q y other
  have heq := funext (probeTail_record p α ha h₀ e hd D probe β ψ f s q y other)
  rw [heq]
  cases probe with
  | third =>
    change SelectedSupport p S
      (fun x => if (fun _ : I => z) = f then thirdTailKet p α ha h₀ d β ψ (t x) else 0)
    by_cases hf : (fun _ : I => z) = f
    · simp only [hf, ite_true]
      let c := ψ s.1.1 * S q * thirdFaultSlice p α ha h₀ d β s.1.2 y *
        recordedFourth p (C : Set W) (fun _ => 1) s.1.2 s.2
      by_cases hr : z = 1
      · have he : (fun x => thirdTailKet p α ha h₀ d β ψ (t x)) =
            (c * firstAfterThird p C s.1.2 other) • S := by
          funext x
          dsimp [t, selectedInput]
          rw [ite_eq_left hr]
          change ψ s.1.1 * firstAfterThird p C s.1.2 other * S q *
            thirdFaultSlice p α ha h₀ d β s.1.2 y *
            recordedFourth p (C : Set W) (fun _ => 1) s.1.2 s.2 * S x = _
          dsimp only [c, Pi.smul_apply, smul_eq_mul]
          ring
        rw [he]
        exact SelectedSupport.clean p S _
      · obtain ⟨u, hu, he⟩ := firstAfterThird_radius_one p C s.1.2
        have hket : (fun x => thirdTailKet p α ha h₀ d β ψ (t x)) =
            (c * S other) • shifted p C u := by
          funext x
          dsimp [t, selectedInput]
          rw [ite_eq_right hr]
          change ψ s.1.1 * firstAfterThird p C s.1.2 x * S q *
            thirdFaultSlice p α ha h₀ d β s.1.2 y *
            recordedFourth p (C : Set W) (fun _ => 1) s.1.2 s.2 * S other = _
          rw [he]
          dsimp only [c, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hket]
        exact SelectedSupport.shifted p C u hu _
    · simp only [hf, ite_false]
      exact SelectedSupport.zero p _
  | fourth =>
    change SelectedSupport p S
      (fun x => if (fun _ : I => z) = f then coherentTailKet p α ha h₀ d β ψ (t x) else 0)
    by_cases hf : (fun _ : I => z) = f
    · simp only [hf, ite_true]
      let c := ψ s.1.1 * coherentProbeAmplitude p α ha h₀ d β
        (PairedReplacement.packProbe p q y) s.1.2 s.2 * S other
      have he : (fun x => coherentTailKet p α ha h₀ d β ψ (t x)) = c • S := by
        funext x
        dsimp [t, selectedInput]
        split_ifs <;> dsimp [coherentTailKet, c, S, C] <;> ring
      rw [he]
      exact SelectedSupport.clean p S c
    · simp only [hf, ite_false]
      exact SelectedSupport.zero p _

/-- Probe preparation with either selected resource. A third preparation
replacement can cause a radius-one shift in a kept branch. On rejection
the fifth resource is clean. A fourth replacement leaves both factors clean. -/
theorem probePreparation_selectedSupport (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (probe : ProbeResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (q y other : W) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (preparationFaultBranch p R α ha h₀ e loc probe f K *ᵥ ψ)
        (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          s q y other x)) := by
  have hs := probeTail_selectedSupport p α ha h₀ e (by omega)
    (reedSolomon α (2 * d + 1)) probe (locatedPreparation p α ha h₀ e loc K) ψ f s q y other
  cases probe <;> exact hs

/-- The preliminary predicate's corrupted lane can change only one
coordinate of the rotated third word. It still passes the paired test. -/
theorem preliminaryPredicate_selectedSupport [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (j : I)
    (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set W))
    (ψ : R → ℂ) (f : W) (s : Spectators R I p) (y w : W) (bank : PreBank I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (factoryWithPredicateLocation p α ha h₀ e j loc f *ᵥ ψ)
        (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          ((s.1.1, w), bank) s.1.2 y s.2 x)) := by
  let M := predicateLocationBeforeTail (R := R) p α ha h₀ e j loc
  apply acceptOnly_selectedSupport p α h₀ d M ψ f s y w bank
  · intro hf
    let φ := (M *ᵥ ψ) ∘ (tailLayout p).symm
    have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by simp [φ, Function.comp_assoc]
    rw [afterTail_supported_accept p α h₀ d M ψ φ hφ ?_ f, ite_eq_right hf]
    intro z hz
    obtain ⟨⟨⟨⟨⟨s', x⟩, y'⟩, w'⟩, bank'⟩, rfl⟩ := (tailLayout p).surjective z
    change ((M *ᵥ ψ) ∘ (tailLayout p).symm) (tailLayout p ((((s', x), y'), w'), bank')) ≠ 0 at hz
    rw [Function.comp_apply, Equiv.symm_apply_apply] at hz
    obtain ⟨E, _, he, hpass⟩ := predicateLocation_beforeTail_with_pass p α ha h₀ e hm
      j loc ψ s' y' w' bank'
    apply hpass
    intro h
    have h' := congrFun he x
    rw [h, Matrix.zero_mulVec] at h'
    exact hz h'
  · obtain ⟨E, hE, hs⟩ := predicateLocation_beforeTail p α ha h₀ e hm j loc ψ s y w bank
    exact SelectedSupport.of_site p hE hs

/-- A faulty preliminary copy leaves the selected block clean. -/
theorem preliminaryCopy_selectedSupport [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (cut : PreliminaryCopyCut (I := I) p) (ψ : R → ℂ) (f : W)
    (s : Spectators R I p) (y w : W) (bank : PreBank I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (factoryWithCopyFault p α ha h₀ e cut.before cut.after cut.replacement f *ᵥ ψ)
        (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          ((s.1.1, w), bank) s.1.2 y s.2 x)) := by
  let M := beforeTailWithCopyFault (R := R) p α ha h₀ e cut.before cut.after cut.replacement
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let S := syndromeTarget C
  apply acceptOnly_selectedSupport p α h₀ d M ψ f s y w bank
  · intro hf
    change factoryWithCopyFault p α ha h₀ e cut.before cut.after cut.replacement f *ᵥ ψ = 0
    rw [factoryWithCopyFault_mulVec p α ha h₀ e hm cut.before cut.after cut.visit.1 cut.visit.2
      cut.cut cut.replacement cut.support, ite_eq_right hf]
  · have hs := beforeTailWithCopyFault_mulVec p α ha h₀ e hm cut.before cut.after cut.visit.1
      cut.visit.2 cut.cut cut.replacement cut.support ψ
    let c := ψ s.1.1 * S s.1.2 * syndromeTarget D y *
      copiedFourth p C cut.before cut.after cut.replacement S w bank * S s.2
    have he : firstSlice p (M *ᵥ ψ) s y w bank = c • S := by
      change firstSlice p (beforeTailWithCopyFault p α ha h₀ e cut.before cut.after
        cut.replacement *ᵥ ψ) s y w bank = _
      rw [hs]
      funext x
      change ψ s.1.1 * S x * S s.1.2 * syndromeTarget D y *
        copiedFourth p C cut.before cut.after cut.replacement S w bank * S s.2 = _
      dsimp only [c, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact SelectedSupport.clean p S c


/-- Physical row with exactly the selected first word free. The genuine
other data word and all raw probe, bank, and scratch outputs stay fixed. -/
def selectedOutputRow (s : TailReference R I p) (other : W) (raw : PairedReplacement.Probe I p)
    (bank : PairedReplacement.Bank I p) (scratch x : W) : TailOutput R I p :=
  (((((s, x), other), raw), bank), scratch)

omit [Fintype R] [DecidableEq R] in
private theorem selectedSourceRecord_eq_row (C D : Set W) (s : TailReference R I p)
    (q y other x : W) :
    selectedSourceRecord p C D s q y other x =
      selectedOutputRow p s other (PairedReplacement.packProbe p q y)
        (fun _ => PairedReplacement.finishedLane p C D (PairedReplacement.packProbe p q y))
        0 x := by
  let raw := PairedReplacement.packProbe p q y
  have h (a b : W) :
      coherentImage p C D (((s, a), b), raw) =
        selectedOutputRow p s
          (if PairedReplacement.reject p C D raw = 1 then a else b) raw
          (fun _ => PairedReplacement.finishedLane p C D raw) 0
          (if PairedReplacement.reject p C D raw = 1 then b else a) := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) rfl
    · exact PairedReplacement.replaced_blocks p C D s a b raw
    · rfl
    · exact PairedReplacement.replacePerm_bank p
        (PairedReplacement.prepared p C D (((s, a), b), raw))
  unfold selectedSourceRecord
  change (if PairedReplacement.reject p C D raw = 1 then
    coherentImage p C D (((s, other), x), raw) else
    coherentImage p C D (((s, x), other), raw)) = _
  split_ifs with ht
  · simpa only [ht, ite_true] using h other x
  · simpa only [ht, ite_false] using h x other

theorem elementaryTail_off_image (C D : Set W)
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (f : W) (o : TailOutput R I p)
    (h : o ∉ Set.range (coherentImage p C D)) :
    (elementaryTail p C D f M *ᵥ ψ) o = 0 := by
  let φ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by simp [φ, Function.comp_assoc]
  rw [elementaryTail_mulVec p C D M ψ φ hφ, Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun x _ => by
    change (if o = coherentImage p C D x then (1 : ℂ) else 0) * _ = _
    rw [ite_eq_right (fun e => h ⟨x, e.symm⟩), zero_mul]

theorem afterTail_off_image (α : W) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (f : W) (o : TailOutput R I p)
    (h : o ∉ Set.range (coherentImage p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W))) :
    (afterTail p α h₀ d f M *ᵥ ψ) o = 0 :=
  elementaryTail_off_image p _ _ M ψ f o h

omit [Fintype R] [DecidableEq R] in
theorem selectedProperty_of_ideal_image (C D : Set W) (P : (W → ℂ) → Prop)
    (h0 : P 0) (φ : TailOutput R I p → ℂ)
    (hzero : ∀ o ∉ Set.range (coherentImage p C D), φ o = 0)
    (hon : ∀ s q y other, P (fun x => φ (selectedSourceRecord p C D s q y other x)))
    (s : TailReference R I p) (other : W) (raw : PairedReplacement.Probe I p)
    (bank : PairedReplacement.Bank I p) (scratch : W) :
    P (fun x => φ (selectedOutputRow p s other raw bank scratch x)) := by
  let q : W := fun i => raw (false, i)
  let y : W := fun i => raw (true, i)
  have hraw : PairedReplacement.packProbe p q y = raw := by
    funext ⟨i, j⟩
    cases i <;> rfl
  by_cases h : bank = (fun _ => PairedReplacement.finishedLane p C D raw) ∧ scratch = 0
  · have he (x : W) : selectedSourceRecord p C D s q y other x =
        selectedOutputRow p s other raw bank scratch x := by
      rw [selectedSourceRecord_eq_row p, hraw, h.1, h.2]
    simpa only [he] using hon s q y other
  · have he : (fun x => φ (selectedOutputRow p s other raw bank scratch x)) = 0 := by
      funext x
      apply hzero
      rintro ⟨t, ht⟩
      obtain ⟨a, b, v, u, hp⟩ := coherentImage_has_selectedSourceRecord p C D t
      rw [hp, selectedSourceRecord_eq_row p] at ht
      apply h
      have hb := congrArg (fun o : TailOutput R I p => o.1.2) ht
      have hq := congrArg (fun o : TailOutput R I p => o.1.1.2) ht
      change PairedReplacement.packProbe p a b = raw at hq
      change (fun _ => PairedReplacement.finishedLane p C D
        (PairedReplacement.packProbe p a b)) = bank at hb
      rw [hq] at hb
      exact ⟨hb.symm, (congrArg Prod.snd ht).symm⟩
    rw [he]
    exact h0

/-- An ideal compiler leaves zero amplitude outside its actual
raw-bank image, including after either native probe replacement. -/
theorem probePreparation_zero_off_image (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (D : Set W) (b : ProbeResource)
    (l : NativePreparationLocation p α ha h₀ e) (K : Matrix (l.Local p) (l.Local p) ℂ)
    (ψ : R → ℂ) (f : W) (o : TailOutput R I p)
    (ho : o ∉ Set.range (coherentImage p (zeroLabelCode α h₀ d : Set W) D)) :
    (probePreparationWithPredicate p α ha h₀ e D b l K f *ᵥ ψ) o = 0 := by
  rw [probePreparationWithPredicate]
  exact elementaryTail_off_image p _ D
    (beforeTailWithProbe p α ha h₀ e b (locatedPreparation p α ha h₀ e l K)) ψ f o ho

/-- A faulty final copy may leave a dirty bank. Its actual recorded
branch still has a clean selected block, including rows outside the
ideal elementary output image. -/
theorem finalCopy_selectedSupport (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (cut : FinalFactoryFault.CopyCut (I := I) p) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (other : W) (raw : PairedReplacement.Probe I p)
    (bank : PairedReplacement.Bank I p) (scratch : W) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (FinalFactoryFault.nativeCopyBranch p α ha h₀ e cut f *ᵥ ψ)
        (selectedOutputRow p s other raw bank scratch x)) := by
  by_cases hf : f = 0
  · subst f
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let S := syndromeTarget C
    let c := if scratch = 0 then
      (FinalFactoryFault.copyProbeOp p (C : Set W) (D : Set W) cut *ᵥ
        fun q => S (fun i => q (false, i)) * syndromeTarget D (fun i => q (true, i))) (raw, bank) *
      (ψ s.1.1 * FactoryProbes.probeProfile p C 0 s.1.2 s.2 * S other) else 0
    have he : (fun x => (FinalFactoryFault.nativeCopyBranch p α ha h₀ e cut 0 *ᵥ ψ)
        (selectedOutputRow p s other raw bank scratch x)) = c • S := by
      funext x
      rw [selectedOutputRow, FinalFactoryFault.nativeCopyBranch_clean_blocks p α ha h₀ e hm]
      dsimp only [c, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [he]
    exact SelectedSupport.clean p S c
  · rw [FinalFactoryFault.nativeCopyBranch_mulVec p α ha h₀ e hm, ite_eq_right hf]
    exact SelectedSupport.zero p _


/-- Uniform selected-block support on the complete hardware branch
space for the covered locations. In particular, the reconstructed
slice uses the spare after a rejecting selection. -/
theorem locatedFault_selectedSupport [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : LocatedFault p α ha h₀ e) (ψ : R → ℂ) (f : W)
    (s : TailReference R I p) (other : W) (raw : PairedReplacement.Probe I p)
    (bank : PairedReplacement.Bank I p) (scratch : W) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => (loc.branch p f *ᵥ ψ) (selectedOutputRow p s other raw bank scratch x)) := by
  let C : Set W := zeroLabelCode α h₀ d
  let D : Set W := reedSolomon α (2 * d + 1)
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  have ideal := selectedProperty_of_ideal_image p C D (SelectedSupport p S)
    (SelectedSupport.zero p S)
    (R := R) (s := s) (other := other) (raw := raw) (bank := bank) (scratch := scratch)
  cases loc with
  | probePreparation probe atLoc K =>
    apply ideal
    · intro o ho
      cases probe with
      | third => exact afterTail_off_image p α h₀ d _ ψ f o ho
      | fourth => exact afterTail_off_image p α h₀ d _ ψ f o ho
    · exact probePreparation_selectedSupport p α ha h₀ e hm probe atLoc K ψ f
  | sourcePreparation source atLoc K =>
    apply ideal
    · exact nativeSource_zero_off_image p α ha h₀ e source atLoc K ψ f
    · intro r q y v
      rcases r with ⟨⟨r, w⟩, b⟩
      exact sourcePreparation_selectedSupport p α ha h₀ e hm source atLoc K f ψ r q y w v b
  | initialGate i g =>
    apply ideal
    · exact afterTail_off_image p α h₀ d _ ψ f
    · intro r q y v
      exact acceptOnly_gate_selectedSupport p α ha h₀ e hm (.inl (i, g)) ψ f
        ((r.1.1, q), v) y r.1.2 r.2
  | preliminaryCopy cut =>
    apply ideal
    · exact afterTail_off_image p α h₀ d _ ψ f
    · intro r q y v
      exact preliminaryCopy_selectedSupport p α ha h₀ e hm cut ψ f
        ((r.1.1, q), v) y r.1.2 r.2
  | preliminaryPredicate i atLoc =>
    apply ideal
    · exact afterTail_off_image p α h₀ d _ ψ f
    · intro r q y v
      exact preliminaryPredicate_selectedSupport p α ha h₀ e hm i atLoc ψ f
        ((r.1.1, q), v) y r.1.2 r.2
  | weightedCell i K =>
    apply ideal
    · exact afterTail_off_image p α h₀ d _ ψ f
    · intro r q y v
      exact acceptOnly_gate_selectedSupport p α ha h₀ e hm (.inr (.inl ⟨i, K⟩)) ψ f
        ((r.1.1, q), v) y r.1.2 r.2
  | lateGate g =>
    apply ideal
    · exact afterTail_off_image p α h₀ d _ ψ f
    · intro r q y v
      exact acceptOnly_gate_selectedSupport p α ha h₀ e hm (.inr (.inr g)) ψ f
        ((r.1.1, q), v) y r.1.2 r.2
  | finalCopy cut =>
    exact finalCopy_selectedSupport p α ha h₀ e hm cut ψ f s other raw bank scratch
  | finalTail fault =>
    have h := finalTail_selectedSupport p α ha h₀ e hm fault ψ f
      ((PairedReplacement.flags p bank, other), scratch)
      ((s, raw), (PairedReplacement.splitFlags p bank).1)
    unfold outputSlice FinalFactoryFault.registers at h
    change SelectedSupport p S
      (fun x => (FinalFactoryFault.factoryBranch p α ha h₀ e fault f *ᵥ ψ)
        (selectedOutputRow p s other raw
          ((PairedReplacement.splitFlags p).symm (PairedReplacement.splitFlags p bank))
          scratch x)) at h
    rwa [Equiv.symm_apply_apply] at h


/-- The external report and every physical spectator are independent
record coordinates. This type includes both accepting and fallback
outputs as well as impossible records, whose amplitudes are zero. -/
structure FactoryOutputRecord (R I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] where
  report : Word I p
  reference : TailReference R I p
  other : Word I p
  probes : PairedReplacement.Probe I p
  bank : PairedReplacement.Bank I p
  scratch : Word I p

/-- The corrected selected output of any covered single fault is the
encoded logical-zero ket tensored with joint junk. The record index
includes the physical fifth-block fallback, the live reference and all
workspace. This is an unnormalized amplitude identity, not a statement
about the probability of a record or about noisy recovery gates. -/
theorem locatedFault_logicalZero [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (loc : LocatedFault p α ha h₀ e) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x z y, correctSlice p α ha h₀ d
        (fun a => (loc.branch p t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a)) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (z, y) := by
  apply corrected_records p α ha h₀ hm hd
  intro t
  exact locatedFault_selectedSupport p α ha h₀ e hm loc ψ t.report
    t.reference t.other t.probes t.bank t.scratch


end FTQCLean.AharonovBenOr.PreparedFactory
