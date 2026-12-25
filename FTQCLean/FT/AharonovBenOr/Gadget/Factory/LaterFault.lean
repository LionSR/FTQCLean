/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FourthBlock
import FTQCLean.FT.AharonovBenOr.Gadget.Live.PrivateFlags
import FTQCLean.Quantum.Code.Equivalence

/-!
# Single faults in the private flag source

The preliminary bank stays live through conditional coupling. The clean third
probe is invariant under translations by the rotated code. Consequently a
copying fault whose flags all accept cannot affect the first block, even when
the source probe itself has changed.

An internal predicate fault can make one flag arbitrary. After fixing
the third word, the first block acquires a multiplier on exactly that
coordinate in the rotated basis. The onsite inverse Fourier conjugates
it to an operator supported on the same site. The final paired decision
depends only on the two probes, so an accepting record keeps that slice.
Each theorem treats ideal resource preparation and one charged location.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes hiding Word

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local instance laterFaultDecEqWord : DecidableEq (FactoryProbes.Word I p) := inferInstance
local instance laterFaultDecEqSpectators : DecidableEq (Spectators R I p) := inferInstance
local instance laterFaultDecEqLiveData :
    DecidableEq (PrivateRejectionFlags.LiveData (Spectators R I p) I p) :=
  inferInstance
local instance laterFaultDecEqHead : DecidableEq (Head R I p) := inferInstance
local instance laterFaultDecEqWithPreBank : DecidableEq (WithPreBank R I p) := inferInstance
local instance laterFaultDecEqPreBank : DecidableEq (PreBank I p) := inferInstance
local instance laterFaultDecEqTailReference : DecidableEq (TailReference R I p) := inferInstance
local instance laterFaultDecEqPairedProbe : DecidableEq (PairedReplacement.Probe I p) :=
  inferInstance
local instance laterFaultDecEqPairedLive :
    DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance laterFaultDecEqPairedBank : DecidableEq (PairedReplacement.Bank I p) :=
  inferInstance
local instance laterFaultDecEqTailInput : DecidableEq (TailInput R I p) := inferInstance
local instance laterFaultDecEqPairedOutput :
    DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance laterFaultDecEqTailOutput : DecidableEq (TailOutput R I p) := inferInstance

private def focusProbe : Head R I p ≃ FactoryProbes.Word I p ×
    PrivateRejectionFlags.LiveData (Spectators R I p) I p :=
  Equiv.prodComm _ _

private def focusProbeBank : WithPreBank R I p ≃
    (FactoryProbes.Word I p × PreBank I p) ×
      PrivateRejectionFlags.LiveData (Spectators R I p) I p where
  toFun t := ((t.1.2, t.2), t.1.1)
  invFun t := ((t.2, t.1.1), t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

open PrivateRejectionFlags in
private theorem runBank_entry {S : Type} [Fintype S] [DecidableEq S]
    (P : Matrix (PreBank I p) (PreBank I p) ℂ)
    (A : Matrix (Input S I p × Raw I p) (Input S I p) ℂ)
    (o : Output S I p) (x : Input S I p) :
    let allocation : Matrix (Output S I p) (Input S I p × Raw I p) ℂ :=
      Matrix.basisInclusion (allocateBank p)
    let Q : Matrix (Output S I p) (Output S I p) ℂ :=
      (1 : Matrix (Input S I p) (Input S I p) ℂ) ⊗ₖ P
    let M : Matrix (Output S I p) (Input S I p) ℂ := (Q * allocation) * A
    M o x =
      ∑ raw : Raw I p, P o.2 (fun k => cleanLane p (raw k)) * A (o.1, raw) x := by
  classical
  dsimp only
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single o.1]
  · apply Finset.sum_congr rfl
    intro raw _
    rw [Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
    change (1 : Matrix (Input S I p) (Input S I p) ℂ) o.1 o.1 * _ * _ = _
    rw [Matrix.one_apply_eq, one_mul]
    rfl
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro raw _
    rw [Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
    change (1 : Matrix (Input S I p) (Input S I p) ℂ) o.1 z * _ * _ = 0
    rw [Matrix.one_apply_ne' hz, zero_mul, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

open PrivateRejectionFlags RepeatedExtraction in
private noncomputable def copyProbeMatrix (C : Set (FactoryProbes.Word I p))
    (before after : List (I × I)) (F : Matrix (Basis I I p) (Basis I I p) ℂ) :
    Matrix (FactoryProbes.Word I p × PreBank I p) (FactoryProbes.Word I p) ℂ :=
  Matrix.of fun o x => prepareCopyReplacement p Unit C before after F (((), o.1), o.2) ((), x)

open PrivateRejectionFlags RepeatedExtraction in
private theorem copyReplacement_lift (C : Set (FactoryProbes.Word I p))
    (before after : List (I × I))
    (F : Matrix (Basis I I p) (Basis I I p) ℂ) :
    prepareCopyReplacement p (LiveData (Spectators R I p) I p) C before after F =
      lift (copyProbeMatrix p C before after F) (focusProbe p) (focusProbeBank p) := by
  classical
  apply Matrix.ext
  intro ⟨⟨s, w⟩, bank⟩ ⟨t, v⟩
  rw [prepareCopyReplacement, runBank_entry, lift, Matrix.submatrix_apply,
    Matrix.kronecker_apply]
  change (∑ raw : Raw I p, _ * replacementColumns p _ before after F ((s, w), raw) (t, v)) =
    prepareCopyReplacement p Unit C before after F (((), w), bank) ((), v) *
      (1 : Matrix (LiveData (Spectators R I p) I p) _ ℂ) s t
  rw [prepareCopyReplacement, runBank_entry, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro raw _
  rw [replacementColumns, replacementColumns, Matrix.kronecker_apply, Matrix.kronecker_apply,
    Matrix.one_apply_eq, one_mul]
  ring

open RepeatedExtraction in
/-- Joint fourth-word and bank amplitude after one faulty copy SUM. -/
noncomputable def copiedFourth (C : Set (FactoryProbes.Word I p)) (before after : List (I × I))
    (F : Matrix (Basis I I p) (Basis I I p) ℂ) (β : FactoryProbes.Word I p → ℂ)
    (w : FactoryProbes.Word I p) (bank : PreBank I p) : ℂ :=
  (copyProbeMatrix p C before after F *ᵥ β) (w, bank)

open PrivateRejectionFlags RepeatedExtraction in
private theorem copiedFourth_zero (C : AddSubgroup (FactoryProbes.Word I p))
    (before after : List (I × I)) (j i : I) (hs : visits I = before ++ (j, i) :: after)
    (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
      (FeedbackGate.addressed (extractionGate (p := p) (j, i))).ports)
    (w : FactoryProbes.Word I p) (bank : PreBank I p) (hb : flags p bank ≠ 0) :
    copiedFourth p C before after F (syndromeTarget C) w bank = 0 := by
  classical
  rw [copiedFourth, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ C
  · have h := congrArg (fun M : Matrix (Output Unit I p) (Input Unit I p) ℂ =>
      M (((), w), bank) ((), x)) (prepareCopyReplacement_accepts (R := Unit) p
        (C : Set (FactoryProbes.Word I p)) before after j i hs F hF)
    have hz : prepareCopyReplacement p Unit C before after F (((), w), bank) ((), x) = 0 := by
      simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, hb, hx] using h.symm
    simp [copyProbeMatrix, hz]
  · have hz : syndromeTarget C x = 0 := ite_eq_right hx
    simp [hz]

open PrivateRejectionFlags RepeatedExtraction in
private theorem copyReplacement_tensor (C : Set (FactoryProbes.Word I p))
    (before after : List (I × I))
    (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (ψ : R → ℂ) (a b c β e : FactoryProbes.Word I p → ℂ) :
    prepareCopyReplacement p (LiveData (Spectators R I p) I p) C before after F *ᵥ
        headTensor p ψ a b c β e =
      liveTensor p ψ a b c (copiedFourth p C before after F β) e := by
  let v : LiveData (Spectators R I p) I p → ℂ := fun z =>
    ψ z.1.1.1.1 * a z.1.2 * b z.1.1.1.2 * c z.2 * e z.1.1.2
  have hProduct : headTensor p ψ a b c β e = fun t =>
      β (focusProbe p t).1 * v (focusProbe p t).2 := by
    funext t
    dsimp [headTensor, focusProbe, v]
    ring
  rw [copyReplacement_lift, hProduct]
  rw [lift_mulVec (copyProbeMatrix p C before after F) (focusProbe (R := R) p)
    (focusProbeBank p) β v]
  funext t
  dsimp [focusProbeBank, copiedFourth, liveTensor, v]
  ring

open PrivateRejectionFlags RepeatedExtraction in
/-- The native five-block head and weighted interaction, with one
replacement at a private copy SUM and all later locations ideal. -/
noncomputable def beforeTailWithCopyFault (α : FactoryProbes.Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (before after : List (I × I)) (F : Matrix (Basis I I p) (Basis I I p) ℂ) :
    Matrix (WithPreBank R I p) R ℂ :=
  undoFirst p (polynomialFourierWeights p α ha h₀) *
    (nativeControl p (Spectators R I p) 1 *
      (prepareCopyReplacement p (LiveData (Spectators R I p) I p)
        (zeroLabelCode α h₀ d) before after F * nativeHead p R α ha h₀ e 0))

open PrivateRejectionFlags RepeatedExtraction in
/-- The actual copy fault can alter the fourth probe and its bank by
an arbitrary coherent amplitude. The other four outputs factor exactly
after the weighted interaction and the first block's inverse rotation. -/
theorem beforeTailWithCopyFault_mulVec_of_lt (α : FactoryProbes.Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hd : d < Fintype.card I)
    (before after : List (I × I)) (j i : I) (hs : visits I = before ++ (j, i) :: after)
    (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
      (FeedbackGate.addressed (extractionGate (p := p) (j, i))).ports)
    (ψ : R → ℂ) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    beforeTailWithCopyFault p α ha h₀ e before after F *ᵥ ψ =
      liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
        (copiedFourth p C before after F (syndromeTarget C)) (syndromeTarget C) := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let U := weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)
  have hU : U.op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  have hInv : U.adjoint.op *ᵥ syndromeTarget D = syndromeTarget C := by
    rw [← hU, Matrix.mulVec_mulVec, QuantumCircuit.UnitaryCircuit.op_adjoint]
    have hu : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
    rw [hu, Matrix.one_mulVec]
  rw [beforeTailWithCopyFault, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, nativeHead_mulVec_of_lt p α ha h₀ e hd]
  change undoFirst p _ *ᵥ (nativeControl p (Spectators R I p) 1 *ᵥ
    (prepareCopyReplacement p _ (C : Set _) before after F *ᵥ
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (shifted p C 0) (syndromeTarget C))) = _
  rw [shifted_zero, copyReplacement_tensor, nativeControl_zeroFlags, undoFirst_tensor, hInv]
  exact copiedFourth_zero p C before after j i hs F hF

open PrivateRejectionFlags RepeatedExtraction in
theorem beforeTailWithCopyFault_mulVec (α : FactoryProbes.Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1)
    (before after : List (I × I)) (j i : I) (hs : visits I = before ++ (j, i) :: after)
    (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
      (FeedbackGate.addressed (extractionGate (p := p) (j, i))).ports)
    (ψ : R → ℂ) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    beforeTailWithCopyFault p α ha h₀ e before after F *ᵥ ψ =
      liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
        (copiedFourth p C before after F (syndromeTarget C)) (syndromeTarget C) := by
  have h := beforeTailWithCopyFault_mulVec_of_lt p α ha h₀ e (by omega)
    before after j i hs F hF ψ
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

open RepeatedExtraction in
/-- The fixed final-word branch of the actual paired predicate and
elementary swap, after a single replacement in the private copy bank. -/
noncomputable def factoryWithCopyFault [Nonempty I] (α : FactoryProbes.Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (before after : List (I × I)) (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (f : FactoryProbes.Word I p) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (beforeTailWithCopyFault p α ha h₀ e before after F)

omit [Fintype R] [DecidableEq R] in
private theorem coherentImage_eq_keep [Nonempty I]
    (C D : Set (FactoryProbes.Word I p)) (x : TailInput R I p)
    (hx : (fun _ : I => PairedReplacement.reject p C D x.2) = 0) :
    coherentImage p C D x = keepEmbedding p C D x := by
  unfold coherentImage keepEmbedding
  simp only [Function.Embedding.trans_apply,
    FifthAcceptance.replaced_accept (R := TailReference R I p) p C D x hx]

/-- An input supported on passing probe pairs has only the all-accept
report in the literal tail circuit, which keeps the first block. -/
theorem afterTail_supported_accept [Nonempty I] (α : FactoryProbes.Word I p)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (M : Matrix (WithPreBank R I p) R ℂ)
    (ψ : R → ℂ) (φ : TailInput R I p → ℂ)
    (hφ : M *ᵥ ψ = φ ∘ tailLayout p)
    (hpair : ∀ x, φ x ≠ 0 →
      PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) x.2 = 0)
    (f : FactoryProbes.Word I p) :
    let C : Set (FactoryProbes.Word I p) := zeroLabelCode α h₀ d
    let D : Set (FactoryProbes.Word I p) := reedSolomon α (2 * d + 1)
    afterTail p α h₀ d f M *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (keepEmbedding p C D) *ᵥ φ else 0 := by
  classical
  let C : Set (FactoryProbes.Word I p) := zeroLabelCode α h₀ d
  let D : Set (FactoryProbes.Word I p) := reedSolomon α (2 * d + 1)
  change afterTail p α h₀ d f M *ᵥ ψ =
    if f = 0 then Matrix.basisInclusion (keepEmbedding p C D) *ᵥ φ else 0
  rw [afterTail_mulVec p α h₀ d M ψ φ hφ]
  by_cases hf : f = 0
  · subst f
    rw [ite_eq_left rfl]
    funext y
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : φ x = 0
    · simp [hx]
    have ht : (fun _ : I => PairedReplacement.reject p C D x.2) = 0 :=
      congrArg (fun z => fun _ : I => z) (hpair x hx)
    have he := coherentImage_eq_keep p C D x ht
    change (if y = coherentImage p C D x then (1 : ℂ) else 0) *
        (if (fun _ : I => PairedReplacement.reject p C D x.2) = 0
          then φ x else 0) =
      (if y = keepEmbedding p C D x then (1 : ℂ) else 0) * φ x
    rw [ite_eq_left ht, he]
  · rw [ite_eq_right hf]
    funext y
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : φ x = 0
    · simp [hx]
    · have ht : (fun _ : I => PairedReplacement.reject p C D x.2) = 0 :=
        congrArg (fun z => fun _ : I => z) (hpair x hx)
      change (if y = coherentImage p C D x then (1 : ℂ) else 0) *
        (if (fun _ : I => PairedReplacement.reject p C D x.2) = f
          then φ x else 0) = 0
      have hbad : (fun _ : I => PairedReplacement.reject p C D x.2) ≠ f :=
        fun h => hf (h.symm.trans ht)
      rw [ite_eq_right hbad, mul_zero]

open RepeatedExtraction in
/-- Only the all-accept final report has support. It leaves the first
and fifth blocks clean while preserving the full faulty work amplitude
and its normalization before any trace. -/
theorem factoryWithCopyFault_mulVec [Nonempty I] (α : FactoryProbes.Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1)
    (before after : List (I × I)) (j i : I)
    (hs : PrivateRejectionFlags.visits I = before ++ (j, i) :: after)
    (F : Matrix (Basis I I p) (Basis I I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : Site I I => ZMod p)
      (FeedbackGate.addressed (extractionGate (p := p) (j, i))).ports)
    (f : FactoryProbes.Word I p) (ψ : R → ℂ) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    factoryWithCopyFault p α ha h₀ e before after F f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (keepEmbedding p (C : Set _) (D : Set _)) *ᵥ
        (liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
          (copiedFourth p C before after F (syndromeTarget C)) (syndromeTarget C) ∘
            (tailLayout p).symm) else 0 := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let φ := liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
    (copiedFourth p C before after F (syndromeTarget C)) (syndromeTarget C) ∘
    (tailLayout p).symm
  have hφ : beforeTailWithCopyFault p α ha h₀ e before after F *ᵥ ψ =
      φ ∘ tailLayout p := by
    rw [beforeTailWithCopyFault_mulVec p α ha h₀ e hm before after j i hs F hF ψ]
    funext x
    change _ = liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
      (copiedFourth p C before after F (syndromeTarget C)) (syndromeTarget C)
        ((tailLayout p).symm (tailLayout p x))
    rw [Equiv.symm_apply_apply]
  have hpair (x : TailInput R I p) (hx : φ x ≠ 0) :
      PairedReplacement.reject p (C : Set _) (D : Set _) x.2 = 0 := by
    let b : FactoryProbes.Word I p := fun i => x.2 (false, i)
    let c : FactoryProbes.Word I p := fun i => x.2 (true, i)
    have hb : b ∈ C := by
      by_contra hn
      have hz : syndromeTarget C b = 0 := ite_eq_right hn
      apply hx
      change _ * _ * syndromeTarget C b * _ * _ * _ = 0
      simp [hz]
    have hc : c ∈ D := by
      by_contra hn
      have hz : syndromeTarget D c = 0 := ite_eq_right hn
      apply hx
      change _ * _ * _ * syndromeTarget D c * _ * _ = 0
      simp [hz]
    have he : PairedReplacement.packProbe p b c = x.2 := by
      funext ⟨i, j⟩
      cases i <;> rfl
    rw [← he]
    exact (PairedReplacement.reject_pack p _ _ b c).mpr
      ⟨PairedProbe.zip b c, ⟨hb, hc⟩, by simp⟩
  exact afterTail_supported_accept p α h₀ d _ ψ φ hφ hpair f

section PredicateLane

open PrivateRejectionFlags

local notation "CodeWord" => FactoryProbes.Word I p

/-- Replace the evaluation of one resident lane, keeping the addressed
arithmetic circuit on every other lane. -/
noncomputable def onePredicateLane (C : Set CodeWord) (j : I)
    (K : Matrix (Lane I p) (Lane I p) ℂ) : Matrix (PreBank I p) (PreBank I p) ℂ :=
  Matrix.piKronecker fun i => if i = j then K
    else AddressedFaultSupport.eval ((laneSchedule p C).map FeedbackGate.addressed)

/-- Keep the ideal copy circuit and its allocation, then use one faulty
resident predicate lane. The surrounding factory registers are spectators. -/
noncomputable def prepareWithPredicateLane (C : Set CodeWord) (j : I)
    (K : Matrix (Lane I p) (Lane I p) ℂ) : Matrix (WithPreBank R I p) (Head R I p) ℂ :=
  (((1 : Matrix (Head R I p) (Head R I p) ℂ) ⊗ₖ onePredicateLane p C j K) *
    Matrix.basisInclusion (allocateBank p)) * copyColumns p (LiveData (Spectators R I p) I p)

private theorem prepareWithPredicateLane_entry (C : Set CodeWord) (j : I)
    (K : Matrix (Lane I p) (Lane I p) ℂ) (o : WithPreBank R I p) (x : Head R I p) :
    prepareWithPredicateLane p C j K o x =
      if o.1 = x then onePredicateLane p C j K o.2 (fun _ => cleanLane p x.2) else 0 := by
  classical
  rw [prepareWithPredicateLane, runBank_entry, copyColumns_eq]
  by_cases h : o.1 = x
  · rw [ite_eq_left h, h, Finset.sum_eq_single (fun _ => x.2)]
    · change _ * (if (x, fun _ : I => x.2) = (x, fun _ : I => x.2) then 1 else 0) = _
      rw [ite_eq_left rfl, mul_one]
    · intro raw _ hr
      change _ * (if (x, raw) = (x, fun _ : I => x.2) then 1 else 0) = 0
      rw [ite_eq_right (fun e => hr (congrArg Prod.snd e)), mul_zero]
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro raw _
    change _ * (if (o.1, raw) = (x, fun _ : I => x.2) then 1 else 0) = 0
    rw [ite_eq_right (fun e => h (congrArg Prod.fst e)), mul_zero]

private noncomputable def predicateLaneWeight (C : Set CodeWord) (j : I)
    (K : Matrix (Lane I p) (Lane I p) ℂ) (β : CodeWord → ℂ)
    (w : CodeWord) (bank : PreBank I p) : ℂ :=
  onePredicateLane p C j K bank (fun _ => cleanLane p w) * β w

private theorem prepareWithPredicateLane_tensor (C : Set CodeWord) (j : I)
    (K : Matrix (Lane I p) (Lane I p) ℂ) (ψ : R → ℂ) (a b c β e : CodeWord → ℂ) :
    prepareWithPredicateLane p C j K *ᵥ headTensor p ψ a b c β e =
      liveTensor p ψ a b c (predicateLaneWeight p C j K β) e := by
  classical
  funext o
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single o.1]
  · rw [prepareWithPredicateLane_entry, ite_eq_left rfl]
    simp only [headTensor, liveTensor, predicateLaneWeight]
    ring
  · intro x _ hx
    rw [prepareWithPredicateLane_entry, ite_eq_right hx.symm, zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

private theorem predicateLaneWeight_zero (C : AddSubgroup CodeWord) (j : I)
    (K : Matrix (Lane I p) (Lane I p) ℂ) (w : CodeWord) (bank : PreBank I p)
    (i : I) (hij : i ≠ j) (hi : flags p bank i ≠ 0) :
    predicateLaneWeight p C j K (syndromeTarget C) w bank = 0 := by
  classical
  by_cases hw : w ∈ C
  · have hz : finishedLane p (C : Set _) w (flagSite p) = 0 := by
      rw [finishedLane_flag]
      exact reject_of_near p (C : Set _) w w hw (by simp)
    have hbad : bank i ≠ finishedLane p (C : Set _) w := fun h =>
      hi (show bank i (flagSite p) = 0 by rw [h, hz])
    rw [predicateLaneWeight, onePredicateLane, Matrix.piKronecker_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [ite_eq_right hij, FeedbackGate.eval_addressed, Qudit.permMatrix_apply,
      lane_ideal, ite_eq_right hbad]
  · rw [predicateLaneWeight, show syndromeTarget C w = 0 from ite_eq_right hw, mul_zero]

/-- The matrix used for one addressed internal replacement in a lane.
The cut is imposed on the actual native lane schedule in
`predicateLocation_beforeTail`. -/
noncomputable def predicateLocationMatrix
    (before after : List (FeedbackGate (CompilerSite I p) p))
    (F : Matrix (Lane I p) (Lane I p) ℂ) : Matrix (Lane I p) (Lane I p) ℂ :=
  AddressedFaultSupport.eval (after.map FeedbackGate.addressed) * F *
    AddressedFaultSupport.eval (before.map FeedbackGate.addressed)

/-- A charged gate in a single physical private predicate lane, with an
arbitrary linear replacement confined to its addressed ports. -/
structure PredicateLocation (C : Set CodeWord) where
  before : List (FeedbackGate (CompilerSite I p) p)
  gate : FeedbackGate (CompilerSite I p) p
  after : List (FeedbackGate (CompilerSite I p) p)
  schedule : laneSchedule p C = before ++ gate :: after
  replacement : Matrix (Lane I p) (Lane I p) ℂ
  support : replacement ∈ ManyBody.supportedOperators (fun _ : CompilerSite I p => ZMod p)
    gate.addressed.ports

/-- The actual weighted coupling and the first inverse Fourier after
one charged internal predicate location. -/
noncomputable def predicateLocationBeforeTail (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : I)
    (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set CodeWord)) :
    Matrix (WithPreBank R I p) R ℂ :=
  undoFirst p (polynomialFourierWeights p α ha h₀) *
    (nativeControl p (Spectators R I p) 1 *
      (prepareWithPredicateLane p (zeroLabelCode α h₀ d) j
        (predicateLocationMatrix p loc.before loc.after loc.replacement) *
        nativeHead p R α ha h₀ e 0))

/-- The weighted onsite Fourier layer preserves the support of first-block operators. -/
theorem weightedFourier_conjugate_supported {S : Finset I} (w : I → (ZMod p)ˣ)
    (E : Matrix CodeWord CodeWord ℂ) (hE : ManyBody.IsSupportedOn E S) :
    let U := weightedFourierCircuit p w
    ManyBody.IsSupportedOn (U.adjoint.op * E * U.op) S := by
  change ManyBody.IsSupportedOn ((weightedFourierCircuit p w).adjoint.op * E *
    (weightedFourierCircuit p w).op) S
  rw [QuantumCircuit.UnitaryCircuit.op_adjoint, weightedFourierCircuit,
    QuantumCircuit.UnitaryCircuit.op_onsite, Matrix.conjTranspose_piKronecker]
  apply hE.piKronecker_mul_mul_piKronecker
  intro i
  exact Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p (w i))

private theorem conjugate_dit_filter (w : I → (ZMod p)ˣ) (j : I) (q : ZMod p → ℂ) :
    let U := weightedFourierCircuit p w
    ManyBody.IsSupportedOn (U.adjoint.op * Matrix.diagonal (fun x : CodeWord => q (x j)) * U.op)
        {j} := by
  classical
  let E : Matrix CodeWord CodeWord ℂ := Matrix.diagonal fun x : CodeWord => q (x j)
  have hE : ManyBody.IsSupportedOn E {j} := by
    constructor
    · intro x y ⟨i, _, hi⟩
      exact Matrix.diagonal_apply_ne _ (fun h => hi (congrFun h i))
    · intro x y x' y' hxx hyy hxy hxy'
      have hj := hxx j (Finset.mem_singleton_self j)
      have he : x = y ↔ x' = y' := by
        have he₁ : x = y ↔ x j = y j := by
          refine ⟨fun h => congrFun h j, fun h => funext fun i => ?_⟩
          by_cases hi : i = j
          · subst i; exact h
          · exact hxy i (by simpa)
        have he₂ : x' = y' ↔ x' j = y' j := by
          refine ⟨fun h => congrFun h j, fun h => funext fun i => ?_⟩
          by_cases hi : i = j
          · subst i; exact h
          · exact hxy' i (by simpa)
        rw [he₁, he₂, hj, hyy j (Finset.mem_singleton_self j)]
      simp only [E, Matrix.diagonal_apply, he, hj]
  exact weightedFourier_conjugate_supported p w E hE

/-- For a single internal predicate gate replacement, every fixed
slice of the first output comes from its clean zero-label ket by an
operator supported at the coordinate controlled by the faulty lane.
The live bank and third probe are kept in the slice label. Every
nonzero slice passes the final paired predicate. -/
theorem predicateLocation_beforeTail_with_pass_of_lt (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hd : d < Fintype.card I) (j : I)
    (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set CodeWord))
    (ψ : R → ℂ) (s : Spectators R I p) (y w : CodeWord) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn E {j} ∧
      firstSlice p (predicateLocationBeforeTail p α ha h₀ e j loc *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C ∧
      (E ≠ 0 → PairedReplacement.reject p (zeroLabelCode α h₀ d)
        (reedSolomon α (Fintype.card I - d)) (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let weights := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p weights
  let K := predicateLocationMatrix p loc.before loc.after loc.replacement
  let φ := predicateLaneWeight p C j K (syndromeTarget C)
  have hU : U.op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  rw [predicateLocationBeforeTail, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, nativeHead_mulVec_of_lt p α ha h₀ e hd]
  change ∃ E : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn E {j} ∧
    firstSlice p (undoFirst p weights *ᵥ (nativeControl p (Spectators R I p) 1 *ᵥ
      (prepareWithPredicateLane p (C : Set _) j K *ᵥ
        headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
          (shifted p C 0) (syndromeTarget C)))) s y w bank = E *ᵥ syndromeTarget C ∧ _
  rw [shifted_zero, prepareWithPredicateLane_tensor, undoFirst_slice]
  by_cases hb : ∀ i ≠ j, flags p bank i = 0
  · rw [nativeControl_oneFlag_slice p D _ _ _ _ s y w bank j hb]
    let q : ZMod p → ℂ := fun z => ψ s.1.1 * syndromeTarget C s.1.2 *
      syndromeTarget D (y - Pi.single j (FlaggedCoupling.increment p 1 (flags p bank j) z - z)) *
      φ w bank * syndromeTarget C s.2
    refine ⟨U.adjoint.op * Matrix.diagonal (fun x : CodeWord => q (x j)) * U.op,
      conjugate_dit_filter p weights j q, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU]
      congr 1
      funext x
      rw [Matrix.mulVec_diagonal]
    · intro hn
      obtain ⟨a, ha'⟩ : ∃ a, q a ≠ 0 := by
        by_contra h
        push Not at h
        apply hn
        rw [show (fun x : CodeWord => q (x j)) = 0 from funext fun x => h (x j)]
        simp
      let v : CodeWord := y - Pi.single j
        (FlaggedCoupling.increment p 1 (flags p bank j) a - a)
      have hq : s.1.2 ∈ C := by
        by_contra h
        exact ha' (by simp [q, show syndromeTarget C s.1.2 = 0 from ite_eq_right h])
      have hv : v ∈ D := by
        by_contra h
        have hv0 : syndromeTarget D v = 0 := ite_eq_right h
        exact ha' (by unfold q; change _ * _ * syndromeTarget D v * _ * _ = 0; simp [hv0])
      apply (PairedReplacement.reject_pack p _ _ _ _).mpr
      refine ⟨PairedProbe.zip s.1.2 v, ⟨hq, hv⟩, ?_⟩
      simpa only [Finset.card_singleton] using
        ClassicalCode.hammingDist_le_card_of_forall_notMem
          (S := ({j} : Finset I)) (fun i hi => by
            have hne : i ≠ j := by simpa using hi
            simp [PairedProbe.zip, v, Pi.single_eq_of_ne hne])
  · push Not at hb
    obtain ⟨i, hij, hi⟩ := hb
    have hz : φ w bank = 0 := predicateLaneWeight_zero p C j K w bank i hij hi
    refine ⟨0, ManyBody.IsSupportedOn.zero _, ?_, fun h => (h rfl).elim⟩
    rw [Matrix.zero_mulVec]
    have hslice : firstSlice p (nativeControl p (Spectators R I p) 1 *ᵥ
        liveTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
          φ (syndromeTarget C)) s y w bank = 0 := by
      rw [nativeControl_firstSlice]
      funext x
      simp [hz]
    change U.adjoint.op *ᵥ _ = _
    rw [hslice, Matrix.mulVec_zero]

theorem predicateLocation_beforeTail_with_pass (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (j : I)
    (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set CodeWord))
    (ψ : R → ℂ) (s : Spectators R I p) (y w : CodeWord) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn E {j} ∧
      firstSlice p (predicateLocationBeforeTail p α ha h₀ e j loc *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C ∧
      (E ≠ 0 → PairedReplacement.reject p (zeroLabelCode α h₀ d)
        (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  have h := predicateLocation_beforeTail_with_pass_of_lt p α ha h₀ e (by omega)
    j loc ψ s y w bank
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- For a single internal predicate gate replacement, every fixed
slice of the first output comes from its clean zero-label ket by an
operator supported at the coordinate controlled by the faulty lane.
The bank and third probe are kept in the slice label. -/
theorem predicateLocation_beforeTail (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (j : I)
    (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set CodeWord))
    (ψ : R → ℂ) (s : Spectators R I p) (y w : CodeWord) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn E {j} ∧
      firstSlice p (predicateLocationBeforeTail p α ha h₀ e j loc *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C := by
  obtain ⟨E, hE, hslice, _⟩ := predicateLocation_beforeTail_with_pass p α ha h₀ e hm
    j loc ψ s y w bank
  exact ⟨E, hE, hslice⟩

/-- The fully recorded factory with one internal preliminary predicate
fault and the ideal paired predicate and elementary replacement. -/
noncomputable def factoryWithPredicateLocation [Nonempty I] (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : I)
    (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set CodeWord)) (f : CodeWord) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (predicateLocationBeforeTail p α ha h₀ e j loc)

/-- The literal all-accept paired branch keeps the first block. This equality
holds for any incoming joint amplitude, with every probe and flag fixed. -/
theorem afterTail_keptSlice [Nonempty I] (α : CodeWord)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (M : Matrix (WithPreBank R I p) R ℂ)
    (ψ : R → ℂ) (s : Spectators R I p) (y w : CodeWord) (bank : PreBank I p)
    (haccept : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p s.1.2 y) = 0) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    (fun x => (afterTail p α h₀ d 0 M *ᵥ ψ)
      (keepEmbedding p (C : Set CodeWord) (D : Set CodeWord)
        (tailLayout p ((((s, x), y), w), bank)))) =
      firstSlice p (M *ᵥ ψ) s y w bank := by
  classical
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let φ : TailInput R I p → ℂ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by
    funext t
    change _ = (M *ᵥ ψ) ((tailLayout p).symm (tailLayout p t))
    rw [Equiv.symm_apply_apply]
  rw [afterTail_mulVec p α h₀ d M ψ φ hφ]
  funext a
  let t : TailInput R I p := tailLayout p ((((s, a), y), w), bank)
  let J := coherentImage (R := R) p (C : Set CodeWord) (D : Set CodeWord)
  have hflags :
      (fun _ : I => PairedReplacement.reject p (C : Set CodeWord) (D : Set CodeWord) t.2) = 0 :=
    congrArg (fun z => fun _ : I => z) haccept
  have hkeep : J t = keepEmbedding p (C : Set CodeWord) (D : Set CodeWord) t :=
    coherentImage_eq_keep p (C : Set CodeWord) (D : Set CodeWord) t hflags
  let k : TailInput R I p → ℂ := fun z => if
    (fun _ : I => PairedReplacement.reject p (C : Set CodeWord) (D : Set CodeWord) z.2) = 0
      then φ z else 0
  change (Matrix.basisInclusion J *ᵥ k)
    (keepEmbedding p (C : Set CodeWord) (D : Set CodeWord) t) = _
  rw [← hkeep, Matrix.mulVec, dotProduct, Finset.sum_eq_single t]
  · have hj : Matrix.basisInclusion J (J t) t = 1 := by
      change (if J t = J t then (1 : ℂ) else 0) = 1
      exact ite_eq_left rfl
    rw [hj, one_mul, show k t = φ t from ite_eq_left hflags]
    change (M *ᵥ ψ) ((tailLayout p).symm (tailLayout p ((((s, a), y), w), bank))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro z _ hz
    change (if J t = J z then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right (fun he => hz (J.injective he).symm), zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

/-- At an accepting paired record, the physical replacement retains
the first block. The branch's entire first-block ket has at most the
one-site error contributed by the faulty preliminary predicate lane. -/
theorem factoryWithPredicateLocation_accepted [Nonempty I] (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (j : I)
    (loc : PredicateLocation p (zeroLabelCode α h₀ d : Set CodeWord))
    (ψ : R → ℂ) (s : Spectators R I p) (y w : CodeWord) (bank : PreBank I p)
    (haccept : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p s.1.2 y) = 0) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    ∃ E : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn E {j} ∧
      (fun x => (factoryWithPredicateLocation p α ha h₀ e j loc 0 *ᵥ ψ)
        (keepEmbedding p (C : Set CodeWord) (D : Set CodeWord)
          (tailLayout p ((((s, x), y), w), bank)))) =
          E *ᵥ syndromeTarget C.toAddSubgroup := by
  obtain ⟨E, hE, hslice⟩ :=
    predicateLocation_beforeTail p α ha h₀ e hm j loc ψ s y w bank
  refine ⟨E, hE, ?_⟩
  unfold factoryWithPredicateLocation
  rw [afterTail_keptSlice p α h₀ d _ ψ s y w bank haccept, hslice]

end PredicateLane

end FTQCLean.AharonovBenOr.PreparedFactory
