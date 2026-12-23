/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PreparedFactoryControl

/-!
# Integrated native preparation, probes, and replacement

All five resources use the same native zero encoder. The fourth shift
parameter is an optional fault at the resource boundary. The actual
paired compiler receives blocks two and three, and the actual
elementary replacement keeps the other registers live.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

abbrev TailReference (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  (R × Word I p) × PreBank I p
abbrev TailInput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  PairedReplacement.Input (TailReference R I p) I p
abbrev TailOutput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  ElementaryReplacement.WithWork (TailReference R I p) I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (TailReference R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output (TailReference R I p) I p) := inferInstance

/-- Only relabel wires. Blocks 2 and 3 become the paired probe input.
Fourth block and preliminary predicate workspace remain in the live reference. -/
def tailLayout : WithPreBank R I p ≃ TailInput R I p where
  toFun
    | ((((((r, b), e), a), c), w), bank) =>
      (((((r, w), bank), a), e), PairedReplacement.packProbe p b c)
  invFun
    | (((((r, w), bank), a), e), raw) =>
      ((((((r, fun i => raw (false, i)), e), a), fun i => raw (true, i)), w), bank)
  left_inv _ := rfl
  right_inv t := by
    rcases t with ⟨⟨⟨⟨⟨r, w⟩, bank⟩, a⟩, e⟩, raw⟩
    change (((((r, w), bank), a), e),
      PairedReplacement.packProbe p (fun i => raw (false, i)) (fun i => raw (true, i))) = _
    refine Prod.ext rfl ?_
    funext ⟨j, i⟩
    cases j <;> rfl

/-- The literal probe circuit on a prepared five-block input matrix. -/
noncomputable def beforeTail (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (A : Matrix (Head R I p) R ℂ) :
    Matrix (WithPreBank R I p) R ℂ :=
  let w := polynomialFourierWeights p α hα h₀
  undoFirst p w *
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
      (zeroLabelCode α h₀ d : Set (Word I p)) 1 *
        (rotate13 p w * (sum34 p * (sum12 p * A))))

/-- Physical sequence up to the input to the paired compiler. -/
noncomputable def nativeBeforeTail (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (u : Word I p) : Matrix (WithPreBank R I p) R ℂ :=
  beforeTail p α hα h₀ d (attachHead p R α hα h₀ e u)

/-- Exact joint amplitudes in the physical layout at the final paired
test. All preliminary flags, words, and the reference are retained. -/
noncomputable def complementaryTailKet (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (u : Word I p) (ψ : R → ℂ) : TailInput R I p → ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) ∘ (tailLayout p).symm

theorem nativeBeforeTail_mulVec_of_lt (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (u : Word I p) (ψ : R → ℂ) :
    nativeBeforeTail p R α hα h₀ e u *ᵥ ψ =
      complementaryTailKet p α h₀ d u ψ ∘ tailLayout p := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let U := weightedFourierCircuit p (polynomialFourierWeights p α hα h₀)
  have hU : U.op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α hα h₀ hd
  have hInv : U.adjoint.op *ᵥ syndromeTarget D = syndromeTarget C := by
    rw [← hU, Matrix.mulVec_mulVec, QuantumCircuit.UnitaryCircuit.op_adjoint]
    have hu : U.opᴴ * U.op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
    rw [hu, Matrix.one_mulVec]
  change (undoFirst p (polynomialFourierWeights p α hα h₀) *
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
      (C : Set (Word I p)) 1 * nativeHead p R α hα h₀ e u)) *ᵥ ψ = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nativeHead_mulVec_of_lt p α hα h₀ e hd]
  change undoFirst p (polynomialFourierWeights p α hα h₀) *ᵥ
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (shifted p C u) (syndromeTarget C)) = _
  rw [preparedControl_tensor p C D u ψ (syndromeTarget C) (syndromeTarget C), undoFirst_tensor]
  change liveTensor p ψ (U.adjoint.op *ᵥ syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) = _
  rw [hInv]
  funext t
  change _ = liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) ((tailLayout p).symm (tailLayout p t))
  rw [Equiv.symm_apply_apply]

/-- Exact joint amplitudes in the physical layout at the final paired
test. All preliminary flags, words, and the reference are retained. -/
noncomputable def tailKet (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (u : Word I p) (ψ : R → ℂ) : TailInput R I p → ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  liveTensor p ψ (syndromeTarget C) (syndromeTarget C) (syndromeTarget D)
      (probeProfile p C u) (syndromeTarget C) ∘ (tailLayout p).symm

theorem nativeBeforeTail_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (ψ : R → ℂ) :
    nativeBeforeTail p R α hα h₀ e u *ᵥ ψ =
      tailKet p α h₀ d u ψ ∘ tailLayout p := by
  rw [nativeBeforeTail_mulVec_of_lt p α hα h₀ e (by omega)]
  simp only [complementaryTailKet, tailKet, show Fintype.card I - d = 2 * d + 1 by omega]

omit [Fintype R] [DecidableEq R] in
/-- Every nonzero input to the final compiler has both probes in their codes. -/
theorem tailKet_probeCodes (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (u : Word I p)
    (ψ : R → ℂ) (x : TailInput R I p) (h : tailKet p α h₀ d u ψ x ≠ 0) :
    (fun i => x.2 (false, i)) ∈ zeroLabelCode α h₀ d ∧
      (fun i => x.2 (true, i)) ∈ reedSolomon α (2 * d + 1) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let b : Word I p := fun i => x.2 (false, i)
  let c : Word I p := fun i => x.2 (true, i)
  have hb : b ∈ C := by
    by_contra hn
    have hz : syndromeTarget C b = 0 := ite_eq_right hn
    apply h
    change _ * _ * syndromeTarget C b * _ * _ * _ = 0
    simp [hz]
  have hc : c ∈ D := by
    by_contra hn
    have hz : syndromeTarget D c = 0 := ite_eq_right hn
    apply h
    change _ * _ * _ * syndromeTarget D c * _ * _ = 0
    simp [hz]
  exact ⟨hb, hc⟩

omit [Fintype R] [DecidableEq R] in
theorem tailKet_accepts (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (u : Word I p)
    (ψ : R → ℂ) (x : TailInput R I p) (h : tailKet p α h₀ d u ψ x ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) x.2 = 0 := by
  classical
  let b : Word I p := fun i => x.2 (false, i)
  let c : Word I p := fun i => x.2 (true, i)
  obtain ⟨hb, hc⟩ := tailKet_probeCodes p α h₀ u ψ x h
  have he : PairedReplacement.packProbe p b c = x.2 := by
    funext ⟨i, j⟩
    cases i <;> rfl
  rw [← he]
  exact (PairedReplacement.reject_pack p _ _ b c).mpr
    ⟨PairedProbe.zip b c, ⟨hb, hc⟩, by simp⟩

/-- The output image when the original first block is retained. Both
probe banks, the spare fifth block and all scratch are still present. -/
noncomputable def keepEmbedding (C D : Set (Word I p)) : TailInput R I p ↪ TailOutput R I p :=
  (PairedReplacement.prepared p C D).trans (ElementaryReplacement.appendScratch p)

open scoped Classical in
private theorem final_on_supported [Nonempty I] (C D : Set (Word I p)) (f : Word I p)
    (ψ : TailInput R I p → ℂ)
    (h : ∀ x, ψ x ≠ 0 → PairedReplacement.reject p C D x.2 = 0) :
    ElementaryReplacement.replacementBranch p (TailReference R I p) C D f *ᵥ ψ =
        if f = 0 then Matrix.basisInclusion (keepEmbedding p C D) *ᵥ ψ else 0 := by
  rw [ElementaryReplacement.replacementBranch_eq, PairedReplacement.replacementBranch_eq,
    ← Matrix.mul_assoc, Matrix.basisInclusion_mul_basisInclusion, ← Matrix.mulVec_mulVec]
  have hs (x : TailInput R I p) (hx : ψ x ≠ 0) :
      (fun _ : I => PairedReplacement.reject p C D x.2) = (0 : Word I p) := by
    rw [h x hx]
    rfl
  let F := Matrix.diagonal (fun x : TailInput R I p =>
    if (fun _ => PairedReplacement.reject p C D x.2) = f then (1 : ℂ) else 0)
  have hF : F *ᵥ ψ = if f = 0 then ψ else 0 := by
    funext x
    by_cases hx : ψ x = 0
    · by_cases hf : f = 0 <;> simp [F, Matrix.mulVec_diagonal, hx, hf]
    · rw [show (F *ᵥ ψ) x = (if (fun _ => PairedReplacement.reject p C D x.2) = f
          then 1 else 0) * ψ x from Matrix.mulVec_diagonal _ _ _, hs x hx]
      by_cases hf : f = 0 <;> simp [hf, eq_comm]
  change Matrix.basisInclusion _ *ᵥ (F *ᵥ ψ) = _
  rw [hF]
  split_ifs with hf
  · funext y
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ψ x = 0
    · simp [hx]
    · change (if y = ElementaryReplacement.appendScratch p (PairedReplacement.replaced p C D x)
        then (1 : ℂ) else 0) * ψ x =
        (if y = ElementaryReplacement.appendScratch p (PairedReplacement.prepared p C D x)
          then 1 else 0) * ψ x
      rw [FifthAcceptance.replaced_accept p C D x (hs x hx)]
  · exact Matrix.mulVec_zero _

/-- Run the existing elementary replacement after the physical probe
circuit. Both banks of private flags are retained. -/
noncomputable def afterTail (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (f : Word I p)
    (M : Matrix (WithPreBank R I p) R ℂ) : Matrix (TailOutput R I p) R ℂ :=
  ElementaryReplacement.publishedBranch p (TailReference R I p) α h₀ d f *
    M.submatrix (tailLayout p).symm id

/-- Actual factory branch. The optional X word is a physical late
fourth-resource disturbance before the first probe interaction. -/
noncomputable def nativeFactoryBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (u f : Word I p) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (nativeBeforeTail p R α hα h₀ e u)

/-- Evaluate the earlier physical circuit in its final compiler layout. -/
theorem nativeTailInput_mulVec_of_lt (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (u : Word I p) (ψ : R → ℂ) :
    ((nativeBeforeTail p R α hα h₀ e u).submatrix (tailLayout p).symm id) *ᵥ ψ =
      complementaryTailKet p α h₀ d u ψ := by
  rw [show (id : R → R) = Equiv.refl R from rfl, Matrix.submatrix_mulVec_equiv]
  change (nativeBeforeTail p R α hα h₀ e u *ᵥ ψ) ∘ (tailLayout p).symm = _
  rw [nativeBeforeTail_mulVec_of_lt p α hα h₀ e hd]
  funext x
  change complementaryTailKet p α h₀ d u ψ (tailLayout p ((tailLayout p).symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- Evaluate the earlier physical circuit in its final compiler layout. -/
theorem nativeTailInput_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (ψ : R → ℂ) :
    ((nativeBeforeTail p R α hα h₀ e u).submatrix (tailLayout p).symm id) *ᵥ ψ =
      tailKet p α h₀ d u ψ := by
  rw [show (id : R → R) = Equiv.refl R from rfl, Matrix.submatrix_mulVec_equiv]
  change (nativeBeforeTail p R α hα h₀ e u *ᵥ ψ) ∘ (tailLayout p).symm = _
  rw [nativeBeforeTail_mulVec p α hα h₀ e hm]
  funext x
  change tailKet p α h₀ d u ψ (tailLayout p ((tailLayout p).symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- The fully wired factory on an arbitrary reference ket. Only the
accepting final flag sector survives, even when the fourth resource has
an arbitrary dit translation and its preliminary flags reject. -/
theorem nativeFactoryBranch_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u f : Word I p) (ψ : R → ℂ) :
    nativeFactoryBranch p R α hα h₀ e u f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion
        (keepEmbedding p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))) *ᵥ
          tailKet p α h₀ d u ψ else 0 := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [nativeFactoryBranch, afterTail, ← Matrix.mulVec_mulVec,
    nativeTailInput_mulVec p α hα h₀ e hm,
    ElementaryReplacement.publishedBranch]
  exact final_on_supported p _ _ f _ fun x hx => tailKet_accepts p α h₀ u ψ x hx

/-- Explicit accepting operator on any reference input. -/
noncomputable def keptAmplitude (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (u : Word I p) :
    Matrix (TailOutput R I p) R ℂ :=
  Matrix.basisInclusion
    (keepEmbedding (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))) *
      (show Matrix (TailInput R I p) R ℂ from
        fun x r => tailKet p α h₀ d u (Pi.single r 1) x)

theorem nativeFactoryBranch_eq (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u f : Word I p) :
    nativeFactoryBranch p R α hα h₀ e u f =
      if f = 0 then keptAmplitude p R α h₀ d u else 0 := by
  apply Matrix.ext_of_mulVec_single
  intro r
  rw [nativeFactoryBranch_mulVec p α hα h₀ e hm]
  by_cases hf : f = 0
  · rw [ite_eq_left hf, ite_eq_left hf, keptAmplitude,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    rfl
  · rw [ite_eq_right hf, ite_eq_right hf, Matrix.zero_mulVec]

/-- The full unnormalized branch on any reference matrix, with no
assumption of a pure reference or conditioning on hidden records. -/
theorem nativeFactoryBranch_map (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u f : Word I p) (ρ : Matrix R R ℂ) :
    (KrausFamily.single (nativeFactoryBranch p R α hα h₀ e u f)).map ρ =
      if f = 0 then (KrausFamily.single (keptAmplitude p R α h₀ d u)).map ρ else 0 := by
  rw [nativeFactoryBranch_eq p α hα h₀ e hm]
  by_cases hf : f = 0 <;> simp [hf, KrausFamily.map_single]

end FTQCLean.AharonovBenOr.PreparedFactory
