/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.LaterFault
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ThirdBlock

/-!
# Simultaneous faults in the two probes

Changes of both polynomial probe records, the remaining support, and one local fault in the weighted
coupling.
-/

/-!
## A local fault in the weighted factory coupling

One charged three-port cell can change its first and third output dits,
and its live preliminary flag. The other registers stay in the physical
layout. Slicing those registers gives a one-site operator on the retained
block, including after the inverse Fourier and the ideal paired test.
-/

section

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes
open PrivateRejectionFlags (Spectator SpareBank splitFlags flags controlBasis)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "CodeWord" => FactoryProbes.Word I p
local notation "WireWords" => (CodeWord × CodeWord) × CodeWord
local notation "CellSpectator" => Spectator (Spectators R I p) I p

local instance couplingDecEqWord : DecidableEq CodeWord := inferInstance
local instance couplingDecEqSpectators : DecidableEq (Spectators R I p) := inferInstance
local instance couplingDecEqPreBank : DecidableEq (PreBank I p) := inferInstance
local instance couplingDecEqWithPreBank : DecidableEq (WithPreBank R I p) := inferInstance
local instance couplingDecEqSpareBank : DecidableEq (SpareBank I p) := inferInstance
local instance couplingFintypeSpectators : Fintype (Spectators R I p) := inferInstance
local instance couplingFintypeSpareBank : Fintype (SpareBank I p) := inferInstance
local instance couplingFintypeCellSpectator : Fintype CellSpectator := inferInstance
local instance couplingDecEqCellSpectator : DecidableEq CellSpectator := inferInstance
local instance couplingDecEqTailReference : DecidableEq (TailReference R I p) := inferInstance
local instance couplingDecEqProbe : DecidableEq (PairedReplacement.Probe I p) := inferInstance

local instance couplingDecEqPairedLive :
    DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance

local instance couplingDecEqPairedBank : DecidableEq (PairedReplacement.Bank I p) := inferInstance

local instance couplingDecEqPairedOutput :
    DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance

local instance couplingDecEqTailOutput : DecidableEq (TailOutput R I p) := inferInstance

private def wireWords : WireWords ≃ FlaggedCoupling.Grid I p where
  toFun t := FlaggedCoupling.pack p t.1.1 t.1.2 t.2
  invFun t := ((fun i => t (i, .reject), fun i => t (i, .data)), fun i => t (i, .target))
  left_inv _ := rfl
  right_inv t := funext fun ⟨i, port⟩ => by cases port <;> rfl

/-- Split the active flag/first/third words from the untouched
register, in the same basis used by the native coupling. -/
def couplingRegisters : WithPreBank R I p ≃ WireWords × CellSpectator :=
  (controlBasis p).trans
    { toFun := fun t => (((t.1.1.2, t.1.2), t.2), t.1.1.1)
      invFun := fun t => (((t.2, t.1.1.1), t.1.1.2), t.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- In the five-block layout, act on the physical flag, first and third
ports while retaining the live reference and other work registers. -/
noncomputable def couplingOp
    (A : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  lift (A.submatrix (wireWords p) (wireWords p)) (couplingRegisters p) (couplingRegisters p)

/-- Extend an operator on the register held throughout the coupling. -/
noncomputable def couplingHeld (E : Matrix CellSpectator CellSpectator ℂ) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  ((1 : Matrix WireWords WireWords ℂ) ⊗ₖ E).submatrix (couplingRegisters p) (couplingRegisters p)

/-- Every installed grid operator commutes with a physically held
operator, including at cuts of the expanded elementary schedule. -/
theorem couplingHeld_commute (A : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
    (E : Matrix CellSpectator CellSpectator ℂ) :
    Commute (couplingOp p A) (couplingHeld p E) := by
  change couplingOp p A * couplingHeld p E = couplingHeld p E * couplingOp p A
  simp only [couplingOp, couplingHeld, lift, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [Fintype R] in
/-- A grid operator preserves the untouched register, including all
nonflag preliminary workspace. -/
theorem couplingOp_apply
    (A : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
    (r s : Spectators R I p) (u x v y w z : CodeWord) (a b : PreBank I p) :
    couplingOp p A ((((r, u), v), w), a) ((((s, x), y), z), b) =
      A (FlaggedCoupling.pack p (flags p a) u v) (FlaggedCoupling.pack p (flags p b) x y) *
        (1 : Matrix CellSpectator CellSpectator ℂ)
          ((r, w), (splitFlags p a).1) ((s, z), (splitFlags p b).1) :=
  rfl

omit [Fintype R] in
/-- The grid lift agrees with the native coupling on the ideal layer. -/
theorem couplingOp_ideal (g : CodeWord) :
    couplingOp p (R := R) (FlaggedCoupling.circuit p g).op =
      PrivateRejectionFlags.nativeControl p (Spectators R I p) g := by
  apply Matrix.ext
  intro x y
  rw [couplingOp, lift, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.submatrix_apply, PrivateRejectionFlags.nativeControl, FlaggedCoupling.withReference,
    Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
  exact mul_comm (G := ℂ) _ _

/-- Composition of grid programs acts on the same physical ports. -/
theorem couplingOp_mul
    (A B : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ) :
    couplingOp p (R := R) (A * B) = couplingOp p A * couplingOp p B := by
  unfold couplingOp
  rw [← lift_mul, Matrix.submatrix_mul_equiv]

/-- Replace the actual addressed cell of the conditional layer. The
operator acts on the flag, data and target ports at that coordinate. -/
noncomputable def nativeControlWithCell (g : CodeWord) (j : I)
    (A : FlaggedCoupling.CellMatrix p j) :
    Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
  couplingOp p (FlaggedCoupling.evalLayer p
    (FlaggedCoupling.replaceAt p (fun i => FlaggedCoupling.cellMatrix p i (g i)) j A))

private theorem nativeControlWithCell_residual (g : CodeWord) (j : I)
    (A : FlaggedCoupling.CellMatrix p j) :
    ∃ E ∈ ManyBody.supportedOperators (FlaggedCoupling.System I p)
        ((FlaggedCoupling.geometry I).cell j),
      nativeControlWithCell p (R := R) g j A =
        couplingOp p E * PrivateRejectionFlags.nativeControl p (Spectators R I p) g := by
  obtain ⟨E, hE, heq⟩ := FlaggedCoupling.replace_one_cell p g j A
  refine ⟨E, hE, ?_⟩
  rw [nativeControlWithCell, heq, couplingOp_mul, couplingOp_ideal]

private theorem couplingOp_mulVec
    (A : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
    (φ : WithPreBank R I p → ℂ) (t : WithPreBank R I p) :
    (couplingOp p A *ᵥ φ) t = ∑ a : WireWords,
      A (wireWords p (couplingRegisters p t).1) (wireWords p a) *
        φ ((couplingRegisters p).symm (a, (couplingRegisters p t).2)) := by
  rw [couplingOp, lift_mulVec_fiber]
  rfl

/-- Fix the output flag and target words, and coherently contract their
inputs. The first-word ports remain the two indices of this operator. -/
private noncomputable def cellSlice
    (E : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
    (fout vout : CodeWord) (weight : CodeWord → CodeWord → ℂ) :
    Matrix CodeWord CodeWord ℂ :=
  Matrix.of fun x u => ∑ f : CodeWord, ∑ v : CodeWord,
    E (FlaggedCoupling.pack p fout x vout) (FlaggedCoupling.pack p f u v) * weight f v

private theorem cellSlice_supported (j : I)
    (E : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (FlaggedCoupling.System I p)
      ((FlaggedCoupling.geometry I).cell j))
    (fout vout : CodeWord) (weight : CodeWord → CodeWord → ℂ) :
    (cellSlice p E fout vout weight).IsSupportedOn {j} := by
  constructor
  · intro x u ⟨i, hi, hne⟩
    have hni : (i, FlaggedCoupling.Port.data) ∉ (FlaggedCoupling.geometry I).cell j := by
      rw [FlaggedCoupling.mem_cell]
      exact fun h => hi (Finset.mem_singleton.mpr h)
    change (∑ f : CodeWord, ∑ v : CodeWord, _ * weight f v) = 0
    apply Finset.sum_eq_zero
    intro f _
    apply Finset.sum_eq_zero
    intro v _
    rw [ManyBody.apply_eq_zero_of_mem_supportedOperators hE hni hne, zero_mul]
  · intro x u x' u' hxx huu hxu hxu'
    change (∑ f : CodeWord, ∑ v : CodeWord, _ * weight f v) =
      ∑ f : CodeWord, ∑ v : CodeWord, _ * weight f v
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro v _
    apply congrArg (· * weight f v)
    apply ManyBody.IsSupportedOn.apply_eq (ManyBody.mem_supportedOperators_iff.mp hE)
    · rintro ⟨i, port⟩ hi
      have hij := (FlaggedCoupling.mem_cell j (i, port)).mp hi
      cases port <;> first | rfl | exact hxx i (Finset.mem_singleton.mpr hij)
    · rintro ⟨i, port⟩ hi
      have hij := (FlaggedCoupling.mem_cell j (i, port)).mp hi
      cases port <;> first | rfl | exact huu i (Finset.mem_singleton.mpr hij)
    · rintro ⟨i, port⟩ hi
      have hin : i ∉ ({j} : Finset I) := fun hj =>
        hi ((FlaggedCoupling.mem_cell _ _).mpr (Finset.mem_singleton.mp hj))
      cases port <;> first | rfl | exact ⟨fun _ => hxu' i hin, fun _ => hxu i hin⟩

private theorem cellSlice_nonzero (j : I)
    (E : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (FlaggedCoupling.System I p)
      ((FlaggedCoupling.geometry I).cell j))
    (fout y : CodeWord) (weight : CodeWord → CodeWord → ℂ)
    (hK : cellSlice p E fout y weight ≠ 0) :
    ∃ f v, weight f v ≠ 0 ∧ ∀ i ≠ j, fout i = f i ∧ y i = v i := by
  classical
  have hentry : ∃ x u, cellSlice p E fout y weight x u ≠ 0 := by
    by_contra! h
    exact hK (Matrix.ext fun x u => h x u)
  obtain ⟨x, u, h⟩ := hentry
  change (∑ f : CodeWord, ∑ v : CodeWord,
      E (FlaggedCoupling.pack p fout x y) (FlaggedCoupling.pack p f u v) * weight f v) ≠ 0 at h
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨hn, hw⟩ := mul_ne_zero_iff.mp hv
  refine ⟨f, v, hw, fun i hi => ⟨?_, ?_⟩⟩
  · by_contra he
    have hport : (i, FlaggedCoupling.Port.reject) ∉ (FlaggedCoupling.geometry I).cell j :=
      fun hmem => hi ((FlaggedCoupling.mem_cell _ _).mp hmem)
    exact hn (ManyBody.apply_eq_zero_of_mem_supportedOperators hE hport he)
  · by_contra he
    have hport : (i, FlaggedCoupling.Port.target) ∉ (FlaggedCoupling.geometry I).cell j :=
      fun hmem => hi ((FlaggedCoupling.mem_cell _ _).mp hmem)
    exact hn (ManyBody.apply_eq_zero_of_mem_supportedOperators hE hport he)

private theorem couplingOp_firstSlice
    (E : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
    (ψ : R → ℂ) (a b c e : CodeWord → ℂ) (φ : CodeWord → PreBank I p → ℂ)
    (s : Spectators R I p) (y w : CodeWord) (bank : PreBank I p) :
    firstSlice p (couplingOp p E *ᵥ liveTensor p ψ a b c φ e) s y w bank =
      cellSlice p E (flags p bank) y (fun f v =>
        ψ s.1.1 * b s.1.2 * c v * φ w ((splitFlags p).symm ((splitFlags p bank).1, f)) *
          e s.2) *ᵥ a := by
  funext x
  rw [firstSlice, couplingOp_mulVec, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  change (∑ f : CodeWord, ∑ v : CodeWord, E (FlaggedCoupling.pack p (flags p bank) x y)
      (FlaggedCoupling.pack p f u v) *
        liveTensor p ψ a b c φ e ((((s, u), v), w),
          (splitFlags p).symm ((splitFlags p bank).1, f))) =
    (∑ f : CodeWord, ∑ v : CodeWord, E (FlaggedCoupling.pack p (flags p bank) x y)
      (FlaggedCoupling.pack p f u v) *
        (ψ s.1.1 * b s.1.2 * c v *
          φ w ((splitFlags p).symm ((splitFlags p bank).1, f)) * e s.2)) * a u
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [liveTensor]
  ring

/-- Actual five-block circuit through the first inverse rotation, with
ideal preparation and one replaced cell in the weighted layer. -/
noncomputable def couplingCellBeforeTail (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : I) (A : FlaggedCoupling.CellMatrix p j) :
    Matrix (WithPreBank R I p) R ℂ :=
  undoFirst p (polynomialFourierWeights p α ha h₀) *
    (nativeControlWithCell p 1 j A *
      (PrivateRejectionFlags.prepare p
        (PrivateRejectionFlags.LiveData (Spectators R I p) I p) (zeroLabelCode α h₀ d) *
        nativeHead p R α ha h₀ e 0))

/-- Every first-block slice immediately before the paired compiler is
the clean zero-label state with an operator at the charged site.
Nonzero slices keep all other actual flags zero and pass the paired test. -/
theorem couplingCell_beforeTail_of_lt (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (A : FlaggedCoupling.CellMatrix p j) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : CodeWord) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ T : Matrix CodeWord CodeWord ℂ, T.IsSupportedOn {j} ∧
      firstSlice p (couplingCellBeforeTail p α ha h₀ e j A *ᵥ ψ) s y w bank =
        T *ᵥ syndromeTarget C ∧
      (T ≠ 0 → (∀ i ≠ j, flags p bank i = 0) ∧
        PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
          (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let weights := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p weights
  have hU : U.op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  obtain ⟨E, hE, heq⟩ := nativeControlWithCell_residual (R := R) p 1 j A
  let H : Matrix (Head R I p) R ℂ := nativeHead p R α ha h₀ e 0
  let P : Matrix (WithPreBank R I p) (Head R I p) ℂ :=
    PrivateRejectionFlags.prepare p (PrivateRejectionFlags.LiveData (Spectators R I p) I p) C
  let Q : Matrix (WithPreBank R I p) (Head R I p) ℂ :=
    PrivateRejectionFlags.prepareAndControl p (Spectators R I p) C 1
  let N : Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ :=
    PrivateRejectionFlags.nativeControl p (Spectators R I p) 1
  let M : Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ := couplingOp p E
  let V : Matrix (WithPreBank R I p) (WithPreBank R I p) ℂ := undoFirst p weights
  have hcut : couplingCellBeforeTail p α ha h₀ e j A = V * (M * (Q * H)) := by
    change V * (nativeControlWithCell p 1 j A * (P * H)) = _
    rw [heq]
    change V * ((M * N) * (P * H)) = V * (M * ((N * P) * H))
    simp only [Matrix.mul_assoc]
  have hH : H *ᵥ ψ = headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
      (shifted p C 0) (syndromeTarget C) := nativeHead_mulVec_of_lt p α ha h₀ e hd 0 ψ
  have hQ : (Q * H) *ᵥ ψ = liveTensor p ψ (syndromeTarget D) (syndromeTarget C)
      (syndromeTarget D) (probeProfile p C 0) (syndromeTarget C) := by
    rw [← Matrix.mulVec_mulVec, hH]
    exact preparedControl_tensor p C D 0 ψ _ _
  rw [hcut, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ]
  let weight : CodeWord → CodeWord → ℂ := fun f v =>
    ψ s.1.1 * syndromeTarget C s.1.2 * syndromeTarget D v *
      probeProfile p C 0 w ((splitFlags p).symm ((splitFlags p bank).1, f)) * syndromeTarget C s.2
  let K := cellSlice p E (flags p bank) y weight
  refine ⟨U.adjoint.op * K * U.op, weightedFourier_conjugate_supported p weights K
    (cellSlice_supported p j E hE _ _ _), ?_, ?_⟩
  · change firstSlice p (undoFirst p weights *ᵥ (couplingOp p E *ᵥ
        liveTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
          (probeProfile p C 0) (syndromeTarget C))) s y w bank =
        (U.adjoint.op * K * U.op) *ᵥ syndromeTarget C
    rw [undoFirst_slice, couplingOp_firstSlice, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hU]
  · intro hT
    have hK : K ≠ 0 := by
      intro hk
      exact hT (by rw [hk, Matrix.mul_zero, Matrix.zero_mul])
    obtain ⟨f, v, hw, hports⟩ := cellSlice_nonzero p j E hE _ _ _ hK
    have hb : s.1.2 ∈ C := by
      by_contra hd'
      have hz : syndromeTarget C s.1.2 = 0 := ite_eq_right hd'
      exact hw (by simp [weight, hz])
    have hv : v ∈ D := by
      by_contra hd'
      have hz : syndromeTarget D v = 0 := ite_eq_right hd'
      exact hw (by simp [weight, hz])
    have hprofile : probeProfile p C 0 w ((splitFlags p).symm ((splitFlags p bank).1, f)) ≠ 0 :=
      fun hz => hw (by simp [weight, hz])
    have hf : f = 0 := by
      have hz : PrivateRejectionFlags.reject p (C : Set CodeWord) 0 = 0 :=
        PrivateRejectionFlags.reject_of_near p _ 0 0 C.zero_mem (by simp)
      have hf := profile_flags p C 0 w _ hprofile
      change (splitFlags p ((splitFlags p).symm ((splitFlags p bank).1, f))).2 = _ at hf
      rw [Equiv.apply_symm_apply, hz] at hf
      exact hf
    refine ⟨fun i hi => (hports i hi).1.trans (congrFun hf i), ?_⟩
    apply (PairedReplacement.reject_pack p _ _ _ _).mpr
    refine ⟨PairedProbe.zip s.1.2 v, ⟨hb, hv⟩, ?_⟩
    simpa only [Finset.card_singleton] using
      ClassicalCode.hammingDist_le_card_of_forall_notMem
        (S := ({j} : Finset I)) (fun i hi => by
          have he := (hports i (by simpa using hi)).2
          simp [PairedProbe.zip, he])

theorem couplingCell_beforeTail (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (A : FlaggedCoupling.CellMatrix p j) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : CodeWord) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ T : Matrix CodeWord CodeWord ℂ, T.IsSupportedOn {j} ∧
      firstSlice p (couplingCellBeforeTail p α ha h₀ e j A *ᵥ ψ) s y w bank =
        T *ᵥ syndromeTarget C ∧
      (T ≠ 0 → (∀ i ≠ j, flags p bank i = 0) ∧
        PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
          (PairedReplacement.packProbe p s.1.2 y) = 0) := by
  have h := couplingCell_beforeTail_of_lt p α ha h₀ e (by omega) j A ψ s y w bank
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- Fixed final report of the physical factory, after replacing one
weighted coupling cell and running the paired predicate and swap. -/
noncomputable def factoryWithCouplingCell [Nonempty I] (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : I)
    (A : FlaggedCoupling.CellMatrix p j) (f : CodeWord) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (couplingCellBeforeTail p α ha h₀ e j A)

/-- The actual coupled factory still has only an all-accept final
report, and retains the entire faulty incoming amplitude at that report. -/
theorem factoryWithCouplingCell_mulVec [Nonempty I] (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (j : I) (A : FlaggedCoupling.CellMatrix p j)
    (ψ : R → ℂ) (f : CodeWord) :
    let C : Set CodeWord := zeroLabelCode α h₀ d
    let D : Set CodeWord := reedSolomon α (2 * d + 1)
    factoryWithCouplingCell p α ha h₀ e j A f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (keepEmbedding p C D) *ᵥ
        ((couplingCellBeforeTail p α ha h₀ e j A *ᵥ ψ) ∘ (tailLayout p).symm) else 0 := by
  classical
  let M : Matrix (WithPreBank R I p) R ℂ := couplingCellBeforeTail p α ha h₀ e j A
  let φ : TailInput R I p → ℂ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by
    funext x
    change _ = (M *ᵥ ψ) ((tailLayout p).symm (tailLayout p x))
    rw [Equiv.symm_apply_apply]
  apply afterTail_supported_accept p α h₀ d M ψ φ hφ
  intro z h
  obtain ⟨t, rfl⟩ := (tailLayout p).surjective z
  rcases t with ⟨⟨⟨⟨s, x⟩, y⟩, w⟩, bank⟩
  change (φ ∘ tailLayout p) ((((s, x), y), w), bank) ≠ 0 at h
  rw [← hφ] at h
  obtain ⟨T, _, hslice, hrecord⟩ := couplingCell_beforeTail p α ha h₀ e hm j A ψ s y w bank
  have hT : T ≠ 0 := by
    intro hzero
    have hz := congrFun hslice x
    change (M *ᵥ ψ) _ = _ at hz
    rw [hzero, Matrix.zero_mulVec] at hz
    exact h hz
  exact (hrecord hT).2

/-- In each accepting record, the kept zero-label ket has suffered an
operator supported on at most the faulty cell's one first-block site.
This is an unnormalized amplitude equality with the reference and the
possibly changed flag included in the record. -/
theorem factoryWithCouplingCell_accepted [Nonempty I] (α : CodeWord)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1) (j : I) (A : FlaggedCoupling.CellMatrix p j)
    (ψ : R → ℂ) (s : Spectators R I p) (y w : CodeWord) (bank : PreBank I p)
    (haccept : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p s.1.2 y) = 0) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    ∃ T : Matrix CodeWord CodeWord ℂ, T.IsSupportedOn {j} ∧
      (fun x => (factoryWithCouplingCell p α ha h₀ e j A 0 *ᵥ ψ)
        (keepEmbedding p (C : Set CodeWord) (D : Set CodeWord)
          (tailLayout p ((((s, x), y), w), bank)))) =
        T *ᵥ syndromeTarget C.toAddSubgroup := by
  obtain ⟨T, hT, hslice, _⟩ := couplingCell_beforeTail p α ha h₀ e hm j A ψ s y w bank
  refine ⟨T, hT, ?_⟩
  unfold factoryWithCouplingCell
  rw [afterTail_keptSlice p α h₀ d _ ψ s y w bank haccept, hslice]

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Simultaneous changes of the two polynomial probe preparations

The two supplied resources enter as a tensor product. Both private
compiler banks and the reference remain live. The preliminary predicate
acts on the sum entering the fourth block, while the back-action in a
computational component depends on the third input word.
-/

section

open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance probeReferenceEq : DecidableEq (TailReference R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance probeInputEq : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance probeRefFin : Fintype (TailReference R I p) := inferInstance

local instance probeLiveFin : Fintype (PairedReplacement.Live (TailReference R I p) I p) :=
  inferInstance

local instance probeInputFin : Fintype (TailInput R I p) := inferInstance

/-- An actual oriented Fourier column for one third input word. -/
noncomputable def probeColumn (c : I → (ZMod p)ˣ) (z : Word I p) : Word I p → ℂ :=
  (weightedFourierCircuit p c).op *ᵥ Pi.single z 1

private theorem probeColumn_eigen (c : I → (ZMod p)ˣ) (z y t : Word I p) :
    probeColumn p c z (y - t) = factoryClock p c (-z) t * probeColumn p c z y := by
  rw [probeColumn, Matrix.mulVec_single_one]
  change (weightedFourierCircuit p c).op (y - t) z =
    factoryClock p c (-z) t * (weightedFourierCircuit p c).op y z
  rw [weightedFourierCircuit_op, weightedFourierCircuit_op, factoryClock,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_left_comm (QuditPauli.phaseChar p (((c i : ZMod p) * (-z) i) * t i))
    (((Real.sqrt p : ℝ) : ℂ)⁻¹), ← AddChar.map_add_eq_mul]
  congr 2
  change (y i - t i) * ((c i : ZMod p) * z i) =
    ((c i : ZMod p) * (-z i)) * t i + y i * ((c i : ZMod p) * z i)
  ring

/-- The fourth record decides whether the addition runs. In a basis
component of the third input the induced dit translation is negative
that input word. -/
noncomputable def firstAfterProbes (C : AddSubgroup (Word I p)) (w z : Word I p) :
    Word I p → ℂ :=
  if PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0
  then shifted p C (-z) else syndromeTarget C

/-- Physical input attachment with two supplied probe resources. -/
noncomputable def attachHeadWithProbes (R : Type) [DecidableEq R] (α : Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (β γ : Word I p → ℂ) : Matrix (Head R I p) R ℂ :=
  let a : Word I p → ℂ := fun x => FifthPreparation.preparationOp p α ha h₀ e x 0
  fun t r => headTensor p (fun s => if s = r then 1 else 0) a a β γ a t

private theorem attachHeadWithProbes_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (β γ : Word I p → ℂ) (ψ : R → ℂ) :
    attachHeadWithProbes p R α ha h₀ e β γ *ᵥ ψ =
      let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
      headTensor p ψ S S β γ S := by
  have hket : (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero]
    exact congrFun (labelZero_eq p α h₀ d) x
  rw [attachHeadWithProbes, hket]
  funext t
  simp only [Matrix.mulVec, dotProduct, headTensor, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem sum34_basis_slices (ψ : R → ℂ) (a b β γ e : Word I p → ℂ) :
    sum34 p *ᵥ headTensor p ψ a b β γ e =
      ∑ w : Word I p, ∑ z : Word I p, (β z * γ (w - z)) •
        headTensor p ψ a b (Pi.single z 1) (Pi.single w 1) e := by
  rw [sum34_tensor_slices]
  apply Finset.sum_congr rfl
  intro w _
  funext t
  rw [Finset.sum_apply, Finset.sum_eq_single t.1.2]
  · simp only [Pi.smul_apply, smul_eq_mul, headTensor, Pi.single_eq_same, mul_one]
    ring
  · intro z _ hz
    simp [headTensor, Pi.single_eq_of_ne hz.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Joint first and third amplitude on a fixed fourth word. The sum
over third computational components is coherent. -/
noncomputable def simultaneousProbeSlice (C : AddSubgroup (Word I p))
    (c : I → (ZMod p)ˣ) (β γ : Word I p → ℂ) (w y a : Word I p) : ℂ :=
  ∑ z, β z * γ (w - z) * firstAfterProbes p C w z a * probeColumn p c z y

/-- Amplitude before the final predicate, in the actual layout. -/
noncomputable def simultaneousTailKet (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β γ : Word I p → ℂ)
    (ψ : R → ℂ) (x : TailInput R I p) : ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let S := syndromeTarget C
  let r := x.1.1.1
  ψ r.1.1 * S (fun i => x.2 (false, i)) *
    simultaneousProbeSlice p C (polynomialFourierWeights p α ha h₀) β γ
      r.1.2 (fun i => x.2 (true, i)) x.1.1.2 *
    recordedFourth p (C : Set (Word I p)) (fun _ => 1) r.1.2 r.2 * S x.1.2

/-- The exact simultaneous amplitude through the native SUMs,
Fouriers, compiled preliminary bank, and controlled interaction. -/
theorem beforeTail_simultaneous_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ψ : R → ℂ) :
    beforeTail p α ha h₀ d (attachHeadWithProbes p R α ha h₀ e β γ) *ᵥ ψ =
      simultaneousTailKet p α ha h₀ d β γ ψ ∘ tailLayout p := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let c := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p c
  have hU : U.op *ᵥ S = T := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm
  have hu : U.adjoint.op * U.op = 1 := by
    rw [QuantumCircuit.UnitaryCircuit.op_adjoint]
    exact Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hInv (w z : Word I p) : U.adjoint.op *ᵥ
      (fun x => if PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0 then
        factoryClock p c (-z) x * T x else T x) = firstAfterProbes p C w z := by
    by_cases h : PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0
    · simp only [h, ite_true, firstAfterProbes]
      rw [← hU, ← Fourier_shift_apply, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
      rfl
    · simp only [h, ite_false, firstAfterProbes]
      rw [← hU, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have hsupport (x : Word I p) (hx : x ∉ C) : S x = 0 := ite_eq_right hx
  rw [beforeTail]
  simp only [← Matrix.mulVec_mulVec, attachHeadWithProbes_mulVec]
  change undoFirst p c *ᵥ (_ *ᵥ (rotate13 p c *ᵥ
    (sum34 p *ᵥ (sum12 p *ᵥ headTensor p ψ S S β γ S)))) = _
  rw [sum12_tensor p C ψ S β γ S hsupport, sum34_basis_slices]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hslice (w z : Word I p) :
      undoFirst p c *ᵥ
        (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
          (rotate13 p c *ᵥ headTensor p ψ S S (Pi.single z 1) (Pi.single w 1) S)) =
      liveTensor p ψ (firstAfterProbes p C w z) S (probeColumn p c z)
        (recordedFourth p (C : Set (Word I p)) (Pi.single w 1)) S := by
    rw [rotate13_tensor, hU]
    change undoFirst p c *ᵥ (_ *ᵥ headTensor p ψ T S
      (probeColumn p c z) (Pi.single w 1) S) = _
    rw [preparedControl_eigen_slice p _ D ψ S _ S w _
      (fun y t _ => probeColumn_eigen p c z y t), undoFirst_tensor, hInv]
  change (∑ w : Word I p, ∑ z : Word I p, (β z * γ (w - z)) •
    (undoFirst p c *ᵥ
      (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
        (rotate13 p c *ᵥ headTensor p ψ S S (Pi.single z 1) (Pi.single w 1) S)))) = _
  simp only [hslice]
  funext ⟨⟨⟨⟨⟨⟨r, b⟩, e'⟩, a⟩, y⟩, w⟩, bank⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ j : Word I p, ∑ z : Word I p, β z * γ (j - z) *
    (ψ r * firstAfterProbes p C j z a * S b * probeColumn p c z y *
      recordedFourth p (C : Set (Word I p)) (Pi.single j 1) w bank * S e')) = _
  rw [Finset.sum_eq_single w]
  · have he : recordedFourth p (C : Set (Word I p)) (Pi.single w 1) w bank =
        recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank := by
      simp [recordedFourth]
    rw [he]
    change _ = ψ r * S b * (∑ z, β z * γ (w - z) * firstAfterProbes p C w z a *
      probeColumn p c z y) * recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank * S e'
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · intro j _ hj
    simp [recordedFourth, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The full factory with both independently supplied resources. -/
noncomputable def factoryWithProbes (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (β γ : Word I p → ℂ) (f : Word I p) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (beforeTail p α ha h₀ d (attachHeadWithProbes p R α ha h₀ e β γ))

/-- Apply the actual paired hardware predicate and elementary
replacement to the simultaneous amplitude. -/
theorem factoryWithProbes_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    factoryWithProbes p R α ha h₀ e β γ f *ᵥ ψ =
      Matrix.basisInclusion (coherentImage p C D) *ᵥ fun x =>
        if (fun _ : I => PairedReplacement.reject p C D x.2) = f
        then simultaneousTailKet p α ha h₀ d β γ ψ x else 0 :=
  afterTail_mulVec p α h₀ d _ ψ _ (beforeTail_simultaneous_mulVec p α ha h₀ e hm β γ ψ) f

/-- The factor at a fixed recorded row when the reference amplitude
there is one. -/
noncomputable def simultaneousOutputCoefficient (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β γ : Word I p → ℂ) (f : Word I p)
    (x : TailInput R I p) : ℂ :=
  if (fun _ : I => PairedReplacement.reject p (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) x.2) = f
  then simultaneousTailKet p α ha h₀ d β γ (fun _ => 1) x else 0

theorem factoryWithProbes_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) (x : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    (factoryWithProbes p R α ha h₀ e β γ f *ᵥ ψ) (J x) =
      ψ x.1.1.1.1.1 * simultaneousOutputCoefficient p α ha h₀ d β γ f x := by
  dsimp only
  let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
    (reedSolomon α (2 * d + 1) : Set (Word I p))
  rw [factoryWithProbes_mulVec p α ha h₀ e hm, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single x]
  · change Matrix.basisInclusion J (J x) x * _ = _
    have hj : Matrix.basisInclusion J (J x) x = 1 := by
      change (if J x = J x then (1 : ℂ) else 0) = 1
      exact ite_eq_left rfl
    rw [hj, one_mul, simultaneousOutputCoefficient]
    split_ifs
    · simp only [simultaneousTailKet, one_mul]
      ring
    · rw [mul_zero]
  · intro y _ hy
    change (if J x = J y then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right (fun h => hy (J.injective h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The full unnormalized density entry, with reference coherences
and the two independent coherent probe changes. -/
theorem factoryWithProbes_map_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let A := simultaneousOutputCoefficient p α ha h₀ d β γ f
    (KrausFamily.single (factoryWithProbes p R α ha h₀ e β γ f)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) := by
  dsimp only
  let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
    (reedSolomon α (2 * d + 1) : Set (Word I p))
  let A := simultaneousOutputCoefficient (R := R) p α ha h₀ d β γ f
  let B := factoryWithProbes p R α ha h₀ e β γ f
  have hB (z : TailInput R I p) (r : R) : B (J z) r =
      if z.1.1.1.1.1 = r then A z else 0 := by
    have h := factoryWithProbes_on_image p α ha h₀ e hm β γ (Pi.single r 1) f z
    rw [Matrix.mulVec_single_one] at h
    change B (J z) r = _ at h
    rw [h]
    by_cases hr : z.1.1.1.1.1 = r <;> simp [A, hr]
  exact reference_row_map B ρ (J x) (J y) _ _ _ _ (hB x) (hB y)

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Support after independent located probe faults

An accepted first row can receive a contribution only from a clean
word shifted within the forward support region of the third fault.
The fourth probe can change which terms contribute and the flag
values, without enlarging this support bound.
-/

section

open Matrix FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance supportReferenceEq : DecidableEq (TailReference R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance supportInputEq : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance supportRefFin : Fintype (TailReference R I p) := inferInstance

local instance supportLiveFin : Fintype (PairedReplacement.Live (TailReference R I p) I p) :=
  inferInstance

local instance supportInputFin : Fintype (TailInput R I p) := inferInstance

/-- A basis word agrees with a member of the code off the allowed
region. The region may be larger than a single gate's ports. -/
def NearRegion (C : AddSubgroup (Word I p)) (S : Finset I) (z : Word I p) : Prop :=
  ∃ c ∈ C, ∀ i ∉ S, z i = c i

omit [DecidableEq I] in
theorem nearRegion_hamming (C : AddSubgroup (Word I p)) (S : Finset I) (z : Word I p)
    (hz : NearRegion p C S z) : ∃ c ∈ C, hammingDist z c ≤ S.card := by
  obtain ⟨c, hc, he⟩ := hz
  refine ⟨c, hc, ?_⟩
  rw [hammingDist_eq_hammingNorm_sub]
  exact hammingNorm_le_card_of_forall_notMem (fun i hi => sub_eq_zero.mpr (he i hi))

private theorem firstAfterProbes_zero_off_region (C : AddSubgroup (Word I p))
    (S : Finset I) (w z a : Word I p) (hz : NearRegion p C S z)
    (ha : ¬ NearRegion p C S a) : firstAfterProbes p C w z a = 0 := by
  rw [firstAfterProbes]
  split_ifs
  · apply shifted_eq_zero_of_notMem
    intro he
    obtain ⟨c, hc, hzc⟩ := hz
    refine ha ⟨(a - -z) - c, C.sub_mem he hc, ?_⟩
    intro i hi
    change a i = a i - -z i - c i
    rw [hzc i hi]
    abel
  · apply ite_eq_right
    exact fun h => ha ⟨a, h, fun _ _ => rfl⟩

/-- The coherent sum may mix dit frames, but every summand vanishes
on a first word outside the same region-supported union of cosets. -/
theorem simultaneousProbeSlice_zero_off_region (C : AddSubgroup (Word I p))
    (S : Finset I) (c : I → (ZMod p)ˣ) (β γ : Word I p → ℂ)
    (hβ : ∀ z, β z ≠ 0 → NearRegion p C S z)
    (w y a : Word I p) (ha : ¬ NearRegion p C S a) :
    simultaneousProbeSlice p C c β γ w y a = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  by_cases h : β z = 0
  · simp [h]
  · rw [firstAfterProbes_zero_off_region p C S w z a (hβ z h) ha, mul_zero, zero_mul]

/-- For the all-zero final flag, the physically retained block is
the first block of the input row. Outside the region-supported
cosets the exact branch amplitude vanishes. -/
theorem factoryWithProbes_accepted_zero_off_region (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ψ : R → ℂ) (S : Finset I)
    (hβ : ∀ z, β z ≠ 0 → NearRegion p (zeroLabelCode α h₀ d).toAddSubgroup S z)
    (o : TailOutput R I p)
    (ho : ¬ NearRegion p (zeroLabelCode α h₀ d).toAddSubgroup S o.1.1.1.1.2) :
    (factoryWithProbes p R α ha h₀ e β γ 0 *ᵥ ψ) o = 0 := by
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let J := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p))
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [factoryWithProbes_mulVec p α ha h₀ e hm, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  change (if o = J x then (1 : ℂ) else 0) *
    (if (fun _ : I => PairedReplacement.reject p C D x.2) = 0 then
      simultaneousTailKet p α ha h₀ d β γ ψ x else 0) = 0
  split_ifs with hJ hf
  · have hk := FifthAcceptance.replaced_accept p (C : Set (Word I p)) (D : Set (Word I p)) x hf
    have hfirst : (J x).1.1.1.1.2 = x.1.1.2 :=
      congrArg (fun a : PairedReplacement.Output (TailReference R I p) I p => a.1.1.1.2) hk
    have hx : ¬ NearRegion p C.toAddSubgroup S x.1.1.2 := by rwa [hJ, hfirst] at ho
    rw [simultaneousTailKet]
    dsimp only
    rw [simultaneousProbeSlice_zero_off_region p C.toAddSubgroup S _ β γ hβ _ _ _ hx]
    simp
  all_goals simp

/-- The accepted block has coherent support on codewords shifted
only inside the forward region, even if both probes are replaced. -/
def PreparationLocation.outputRegion {gs : List (FeedbackGate I p)}
    (loc : PreparationLocation p d gs) : Finset I :=
  match loc with
  | .seed _ => ∅
  | .fill _ after g _ => forward (after.map FeedbackGate.addressed) g.ports

theorem locatedPreparation_nearRegion (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (z : Word I p)
    (hz : locatedPreparation p α ha h₀ e loc K z ≠ 0) :
    NearRegion p (zeroLabelCode α h₀ d).toAddSubgroup (loc.outputRegion p) z := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  cases loc with
  | seed j =>
    refine ⟨z, ?_, fun _ _ => rfl⟩
    exact seedReplacement_supported p α ha h₀ e j K z hz
  | fill before after g cut =>
    let S := forward (after.map FeedbackGate.addressed) g.ports
    change fourthReplacement p e before after g K z ≠ 0 at hz
    obtain ⟨E, hE, hword⟩ := fourthReplacement_boundary p α ha h₀ e before after g cut K
    rw [hword] at hz
    have hprep : (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) =
        syndromeTarget C := by
      funext x
      rw [FifthPreparation.preparationOp_zero]
      exact congrFun (labelZero_eq p α h₀ d) x
    rw [hprep, Matrix.mulVec, dotProduct] at hz
    have hterm : ∃ x : Word I p, E z x * syndromeTarget C x ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hz (Finset.sum_eq_zero fun x _ => hn x)
    obtain ⟨x, hx⟩ := hterm
    refine ⟨x, ?_, ?_⟩
    · by_contra hn
      exact hx (by rw [show syndromeTarget C x = 0 from ite_eq_right hn, mul_zero])
    · intro i hi
      by_contra hn
      exact hx (by rw [hE.1 z x ⟨i, hi, hn⟩, zero_mul])

/-- Two separate physical preparation locations, each with its own
Kraus operator. There is no shared ancillary input in this model. -/
noncomputable def simultaneousPreparationBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (loc₃ loc₄ : NativePreparationLocation p α ha h₀ e)
    (K₃ : Matrix (loc₃.Local p) (loc₃.Local p) ℂ) (K₄ : Matrix (loc₄.Local p) (loc₄.Local p) ℂ)
    (f : Word I p) : Matrix (TailOutput R I p) R ℂ :=
  factoryWithProbes p R α ha h₀ e (locatedPreparation p α ha h₀ e loc₃ K₃)
    (locatedPreparation p α ha h₀ e loc₄ K₄) f

/-- On any all-accept record the retained first block has no
amplitude outside the third location's forward region modulo the
zero-label code. -/
theorem simultaneousPreparation_accepted_zero_off_region (α : Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1)
    (loc₃ loc₄ : NativePreparationLocation p α ha h₀ e)
    (K₃ : Matrix (loc₃.Local p) (loc₃.Local p) ℂ) (K₄ : Matrix (loc₄.Local p) (loc₄.Local p) ℂ)
    (ψ : R → ℂ) (o : TailOutput R I p)
    (ho : ¬ NearRegion p (zeroLabelCode α h₀ d).toAddSubgroup
      (loc₃.outputRegion p) o.1.1.1.1.2) :
    (simultaneousPreparationBranch p R α ha h₀ e loc₃ loc₄ K₃ K₄ 0 *ᵥ ψ) o = 0 :=
  factoryWithProbes_accepted_zero_off_region p α ha h₀ e hm _ _ ψ _
    (locatedPreparation_nearRegion p α ha h₀ e loc₃ K₃) o ho

/-- The exact paired fixed-record density entry for the two physical
local replacements, before discarding any output or reference. -/
theorem simultaneousPreparation_map_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc₃ loc₄ : NativePreparationLocation p α ha h₀ e)
    (K₃ : Matrix (loc₃.Local p) (loc₃.Local p) ℂ) (K₄ : Matrix (loc₄.Local p) (loc₄.Local p) ℂ)
    (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let A := simultaneousOutputCoefficient p α ha h₀ d
      (locatedPreparation p α ha h₀ e loc₃ K₃) (locatedPreparation p α ha h₀ e loc₄ K₄) f
    (KrausFamily.single (simultaneousPreparationBranch p R α ha h₀ e loc₃ loc₄ K₃ K₄ f)).map ρ
        (J x) (J y) = A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) :=
  factoryWithProbes_map_on_image p α ha h₀ e hm _ _ ρ f x y

/-- The physical Hamming radius is bounded by the size of the
third location's forward region, independently of the fourth
replacement. -/
theorem simultaneousPreparation_accepted_zero_outside_radius (α : Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (hm : Fintype.card I = 3 * d + 1)
    (loc₃ loc₄ : NativePreparationLocation p α ha h₀ e)
    (K₃ : Matrix (loc₃.Local p) (loc₃.Local p) ℂ) (K₄ : Matrix (loc₄.Local p) (loc₄.Local p) ℂ)
    (ψ : R → ℂ) (o : TailOutput R I p)
    (ho : ∀ c ∈ zeroLabelCode α h₀ d,
      (loc₃.outputRegion p).card < hammingDist o.1.1.1.1.2 c) :
    (simultaneousPreparationBranch p R α ha h₀ e loc₃ loc₄ K₃ K₄ 0 *ᵥ ψ) o = 0 := by
  apply simultaneousPreparation_accepted_zero_off_region p α ha h₀ e hm loc₃ loc₄ K₃ K₄ ψ o
  intro h
  obtain ⟨c, hc, hd⟩ := nearRegion_hamming p _ _ _ h
  exact (not_lt_of_ge hd) (ho c hc)

/-- Contribution of one third computational word at a fixed record.
The fourth-resource amplitude is evaluated at the matching input
word. -/
noncomputable def simultaneousComponent (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β γ : Word I p → ℂ) (f : Word I p)
    (x : TailInput R I p) (z : Word I p) : ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := reedSolomon α (2 * d + 1)
  let S := syndromeTarget C
  let w := x.1.1.1.1.2
  let bank := x.1.1.1.2
  if (fun _ : I => PairedReplacement.reject p (zeroLabelCode α h₀ d) D x.2) = f then
    S (fun i => x.2 (false, i)) *
      (β z * γ (w - z) * firstAfterProbes p C w z x.1.1.2 *
        probeColumn p (polynomialFourierWeights p α ha h₀) z (fun i => x.2 (true, i))) *
      recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank * S x.1.2
  else 0

omit [Fintype R] [DecidableEq R] in
theorem simultaneousOutputCoefficient_sum (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β γ : Word I p → ℂ) (f : Word I p) (x : TailInput R I p) :
    simultaneousOutputCoefficient p α ha h₀ d β γ f x =
      ∑ z, simultaneousComponent p α ha h₀ d β γ f x z := by
  unfold simultaneousOutputCoefficient simultaneousComponent
  by_cases hf : (fun _ : I => PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) x.2) = f
  · simp only [hf, ite_true, simultaneousTailKet, simultaneousProbeSlice, one_mul,
      Finset.mul_sum, Finset.sum_mul]
  · simp [hf]

/-- The third-word contributions are summed on both sides of the
density matrix, including the off-diagonal cross terms. Each
contribution contains the complex amplitudes of both actual
local replacements. -/
theorem simultaneousPreparation_crossTerms (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc₃ loc₄ : NativePreparationLocation p α ha h₀ e)
    (K₃ : Matrix (loc₃.Local p) (loc₃.Local p) ℂ) (K₄ : Matrix (loc₄.Local p) (loc₄.Local p) ℂ)
    (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let A := simultaneousComponent p α ha h₀ d
      (locatedPreparation p α ha h₀ e loc₃ K₃) (locatedPreparation p α ha h₀ e loc₄ K₄) f
    (KrausFamily.single (simultaneousPreparationBranch p R α ha h₀ e loc₃ loc₄ K₃ K₄ f)).map ρ
        (J x) (J y) = ∑ z, ∑ t, A x z * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y t) := by
  dsimp only
  rw [simultaneousPreparation_map_on_image p α ha h₀ e hm,
    simultaneousOutputCoefficient_sum, simultaneousOutputCoefficient_sum, star_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end FTQCLean.AharonovBenOr.PreparedFactory

end
