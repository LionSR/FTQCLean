/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryLaterFault

/-!
# A local fault in the weighted factory coupling

One charged three-port cell can change its first and third output dits,
and its live preliminary flag. The other registers stay in the physical
layout. Slicing those registers gives a one-site operator on the retained
block, including after the inverse Fourier and the ideal paired test.
-/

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
    ManyBody.IsSupportedOn (cellSlice p E fout vout weight) {j} := by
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
    ∃ T : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn T {j} ∧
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
    ∃ T : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn T {j} ∧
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
    ∃ T : Matrix CodeWord CodeWord ℂ, ManyBody.IsSupportedOn T {j} ∧
      (fun x => (factoryWithCouplingCell p α ha h₀ e j A 0 *ᵥ ψ)
        (keepEmbedding p (C : Set CodeWord) (D : Set CodeWord)
          (tailLayout p ((((s, x), y), w), bank)))) =
        T *ᵥ syndromeTarget C.toAddSubgroup := by
  obtain ⟨T, hT, hslice, _⟩ := couplingCell_beforeTail p α ha h₀ e hm j A ψ s y w bank
  refine ⟨T, hT, ?_⟩
  unfold factoryWithCouplingCell
  rw [afterTail_keptSlice p α h₀ d _ ψ s y w bank haccept, hslice]

end FTQCLean.AharonovBenOr.PreparedFactory
