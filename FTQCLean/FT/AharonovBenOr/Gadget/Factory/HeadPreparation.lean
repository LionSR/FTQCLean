/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ElementarySwaps
import FTQCLean.Circuit.KrausMarginals
import FTQCLean.FT.Threshold.StarCorrect

/-!
# Preparation and probes of the five blocks

The head of the five-block factory, the probe arithmetic, and the preparation and acceptance of the
fifth block.
-/

/-!
## Native state preparation for the fifth block

Start all m physical dits in zero. Apply a Fourier gate at each of
the d information sites, then fill the other sites with the verified
systematic SUM schedule. The information sites belong to the output
codeword, so no coefficient register needs to be discarded.
-/

section

open Matrix Finset QuantumCircuit Module
open scoped Kronecker
open FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.FifthPreparation

open ZeroLabelEncoder
open FeedbackGate

variable {I R : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

private noncomputable def amplitude : ℂ := ((Real.sqrt p : ℝ) : ℂ)⁻¹

/-- Onsite Fourier only on the selected output sites. -/
noncomputable def seedFourier (e : Fin d ↪ I) :
    UnitaryCircuit (Geometry.sites I) (fun _ : I => ZMod p) := by
  classical
  refine UnitaryCircuit.onsite
    (fun i => if i ∈ Set.range e then weightedFourier p 1 else 1) ?_
  intro i
  split_ifs
  · exact weightedFourier_unitary p 1
  · exact one_mem _

private theorem weightedFourier_zero (a : ZMod p) : weightedFourier p 1 a 0 = amplitude p := by
  rw [weightedFourier_apply]
  simp [amplitude]

open scoped Classical in
theorem seedFourier_zero (e : Fin d ↪ I) (x : Word I p) :
    (seedFourier p e).op x 0 =
      if ∀ i ∉ Set.range e, x i = 0 then amplitude p ^ d else 0 := by
  classical
  rw [seedFourier, UnitaryCircuit.op_onsite, Matrix.piKronecker_apply]
  by_cases hx : ∀ i ∉ Set.range e, x i = 0
  · rw [ite_eq_left hx]
    have hi (i : I) :
        (if i ∈ Set.range e then weightedFourier p 1 else 1) (x i) ((0 : Word I p) i) =
          if i ∈ Set.range e then amplitude p else 1 := by
      split_ifs with h
      · exact weightedFourier_zero p _
      · rw [Matrix.one_apply, hx i h]
        exact ite_eq_left rfl
    rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, one_pow, mul_one]
    have hS : (Finset.univ : Finset I).filter (fun i => i ∈ Set.range e) =
        (Finset.univ : Finset (Fin d)).map e := by
      ext i
      simp [Set.mem_range]
    rw [hS, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hx]
    push Not at hx
    obtain ⟨i, hi, hn⟩ := hx
    apply Finset.prod_eq_zero (mem_univ i)
    rw [ite_eq_right hi, Matrix.one_apply]
    exact ite_eq_right hn

omit [DecidableEq I] [Fintype I] in
private theorem amplitude_eq (C : AddSubgroup (Word I p)) (hcard : Nat.card C = p ^ d) :
    syndromeAmplitude C = amplitude p ^ d := by
  have hs (n : ℕ) : Real.sqrt ((p : ℝ) ^ n) = (Real.sqrt p) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), ih, pow_succ]
  rw [syndromeAmplitude, hcard, Nat.cast_pow, hs, Complex.ofReal_inv, Complex.ofReal_pow,
    amplitude, inv_pow]

/-- The actual matrix of the preparation after allocating a blank output
block. The right factor is the onsite Fourier layer and the left factor
is the physical chronological SUM fill. -/
noncomputable def preparationOp (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) : Matrix (Word I p) (Word I p) ℂ :=
  eval ((schedule e (encode α ha h₀ e)).map FeedbackGate.addressed) * (seedFourier p e).op

/-- The fifth block is prepared in the published polynomial |S0> state,
including its exact amplitudes, rather than only the right classical support. -/
theorem preparationOp_zero (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (y : Word I p) :
    preparationOp p α ha h₀ e y 0 = polynomialLabelKet α h₀ d 0 y := by
  classical
  let E := schedulePerm (schedule e (encode α ha h₀ e))
  have hcard : Nat.card (zeroLabelCode α h₀ d).toAddSubgroup = p ^ d := by
    change Nat.card (zeroLabelCode α h₀ d) = _
    rw [← Nat.card_congr (encodeEquiv α ha h₀ e).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [preparationOp, FeedbackGate.eval_addressed, Qudit.permMatrix_mul_apply, seedFourier_zero,
    polynomialLabelKet, show (fun _ : I => (0 : ZMod p)) = 0 from rfl, sub_zero,
    syndromeTarget, amplitude_eq p _ hcard]
  have h : (∀ i ∉ Set.range e, (E.symm y) i = 0) ↔ y ∈ zeroLabelCode α h₀ d := by
    constructor
    · intro hs
      have he := schedule_on_seeds α ha h₀ e (E.symm y) hs
      change E (E.symm y) = _ at he
      rw [Equiv.apply_symm_apply] at he
      rw [he]
      exact encode_mem α ha h₀ e _
    · intro hy
      let x : Word I p := fun i => if i ∈ Set.range e then y i else 0
      have hx (i : I) (hi : i ∉ Set.range e) : x i = 0 := ite_eq_right hi
      have hr : readSeeds e x = readSeeds e y := by
        funext j
        exact ite_eq_left (show e j ∈ Set.range e from ⟨j, rfl⟩)
      have he := schedule_on_seeds α ha h₀ e x hx
      change E x = encode α ha h₀ e (readSeeds e x) at he
      rw [hr, encode_readSeeds α ha h₀ e hy] at he
      simpa only [← he, Equiv.symm_apply_apply] using hx
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

/-- Physical fifth resource attachment with arbitrary untouched reference. -/
noncomputable def prepare (R : Type) [DecidableEq R] (α : I → ZMod p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) :
    KrausFamily R (R × Word I p) :=
  KrausFamily.attach R (fun _ : Unit => fun y => preparationOp p α ha h₀ e y 0)

variable [DecidableEq R]

theorem prepare_eq (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) :
    prepare p R α ha h₀ e = KrausFamily.attach R (fun _ : Unit => polynomialLabelKet α h₀ d 0) := by
  unfold prepare
  congr 1
  exact funext fun _ => funext (preparationOp_zero p α ha h₀ e)

theorem prepare_isTP [Fintype R] (α : I → ZMod p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) : (prepare p R α ha h₀ e).IsTP := by
  rw [prepare_eq]
  apply KrausFamily.isTP_attach
  rw [Fintype.sum_unique]
  simp only [dotProduct, polynomialLabelKet, Pi.star_apply,
    show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
  exact syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup

end FTQCLean.AharonovBenOr.FifthPreparation

end

/-!
## The accepted first-block branch bypasses the fifth resource

A single bad preparation in the fifth block of the five-block factory
can be arbitrarily bad on that block. On the all-zero private flag
branch the physical elementary swap schedule leaves it on its own
wires. Discarding it preserves the whole retained marginal.
-/

section

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FifthAcceptance

open PairedReplacement (Word Probe Bank Input Output)
open ElementaryReplacement (WithWork)

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

abbrev RetainedInput (R I : Type) (p : ℕ) := (R × Word I p) × Probe I p

abbrev RetainedOutput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  (RetainedInput R I p × Bank I p) × Word I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance
local instance : DecidableEq (WithWork R I p) := inferInstance
local instance : DecidableEq (RetainedInput R I p) := inferInstance
local instance : DecidableEq (RetainedOutput R I p) := inferInstance

/-- Put the fifth register in the physical input layout. -/
def inputLayout : (RetainedInput R I p × Word I p) ≃ Input R I p where
  toFun a := ((a.1.1, a.2), a.1.2)
  invFun a := ((a.1.1, a.2), a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Put the fifth output in a separate factor for the eventual discard.
The first block, probes, scratch, flags and reference remain together. -/
def outputLayout : (RetainedOutput R I p × Word I p) ≃ WithWork R I p where
  toFun a := ((inputLayout p (a.1.1.1, a.2), a.1.1.2), a.1.2)
  invFun a := (((((inputLayout p).symm a.1.1).1, a.1.2), a.2), ((inputLayout p).symm a.1.1).2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def kept (C D : Set (Word I p)) :
    RetainedInput R I p ↪ RetainedOutput R I p :=
  ⟨fun a => ((a, fun _ => PairedReplacement.finishedLane p C D a.2), 0),
    fun _ _ h => congrArg (fun a => a.1.1) h⟩

omit [DecidableEq R] in
theorem replaced_accept [Nonempty I] (C D : Set (Word I p)) (x : Input R I p)
    (h : (fun _ : I => PairedReplacement.reject p C D x.2) = 0) :
    PairedReplacement.replaced p C D x = PairedReplacement.prepared p C D x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hz : PairedReplacement.reject p C D x.2 = 0 := congrFun h i
  rcases x with ⟨⟨⟨r, u⟩, v⟩, w⟩
  apply Prod.ext
  · apply Prod.ext
    · rw [PairedReplacement.replaced_blocks, hz]
      change ((r, if (0 : ZMod p) = 1 then v else u), if (0 : ZMod p) = 1 then u else v) =
        ((r, u), v)
      simp
    · rfl
  · exact PairedReplacement.replacePerm_bank p (PairedReplacement.prepared p C D _)

variable [Fintype R]

/-- The retained unnormalized branch, with the original first block kept. -/
noncomputable def keepBranch (R : Type) [Fintype R] [DecidableEq R]
    (C D : Set (Word I p)) : Matrix (RetainedOutput R I p) (RetainedInput R I p) ℂ :=
  Matrix.basisInclusion (kept p C D) * Matrix.diagonal (fun a =>
    if (fun _ : I => PairedReplacement.reject p C D a.2) = 0 then (1 : ℂ) else 0)

/-- The actual elementary all-accept branch with the fifth block
addressed as the last tensor factor. -/
noncomputable def accepted (R : Type) [Fintype R] [DecidableEq R] (C D : Set (Word I p)) :
    Matrix (RetainedOutput R I p × Word I p) (RetainedInput R I p × Word I p) ℂ :=
  (ElementaryReplacement.replacementBranch p R C D 0).submatrix
    (outputLayout p) (inputLayout p)

theorem accepted_eq [Nonempty I] (C D : Set (Word I p)) :
    accepted p R C D = keepBranch p R C D ⊗ₖ (1 : Matrix (Word I p) (Word I p) ℂ) := by
  ext y x
  rw [accepted, Matrix.submatrix_apply, ElementaryReplacement.replacementBranch_eq,
    PairedReplacement.replacementBranch_eq, ← Matrix.mul_assoc,
    Matrix.basisInclusion_mul_basisInclusion, Matrix.mul_diagonal, keepBranch,
    Matrix.kronecker_apply, Matrix.mul_diagonal, Matrix.one_apply]
  let h := (fun _ : I => PairedReplacement.reject p C D x.1.2) = (0 : Word I p)
  change
    (if outputLayout p y =
        ElementaryReplacement.appendScratch p
          (PairedReplacement.replaced p C D (inputLayout p x)) then (1 : ℂ) else 0) *
        (if h then 1 else 0) =
      ((if y.1 = kept p C D x.1 then 1 else 0) * (if h then 1 else 0)) *
        (if y.2 = x.2 then 1 else 0)
  by_cases hx : h
  · have hkeep := replaced_accept p C D (inputLayout p x) hx
    rw [hkeep]
    change (if outputLayout p y = outputLayout p (kept p C D x.1, x.2) then (1 : ℂ) else 0) *
        (if h then 1 else 0) = _
    have he : outputLayout p y = outputLayout p (kept p C D x.1, x.2) ↔
        y = (kept p C D x.1, x.2) := (outputLayout p).apply_eq_iff_eq
    have hs : y = (kept p C D x.1, x.2) ↔ y.1 = kept p C D x.1 ∧ y.2 = x.2 :=
      ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
    by_cases ha : y.1 = kept p C D x.1 <;>
      by_cases hb : y.2 = x.2 <;> simp [he, hs, hx, ha, hb]
  · simp [hx]

/-- Discarding the unused fifth block leaves the exact accepted
unnormalized joint matrix of the first block and live reference. -/
theorem accepted_marginal [Nonempty I] (C D : Set (Word I p))
    (ρ : Matrix (RetainedInput R I p × Word I p) (RetainedInput R I p × Word I p) ℂ) :
    Matrix.partialTraceRight ((KrausFamily.single (accepted p R C D)).map ρ) =
      (KrausFamily.single (keepBranch p R C D)).map (Matrix.partialTraceRight ρ) := by
  rw [accepted_eq, KrausFamily.map_single, KrausFamily.map_single]
  exact Matrix.partialTraceRight_kronecker_conj_of_right_isometry _ _ (by simp) _

/-- An arbitrary trace-preserving replacement of the fifth preparation
has no effect on the accepted output. The statement holds even if the
bad preparation's input was entangled with the retained registers. -/
theorem accepted_after_fifth_channel [Nonempty I] {B : Type} [Fintype B] [DecidableEq B]
    (C D : Set (Word I p)) (Q : KrausFamily B (Word I p)) (hQ : Q.IsTP)
    (ρ : Matrix (RetainedInput R I p × B) (RetainedInput R I p × B) ℂ) :
    Matrix.partialTraceRight ((KrausFamily.single (accepted p R C D)).map
      (((KrausFamily.single
        (1 : Matrix (RetainedInput R I p) (RetainedInput R I p) ℂ)).prod Q).map ρ)) =
        (KrausFamily.single (keepBranch p R C D)).map (Matrix.partialTraceRight ρ) := by
  rw [accepted_marginal, KrausFamily.partialTraceRight_map_prod _ _ hQ]
  congr 1
  rw [KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Compose the new physical fifth preparation with the published
polynomial replacement branch. Its scratch and keep records stay live. -/
theorem accepted_with_prepared_fifth [Nonempty I] {d : ℕ}
    (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (ρ : Matrix (RetainedInput R I p) (RetainedInput R I p) ℂ) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    Matrix.partialTraceRight ((KrausFamily.single (accepted p R C D)).map
      ((FifthPreparation.prepare p (RetainedInput R I p) α ha h₀ e).map ρ)) =
        (KrausFamily.single (keepBranch p R C D)).map ρ := by
  dsimp only
  rw [accepted_marginal, FifthPreparation.prepare_eq]
  have hnorm : ∑ _ : Unit, star (polynomialLabelKet α h₀ d 0) ⬝ᵥ
      polynomialLabelKet α h₀ d 0 = 1 := by
    simp only [Fintype.sum_unique, dotProduct, polynomialLabelKet, Pi.star_apply,
      show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
    exact syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup
  have h := KrausFamily.map_traceRight_map_attach hnorm ρ
  rw [KrausFamily.map_traceRight] at h
  rw [h]

end FTQCLean.AharonovBenOr.FifthAcceptance

end

/-!
## Native probe arithmetic for the five-block polynomial factory

A uniform code ket, including a translated code ket, is invariant
under additions from that code. This gives the exact block 1-to-2
and block 3-to-4 SUM amplitudes and the fourth-probe shift case.
-/

section

open Matrix Finset FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p

/-- A reference-stable tensor embedding for an actual rectangular gate. -/
noncomputable def lift {A B S X Y : Type} [DecidableEq S]
    (M : Matrix B A ℂ) (src : X ≃ A × S) (dst : Y ≃ B × S) : Matrix Y X ℂ :=
  (M ⊗ₖ (1 : Matrix S S ℂ)).submatrix dst src

theorem lift_mulVec {A B S X Y : Type} [DecidableEq S] [Fintype X] [Fintype A] [Finite S]
    (M : Matrix B A ℂ) (src : X ≃ A × S) (dst : Y ≃ B × S) (u : A → ℂ) (v : S → ℂ) :
    (lift M src dst) *ᵥ (fun x => u (src x).1 * v (src x).2) =
      fun y => (M *ᵥ u) (dst y).1 * v (dst y).2 := by
  let : Fintype S := Fintype.ofFinite S
  rw [lift, Matrix.submatrix_mulVec_equiv]
  have h : (fun x => u (src x).1 * v (src x).2) ∘ src.symm =
      fun z => u z.1 * v z.2 := by
    funext z
    simp
  rw [h, Matrix.kronecker_mulVec_prod, Matrix.one_mulVec]
  rfl

/-- Multiplication of gates embedded in the same basis keeps the untouched register fixed. -/
theorem lift_mul {A S X : Type} [Fintype A] [Finite S] [Fintype X] [DecidableEq S]
    (M N : Matrix A A ℂ) (e : X ≃ A × S) :
    lift (M * N) e e = lift M e e * lift N e e := by
  let : Fintype S := Fintype.ofFinite S
  simp only [lift, Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- A fixed spectator record can be sliced before applying an embedded gate. -/
theorem lift_mulVec_fiber {A B S X Y : Type}
    [Fintype A] [Finite S] [Fintype X] [DecidableEq S]
    (M : Matrix B A ℂ) (src : X ≃ A × S) (dst : Y ≃ B × S) (φ : X → ℂ) (y : Y) :
    (lift M src dst *ᵥ φ) y =
      (M *ᵥ fun a => φ (src.symm (a, (dst y).2))) (dst y).1 := by
  let : Fintype S := Fintype.ofFinite S
  rw [lift, Matrix.submatrix_mulVec_equiv]
  change ((M ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (φ ∘ src.symm)) (dst y) = _
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (dst y).2]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
    rfl
  · intro z _ hz
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne' hz, mul_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The uniform ket in the coset reached by a dit shift. -/
noncomputable def shifted (C : AddSubgroup (Word I p)) (u : Word I p) (x : Word I p) : ℂ :=
  syndromeTarget C (x - u)

omit [Fintype I] [DecidableEq I] in
theorem labelZero_eq (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) :
    polynomialLabelKet α h₀ d 0 = syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  funext x
  rw [polynomialLabelKet, show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]

omit [Fintype I] [DecidableEq I] in
theorem shifted_zero (C : AddSubgroup (Word I p)) : shifted p C 0 = syndromeTarget C := by
  funext x
  rw [shifted, sub_zero]

omit [Fintype I] [DecidableEq I] in
theorem shifted_eq_zero_of_notMem (C : AddSubgroup (Word I p)) (u x : Word I p)
    (hx : x - u ∉ C) : shifted p C u x = 0 := by
  classical
  unfold shifted syndromeTarget
  exact ite_eq_right hx

omit [Fintype I] [DecidableEq I] in
theorem shifted_sub (C : AddSubgroup (Word I p)) (u x s : Word I p) (hs : s ∈ C) :
    shifted p C u (x - s) = shifted p C u x := by
  classical
  unfold shifted syndromeTarget
  have h : (x - s) - u ∈ C ↔ x - u ∈ C := by
    rw [show (x - s) - u = (x - u) - s by abel]
    constructor
    · intro he
      simpa only [sub_add_cancel] using C.add_mem he hs
    · intro he
      exact C.sub_mem he hs
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

/-- Native transversal SUM in the actual data/target product basis. -/
noncomputable def pairSUM : Matrix (Word I p × Word I p) (Word I p × Word I p) ℂ :=
  (syndromeSumCircuit p).op.submatrix (syndromeWordBasis p).symm (syndromeWordBasis p).symm

theorem pairSUM_eq :
    pairSUM (I := I) p = forwardMatrix (controlledAdd (id : Word I p → Word I p)) := by
  ext y x
  rw [pairSUM, Matrix.submatrix_apply, syndromeSumCircuit_op]
  simp only [Equiv.apply_symm_apply, forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq,
    controlledAdd_apply, id_eq]

/-- The native SUM leaves a uniform target coset unchanged when the
source amplitudes are supported on the underlying subgroup. -/
theorem pairSUM_product (C : AddSubgroup (Word I p)) (e : Word I p)
    (u : Word I p → ℂ) (hu : ∀ x ∉ C, u x = 0) :
    pairSUM p *ᵥ (fun z => u z.1 * shifted p C e z.2) =
      fun z => u z.1 * shifted p C e z.2 := by
  rw [pairSUM_eq, forwardMatrix_mulVec]
  funext ⟨x, y⟩
  change u x * shifted p C e (y - x) = _
  by_cases hx : x ∈ C
  · rw [shifted_sub p C e y x hx]
  · rw [hu x hx, zero_mul, zero_mul]

theorem reject_translate (C : AddSubgroup (Word I p)) (w e : Word I p) (hw : w ∈ C) :
    PrivateRejectionFlags.reject p (C : Set (Word I p)) (w + e) =
      PrivateRejectionFlags.reject p (C : Set (Word I p)) e := by
  classical
  unfold PrivateRejectionFlags.reject
  have hdist (x y z : Word I p) : hammingDist (x + z) (y + z) = hammingDist x y := by
    unfold hammingDist
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply]
    exact not_congr ⟨add_right_cancel, fun h => congrArg (fun t => t + z i) h⟩
  have h : (∃ x ∈ C, hammingDist x (w + e) ≤ 1) ↔ ∃ x ∈ C, hammingDist x e ≤ 1 := by
    constructor
    · rintro ⟨x, hx, hd⟩
      have hd' := hdist (x - w) e w
      rw [sub_add_cancel, add_comm e w] at hd'
      exact ⟨x - w, C.sub_mem hx hw, hd' ▸ hd⟩
    · rintro ⟨x, hx, hd⟩
      have hd' := hdist x e w
      rw [add_comm e w] at hd'
      exact ⟨x + w, C.add_mem hx hw, hd'.symm ▸ hd⟩
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

theorem reject_binary (C : Set (Word I p)) (w : Word I p) :
    PrivateRejectionFlags.reject p C w = 0 ∨ PrivateRejectionFlags.reject p C w = 1 := by
  classical
  unfold PrivateRejectionFlags.reject
  split_ifs <;> simp

/-- The coherent, retained fourth probe and its complete compiler bank. -/
noncomputable def probeProfile (C : AddSubgroup (Word I p)) (e : Word I p)
    (w : Word I p) (b : PrivateRejectionFlags.Bank I p) : ℂ :=
  if b = fun _ => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) w
    then shifted p C e w else 0

theorem profile_flags (C : AddSubgroup (Word I p)) (e w : Word I p)
    (b : PrivateRejectionFlags.Bank I p) (h : probeProfile p C e w b ≠ 0) :
    PrivateRejectionFlags.flags p b =
      fun _ => PrivateRejectionFlags.reject p (C : Set (Word I p)) e := by
  classical
  have hb : b = fun _ => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) w := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hw : w - e ∈ C := by
    by_contra hn
    exact h (by rw [probeProfile, ite_eq_left hb, shifted_eq_zero_of_notMem p C e w hn])
  subst b
  funext i
  rw [show PrivateRejectionFlags.flags p
      (fun _ => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) w) i =
      PrivateRejectionFlags.reject p (C : Set (Word I p)) w from rfl,
    ← sub_add_cancel w e, reject_translate p C _ e hw]

end FTQCLean.AharonovBenOr.FactoryProbes

end

/-!
## Physical head of the five-block factory

All five resources come from the systematic native zero preparation.
The two transversal SUMs collect the second and fourth probe words.
The first and third blocks then undergo the literal weighted rotations.
-/

section

open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes
open scoped Kronecker

variable {I R : Type} [Fintype I] [DecidableEq I] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

abbrev Spectators (R I : Type) (p : ℕ) := (R × Word I p) × Word I p

abbrev Head (R I : Type) (p : ℕ) := PrivateRejectionFlags.ControlInput (Spectators R I p) I p

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Spectators R I p) := inferInstance

local instance : DecidableEq (PrivateRejectionFlags.LiveData (Spectators R I p) I p) :=
  inferInstance

local instance : DecidableEq (Head R I p) := inferInstance

/-- Tensor product amplitudes in the physical order of the prepared
private flag control. The five arguments are in block number order. -/
def headTensor (ψ : R → ℂ) (a b c d e : Word I p → ℂ) (t : Head R I p) : ℂ :=
  ψ t.1.1.1.1.1 * a t.1.1.2 * b t.1.1.1.1.2 * c t.1.2 * d t.2 * e t.1.1.1.2

private def firstSecond : Head R I p ≃ (Word I p × Word I p) ×
    (((R × Word I p) × Word I p) × Word I p) where
  toFun
    | (((((r, b), e), a), c), d) => ((a, b), (((r, e), c), d))
  invFun
    | ((a, b), (((r, e), c), d)) => (((((r, b), e), a), c), d)
  left_inv _ := rfl
  right_inv _ := rfl

private def thirdFourth : Head R I p ≃ (Word I p × Word I p) ×
    (Spectators R I p × Word I p) where
  toFun
    | (((s, a), c), d) => ((c, d), (s, a))
  invFun
    | ((c, d), (s, a)) => (((s, a), c), d)
  left_inv _ := rfl
  right_inv _ := rfl

private def firstThird : Head R I p ≃ (Word I p × Word I p) ×
    (Spectators R I p × Word I p) where
  toFun
    | (((s, a), c), d) => ((a, c), (s, d))
  invFun
    | ((a, c), (s, d)) => (((s, a), c), d)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def sum12 : Matrix (Head R I p) (Head R I p) ℂ :=
  lift (pairSUM p) (firstSecond p) (firstSecond p)

noncomputable def sum34 : Matrix (Head R I p) (Head R I p) ℂ :=
  lift (pairSUM p) (thirdFourth p) (thirdFourth p)

noncomputable def rotate13 (c : I → (ZMod p)ˣ) : Matrix (Head R I p) (Head R I p) ℂ :=
  lift ((weightedFourierCircuit p c).op ⊗ₖ (weightedFourierCircuit p c).op)
    (firstThird p) (firstThird p)

variable [Fintype R]

theorem sum12_tensor (C : AddSubgroup (Word I p)) (ψ : R → ℂ)
    (a c d e : Word I p → ℂ) (ha : ∀ x ∉ C, a x = 0) :
    sum12 p *ᵥ headTensor p ψ a (syndromeTarget C) c d e =
      headTensor p ψ a (syndromeTarget C) c d e := by
  have hPair : pairSUM p *ᵥ (fun z => a z.1 * syndromeTarget C z.2) =
      fun z => a z.1 * syndromeTarget C z.2 := by
    simpa only [shifted_zero] using pairSUM_product p C 0 a ha
  have hProduct : headTensor p ψ a (syndromeTarget C) c d e =
      fun t => (a (firstSecond p t).1.1 * syndromeTarget C (firstSecond p t).1.2) *
        (ψ (firstSecond p t).2.1.1.1 * e (firstSecond p t).2.1.1.2 *
          c (firstSecond p t).2.1.2 * d (firstSecond p t).2.2) := by
    funext t
    dsimp [headTensor, firstSecond]
    ring
  rw [sum12, hProduct, lift_mulVec (pairSUM p) (firstSecond (R := R) p) (firstSecond p)
      (fun z => a z.1 * syndromeTarget C z.2)
    (fun z => ψ z.1.1.1 * e z.1.1.2 * c z.1.2 * d z.2), hPair]

/-- Fixing the actual second word after the first SUM leaves the
corresponding conditional first ket. The slices are summed coherently. -/
theorem sum12_tensor_slices (ψ : R → ℂ) (a β c d e : Word I p → ℂ) :
    sum12 p *ᵥ headTensor p ψ a β c d e =
      ∑ w : Word I p,
        headTensor p ψ (fun z => a z * β (w - z)) (Pi.single w 1) c d e := by
  have hProduct : headTensor p ψ a β c d e =
      fun t => (a (firstSecond p t).1.1 * β (firstSecond p t).1.2) *
        (ψ (firstSecond p t).2.1.1.1 * e (firstSecond p t).2.1.1.2 *
          c (firstSecond p t).2.1.2 * d (firstSecond p t).2.2) := by
    funext t
    dsimp [headTensor, firstSecond]
    ring
  rw [sum12, hProduct, lift_mulVec (pairSUM p) (firstSecond (R := R) p) (firstSecond p)
      (fun z => a z.1 * β z.2) (fun z => ψ z.1.1.1 * e z.1.1.2 * c z.1.2 * d z.2),
    pairSUM_eq, forwardMatrix_mulVec]
  funext ⟨⟨⟨⟨⟨r, b⟩, v⟩, x⟩, y⟩, w⟩
  change a x * β (b - x) * (ψ r * e v * c y * d w) =
    (∑ j : Word I p, headTensor p ψ (fun z => a z * β (j - z)) (Pi.single j 1) c d e)
      (((((r, b), v), x), y), w)
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp only [headTensor, Pi.single_eq_same, mul_one]
    ring
  · intro j _ hj
    simp [headTensor, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem sum34_tensor (C : AddSubgroup (Word I p)) (u : Word I p)
    (ψ : R → ℂ) (a b c e : Word I p → ℂ) (hc : ∀ x ∉ C, c x = 0) :
    sum34 p *ᵥ headTensor p ψ a b c (shifted p C u) e =
      headTensor p ψ a b c (shifted p C u) e := by
  have hProduct : headTensor p ψ a b c (shifted p C u) e =
      fun t => (c (thirdFourth p t).1.1 * shifted p C u (thirdFourth p t).1.2) *
        (ψ (thirdFourth p t).2.1.1.1 * b (thirdFourth p t).2.1.1.2 *
          e (thirdFourth p t).2.1.2 * a (thirdFourth p t).2.2) := by
    funext t
    dsimp [headTensor, thirdFourth]
    ring
  rw [sum34, hProduct, lift_mulVec (pairSUM p) (thirdFourth (R := R) p) (thirdFourth p)
      (fun z => c z.1 * shifted p C u z.2)
    (fun z => ψ z.1.1.1 * b z.1.1.2 * e z.1.2 * a z.2), pairSUM_product p C u c hc]

/-- Exact fourth-word slices after the native third-to-fourth SUM.
The slice is retained coherently as a basis vector of block four. -/
theorem sum34_tensor_slices (ψ : R → ℂ) (a b c β e : Word I p → ℂ) :
    sum34 p *ᵥ headTensor p ψ a b c β e =
      ∑ w : Word I p,
        headTensor p ψ a b (fun z => c z * β (w - z)) (Pi.single w 1) e := by
  have hProduct : headTensor p ψ a b c β e =
      fun t => (c (thirdFourth p t).1.1 * β (thirdFourth p t).1.2) *
        (ψ (thirdFourth p t).2.1.1.1 * b (thirdFourth p t).2.1.1.2 *
          e (thirdFourth p t).2.1.2 * a (thirdFourth p t).2.2) := by
    funext t
    dsimp [headTensor, thirdFourth]
    ring
  rw [sum34, hProduct, lift_mulVec (pairSUM p) (thirdFourth (R := R) p) (thirdFourth p)
      (fun z => c z.1 * β z.2)
      (fun z => ψ z.1.1.1 * b z.1.1.2 * e z.1.2 * a z.2),
    pairSUM_eq, forwardMatrix_mulVec]
  funext ⟨⟨⟨s, x⟩, y⟩, w⟩
  change c y * β (w - y) * (ψ s.1.1 * b s.1.2 * e s.2 * a x) =
    (∑ j : Word I p, headTensor p ψ a b (fun z => c z * β (j - z)) (Pi.single j 1) e)
      (((s, x), y), w)
  rw [Finset.sum_apply, Finset.sum_eq_single w]
  · simp only [headTensor, Pi.single_eq_same, mul_one]
    ring
  · intro j _ hj
    simp [headTensor, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem rotate13_tensor (w : I → (ZMod p)ˣ) (ψ : R → ℂ) (a b c d e : Word I p → ℂ) :
    rotate13 p w *ᵥ headTensor p ψ a b c d e =
      headTensor p ψ ((weightedFourierCircuit p w).op *ᵥ a) b
        ((weightedFourierCircuit p w).op *ᵥ c) d e := by
  have hProduct : headTensor p ψ a b c d e =
      fun t => (a (firstThird p t).1.1 * c (firstThird p t).1.2) *
        (ψ (firstThird p t).2.1.1.1 * b (firstThird p t).2.1.1.2 *
          e (firstThird p t).2.1.2 * d (firstThird p t).2.2) := by
    funext t
    dsimp [headTensor, firstThird]
    ring
  rw [rotate13, hProduct,
    lift_mulVec ((weightedFourierCircuit p w).op ⊗ₖ (weightedFourierCircuit p w).op)
      (firstThird (R := R) p) (firstThird p) (fun z => a z.1 * c z.2)
    (fun z => ψ z.1.1.1 * b z.1.1.2 * e z.1.2 * d z.2),
    Matrix.kronecker_mulVec_prod]
  funext t
  dsimp [firstThird, headTensor]
  ring

variable {d : ℕ}

/-- Attach four native resources and a physically supplied fourth ket.
The arbitrary reference is carried by the identity matrix. -/
noncomputable def attachHeadWithFourth (R : Type) [DecidableEq R] (α : Word I p)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (b : Word I p → ℂ) :
    Matrix (Head R I p) R ℂ :=
  let a : Word I p → ℂ := fun x => FifthPreparation.preparationOp p α hα h₀ e x 0
  fun t r => headTensor p (fun s => if s = r then 1 else 0) a a a b a t

/-- The fourth resource has an optional late X word, applied after
native preparation and before the third-to-fourth SUM. -/
noncomputable def attachHead (R : Type) [DecidableEq R] (α : Word I p)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u : Word I p) :
    Matrix (Head R I p) R ℂ :=
  attachHeadWithFourth p R α hα h₀ e
    (forwardMatrix (Equiv.addRight u) *ᵥ fun x => FifthPreparation.preparationOp p α hα h₀ e x 0)

/-- Attaching a physical fourth ket is the identity on every live
reference amplitude and prepares the other four resources natively. -/
theorem attachHeadWithFourth_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (β : Word I p → ℂ) (ψ : R → ℂ) :
    attachHeadWithFourth p R α hα h₀ e β *ᵥ ψ =
      let a := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
      headTensor p ψ a a a β a := by
  have hket : (fun x => FifthPreparation.preparationOp p α hα h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero, polynomialLabelKet,
      show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
  rw [attachHeadWithFourth, hket]
  funext t
  simp only [Matrix.mulVec, dotProduct, headTensor]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem attachHead_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u : Word I p) (ψ : R → ℂ) :
    attachHead p R α hα h₀ e u *ᵥ ψ =
      let C := (zeroLabelCode α h₀ d).toAddSubgroup
      let a := syndromeTarget C
      headTensor p ψ a a a (shifted p C u) a := by
  have hket : (fun x => FifthPreparation.preparationOp p α hα h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero, polynomialLabelKet,
      show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  have hs : (fun x => syndromeTarget C ((Equiv.addRight u).symm x)) = shifted p C u := by
    funext x
    change syndromeTarget C ((Equiv.addRight u).symm x) = syndromeTarget C (x - u)
    rw [Equiv.addRight_symm_apply, sub_eq_add_neg]
  rw [attachHead, hket, attachHeadWithFourth_mulVec, forwardMatrix_mulVec, hs]

/-- Literal order of the four-register probe head, with the fifth block
carried as a spectator after its preparation. -/
noncomputable def nativeHead (R : Type) [Fintype R] [DecidableEq R] (α : Word I p)
    (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u : Word I p) :
    Matrix (Head R I p) R ℂ :=
  rotate13 p (polynomialFourierWeights p α hα h₀) *
    (sum34 p * (sum12 p * attachHead p R α hα h₀ e u))

theorem nativeHead_mulVec_of_lt (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (u : Word I p) (ψ : R → ℂ) :
    nativeHead p R α hα h₀ e u *ᵥ ψ =
      let C := (zeroLabelCode α h₀ d).toAddSubgroup
      let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (shifted p C u) (syndromeTarget C) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  have hs (x : Word I p) (hx : x ∉ C) : syndromeTarget C x = 0 := ite_eq_right hx
  have hFourier :
      (weightedFourierCircuit p (polynomialFourierWeights p α hα h₀)).op *ᵥ syndromeTarget C =
        syndromeTarget (reedSolomon α (Fintype.card I - d)).toAddSubgroup := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α hα h₀ hd
  rw [nativeHead, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    attachHead_mulVec, sum12_tensor p C _ _ _ _ _ hs, sum34_tensor p C _ _ _ _ _ _ hs,
    rotate13_tensor]
  rw [hFourier]

theorem nativeHead_mulVec (α : Word I p) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (ψ : R → ℂ) :
    nativeHead p R α hα h₀ e u *ᵥ ψ =
      let C := (zeroLabelCode α h₀ d).toAddSubgroup
      let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (shifted p C u) (syndromeTarget C) := by
  have h := nativeHead_mulVec_of_lt p α hα h₀ e (by omega) u ψ
  rw [show Fintype.card I - d = 2 * d + 1 by omega] at h
  exact h

section ByCoordinate

local notation "Dit" => ZMod p
local notation "Pair" => Dit × Dit
local notation "Cell" => Pair × Pair
local notation "Word" => FactoryProbes.Word I p

/-- Group the four interacted block dits at each coordinate. The live
reference and spare fifth block stay in an independent register. -/
def headByCoordinate : Head R I p ≃ (I → Cell) × (R × Word) where
  toFun
    | (((((r, b), e), a), c), d) => (fun i => ((a i, b i), (c i, d i)), (r, e))
  invFun
    | (g, (r, e)) => (((((r, fun i => (g i).1.2), e), fun i => (g i).1.1),
        fun i => (g i).2.1), fun i => (g i).2.2)
  left_inv _ := rfl
  right_inv t := by
    obtain ⟨g, ⟨r, e⟩⟩ := t
    exact Prod.ext (funext fun i => by obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g i; rfl) rfl

/-- Act on the four active words in coordinate order, keeping the
reference and spare word fixed. -/
noncomputable def headCoordinateOp (A : Matrix (I → Cell) (I → Cell) ℂ) :
    Matrix (Head R I p) (Head R I p) ℂ :=
  lift A (headByCoordinate p) (headByCoordinate p)

theorem headCoordinateOp_mul (A B : Matrix (I → Cell) (I → Cell) ℂ) :
    headCoordinateOp p (R := R) (A * B) = headCoordinateOp p A * headCoordinateOp p B :=
  lift_mul A B (headByCoordinate p)

/-- The native computational SUM on the two dits of one coordinate. -/
noncomputable def ditSUM : Matrix Pair Pair ℂ :=
  Qudit.permMatrix (controlledAdd (id : Dit → Dit))

theorem ditSUM_unitary : ditSUM p ∈ Matrix.unitaryGroup Pair ℂ :=
  Qudit.permMatrix_mem_unitaryGroup _

private theorem pairSUM_entry_product (a b c e : Word) :
    pairSUM p (a, b) (c, e) = ∏ i, ditSUM p (a i, b i) (c i, e i) := by
  rw [pairSUM_eq, ditSUM]
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, Qudit.permMatrix_apply,
    controlledAdd_apply, id_eq, Prod.mk.injEq, Fintype.prod_boole]
  apply ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro h i
    exact ⟨congrFun h.1 i, congrFun h.2 i⟩
  · intro h
    exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩

private theorem identity_pair_entry {A B : Type} [DecidableEq A] [DecidableEq B]
    (a c : A) (b e : B) : (1 : Matrix (A × B) (A × B) ℂ) (a, b) (c, e) =
      (1 : Matrix A A ℂ) a c * (1 : Matrix B B ℂ) b e := by
  by_cases h₁ : a = c <;> by_cases h₂ : b = e <;> simp [Matrix.one_apply, h₁, h₂]

omit [DecidableEq I] [Fact p.Prime] in
private theorem identity_word_entry (a b : Word) :
    (1 : Matrix Word Word ℂ) a b = ∏ i, (1 : Matrix Dit Dit ℂ) (a i) (b i) := by
  rw [← Matrix.piKronecker_one]
  rfl

omit [Fintype R] in
/-- Exact regrouping of the original two-port native SUM layer. -/
theorem sum12_coordinate : sum12 p (R := R) = headCoordinateOp p
    (Matrix.piKronecker fun _ : I => ditSUM p ⊗ₖ (1 : Matrix Pair Pair ℂ)) := by
  ext ⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, c⟩, d⟩ ⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, c'⟩, d'⟩
  rw [sum12, headCoordinateOp]
  simp only [lift, Matrix.submatrix_apply, Matrix.kronecker_apply, firstSecond, headByCoordinate,
    Equiv.coe_fn_mk, Matrix.piKronecker_apply]
  rw [pairSUM_entry_product, identity_pair_entry, identity_pair_entry,
    identity_word_entry p c c', identity_word_entry p d d']
  simp only [identity_pair_entry, Finset.prod_mul_distrib]
  ring

omit [Fintype R] in
/-- Exact regrouping of the native SUM from block three to block four. -/
theorem sum34_coordinate : sum34 p (R := R) = headCoordinateOp p
    (Matrix.piKronecker fun _ : I => (1 : Matrix Pair Pair ℂ) ⊗ₖ ditSUM p) := by
  ext ⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, c⟩, d⟩ ⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, c'⟩, d'⟩
  rw [sum34, headCoordinateOp]
  simp only [lift, Matrix.submatrix_apply, Matrix.kronecker_apply, thirdFourth, headByCoordinate,
    Equiv.coe_fn_mk, Matrix.piKronecker_apply]
  rw [pairSUM_entry_product, identity_pair_entry, identity_pair_entry, identity_pair_entry,
    identity_word_entry p a a', identity_word_entry p b b']
  simp only [identity_pair_entry, Finset.prod_mul_distrib]
  ring

omit [Fintype R] in
/-- Exact regrouping of the two native rotations. Each factor acts on
its own dit and leaves the other two active block dits unchanged. -/
theorem rotate13_coordinate (c : I → (ZMod p)ˣ) : rotate13 (R := R) p c =
    headCoordinateOp p (Matrix.piKronecker fun i =>
      (weightedFourier p (c i) ⊗ₖ (1 : Matrix Dit Dit ℂ)) ⊗ₖ
        (weightedFourier p (c i) ⊗ₖ (1 : Matrix Dit Dit ℂ))) := by
  ext ⟨⟨⟨⟨⟨r, b⟩, e⟩, a⟩, v⟩, d⟩ ⟨⟨⟨⟨⟨r', b'⟩, e'⟩, a'⟩, v'⟩, d'⟩
  rw [rotate13, headCoordinateOp]
  simp only [lift, Matrix.submatrix_apply, Matrix.kronecker_apply, firstThird, headByCoordinate,
    Equiv.coe_fn_mk, Matrix.piKronecker_apply]
  simp only [weightedFourierCircuit, QuantumCircuit.UnitaryCircuit.op_onsite]
  rw [identity_pair_entry, identity_pair_entry, identity_pair_entry,
    identity_word_entry p b b', identity_word_entry p d d']
  simp only [Matrix.piKronecker_apply, Finset.prod_mul_distrib, identity_pair_entry]
  ring

end ByCoordinate

end FTQCLean.AharonovBenOr.PreparedFactory

end
