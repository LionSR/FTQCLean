/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanWeylPreservation
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.TwoBlockSumBoundary

/-!
# A clean recovery observation on one half of the native two-block SUM

Put the other polynomial block in the spectator register alongside the
external reference. Prove both of the clean addressed recovery premises
on the actual pair code, including for off-diagonal logical dyads.
-/

open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr.NativeEncodedCut

open CleanPhaseRange CleanWeylPreservation CleanRawSyndromeInstrument
open CleanNativeReportTrace CleanLogicalPreservation TwoBlockSumBoundary RepeatedExtraction

variable {I : Type} {p : ℕ} [Fact p.Prime]
variable {R : Type}

local notation "U" => I → ZMod p
local notation "Q" => (ZMod p × ZMod p)

/-- A computational coordinate of a polynomial codeword outside the dit code is zero. -/
theorem labelKet_vanish_of_not_mem (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (a : ZMod p) (x : U) (hx : x ∉ reedSolomon α (d + 1)) :
    polynomialLabelKet α hα d a x = 0 := by
  classical
  have h : x - (fun _ => a) ∉ zeroLabelCode α hα d := by
    intro hm
    obtain ⟨f, hf⟩ := (mem_polynomialLabelFiber_iff α hα d a x).mp hm
    apply hx
    exact mem_reedSolomon.mpr ⟨f.poly,
      (Polynomial.degree_le_of_natDegree_le f.natDegree_le).trans_lt (by
        exact_mod_cast d.lt_succ_self),
      hf⟩
  simp [polynomialLabelKet, syndromeTarget, h]

/-- The arbitrary logical label is unchanged by a translation from the zero-label code. -/
theorem labelKet_translate (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (a : ZMod p)
    (x k : U) (hk : k ∈ zeroLabelCode α hα d) :
    polynomialLabelKet α hα d a (x + k) = polynomialLabelKet α hα d a x := by
  classical
  let C := (zeroLabelCode α hα d).toAddSubgroup
  have hkC : k ∈ C := hk
  have he : (x + k) - (fun _ => a) = (x - (fun _ => a)) + k := by abel
  have hm : (x - (fun _ => a)) + k ∈ C ↔ (x - (fun _ => a)) ∈ C := by
    constructor
    · intro h
      simpa using C.sub_mem h hkC
    · exact fun h => C.add_mem h hkC
  simp only [polynomialLabelKet, syndromeTarget, he]
  rw [show (x - (fun _ => a)) + k ∈ (zeroLabelCode α hα d).toAddSubgroup ↔
    x - (fun _ => a) ∈ (zeroLabelCode α hα d).toAddSubgroup from hm]

/-- Reindex the actual addressed code so the active word is first.
The other word belongs to the reference and is never measured here. -/
noncomputable def pairCutKet (side : Bool) (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × Q → ℂ) (x : U × (R × U)) : ℂ :=
  polynomialPairKet α hα d ψ
    (x.2.1, if side then (x.2.2, fun _ => x.1) else (x.1, fun _ => x.2.2))

theorem pairCutKet_eq_addressed (side : Bool) (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × Q → ℂ) (x : U × (R × U)) :
    pairCutKet side α hα d ψ x = encodedPair α hα d ψ
      (x.2.1, (wordBasis (I := I) (J := Unit) (p := p)).symm
        (if side then (x.2.2, fun _ => x.1) else (x.1, fun _ => x.2.2))) := by
  simp only [pairCutKet, encodedPair, Equiv.apply_symm_apply]

theorem pairCutKet_vanish_of_not_mem (side : Bool) (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × Q → ℂ) (x : U × (R × U)) (hx : x.1 ∉ reedSolomon α (d + 1)) :
    pairCutKet side α hα d ψ x = 0 := by
  cases side <;>
    simp [pairCutKet, polynomialPairKet, labelKet_vanish_of_not_mem α hα d _ _ hx]

theorem pairCutKet_translate (side : Bool) (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × Q → ℂ) (x : U × (R × U)) (k : U) (hk : k ∈ zeroLabelCode α hα d) :
    pairCutKet side α hα d ψ (x.1 + k, x.2) = pairCutKet side α hα d ψ x := by
  cases side <;> simp [pairCutKet, polynomialPairKet, labelKet_translate α hα d _ _ k hk]

/-- A dyad, not just a normalized state: the clean identity applies
to arbitrary reference coherences and coherences between logical labels. -/
noncomputable def pairCutDyad (side : Bool) (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ φ : R × Q → ℂ) : Matrix (U × (R × U)) (U × (R × U)) ℂ :=
  fun x y => pairCutKet side α hα d ψ x * star (pairCutKet side α hα d φ y)

theorem pairCutDyad_supported (side : Bool) (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ φ : R × Q → ℂ) :
    Supported (reedSolomon α (d + 1) : Set U) (pairCutDyad side α hα d ψ φ) := by
  intro x y h
  rcases h with hx | hy
  · rw [pairCutDyad, pairCutKet_vanish_of_not_mem side α hα d ψ x hx, zero_mul]
  · rw [pairCutDyad, pairCutKet_vanish_of_not_mem side α hα d φ y hy, star_zero, mul_zero]

theorem pairCutDyad_shiftFixed (side : Bool) (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ φ : R × Q → ℂ) :
    ShiftFixed (zeroLabelCode α hα d).toAddSubgroup (pairCutDyad side α hα d ψ φ) := by
  constructor
  · intro k hk x y
    simp only [pairCutDyad, pairCutKet_translate side α hα d ψ x k hk]
  · intro k hk x y
    simp only [pairCutDyad, pairCutKet_translate side α hα d φ y k hk]

section Spectator

variable {B W : Type} [Fintype B]

/-- Apply the same spectator operator on both sides without acting on the active word. -/
noncomputable def spectatorPush (A : Matrix B B ℂ) (ρ : Matrix (W × B) (W × B) ℂ) :
    Matrix (W × B) (W × B) ℂ :=
  fun x y => ∑ l, ∑ r, A x.2 l * ρ (x.1, l) (y.1, r) * star (A y.2 r)

theorem spectatorPush_supported (A : Matrix B B ℂ) (E : Set W)
    {ρ : Matrix (W × B) (W × B) ℂ} (hρ : Supported E ρ) :
    Supported E (spectatorPush A ρ) := by
  intro x y h
  unfold spectatorPush
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro r _
  rw [hρ (x.1, l) (y.1, r) h, mul_zero, zero_mul]

theorem spectatorPush_shiftFixed [AddCommGroup W] (A : Matrix B B ℂ) (K : AddSubgroup W)
    {ρ : Matrix (W × B) (W × B) ℂ} (hρ : ShiftFixed K ρ) :
    ShiftFixed K (spectatorPush A ρ) := by
  constructor
  · intro k hk x y
    unfold spectatorPush
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro r _
    rw [hρ.left k hk (x.1, l) (y.1, r)]
  · intro k hk x y
    unfold spectatorPush
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro r _
    rw [hρ.right k hk (x.1, l) (y.1, r)]


/-- Slicewise linear action on the spectator half, with no partial trace. -/
noncomputable def spectatorAct (A : Matrix B B ℂ) (v : W × B → ℂ) (x : W × B) : ℂ :=
  ∑ l, A x.2 l * v (x.1, l)

theorem spectatorPush_dyad (A : Matrix B B ℂ) (v w : W × B → ℂ) :
    spectatorPush A (fun x y => v x * star (w y)) =
      fun x y => spectatorAct A v x * star (spectatorAct A w y) := by
  funext x y
  unfold spectatorPush spectatorAct
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [star_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [star_mul]
  ring

theorem spectatorPush_one [DecidableEq B] (ρ : Matrix (W × B) (W × B) ℂ) :
    spectatorPush (1 : Matrix B B ℂ) ρ = ρ := by
  funext x y
  classical
  simp [spectatorPush, Matrix.one_apply, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]


/-- A weighted pullback on the spectator coordinates. -/
noncomputable def spectatorPullback (q : B → B) (f : B → ℂ) : Matrix B B ℂ := by
  classical
  exact fun x y => if y = q x then f y else 0

theorem spectatorPush_pullback (q : B → B) (f : B → ℂ)
    (ρ : Matrix (W × B) (W × B) ℂ) (x y : W × B) :
    spectatorPush (spectatorPullback q f) ρ x y =
      f (q x.2) * ρ (x.1, q x.2) (y.1, q y.2) * star (f (q y.2)) := by
  classical
  simp [spectatorPush, spectatorPullback, apply_ite (star : ℂ → ℂ), ite_mul, mul_ite]

end Spectator

/-- Exchange which word is active without changing the external reference index. -/
def swapCut (x : U × (R × U)) : U × (R × U) := (x.2.2, (x.2.1, x.1))

def swapCutOperator (ρ : Matrix (U × (R × U)) (U × (R × U)) ℂ) :
    Matrix (U × (R × U)) (U × (R × U)) ℂ :=
  fun x y => ρ (swapCut x) (swapCut y)

theorem swapCutOperator_dyad (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ φ : R × Q → ℂ) :
    swapCutOperator (pairCutDyad false α hα d ψ φ) = pairCutDyad true α hα d ψ φ := rfl

variable [Fintype I] [DecidableEq I]

/-- Spectator matrix of a Weyl with the same shift direction and Fourier
weights used by the actual addressed recovery. The external reference
index participates only in the identity delta. -/
noncomputable def spectatorWeyl (c : I → (ZMod p)ˣ) (e z : U) :
    Matrix (R × U) (R × U) ℂ :=
  spectatorPullback (fun x => (x.1, x.2 + -e))
    (fun y => QuditPauli.phaseChar p (weightedPair c z y.2))

theorem swapCutOperator_spectatorWeyl [Fintype R] (c : I → (ZMod p)ˣ) (e z : U)
    (ρ : Matrix (U × (R × U)) (U × (R × U)) ℂ) :
    swapCutOperator (spectatorPush (spectatorWeyl c e z) ρ) =
      shiftBack (-e) (phaseModulate c z (swapCutOperator ρ)) := by
  funext x y
  unfold swapCutOperator spectatorWeyl
  rw [spectatorPush_pullback]
  rfl

/-- Exact clean addressed dit and Fourier-phase halves, with raw outcomes summed
only at this final observation. No additional correction is inserted into the
history whose good-path identity this decoder will witness. -/
noncomputable def cleanWordObservation [Fintype R] {S T : Type}
    [AddCommGroup S] [AddCommGroup T] (α : U) (hα : Function.Injective α)
    (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (checkDit : U →+ S) (checkPhase : U →+ T) (qx qz : ℕ) (order : List I)
    (cx cz : ℂ) (reserveDit reservePhase : U → ℂ)
    (ρ : Matrix (U × (R × U)) (U × (R × U)) ℂ) :
    Matrix (U × (R × U)) (U × (R × U)) ℂ :=
  let w := polynomialFourierWeights p α hα hα₀
  let F := weightedFourierCircuit p w
  let σ := ∑ raw : I → U, physicalBranch checkDit (reedSolomon α (d + 1))
    qx order cx raw reserveDit ρ
  conjData F.adjoint.op (∑ raw : I → U,
    physicalBranch checkPhase (reedSolomon α (2 * d + 1)) qz order cz raw reservePhase
      (conjData F.op σ))

/-- The two actual addressed correction halves undo an admitted error on
either active block even when the other block and reference remain coherent. -/
theorem clean_halves_correct_pair_cut [Fintype R] {S T : Type} [AddCommGroup S] [AddCommGroup T]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hdit : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hphase : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order) (j : I)
    (cx cz : ℂ) (reserveDit reservePhase : U → ℂ)
    (hreserveDit : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hreservePhase : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcx : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcz : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set U))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U))
    {e z : U} (he : hammingNorm e ≤ qx) (hex : hammingNorm e + qx < DX)
    (hz : hammingNorm (-z) ≤ qz) (hzz : hammingNorm (-z) + qz < DZ)
    (side : Bool) (ψ φ : R × Q → ℂ) (A : Matrix (R × U) (R × U) ℂ) :
    let ρ := spectatorPush A (pairCutDyad side α hα₀ d ψ φ)
    let w := polynomialFourierWeights p α hα hα₀
    cleanWordObservation α hα hα₀ d checkDit checkPhase qx qz order
      cx cz reserveDit reservePhase
      (shiftBack (-e) (phaseModulate w z ρ)) = ρ := by
  exact sum_twoPhysicalHalves_correct_weyl α hα hα₀ hm checkDit checkPhase hdit hphase
    qx qz order hn hall j cx cz reserveDit reservePhase hreserveDit hreservePhase hcx hcz
    hDX hDZ he hex hz hzz _
    (spectatorPush_supported A _ (pairCutDyad_supported side α hα₀ d ψ φ))
    (spectatorPush_shiftFixed A _ (pairCutDyad_shiftFixed side α hα₀ d ψ φ))

/-- Sequentially observe both blocks with the same fixed clean circuit.
The second Weyl is present from the outset, not introduced after the first observation. -/
theorem clean_two_words_correct_pair_dyad [Fintype R] {S T : Type} [AddCommGroup S] [AddCommGroup T]
    (α : I → ZMod p) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hdit : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hphase : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (order : List I) (hn : order.Nodup) (hall : ∀ j, j ∈ order) (j : I)
    (cx cz : ℂ) (reserveDit reservePhase : U → ℂ)
    (hreserveDit : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hreservePhase : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcx : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcz : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {DX DZ : ℕ}
    (hDX : (DX : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (d + 1) : Set U))
    (hDZ : (DZ : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U))
    (e z e' z' : U)
    (he : hammingNorm e ≤ qx) (hex : hammingNorm e + qx < DX)
    (hz : hammingNorm (-z) ≤ qz) (hzz : hammingNorm (-z) + qz < DZ)
    (he' : hammingNorm e' ≤ qx) (hex' : hammingNorm e' + qx < DX)
    (hz' : hammingNorm (-z') ≤ qz) (hzz' : hammingNorm (-z') + qz < DZ)
    (ψ φ : R × Q → ℂ) :
    let w := polynomialFourierWeights p α hα hα₀
    let C := cleanWordObservation (R := R) α hα hα₀ d checkDit checkPhase qx qz order
      cx cz reserveDit reservePhase
    let ρ := spectatorPush (spectatorWeyl w e' z') (pairCutDyad false α hα₀ d ψ φ)
    C (swapCutOperator (C (shiftBack (-e) (phaseModulate w z ρ)))) =
      pairCutDyad true α hα₀ d ψ φ := by
  intro w C ρ
  have hfirst := clean_halves_correct_pair_cut α hα hα₀ hm checkDit checkPhase hdit hphase
    qx qz order hn hall j cx cz reserveDit reservePhase hreserveDit hreservePhase hcx hcz
    hDX hDZ he hex hz hzz false ψ φ (spectatorWeyl (R := R) w e' z')
  change C (shiftBack (-e) (phaseModulate w z ρ)) = ρ at hfirst
  rw [hfirst]
  change C (swapCutOperator (spectatorPush (spectatorWeyl w e' z')
    (pairCutDyad false α hα₀ d ψ φ))) = _
  rw [swapCutOperator_spectatorWeyl, swapCutOperator_dyad]
  classical
  have hsecond := clean_halves_correct_pair_cut α hα hα₀ hm checkDit checkPhase hdit hphase
    qx qz order hn hall j cx cz reserveDit reservePhase hreserveDit hreservePhase hcx hcz
    hDX hDZ he' hex' hz' hzz' true ψ φ (1 : Matrix (R × U) (R × U) ℂ)
  simpa only [spectatorPush_one] using hsecond

end FTQCLean.AharonovBenOr.NativeEncodedCut
