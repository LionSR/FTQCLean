/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanCorrection

/-!
# The clean observation cut of the two-block SUM

A clean recovery observed on one half of the native SUM, and the Pauli generators at the cut.
-/

/-!
## A clean recovery observation on one half of the native two-block SUM

Put the other polynomial block in the spectator register alongside the
external reference. Prove both of the clean addressed recovery premises
on the actual pair code, including for off-diagonal logical dyads.
-/

section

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

end

/-!
## Physical Pauli generators at the clean observation cut

Split a Pauli on the addressed wire pair into two weighted word Weyls.
The weights convert Fourier coordinates, not physical support. The
global phase is kept at ket level so the identity may be used on
coherent superpositions of different generators.
-/

section

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.NativeCutPauli

open TwoBlockSumBoundary RepeatedExtraction CleanPhaseRange

variable {I R : Type} {p : ℕ} [Fact p.Prime] [Fintype I] [DecidableEq I]

local notation "U" => Word I p
local notation "W" => WordPair I p

omit [DecidableEq I] in
/-- A common physical column set bounds each block's induced Weyl independently. -/
theorem hammingNorm_of_zero_off (D : Finset I) (x : U)
    (hx : ∀ i ∉ D, x i = 0) : hammingNorm x ≤ D.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (hx i hn)

/-- Convert a physical phase exponent to the coordinates of the Fourier check. -/
def rotated (c : I → (ZMod p)ˣ) (z : U) : U :=
  fun i => (↑((c i)⁻¹) : ZMod p) * z i

omit [DecidableEq I] in
theorem weightedPair_rotated (c : I → (ZMod p)ˣ) (z x : U) :
    weightedPair c (rotated c z) x = z ⬝ᵥ x := by
  unfold weightedPair dotProduct
  apply Finset.sum_congr rfl
  intro i _
  have h : (↑((c i)⁻¹) : ZMod p) * ↑(c i) = 1 := by
    exact_mod_cast Units.inv_mul (c i)
  calc
    rotated c z i * ((c i : ZMod p) * x i) =
        ((↑((c i)⁻¹) : ZMod p) * ↑(c i)) * (z i * x i) := by
          unfold rotated
          ring
    _ = z i * x i := by rw [h, one_mul]

theorem restricted_radii (D : Finset I) (P : QuditPauli p (Wire I))
    (hP : P.support ⊆ region D) (c : I → (ZMod p)ˣ) (side : Option Unit) :
    hammingNorm (fun i => P.x (side, i)) ≤ D.card ∧
      hammingNorm (-rotated c (fun i => P.z (side, i))) ≤ D.card := by
  have hoff (i : I) (hi : i ∉ D) :
      P.x (side, i) = 0 ∧ P.z (side, i) = 0 := by
    have h : (side, i) ∉ P.support := fun ht => hi ((mem_region D (side, i)).mp (hP ht))
    simpa only [GenPauli.mem_support, not_or, not_not] using h
  exact ⟨hammingNorm_of_zero_off D _ fun i hi => (hoff i hi).1,
    hammingNorm_of_zero_off D _ fun i hi => by
      simp only [Pi.neg_apply, rotated, (hoff i hi).2, mul_zero, neg_zero]⟩

/-- At fixed output coordinate, the Pauli sum has exactly one input index. -/
theorem onPair_pauli_apply (P : QuditPauli p (Wire I)) (ψ : R × W → ℂ) (r : R) (t : W) :
    onPair (QuditPauli.toMatrix P) ψ (r, t) =
      (QuditPauli.phaseChar p P.phase * QuditPauli.phaseChar p (P.z ⬝ᵥ (t - P.x))) *
        ψ (r, t - P.x) := by
  classical
  change (∑ s, QuditPauli.toMatrix P t s * ψ (r, s)) = _
  simp only [QuditPauli.toMatrix_apply, ite_mul, zero_mul,
    show ∀ s : W, t = s + P.x ↔ s = t - P.x from fun s =>
      ⟨fun h => (sub_eq_iff_eq_add.mpr h).symm, fun h => (sub_eq_iff_eq_add.mp h.symm)⟩]
  simp

omit [DecidableEq I] in
/-- Split the physical character over the two disjoint word registers. -/
theorem split_character (c : I → (ZMod p)ˣ) (z : W) (x y : U) :
    QuditPauli.phaseChar p (z ⬝ᵥ
      (wordBasis (I := I) (J := Unit) (p := p)).symm (x, fun _ => y)) =
    QuditPauli.phaseChar p (weightedPair c (rotated c (fun i => z (none, i))) x) *
      QuditPauli.phaseChar p (weightedPair c (rotated c (fun i => z (some (), i))) y) := by
  rw [weightedPair_rotated, weightedPair_rotated, ← AddChar.map_add_eq_mul]
  congr 1
  unfold dotProduct
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp [wordBasis]

omit [Fintype I] [DecidableEq I] in
/-- Pull back both shifted word coordinates while leaving the reference untouched. -/
theorem wordBasis_symm_sub (x y : U) (v : W) :
    (wordBasis (I := I) (J := Unit) (p := p)).symm (x, fun _ => y) - v =
      (wordBasis (I := I) (J := Unit) (p := p)).symm
        (x - (fun i => v (none, i)), fun _ => y - (fun i => v (some (), i))) := by
  funext t
  rcases t with ⟨o, i⟩
  rcases o with _ | ⟨⟩ <;> rfl

/-- The actual addressed Pauli in the coordinates of the two clean recovery stages. -/
theorem onPair_pauli_word (c : I → (ZMod p)ˣ) (P : QuditPauli p (Wire I))
    (ψ : R × W → ℂ) (r : R) (x y : U) :
    let b := wordBasis (I := I) (J := Unit) (p := p)
    let u := x - (fun i => P.x (none, i))
    let v := y - (fun i => P.x (some (), i))
    let a := rotated c (fun i => P.z (none, i))
    let z := rotated c (fun i => P.z (some (), i))
    onPair (QuditPauli.toMatrix P) ψ (r, b.symm (x, fun _ => y)) =
      (QuditPauli.phaseChar p P.phase *
        (QuditPauli.phaseChar p (weightedPair c a u) *
          QuditPauli.phaseChar p (weightedPair c z v))) *
        ψ (r, b.symm (u, fun _ => v)) := by
  dsimp only
  rw [onPair_pauli_apply, wordBasis_symm_sub, split_character c]

open NativeEncodedCut CleanLogicalPreservation CleanWeylPreservation

/-- Start with the source word active and reindex both legs of a physical dyad. -/
noncomputable def cutDyad (u v : R × W → ℂ) :
    Matrix (U × (R × U)) (U × (R × U)) ℂ :=
  fun x y =>
    u (x.2.1, wordBasis.symm (x.1, fun _ => x.2.2)) *
      star (v (y.2.1, wordBasis.symm (y.1, fun _ => y.2.2)))

omit [Fintype I] [DecidableEq I] in
theorem cutDyad_encoded (α : U) (hα₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ φ : R × (ZMod p × ZMod p) → ℂ) :
    cutDyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d φ) =
      pairCutDyad false α hα₀ d ψ φ := by
  funext x y
  simp only [cutDyad, pairCutDyad, pairCutKet_eq_addressed, Bool.false_eq_true, ite_false]

/-- A same-generator dyad is exactly the two native Weyl actions.
Only the shared global phase cancels; no such cancellation is assumed
between different Pauli generators. -/
theorem cutDyad_pauli [Fintype R] (c : I → (ZMod p)ˣ)
    (P : QuditPauli p (Wire I)) (u v : R × W → ℂ) :
    let a : U := fun i => P.x (none, i)
    let b : U := fun i => P.x (some (), i)
    let z := rotated c (fun i => P.z (none, i))
    let w := rotated c (fun i => P.z (some (), i))
    cutDyad (onPair (QuditPauli.toMatrix P) u) (onPair (QuditPauli.toMatrix P) v) =
      shiftBack (-a) (phaseModulate c z (spectatorPush (spectatorWeyl c b w) (cutDyad u v))) := by
  intro a b z w
  funext x y
  change _ = phaseModulate c z (spectatorPush (spectatorWeyl c b w) (cutDyad u v))
    (x.1 + -a, x.2) (y.1 + -a, y.2)
  simp only [phaseModulate, modulate, spectatorWeyl, spectatorPush_pullback, cutDyad,
    onPair_pauli_word c, sub_eq_add_neg, a, b, z, w, star_mul]
  let η := QuditPauli.phaseChar p P.phase
  have hη : η * star η = 1 := by
    change QuditPauli.phaseChar p P.phase * star (QuditPauli.phaseChar p P.phase) = 1
    rw [GenPauli.star_addChar, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  let A := QuditPauli.phaseChar p (weightedPair c z (x.1 + -a))
  let B := QuditPauli.phaseChar p (weightedPair c w (x.2.2 + -b))
  let E := QuditPauli.phaseChar p (weightedPair c z (y.1 + -a))
  let F := QuditPauli.phaseChar p (weightedPair c w (y.2.2 + -b))
  let U₀ := u (x.2.1, wordBasis.symm (x.1 + -a, fun _ => x.2.2 + -b))
  let V₀ := v (y.2.1, wordBasis.symm (y.1 + -a, fun _ => y.2.2 + -b))
  change (η * (A * B) * U₀) * (star V₀ * ((star F * star E) * star η)) =
    A * (B * (U₀ * star V₀) * star F) * star E
  linear_combination (norm := ring) (A * B * U₀ * star V₀ * star E * star F) * hη

open CleanRawSyndromeInstrument CleanNativeReportTrace

/-- Each generator admitted by the actual handoff's column support is
corrected by the common clean observation, provided the column budget
fits both decoding distances. The clean circuit does not depend on the
particular generator or its column set. -/
theorem clean_pair_generator [Fintype R] {S T : Type} [AddCommGroup S] [AddCommGroup T]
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
    (D : Finset I) (P : QuditPauli p (Wire I)) (hP : P.support ⊆ region D)
    (hx : D.card ≤ qx) (hz : D.card ≤ qz)
    (hxx : D.card + qx < DX) (hzz : D.card + qz < DZ)
    (ψ φ : R × (ZMod p × ZMod p) → ℂ) :
    let C := cleanWordObservation (R := R) α hα hα₀ d checkDit checkPhase qx qz order
      cx cz reserveDit reservePhase
    let u := onPair (QuditPauli.toMatrix P) (encodedPair α hα₀ d ψ)
    let v := onPair (QuditPauli.toMatrix P) (encodedPair α hα₀ d φ)
    C (swapCutOperator (C (cutDyad u v))) = pairCutDyad true α hα₀ d ψ φ := by
  intro C u v
  let c := polynomialFourierWeights p α hα hα₀
  obtain ⟨hea, hza⟩ := restricted_radii D P hP c none
  obtain ⟨heb, hzb⟩ := restricted_radii D P hP c (some ())
  dsimp only [u, v]
  rw [cutDyad_pauli c, cutDyad_encoded]
  exact clean_two_words_correct_pair_dyad α hα hα₀ hm checkDit checkPhase hdit hphase
    qx qz order hn hall j cx cz reserveDit reservePhase hreserveDit hreservePhase hcx hcz
    hDX hDZ _ _ _ _ (hea.trans hx) ((Nat.add_le_add_right hea qx).trans_lt hxx)
    (hza.trans hz) ((Nat.add_le_add_right hza qz).trans_lt hzz)
    (heb.trans hx) ((Nat.add_le_add_right heb qx).trans_lt hxx)
    (hzb.trans hz) ((Nat.add_le_add_right hzb qz).trans_lt hzz) ψ φ

end FTQCLean.AharonovBenOr.NativeCutPauli

end
