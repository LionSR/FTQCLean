/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.EncodedCut

/-!
# Physical Pauli generators at the clean observation cut

Split a Pauli on the addressed wire pair into two weighted word Weyls.
The weights convert Fourier coordinates, not physical support. The
global phase is kept at ket level so the identity may be used on
coherent superpositions of different generators.
-/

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
