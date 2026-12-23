/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ThirdFault

/-!
# Located preparation faults in the two probe resources

A location is either one actual seed Fourier or a certified cut
through the native SUM fill. The same operator interface supplies
the third or fourth resource without changing the factory stages.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

inductive ProbeResource where
  | third
  | fourth

/-- The location includes a seed index or a witness that the nominated
SUM belongs to the actual preparation list at the stated cut. -/
inductive PreparationLocation (p : ℕ) [Fact p.Prime] [DecidableEq I] (d : ℕ)
    (gs : List (FeedbackGate I p)) where
  | seed (j : Fin d)
  | fill (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
      (cut : gs = before ++ g :: after)

/-- Local computational basis for the declared site or ports. -/
def PreparationLocation.Local {gs : List (FeedbackGate I p)}
    (loc : PreparationLocation p d gs) : Type :=
  match loc with
  | .seed _ => ZMod p
  | .fill _ _ g _ => Ports p g.ports

instance {gs : List (FeedbackGate I p)} (loc : PreparationLocation p d gs) :
    Fintype (loc.Local p) := by cases loc <;> unfold PreparationLocation.Local <;> infer_instance

instance {gs : List (FeedbackGate I p)} (loc : PreparationLocation p d gs) :
    DecidableEq (loc.Local p) := by
  cases loc <;> unfold PreparationLocation.Local <;> infer_instance

abbrev NativePreparationLocation (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) :=
  PreparationLocation p d (ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e))

/-- The native block preparation with precisely the given local
operator in place of the gate. -/
noncomputable def locatedPreparation (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (loc : NativePreparationLocation p α ha h₀ e) :
    Matrix (loc.Local p) (loc.Local p) ℂ →ₗ[ℂ] (Word I p → ℂ) :=
  match loc with
  | .seed j => seedReplacementLinear p α ha h₀ e j
  | .fill before after g _ => fillReplacementLinear p e before after g

/-- The fixed-record linear operator from the location's port matrix
to the entire factory output with its reference. -/
noncomputable def preparationFaultBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (loc : NativePreparationLocation p α ha h₀ e) (block : ProbeResource) (f : Word I p) :
    Matrix (loc.Local p) (loc.Local p) ℂ →ₗ[ℂ] Matrix (TailOutput R I p) R ℂ :=
  (match block with
    | .third => thirdBranchLinear p R α ha h₀ e f
    | .fourth => fourthBranchLinear p R α ha h₀ e f).comp (locatedPreparation p α ha h₀ e loc)

/-- All cross terms of a coherent local replacement survive in the
fixed-record instrument; this applies to both resource blocks and
both physical kinds of location. -/
theorem preparationFault_crossTerms (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (loc : NativePreparationLocation p α ha h₀ e)
    (block : ProbeResource) (f : Word I p) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ρ : Matrix R R ℂ) :
    let B := preparationFaultBranch p R α ha h₀ e loc block f
    let A := fun z : loc.Local p × loc.Local p => K z.1 z.2 • B (Matrix.single z.1 z.2 1)
    (KrausFamily.single (B K)).map ρ = ∑ z, ∑ z', A z * ρ * (A z')ᴴ :=
  branch_crossTerms _ K ρ

/-- The actual third-block kept record has a radius-one dit frame.
For a seed Fourier replacement that frame can always be zero. -/
theorem preparationFault_third_accepted (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ψ : R → ℂ) (x : TailInput R I p) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    let o := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p)) x
    let β := locatedPreparation p α ha h₀ e loc K
    ∃ u : Word I p, hammingNorm u ≤ 1 ∧
      (∀ j, loc = .seed j → u = 0) ∧
      (preparationFaultBranch p R α ha h₀ e loc .third 0 K *ᵥ ψ) o =
        ψ x.1.1.1.1.1 * (shifted p C.toAddSubgroup u o.1.1.1.1.2 *
          thirdAcceptedProbeCoefficient p α ha h₀ d β x) := by
  dsimp only
  let β := locatedPreparation p α ha h₀ e loc K
  change ∃ u : Word I p, hammingNorm u ≤ 1 ∧
    (∀ j, loc = .seed j → u = 0) ∧
    (factoryWithThird p R α ha h₀ e β 0 *ᵥ ψ) _ = _
  obtain ⟨u, hu, hzero, he⟩ := thirdAccepted_factor p α ha h₀ hm β x
  refine ⟨u, hu, ?_, ?_⟩
  · intro j hj
    apply hzero
    subst loc
    exact seedReplacement_supported p α ha h₀ e j K
  · rw [factoryWithThird_on_image p α ha h₀ e hm β ψ 0 x, he]

/-- An arbitrary physical fourth preparation replacement has the
exact clean first and spare factors from the fourth-boundary theorem. -/
theorem preparationFault_fourth_map (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let β := locatedPreparation p α ha h₀ e loc K
    let A := coherentOutputCoefficient p α ha h₀ d β f
    (KrausFamily.single (preparationFaultBranch p R α ha h₀ e loc .fourth f K)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) :=
  factoryWithFourth_map_on_image p α ha h₀ e hm (locatedPreparation p α ha h₀ e loc K) ρ f x y

/-- Every third preparation cut retains the exact mixed-reference
entries of the branch, with a separately trackable dit frame. -/
theorem preparationFault_third_map (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let β := locatedPreparation p α ha h₀ e loc K
    let A := thirdOutputCoefficient p α ha h₀ d β f
    (KrausFamily.single (preparationFaultBranch p R α ha h₀ e loc .third f K)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) :=
  factoryWithThird_map_on_image p α ha h₀ e hm (locatedPreparation p α ha h₀ e loc K) ρ f x y

end FTQCLean.AharonovBenOr.PreparedFactory
