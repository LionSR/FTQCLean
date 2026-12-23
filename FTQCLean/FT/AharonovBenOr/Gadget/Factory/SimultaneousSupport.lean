/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SimultaneousProbes

/-!
# Support after independent located probe faults

An accepted first row can receive a contribution only from a clean
word shifted within the forward support region of the third fault.
The fourth probe can change which terms contribute and the flag
values, without enlarging this support bound.
-/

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
