/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BranchSupport

/-!
# Physical boundary recovery for the verified-zero factory

Specialize the initialization column, selected-data delay, and flag
instrument to the actual factory branch. A terminal fault is the only
charged fault in these statements.
-/

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes (Word)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local notation "W" => Word I p

/-- A seed initialization replacement uses the established seed Fourier
case in whichever resource is supplied. The equality before the native
fill is established by seedInitialization_eq. -/
noncomputable def seedInitializationLocation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (resource : SourceResource ⊕ ProbeResource)
    (j : Fin d) (a : ZMod p → ℂ) : LocatedFault p α ha h₀ e :=
  let K := weightedFourier p 1 * Matrix.of (fun i k : ZMod p => if k = 0 then a i else 0)
  match resource with
  | .inl b => .sourcePreparation b (.seed j) K
  | .inr b => .probePreparation b (.seed j) K

/-- With all earlier locations ideal, every physical selected slice
is a scalar multiple of the clean zero-label state. -/
theorem ideal_complement_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hk : d < Fintype.card I)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, (fun x => (elementaryTail p (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d)) t.report (nativeBeforeTail p R α ha h₀ e 0) *ᵥ ψ)
        (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)) =
      c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  let C : Set W := zeroLabelCode α h₀ d
  let D : Set W := reedSolomon α (Fintype.card I - d)
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  apply selectedProperty_of_ideal_image p C D (fun a => ∃ c : ℂ, a = c • S)
  · exact ⟨0, (zero_smul ℂ S).symm⟩
  · exact elementaryTail_off_image p C D _ ψ t.report
  · intro s q y other
    let z := PairedReplacement.reject p C D (PairedReplacement.packProbe p q y)
    let v := fun x : W => selectedInput p C D s q y other x
    let A := nativeBeforeTail p R α ha h₀ e 0
    by_cases hf : (fun _ : I => z) = t.report
    · let T := syndromeTarget (reedSolomon α (Fintype.card I - d)).toAddSubgroup
      let c := ψ s.1.1 * S q * T y *
        FactoryProbes.probeProfile p (zeroLabelCode α h₀ d).toAddSubgroup 0 s.1.2 s.2 * S other
      refine ⟨c, ?_⟩
      funext x
      change (elementaryTail p C D t.report A *ᵥ ψ)
        (selectedSourceRecord p C D s q y other x) = _
      rw [elementaryTail_record, ite_eq_left hf, nativeBeforeTail_mulVec_of_lt p α ha h₀ e hk,
        Function.comp_apply, Equiv.apply_symm_apply]
      change complementaryTailKet p α h₀ d 0 ψ (v x) = _
      dsimp [v, selectedInput]
      have hk (a b : W) :
          complementaryTailKet p α h₀ d 0 ψ ((((s, a), b), PairedReplacement.packProbe p q y)) =
            ψ s.1.1 * S a * S q * T y *
              FactoryProbes.probeProfile p (zeroLabelCode α h₀ d).toAddSubgroup 0 s.1.2 s.2 *
                S b := by
        rcases s with ⟨⟨r, w⟩, bank⟩
        rfl
      split_ifs <;> rw [hk] <;> dsimp only [c, T, Pi.smul_apply, smul_eq_mul] <;> ring
    · refine ⟨0, ?_⟩
      funext x
      change (elementaryTail p C D t.report A *ᵥ ψ)
        (selectedSourceRecord p C D s q y other x) = _
      rw [elementaryTail_record, ite_eq_right hf, zero_smul]
      rfl

/-- With all earlier locations ideal, every physical selected slice
is a scalar multiple of the clean zero-label state. -/
theorem ideal_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ c : ℂ, (fun x => (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
      (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)) = c • S := by
  obtain ⟨a, h⟩ := ideal_complement_selectedScalar p α ha h₀ e (by omega) ψ t
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  refine ⟨a, ?_⟩
  simpa only [hdim, nativeFactoryBranch, afterTail, ElementaryReplacement.publishedBranch,
    elementaryTail] using h

/-- A single explicit identity slot on the selected output, with ideal
earlier locations and the ordinary flag readout. -/
theorem selectedIdle_logicalZero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x z y, correctSlice p α ha h₀ d
        (selectedIdleFault p j K (fun a => (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a))) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (z, y) := by
  classical
  have h (t : FactoryOutputRecord R I p) : ∃ η : W × W → ℂ, ∀ x z y,
      correctSlice p α ha h₀ d
        (selectedIdleFault p j K (fun a => (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a))) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * η (z, y) := by
    obtain ⟨c, hc⟩ := ideal_selectedScalar p α ha h₀ e hm ψ t
    obtain ⟨η, hη⟩ := selectedIdleFault_corrected p α ha h₀ hm hd j K c
    rw [hc, hη, FactoryProbes.labelZero_eq p α h₀ d]
    exact ⟨η, fun _ _ _ => rfl⟩
  choose junk hjunk using h
  exact ⟨junk, hjunk⟩

/-- The record seen by a terminal readout leaves the flag digits free
and keeps the actual nonflag scratch and the other data block. -/
structure BeforeFlagReadout (R I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] where
  reference : TailReference R I p
  other : Word I p
  probes : PairedReplacement.Probe I p
  work : PairedReplacement.SpareBank I p
  scratch : Word I p

/-- Slice the ideal pre-read amplitude at a candidate old flag word.
Each slice is supplied by the actual factory projector for that word. -/
noncomputable def idealFlagInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (ψ : R → ℂ) (f : W) (t : BeforeFlagReadout R I p) : W → ℂ :=
  fun x => (nativeFactoryBranch p R α ha h₀ e 0 f *ᵥ ψ)
    (selectedOutputRow p t.reference t.other t.probes
      ((PairedReplacement.splitFlags p).symm (t.work, f)) t.scratch x)

/-- Replace a single final flag readout, with no earlier fault. The
declared readout may report a different value or keep a live environment
amplitude. The physical data had already been chosen before it acted. -/
theorem flagReadout_logicalZero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (ψ : R → ℂ) :
    ∃ junk : (W × BeforeFlagReadout R I p) → W × W → ℂ,
      ∀ t x z y, correctSlice p α ha h₀ d
        (flagReadoutFault p j K (idealFlagInput p α ha h₀ e ψ) t.1 t.2) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (z, y) := by
  classical
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  have hs (f : W) (t : BeforeFlagReadout R I p) :
      SelectedSupport p S (idealFlagInput p α ha h₀ e ψ f t) := by
    obtain ⟨c, hc⟩ := ideal_selectedScalar p α ha h₀ e hm ψ
      ⟨f, t.reference, t.other, t.probes, (PairedReplacement.splitFlags p).symm (t.work, f),
        t.scratch⟩
    rw [show idealFlagInput p α ha h₀ e ψ f t = c • S from hc]
    exact SelectedSupport.clean p S c
  choose E hE he using hs
  apply corrected_records p α ha h₀ hm hd
  intro t
  exact flagReadoutFault_siteErrors p j K _ E hE he t.1 t.2

end FTQCLean.AharonovBenOr.PreparedFactory
