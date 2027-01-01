/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Detector

/-!
# Exact three-round EC for Pauli-shifted input

The first-success hardware chooses the resident bank independently in each of
six half-rounds. The output Pauli on encoded data is determined by the incoming
shift. All six raw amplitudes survive until the final classical sum.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.HadamardRect (Sector syndromeOf representative)

namespace Steane713.Syndrome.PauliHistory

abbrev RoundRaw := HalfRaw × HalfRaw
abbrev ECRaw := RoundRaw × RoundRaw × RoundRaw
instance roundFintype : Fintype RoundRaw := instFintypeProd HalfRaw HalfRaw

instance rawFintype : Fintype ECRaw :=
  @instFintypeProd RoundRaw (RoundRaw × RoundRaw) roundFintype (instFintypeProd RoundRaw RoundRaw)

abbrev RoundLabel := Axis → Detector
abbrev ECLabel := Position → RoundLabel

def roundLog (r : RoundRaw) : Log := ⟨halfRecord r.1,halfRecord r.2⟩

def transcript (r : ECRaw) : Hadamard.Transcript :=
  ⟨roundLog r.1,roundLog r.2.1,roundLog r.2.2⟩

noncomputable def roundMap (v : RoundLabel) (r : RoundRaw) : CNOT.EndBlock :=
  (half (v .phase) .phase r.2).comp (half (v .bit) .bit r.1)

noncomputable def roundAmp (v : RoundLabel) (s : Sector) (r : RoundRaw) : ℂ :=
  halfAmp (v .phase) s.2 r.2 * halfAmp (v .bit) s.1 r.1

abbrev labelSector (v : Label) : Sector := (report v.1, report v.2)

theorem round_shift (f : RoundLabel) (r : RoundRaw) (v : Label) {d : Ket}
    (hd : d ∈ code.codeSpace) : roundMap f r (act (pauli v) d) =
      roundAmp f (labelSector v) r • act (pauli v) d := by
  rw [roundMap, LinearMap.comp_apply, half_shift _ _ _ _ hd, map_smul, half_shift _ _ _ _ hd,
    smul_smul]
  congr 1
  exact mul_comm ..

theorem amp_sector {f : RoundLabel} {r : RoundRaw} {s : Sector}
    (h : roundAmp f s r ≠ 0) : sector (roundLog r) = s := by
  apply Prod.ext
  · by_contra hn
    change report r.1.2.2.1 ≠ s.1 at hn
    simp [roundAmp, halfAmp, hn] at h
  · by_contra hn
    change report r.2.2.2.1 ≠ s.2 at hn
    simp [roundAmp, halfAmp, hn] at h

noncomputable def ec (f : ECLabel) (r : ECRaw) : CNOT.EndBlock :=
  (frame (chosen (roundLog r.1) (roundLog r.2.1) (roundLog r.2.2))).comp
    ((roundMap (f .last) r.2.2).comp
      ((roundMap (f .middle) r.2.1).comp (roundMap (f .first) r.1)))

/-- Evaluate the actual resident coupling, verifier reads and discarded-candidate
measurement six times before applying the frame determined by these same records. -/
theorem ec_physical (f : ECLabel) (r : ECRaw) (d : Ket) :
    let run (v : RoundLabel) (t : RoundRaw) (x : Ket) :=
      physicalHalf (v .phase) .phase t.2 (physicalHalf (v .bit) .bit t.1 x)
    ec f r d = frame (chosen (roundLog r.1) (roundLog r.2.1) (roundLog r.2.2))
      (run (f .last) r.2.2 (run (f .middle) r.2.1 (run (f .first) r.1 d))) := by
  simp only [ec, roundMap, LinearMap.comp_apply, half_physical]

noncomputable def ecAmp (f : ECLabel) (s : Sector) (r : ECRaw) : ℂ :=
  roundAmp (f .first) s r.1 * (roundAmp (f .middle) s r.2.1 * roundAmp (f .last) s r.2.2)

/-- Applies even when the incoming Pauli has full seven-wire support. -/
theorem ec_shift (f : ECLabel) (r : ECRaw) (v : Label) {d : Ket} (hd : d ∈ code.codeSpace) :
    ec f r (act (pauli v) d) = ecAmp f (labelSector v) r • act (residual v) d := by
  simp only [ec, LinearMap.comp_apply, round_shift _ _ _ hd, map_smul, smul_smul, mul_assoc]
  change ecAmp f (labelSector v) r • _ = _
  by_cases h : ecAmp f (labelSector v) r = 0
  · rw [h, zero_smul, zero_smul]
  · have ha : roundAmp (f .first) (labelSector v) r.1 ≠ 0 := fun ha => h (by simp [ecAmp, ha])
    have hb : roundAmp (f .middle) (labelSector v) r.2.1 ≠ 0 := fun hb => h (by simp [ecAmp, hb])
    rw [chosen, amp_sector ha, amp_sector hb, ite_eq_left rfl]
    apply congrArg (ecAmp f (labelSector v) r • ·)
    change act (representative (labelSector v))⁻¹ (act (pauli v) d) = _
    rw [← act_mul]
    congr 1
    simp [residual, labelSector, syndromeOf, pauli, xz]

theorem product_mass {A B : Type*} [Fintype A] [Fintype B] (p : A → ℂ) (q : B → ℂ)
    (hp : ∑ a, Complex.normSq (p a) = 1) (hq : ∑ b, Complex.normSq (q b) = 1) :
    ∑ v : A × B, Complex.normSq (p v.1 * q v.2) = 1 := by
  simp only [Fintype.sum_prod_type, Complex.normSq_mul, ← mul_sum, hq, mul_one, hp]

theorem round_mass (f : RoundLabel) (s : Sector) : ∑ r, Complex.normSq (roundAmp f s r) = 1 := by
  simpa only [roundAmp, mul_comm (halfAmp (f .phase) _ _)] using
    product_mass _ _ (half_mass (f .bit) s.1) (half_mass (f .phase) s.2)

theorem ec_mass (f : ECLabel) (s : Sector) : ∑ r, Complex.normSq (ecAmp f s r) = 1 := by
  exact @product_mass RoundRaw (RoundRaw × RoundRaw) roundFintype
    (instFintypeProd RoundRaw RoundRaw) (roundAmp (f .first) s)
    (fun p => roundAmp (f .middle) s p.1 * roundAmp (f .last) s p.2)
    (round_mass _ _) (@product_mass RoundRaw RoundRaw roundFintype roundFintype
      (roundAmp (f .middle) s) (roundAmp (f .last) s) (round_mass _ _) (round_mass _ _))

end Steane713.Syndrome.PauliHistory
