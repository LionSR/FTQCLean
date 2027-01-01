/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.HistoryEC
import FTQCLean.FT.Threshold.Steane.WaitHistory.ProgramCongr

/-!
# One-level reduction for factories that preserve their candidate ket

Verifier frames may be arbitrarily large and may change which physical port
is used. The covariance proof applies whenever the candidate frame fixes the
known zero ket on both attempts. All external extraction, wait and gate faults
remain arbitrary. The witnesses use the original physical path.
-/

open Matrix Finset ExRecWiring Steane713.Syndrome Steane713.Syndrome.Wiring
open Steane713.Syndrome.Layout.ThreeRound Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.WaitHistory

namespace Steane713.Ancilla.FactoryHistory

def HalfHistory.FixesCandidates (h : HalfHistory) : Prop :=
  ∀ b, act (h.words b) zeroKet = zeroKet

def readCheck (h : HalfHistory) : Check := ⟨h.half,some h.extraction⟩

theorem read_check_run (h : HalfHistory) (fixed : h.FixesCandidates)
    (a : Axis) (r : HalfRaw) (x : Ket) : h.run a r x = (readCheck h).run a r x := by
  have same (b : Bool) : output (h.attempts b) ((halfRecord r).verifier b) =
      Extraction.prepared h.half r b := by
    rw [output_eq, show candidate (h.attempts b) = h.words b from rfl, fixed b, weight_eq]
    simp only [Extraction.prepared, HalfHistory.half, detectorFactory_eq, verifier, detector_word]
  change _ = Extraction.resident h.half h.extraction a r x
  simp only [HalfHistory.run, Extraction.resident, same]
  rfl

def readEC (h : Six) : EC := fun p a => readCheck (h p a)

theorem read_ec_eq (h : Six) (fixed : ∀ p a, (h p a).FixesCandidates) (r : ECRaw) (x : Ket) :
    nativeEC h r x = (readEC h).branch r x := by
  simp only [nativeEC, nativeRound, read_check_run _ (fixed _ _), readEC, EC.branch, Round.branch,
    LinearMap.comp_apply]

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

def LayoutHistory.readHistory (h : LayoutHistory E n) : WaitHistory.History E n :=
  ⟨h.gates, fun e => readEC (h.ec e)⟩

def LayoutHistory.FixesCandidates (h : LayoutHistory E n) := ∀ e p a, (h.ec e p a).FixesCandidates

theorem read_confined {h : LayoutHistory E n} {Φ : Finset (Wiring.Site E n)} (inside : h.path ⊆ Φ) :
    h.readHistory.DataConfined Φ := by
  constructor
  · intro i b j hj
    apply inside
    exact mem_filter.mpr ⟨mem_univ _, decide_eq_true ⟨b,hj⟩⟩
  · intro e p a k j hj
    apply inside
    simp only [LayoutHistory.path, mem_filter, mem_univ, true_and, waitSite, LayoutHistory.hit,
      decide_eq_true_eq, HalfHistory.charged, mem_union]
    exact Or.inl (Or.inr (mem_image.mpr ⟨(k,j),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩))
  · intro e p a t b j hj
    apply inside
    simp only [LayoutHistory.path, mem_filter, mem_univ, true_and, LayoutHistory.hit,
      decide_eq_true_eq, HalfHistory.charged, mem_union]
    exact Or.inr (mem_image.mpr ⟨(t,b,j),mem_filter.mpr ⟨mem_univ _,Or.inl hj⟩,rfl⟩)

variable {Ref Out : Type*} [Fintype Ref] [Fintype Out] [DecidableEq Out]
variable (s : Schedule E n) (l : Resident s) (decode : Registers → Out) (d : Input Ref)

omit [Fintype Out] in
theorem fixed_output {h : LayoutHistory E n} {Φ : Finset (Wiring.Site E n)}
    (fixed : h.FixesCandidates) (inside : h.path ⊆ Φ) :
    distribution (assembly s l h.compile) decode d =
      logicalOut decode d (coarse s l (normals s l Φ h.readHistory)) := by
  refine (distribution_congr s l (a := h.compile) (b := h.readHistory)
    rfl (fun e r => ?_) decode d).trans
    (output_eq_data s l decode d (read_confined inside))
  apply LinearMap.ext
  intro x
  exact (ec_eq (h.ec e) r x).symm.trans (read_ec_eq (h.ec e) (fixed e) r x)

/-- This realization executes the same fixed-record EC as the native twelve
factory circuits by `read_ec_eq`. A history with two rejected factories is
allowed. The noise process may additionally declare silent fault addresses. -/
noncomputable def fixedModel : NoisyCircuit (Wiring.Site E n) Out where
  Real Φ := {h : LayoutHistory E n // h.FixesCandidates ∧ h.path ⊆ Φ}
  out r := distribution (assembly s l r.val.compile) decode d
  ideal := logicalOut decode d (coarse s l 1)
  isProbDist_out r := by
    rw [fixed_output s l decode d r.property.1 r.property.2]
    exact logical_prob ..
  isProbDist_ideal := logical_prob ..
  out_empty r := by
    have good (i : Fin n) : i ∉ bad s.wire (∅ : Finset (Wiring.Site E n)) := by
      intro hi
      simpa using (flag_rule s.wire _ i).mp hi
    have clean : normals s l ∅ r.val.readHistory = 1 :=
      funext fun i => funext (good_normal s l r.val.readHistory (good i))
    rw [fixed_output s l decode d r.property.1 r.property.2, clean]

noncomputable def fixedReduction :
    LevelReduction (fixedModel s l decode d) (logicalModel s l decode d) where
  bad := bad s.wire
  malignant := (WaitHistory.reduction s l decode d).malignant
  sim := by
    intro Φ r
    exact ⟨⟨normals s l Φ r.val.readHistory, fun _ hi => good_normal s l _ hi⟩,
      (fixed_output s l decode d r.property.1 r.property.2).symm⟩
  exists_disjoint_witness := (WaitHistory.reduction s l decode d).exists_disjoint_witness

theorem fixed_one_level {I : Type*} [Fintype I] (ν : AdvNoise (fixedModel s l decode d) I)
    {q : ℝ} (rates : ∀ a, ν.rate a ≤ q) :
    let R := fixedReduction s l decode d
    (R.reduce ν).w = ν.w ∧ (∀ i, (R.reduce ν).path i = bad s.wire (ν.path i)) ∧
      (R.reduce ν).out = ν.out ∧ ∀ i, (R.reduce ν).rate i ≤ (s.ports i).pairs * q ^ 2 := by
  let R := fixedReduction s l decode d
  refine ⟨rfl, fun _ => rfl, R.reduce_out ν, fun i => ?_⟩
  calc (R.reduce ν).rate i ≤ R.enumerator i q := R.rate_le_enumerator ν.rate_nonneg rates i
    _ = _ := pair_enumerator s l decode d i q

end Steane713.Ancilla.FactoryHistory
