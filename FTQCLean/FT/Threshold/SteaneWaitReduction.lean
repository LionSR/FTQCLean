/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneExtractionReadout
import FTQCLean.FT.Threshold.SteaneWaitEndpoints
import FTQCLean.FT.Threshold.SteaneWaitProgram
import FTQCLean.FT.Threshold.SteaneWaitInvariant

/-!
# One-level reduction with physical extraction and data-wait Pauli faults

A history fixes arbitrary jointly correlated Pauli labels on the transversal
gates, verifier detectors, data waits, both candidate lanes and the enabled
extraction CNOTs. The physical and logical laws agree after correcting and
reading the final data. Both factors of a joint extraction fault use its
original address when assigning flags and disjoint physical pairs.
-/

open Finset ExRecWiring Steane713.Ancilla Steane713.Syndrome.Wiring
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

variable {E Ref Out : Type*} [DecidableEq E] {n : ℕ} [Fintype Ref]
variable [DecidableEq Out]
variable (s : Schedule E n) (l : Resident s) (decode : Registers → Out) (d : Input Ref)

theorem safe_prefix_cover [Finite E] (Φ : Finset (Wiring.Site E n)) {h : History E n}
    (c : ColumnCover s Φ h) (k : ℕ) (hk : k ≤ n) :
    SafeOn s l Φ c.edge k (frames (assembly s l h) (ownsOutput s l Φ) k hk) := by
  induction k with
  | zero => exact safe_zero_on ..
  | succ k ih => exact safe_step_cover s l h Φ (i := ⟨k,hk⟩) c (ih (Nat.le_of_succ_le hk))

theorem safe_prefix_data [Finite E] (Φ : Finset (Wiring.Site E n)) {h : History E n}
    (conf : h.DataConfined Φ) (k : ℕ) (hk : k ≤ n) :
    Safe s l h Φ k (frames (assembly s l h) (ownsOutput s l Φ) k hk) := by
  induction k with
  | zero => exact safe_zero ..
  | succ k ih => exact safe_step_data s l h Φ (i := ⟨k,hk⟩) (ih (Nat.le_of_succ_le hk)) conf

theorem safe_prefix [Finite E] (Φ : Finset (Wiring.Site E n)) {h : History E n}
    (conf : h.Confined Φ) (k : ℕ) (hk : k ≤ n) :
    Safe s l h Φ k (frames (assembly s l h) (ownsOutput s l Φ) k hk) :=
  safe_prefix_data s l Φ conf.data k hk

def normals (Φ : Finset (Wiring.Site E n)) (h : History E n) :=
  noiseAt (assembly s l h) (ownsOutput s l Φ)

theorem good_normal {Φ : Finset (Wiring.Site E n)} (h : History E n) {i : Fin n}
    (good : i ∉ bad s.wire Φ) (b : Bool) : normals s l Φ h i b = 1 := by
  simp [normals, noiseAt, Vertex.noise, Vertex.take, good_owns s l Φ good, normal]

theorem output_eq_cover [Finite E] {Φ : Finset (Wiring.Site E n)} {h : History E n}
    (c : ColumnCover s Φ h) : distribution (assembly s l h) decode d =
      logicalOut decode d (coarse s l (normals s l Φ h)) := by
  rw [distribution_eq _ (ownsOutput s l Φ) decode d
    (safe_final_on s l Φ (safe_prefix_cover s l Φ c n le_rfl))]
  apply congrArg (logicalOut decode d)
  unfold coarse
  apply congrArg (fun f => (List.finRange n).map f)
  funext i
  cases hg : s.ports i <;>
    simp [coarseAt, assembly, whichGate, coarseGate, hg, Gate.logical, normals]

theorem output_eq_data [Finite E] {Φ : Finset (Wiring.Site E n)} {h : History E n}
    (conf : h.DataConfined Φ) : distribution (assembly s l h) decode d =
      logicalOut decode d (coarse s l (normals s l Φ h)) := by
  let _ := Fintype.ofFinite E
  exact output_eq_cover s l decode d (conf.cover s Φ)

theorem output_eq [Finite E] {Φ : Finset (Wiring.Site E n)} {h : History E n}
    (conf : h.Confined Φ) : distribution (assembly s l h) decode d =
      logicalOut decode d (coarse s l (normals s l Φ h)) := output_eq_data s l decode d conf.data

variable [Fintype E] [Fintype Out]

noncomputable def physicalModel : NoisyCircuit (Wiring.Site E n) Out where
  Real Φ := {h : History E n // h.Confined Φ}
  out r := distribution (assembly s l r.val) decode d
  ideal := logicalOut decode d (coarse s l 1)
  isProbDist_out r := by rw [output_eq s l decode d r.property]; exact logical_prob ..
  isProbDist_ideal := logical_prob ..
  out_empty r := by
    have good (i : Fin n) : i ∉ bad s.wire (∅ : Finset (Wiring.Site E n)) := by
      intro hi
      simpa using (flag_rule s.wire _ i).mp hi
    have clean : normals s l ∅ r.val = 1 := funext fun i => funext (good_normal s l r.val (good i))
    rw [output_eq s l decode d r.property, clean]

noncomputable def reduction :
    LevelReduction (physicalModel s l decode d) (logicalModel s l decode d) where
  bad := bad s.wire
  malignant i := (region (EC := Layout.ThreeRound.Address) (Gate := Wire)
    s.wire ∅ i).powersetCard 2
  sim := by
    intro Φ r
    exact ⟨⟨normals s l Φ r.val, fun _ hi => good_normal s l r.val hi⟩,
      (output_eq s l decode d r.property).symm⟩
  exists_disjoint_witness Φ := disjoint_witness s.wire Φ Subset.rfl (empty_subset _)

theorem pair_enumerator (i : Fin n) (q : ℝ) :
    (reduction s l decode d).enumerator i q = (s.ports i).pairs * q ^ 2 := by
  let R := reduction s l decode d
  rw [R.enumerator_eq_card_mul (t := 1) (fun _ h => (mem_powersetCard.mp h).2)]
  change (((region (EC := Layout.ThreeRound.Address) (Gate := Wire) s.wire ∅ i).powersetCard
    2).card : ℝ) * q ^ 2 = _
  rw [card_powersetCard, s.full_pairs]

theorem reduce_history {I : Type*} [Fintype I]
    (ν : AdvNoise (physicalModel s l decode d) I) {q : ℝ} (rates : ∀ a, ν.rate a ≤ q) :
    let R := reduction s l decode d
    (R.reduce ν).w = ν.w ∧ (∀ i, (R.reduce ν).path i = bad s.wire (ν.path i)) ∧
      (R.reduce ν).out = ν.out ∧ ∀ i, (R.reduce ν).rate i ≤ (s.ports i).pairs * q ^ 2 := by
  let R := reduction s l decode d
  refine ⟨rfl, fun _ => rfl, R.reduce_out ν, fun i => ?_⟩
  calc (R.reduce ν).rate i ≤ R.enumerator i q := R.rate_le_enumerator ν.rate_nonneg rates i
    _ = _ := pair_enumerator s l decode d i q

theorem one_level (I : Type*) [Fintype I] (q : ℝ) :
    LevelReduces I (physicalModel s l decode d) (logicalModel s l decode d)
      q (138020805 * q ^ 2) := by
  intro ν rates
  let R := reduction s l decode d
  have h := reduce_history s l decode d ν rates
  refine ⟨R.reduce ν, h.2.2.1, fun i => (h.2.2.2 i).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
  cases s.ports i <;> norm_num [Ports.pairs]

end Steane713.Syndrome.WaitHistory
