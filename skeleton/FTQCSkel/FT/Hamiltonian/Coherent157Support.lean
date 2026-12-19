/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157

/-!
# Lemma 15.7: the decoded records of a fault run are records of fault runs of `E`

The support half of the decoder of Gottesman's Lemma 15.7 for one level of the Steane
simulation `QHam.ftW E σ`: a configuration on which a fault run of the simulation with bad
locations in `Ω` does not vanish decodes to a record on which a fault run of `E` on `Ω` does not
vanish. The proof goes through Pauli faults: the amplitude of a fault run vanishes unless some
Pauli fault pattern on the fault path gives the record positive probability
(`QCoh.exists_recDist_pos_of_runC_ne_zero`), Lemma 14.5 for Pauli faults (`QHam.recDist_badW`)
moves the pattern to the bad locations, and a Pauli fault pattern is a fault run.

## Main statements

* `QHam.regRec_regRec`: the record of a record is the record.
* `QHam.exists_frames_of_recDist_pos`: a record of positive probability under Pauli faults on
  `Ω` is the record of a configuration on which a fault run on `Ω` does not vanish.
* `QHam.recDist_decP_pos`: Lemma 14.5 on the support of a fault run.
* `QHam.exists_stabFix_of_runC_ne_zero`, `QHam.regRec_decP_of_runC_ne_zero`: the consequences
  used by the decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312) and Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {Out : Type}

/-- The record of a record is the record. -/
theorem regRec_regRec (D : STower.Circuit Out) (s : D.L → Bool) :
    regRec D.prog (regRec D.prog s) = regRec D.prog s := by
  funext l
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
  rw [regRec_of_mem D.nodup _ hx, regRec_of_mem D.nodup _ hx, ← Bool.and_assoc, Bool.and_self]

-- SKEL unit=g15.lc_support size=M route=M l b = skraus (G l) (b + flip); runC = kcol
/-- **A Pauli fault pattern is a fault run**: a record of positive probability under Pauli
faults confined to `Ω` is the record of a configuration on which a fault run on `Ω` does not
vanish. -/
theorem exists_frames_of_recDist_pos (D : STower.Circuit Out) {Ω : Finset D.L}
    {G : D.L → Fault} (hG : ∀ l, l ∉ Ω → G l = 0) {r : D.L → Bool} (hr : 0 < D.recDist G r) :
    ∃ M ∈ Frames D Ω, ∃ q : Cfg D.L D.Q, regRec D.prog q.1 = r ∧ runC D.prog M q ≠ 0 := by
  sorry

/-- **Lemma 14.5 on the support of a fault run**: the decoded record of a configuration on which
a fault run of the simulation does not vanish has positive probability in `E` under some Pauli
faults confined to the bad locations. -/
theorem recDist_decP_pos (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Φ : Finset (ftW E σ).L}
    {M : (ftW E σ).L → Bool → Matrix ((ftW E σ).Q → F2) ((ftW E σ).Q → F2) ℂ}
    (hM : M ∈ Frames (ftW E σ) Φ) {p : Cfg (ftW E σ).L (ftW E σ).Q}
    (hp : runC (ftW E σ).prog M p ≠ 0) :
    ∃ G : E.L → Fault, (∀ l, l ∉ badW E σ Φ → G l = 0) ∧ 0 < E.recDist G (decP E σ p) := by
  obtain ⟨F, hF, h⟩ := exists_recDist_pos_of_runC_ne_zero (ftW E σ) hM hp
  obtain ⟨G, hG, hlaw⟩ := recDist_badW E σ hE hσ hF
  refine ⟨G, hG, ?_⟩
  rw [← hlaw (decP E σ p)]
  refine lt_of_lt_of_le h ?_
  refine le_trans ?_ (single_le_sum (fun ρ _ => ?_) (mem_univ (regRec (ftW E σ).prog p.1)))
  · exact le_of_eq (ite_eq_left rfl).symm
  · split_ifs
    · exact (ftW E σ).recDist_nonneg F ρ
    · exact le_rfl

/-- **The decoded record of a fault run is reached by the fixed vectors**: a configuration on
which a fault run with bad locations in `Ω` does not vanish decodes to the record of a
configuration on which a vector fixed by the stabilizers of `E` avoiding `Ω` does not vanish. -/
theorem exists_stabFix_of_runC_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {Φ : Finset (ftW E σ).L} (hΦ : badW E σ Φ ⊆ Ω)
    {M : (ftW E σ).L → Bool → Matrix ((ftW E σ).Q → F2) ((ftW E σ).Q → F2) ℂ}
    (hM : M ∈ Frames (ftW E σ) Φ) {p : Cfg (ftW E σ).L (ftW E σ).Q}
    (hp : runC (ftW E σ).prog M p ≠ 0) :
    ∃ η ∈ stabFix E Ω, ∃ q : Cfg E.L E.Q, regRec E.prog q.1 = decP E σ p ∧ η q ≠ 0 := by
  obtain ⟨G, hG, h⟩ := recDist_decP_pos E σ hE hσ hM hp
  obtain ⟨M', hM', q, hq, hne⟩ := exists_frames_of_recDist_pos E hG h
  exact ⟨runC E.prog M', runSpanC_le_stabFix E hΦ (Submodule.subset_span ⟨M', hM', rfl⟩), q,
    hq, hne⟩

/-- The decoded record of a configuration on which a fault run does not vanish is a record:
it vanishes at the locations that are not measurements. -/
theorem regRec_decP_of_runC_ne_zero (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Φ : Finset (ftW E σ).L}
    {M : (ftW E σ).L → Bool → Matrix ((ftW E σ).Q → F2) ((ftW E σ).Q → F2) ℂ}
    (hM : M ∈ Frames (ftW E σ) Φ) {p : Cfg (ftW E σ).L (ftW E σ).Q}
    (hp : runC (ftW E σ).prog M p ≠ 0) : regRec E.prog (decP E σ p) = decP E σ p := by
  obtain ⟨_, _, q, hq, _⟩ := exists_stabFix_of_runC_ne_zero E σ hE hσ (subset_refl _) hM hp
  rw [← hq, regRec_regRec]

end QHam
