/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157

/-!
# Lemma 15.7: the decoded records of a fault run are records of fault runs of `E`

The support half of the decoder of Gottesman's Lemma 15.7 for one level of the Steane
simulation `QHam.ftW E σ`: a configuration on which a fault run of the simulation with bad
locations in `Ω` does not vanish decodes to a record on which a fault run of `E` on `Ω` does not
vanish. The proof goes through Pauli faults: the amplitude of a fault run vanishes unless some
Pauli fault pattern on the fault path gives the record positive probability
(`QCoh.exists_recDist_pos_of_runC_ne_zero`), Lemma 14.5 for Pauli faults (`QHam.recDist_badW`)
moves the pattern to the bad locations, and a Pauli fault pattern is a fault run.

## Main definitions

* `QHam.pauliFaultM`: the location operators of a Pauli fault pattern.

## Main statements

* `QHam.regRec_regRec`: the record of a record is the record.
* `QHam.runC_pauliFaultM_apply`: the run of a Pauli fault pattern is its Kraus column.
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

/-- **The location operators of a Pauli fault pattern** `G`: at every location, the Kraus
operator with the Pauli fault `G l`, whose outcome is the record bit minus the record flip of
the fault. -/
noncomputable def pauliFaultM (D : STower.Circuit Out) (G : D.L → Fault) :
    D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun l b => skraus (D.basis l) (D.had l) (D.ph l) (D.dg l) (opOf D l) (G l)
    (b + flipOf (D.basis l) (G l))

/-- **The run of a Pauli fault pattern is its Kraus column**: after the prefix `P`, the fault
run of `pauliFaultM D G` has the amplitude `K_{G, m} |0…0⟩` at the register `s` (clear outside
`P`), where the branch `m` is the register plus the record flips of the faults. -/
theorem runC_pauliFaultM_apply (D : STower.Circuit Out) (G : D.L → Fault) :
    ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      ∀ p : Cfg D.L D.Q, runC P (pauliFaultM D G) p =
        if ∀ l, l ∉ P.map Prod.fst → p.1 l = false then
          kcol D.basis D.had D.ph D.dg G P (p.1 + fun l => flipOf (D.basis l) (G l)) p.2
        else 0 := by
  set fl : D.L → Bool := fun l => flipOf (D.basis l) (G l)
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ _ p
    obtain ⟨s, u⟩ := p
    simp only [runC, runF, List.foldl_nil, cfg0, List.map_nil, List.not_mem_nil, not_false_eq_true,
      forall_const, kcol, skprod, Matrix.one_apply]
    by_cases hs : s = 0
    · subst hs
      by_cases hu : u = 0
      · simp [hu]
      · simp [hu]
    · have : ¬ ∀ l, s l = false := fun h => hs (funext h)
      simp [hs, this]
  | append_singleton P x ih =>
    intro hnd hsub p
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have hxp : x ∈ D.prog := hsub x (List.mem_append_right _ (List.mem_singleton_self _))
    have ih' := ih hnd' fun y hy => hsub y (List.mem_append_left _ hy)
    have hMx : pauliFaultM D G x.1 = fun b => skraus (D.basis x.1) (D.had x.1) (D.ph x.1)
        (D.dg x.1) x.2 (G x.1) (b + fl x.1) := by
      funext b
      simp only [pauliFaultM, opOf_eq' D hxp, fl]
    obtain ⟨s, u⟩ := p
    rw [runC_snoc, slotC, hMx]
    simp only [ih']
    have hcond : (∀ l, l ∉ P.map Prod.fst → Function.update s x.1 false l = false) ↔
        ∀ l, l ∉ (P ++ [x]).map Prod.fst → s l = false := by
      constructor
      · intro h l hl
        have hne : l ≠ x.1 := fun e => hl (by simp [e])
        have := h l (fun h' => hl (by simp [h']))
        rwa [Function.update_of_ne hne] at this
      · intro h l hl
        by_cases e : l = x.1
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact h l (by simp [hl, e])
    by_cases hc : ∀ l, l ∉ (P ++ [x]).map Prod.fst → s l = false
    · rw [ite_eq_left hc]
      simp only [ite_eq_left (hcond.mpr hc)]
      have hk := kcol_snoc D.basis D.had D.ph D.dg G x hx (s + fl) (G x.1) ((s + fl) x.1)
      rw [Function.update_eq_self, Function.update_eq_self] at hk
      have hk' : kcol D.basis D.had D.ph D.dg G P (Function.update s x.1 false + fl) =
          kcol D.basis D.had D.ph D.dg G P (s + fl) := by
        funext v
        refine congrFun (congrFun (foldl_congr_mem (fun y hy M => ?_)
          (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ)) v) 0
        rw [Pi.add_apply, Pi.add_apply, Function.update_of_ne (ne_of_not_mem_fst hx hy)]
      rw [hk, hk']
      rfl
    · rw [ite_eq_right hc]
      have hc' : ¬ ∀ l, l ∉ P.map Prod.fst → Function.update s x.1 false l = false :=
        fun h => hc (hcond.mp h)
      simp only [ite_eq_right hc', mul_zero, sum_const_zero]

/-- **A Pauli fault pattern is a fault run**: a record of positive probability under Pauli
faults confined to `Ω` is the record of a configuration on which a fault run on `Ω` does not
vanish. -/
theorem exists_frames_of_recDist_pos (D : STower.Circuit Out) {Ω : Finset D.L}
    {G : D.L → Fault} (hG : ∀ l, l ∉ Ω → G l = 0) {r : D.L → Bool} (hr : 0 < D.recDist G r) :
    ∃ M ∈ Frames D Ω, ∃ q : Cfg D.L D.Q, regRec D.prog q.1 = r ∧ runC D.prog M q ≠ 0 := by
  set fl : D.L → Bool := fun l => flipOf (D.basis l) (G l)
  obtain ⟨m, hm, hpos⟩ : ∃ m, D.qrecord G m = r ∧ 0 < D.branchProb G m := by
    by_contra hcon
    push Not at hcon
    refine (not_le.mpr hr) (sum_nonpos fun m _ => ?_)
    split_ifs with h
    · exact hcon m h
    · exact le_rfl
  obtain ⟨u, hu⟩ : ∃ u, D.krausOf G m u 0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [STower.Circuit.branchProb, hcon] at hpos
  refine ⟨pauliFaultM D G, fun x hx => ⟨fun hxΩ => ?_, fun _ b => ?_⟩, (m + fl, u), ?_, ?_⟩
  · funext b
    simp only [pauliFaultM, idealK, opOf_eq' D hx, hG x.1 hxΩ, CSSTower.flipOf_zero, Bool.add_false]
  · simp only [pauliFaultM, opOf_eq' D hx]
    exact QCoh.isLocalMat_skraus_fault _ _ _ _ _ _ _
  · rw [← hm]
    rfl
  · rw [runC_pauliFaultM_apply D G D.prog D.nodup (fun _ h => h),
      ite_eq_left fun l hl => absurd (D.complete l) hl]
    have e : m + fl + fl = m := funext fun l => by
      change m l + fl l + fl l = m l
      cases m l <;> cases fl l <;> rfl
    rw [e]
    exact hu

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
