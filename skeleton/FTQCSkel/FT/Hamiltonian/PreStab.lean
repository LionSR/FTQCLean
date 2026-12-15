/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WaitStab
import FTQCLean.FT.Tower.CoherentCliffordLiftPieces
import FTQCSkel.FT.Hamiltonian.PreRecord

/-!
# Spacetime stabilizers of a circuit with its prewaits

Lemma 15.7 is proved in the library through spacetime stabilizers avoiding the fault paths
(`QCoh.Stab`) and their binary symplectic shadows (`QCoh.SPath`). This file carries them from a
scheduled circuit `D` whose locations act on prepared qubits to the circuit with its prewaits
`QHam.pfill D σ T`: a stabilizer of `D` avoiding a set `Ψ` of locations gives a stabilizer of
`QHam.pfill D σ T` avoiding every set of locations whose locations of `D` lie in `Ψ`, whatever
prewaits it contains, with the same register of the cells of `D`.

A stabilizer of `D` fixes the initial state `|0…0⟩`, so it has no `X` part at time `0`, but its
`Z` part may act on a qubit before the preparation of the qubit, where an avoided prewait would
require it to vanish. On a qubit that is not prepared initially the locations before the
preparation are plain waits, which carry `Z` unchanged, and the preparation absorbs it: removing
it changes only the flip of the record of the preparation (`QHam.spath_clear_of_nodup`), which
the register of the records does not read (`QHam.regRec_congr_meas`).

## Main statements

* `QHam.regRec_congr_meas`: the register reads only the cells of the measurements.
* `QHam.spath_clear_of_nodup`, `QHam.spath_clear`: the `Z` part on the qubits not prepared
  initially can be removed.
* `QHam.spath_pfill`, `QHam.stab_pfill`: paths and spacetime stabilizers of the circuit with its
  prewaits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), for the locations of Definition 15.2 (p. 308) before the preparations.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

section Clear

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

omit [DecidableEq Q] in
/-- **The register reads only the cells of the measurements.** -/
theorem regRec_congr_meas (P : List (L × Op Q)) {s s' : L → Bool}
    (h : ∀ y ∈ P, (∃ q, y.2 = Op.meas q) → s y.1 = s' y.1) : regRec P s = regRec P s' := by
  unfold regRec
  refine List.foldl_ext _ _ _ fun r y hy => ?_
  obtain ⟨l, op⟩ := y
  cases op with
  | meas q => simp only [qupd, h _ hy ⟨q, rfl⟩]
  | _ => rfl

/-- A location acting on qubits of `S` takes the same step on the bits with the `Z` part cut to
`S`. -/
theorem sstep_indicator {β h p : Bool} {op : Op Q} {S : Set Q} {w w₁ : (Q → F2) × (Q → F2)}
    {a : Bool} (hsub : ∀ j ∈ opSupp op, j ∈ S) (hs : SStep β h p op w w₁ a) :
    SStep β h p op (w.1, S.indicator w.2) (w₁.1, S.indicator w₁.2) a := by
  classical
  refine QHam.sstep_local hs (fun j hj => ⟨rfl, Set.indicator_of_mem (hsub j hj) _⟩)
    (fun j hj => ?_) (fun j hj => ⟨rfl, Set.indicator_of_mem (hsub j hj) _⟩)
  obtain ⟨e1, e2⟩ := sstep_frame hs j hj
  exact ⟨e1, by simp only [Set.indicator_apply, e2]⟩

/-- **One location with the `Z` part cut to the prepared qubits**: if the location acts on
qubits of `S` where it needs a prepared qubit, and the bits have no `X` part outside `S`, then a
step of the location is matched by a step from the bits with the `Z` part cut to `S` to the next
bits with the `Z` part cut to the qubits prepared after it, with the same flip unless the
location is a preparation; the next bits have no `X` part outside the qubits prepared after
it. -/
theorem lstep_clear {β h p : L → Bool} {A : Finset L} {F : L → Bool} {y : L × Op Q} {S : Set Q}
    {w w₁ : (Q → F2) × (Q → F2)} (hN : ∀ q, Needs (fun l => h l || p l) y q → q ∈ S)
    (hS : ∀ q ∉ S, w.1 q = 0) (hy : LStep β h p A F y w w₁) :
    ∃ a : Bool, ((∀ q, y.2 ≠ Op.prep q) → a = F y.1) ∧
      (∀ G : L → Bool, G y.1 = a → LStep β h p A G y (w.1, S.indicator w.2)
        (w₁.1, (prepSet S y).indicator w₁.2)) ∧ ∀ q ∉ prepSet S y, w₁.1 q = 0 := by
  classical
  obtain ⟨l, op⟩ := y
  by_cases hl : l ∈ A
  · simp only [LStep, hl, ↓reduceIte] at hy
    obtain ⟨hF, hz, rfl⟩ := hy
    refine ⟨false, fun _ => hF.symm, fun G hG => ?_,
      fun q hq => hS q fun h' => hq (subset_prepSet S _ h')⟩
    simp only [LStep, hl, ↓reduceIte]
    refine ⟨hG, fun q hq => ⟨(hz q hq).1, ?_⟩, ?_⟩
    · exact Set.indicator_apply_eq_zero.mpr fun _ => (hz q hq).2
    · cases op with
      | prep q =>
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j = q
        · subst hj
          have h0 : w₁.2 j = 0 := (hz j (by simp [opSupp])).2
          dsimp only
          rw [Set.indicator_apply_eq_zero.mpr fun _ => h0,
            Set.indicator_apply_eq_zero.mpr fun _ => h0]
        · simp [prepSet, Set.indicator_apply, hj]
      | _ => rfl
  simp only [LStep, hl, ↓reduceIte] at hy ⊢
  by_cases hsub : (∀ j ∈ opSupp op, j ∈ S) ∧ ∀ q, op ≠ Op.prep q
  · have e : prepSet S (l, op) = S := by
      cases op with
      | prep q => exact absurd rfl (hsub.2 q)
      | _ => rfl
    refine ⟨F l, fun _ => rfl, fun G hG => ?_, fun j hj => ?_⟩
    · rw [hG, e]
      exact sstep_indicator hsub.1 hy
    · rw [e] at hj
      rw [(sstep_frame hy j fun h' => hj (hsub.1 j h')).1]
      exact hS j hj
  cases op with
  | prep q =>
    obtain ⟨-, hoff, hq⟩ := hy
    refine ⟨boolOf (if β l then S.indicator w.2 q else w.1 q), fun h' => absurd rfl (h' q),
      fun G hG => ?_, fun j hj => ?_⟩
    · rw [hG]
      refine ⟨rfl, fun j hj => ⟨(hoff j hj).1, ?_⟩, ?_⟩
      · simp [prepSet, Set.indicator_apply, hj, (hoff j hj).2]
      · simp only [prepSet, Set.indicator_of_mem (Set.mem_insert q S)]
        exact hq
    · simp only [prepSet, Set.mem_insert_iff, not_or] at hj
      rw [(hoff j hj.1).1]
      exact hS j hj.2
  | cnot c t hct =>
    refine absurd ⟨fun j hj => ?_, fun _ h' => nomatch h'⟩ hsub
    have hj' : j = c ∨ j = t := by simpa [opSupp] using hj
    exact hN j hj'
  | meas q =>
    refine absurd ⟨fun j hj => ?_, fun _ h' => nomatch h'⟩ hsub
    exact hN j (show j = q by simpa [opSupp] using hj)
  | wait q =>
    by_cases hg : (h l || p l) = true
    · refine absurd ⟨fun j hj => ?_, fun _ h' => nomatch h'⟩ hsub
      exact hN j ⟨hg, by simpa [opSupp] using hj⟩
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hg
      obtain ⟨hF, hw⟩ := hy
      simp only [hg.1, hg.2, Bool.false_eq_true, ↓reduceIte] at hw
      subst hw
      refine ⟨F l, fun _ => rfl, fun G hG => ⟨hG.trans hF, ?_⟩, fun j hj => hS j hj⟩
      simp [hg.1, hg.2, prepSet]

/-- The induction behind `QHam.spath_clear_of_nodup`, from bits with no `X` part outside the
qubits `S` prepared so far. -/
theorem spath_clear_aux {β h p : L → Bool} {A : Finset L} :
    ∀ (P : List (L × Op Q)) (S : Set Q) (w w' : (Q → F2) × (Q → F2)) (F : L → Bool),
      (P.map Prod.fst).Nodup → PrepFirstH (fun l => h l || p l) S P → (∀ q ∉ S, w.1 q = 0) →
      SPath β h p A P w w' F →
      ∃ (w'' : (Q → F2) × (Q → F2)) (F' : L → Bool),
        SPath β h p A P (w.1, S.indicator w.2) w'' F' ∧
        ∀ y ∈ P, (∀ q, y.2 ≠ Op.prep q) → F' y.1 = F y.1
  | [], _, _, _, F, _, _, _, _ => ⟨_, F, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | y :: P, S, w, w', F, hnd, hP, hS, hs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [prepFirstH_cons_iff] at hP
    rw [spath_cons_iff] at hs
    obtain ⟨w₁, hy, hr⟩ := hs
    obtain ⟨a, ha, hst, hS'⟩ := lstep_clear hP.1 hS hy
    obtain ⟨w'', F₀, hr', hF₀⟩ := spath_clear_aux P (prepSet S y) w₁ w' F hnd.2 hP.2 hS' hr
    have hne : ∀ z ∈ P, z.1 ≠ y.1 := fun z hz e => hnd.1 (e ▸ List.mem_map_of_mem hz)
    refine ⟨w'', Function.update F₀ y.1 a, spath_cons_iff.mpr ⟨_, hst _ (Function.update_self ..),
      spath_congr β h p A P _ _ F₀ _ hr' fun z hz => (Function.update_of_ne (hne z hz) _ _).symm⟩,
      fun z hz hzp => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [Function.update_self]
      exact ha hzp
    · rw [Function.update_of_ne (hne z hz)]
      exact hF₀ z hz hzp

/-- **The `Z` part on the qubits that are not prepared initially can be removed**, along a
program whose locations have distinct labels: if the Hadamard and phase gates, the `CNOT`s and
the measurements act on qubits prepared initially (in `S`) or by an earlier location, a path
from `(0, z)` gives a path from `(0, z)` cut to `S`, with the same flips at every location that
is not a preparation. -/
theorem spath_clear_of_nodup {β h p : L → Bool} {A : Finset L} {S : Set Q}
    {P : List (L × Op Q)} (hnd : (P.map Prod.fst).Nodup)
    (hP : PrepFirstH (fun l => h l || p l) S P) {z : Q → F2} {w' : (Q → F2) × (Q → F2)}
    {F : L → Bool} (hs : SPath β h p A P (0, z) w' F) :
    ∃ (w'' : (Q → F2) × (Q → F2)) (F' : L → Bool), SPath β h p A P (0, S.indicator z) w'' F' ∧
      ∀ y ∈ P, (∀ q, y.2 ≠ Op.prep q) → F' y.1 = F y.1 :=
  spath_clear_aux P S (0, z) w' F hnd hP (fun _ _ => rfl) hs

-- SKEL unit=g15.ap_stab size=M route=induction on P; plain waits carry Z, sstep_local at the prep
/-- **The `Z` part on the qubits that are not prepared initially can be removed**: if the
Hadamard and phase gates, the `CNOT`s and the measurements act on qubits prepared initially (in
`S`) or by an earlier location, a path from `(0, z)` gives a path from `(0, z)` cut to `S`, with
the same flips at every location that is not a preparation. On a qubit outside `S` the
locations before its preparation are plain waits, and the preparation absorbs the `Z` part,
changing only the flip of its own record. -/
theorem spath_clear {β h p : L → Bool} {A : Finset L} {S : Set Q} {P : List (L × Op Q)}
    (hP : PrepFirstH (fun l => h l || p l) S P) {z : Q → F2} {w' : (Q → F2) × (Q → F2)}
    {F : L → Bool} (hs : SPath β h p A P (0, z) w' F) :
    ∃ (w'' : (Q → F2) × (Q → F2)) (F' : L → Bool), SPath β h p A P (0, S.indicator z) w'' F' ∧
      ∀ y ∈ P, (∀ q, y.2 ≠ Op.prep q) → F' y.1 = F y.1 := by
  sorry

end Clear

variable {Out : Type}

/-- **Binary symplectic paths of the circuit with its prewaits**: a path of `D` from `(0, 0)`
avoiding `Ψ` is, with no flip at the prewaits, a path of the circuit with its prewaits avoiding
every set of locations whose locations of `D` lie in `Ψ`. -/
theorem spath_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {Ψ : Finset D.L} {w' : (D.Q → F2) × (D.Q → F2)} {Fl : D.L → Bool}
    (h : SPath D.basis D.had D.ph Ψ D.prog (0, 0) w' Fl) (A : Finset (pfill D σ T).L)
    (hA : A.toLeft ⊆ Ψ) :
    SPath (pfill D σ T).basis (pfill D σ T).had (pfill D σ T).ph A (pfill D σ T).prog (0, 0) w'
      (Sum.elim Fl fun _ => false) := by
  have e : pall D.prog σ T = ((List.range (wsteps σ)).flatMap fun j =>
      (univ : Finset (PCell D.prog σ T)).toList.filter fun c => (c.val.1 : ℕ) = j).map
        fun c => (Sum.inr c, Op.wait c.val.2) := by
    rw [pall, List.map_flatMap]
    rfl
  have hw : SPath (pfill D σ T).basis (pfill D σ T).had (pfill D σ T).ph A (pall D.prog σ T)
      (0, 0) (0, 0) (Sum.elim Fl fun _ => false) := by
    rw [e]
    exact spath_waits _ D.had D.ph Fl (fun c : PCell D.prog σ T => c.val.2) _ (0, 0)
      fun _ _ _ => ⟨rfl, rfl⟩
  have hi := spath_map_inl (A := A) (fun _ => false) (fun _ => false) (fun _ => false)
    (fun _ => false) D.prog (0, 0) w' (fun y _ hy => hA (Finset.mem_toLeft.mpr hy)) h
  have hperm : (pall D.prog σ T ++ pinl D.prog).Perm (pprog D.prog σ T) := by
    rw [pprog_eq_sortP]
    exact (sortP_perm _ fun y _ => ptime_lt _ _ _ y.1).symm
  exact spath_perm (ptime D.prog σ T) (pprog D.prog σ T) _ (0, 0) w' hperm
    (isSched_pall_append hσ T) (isSched_pprog hσ T) (spath_append _ _ _ _ _ _ _ _ _ _ hw hi)

/-- **Spacetime stabilizers of the circuit with its prewaits**: if the locations of `D` act on
prepared qubits, a spacetime stabilizer of `D` avoiding `Ψ` gives a spacetime stabilizer of the
circuit with its prewaits avoiding every set `A` of locations whose locations of `D` lie in
`Ψ`, with the same register of the cells of `D`. The prewaits of `A` are arbitrary: a fault
before the preparation of a qubit is never bad. -/
theorem stab_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) (hD : PrepFirstH D.gates ∅ D.prog) {Ψ : Finset D.L}
    {V : PFrame D.L D.Q} (hV : Stab D Ψ V) (A : Finset (pfill D σ T).L) (hA : A.toLeft ⊆ Ψ) :
    ∃ V' : PFrame (pfill D σ T).L (pfill D σ T).Q, Stab (pfill D σ T) A V' ∧
      ∀ l : D.L, regRec (pfill D σ T).prog V'.flip (Sum.inl l) = regRec D.prog V.flip l := by
  obtain ⟨U, h0, hu, hch⟩ := hV
  have hs := spath_of_achain D D.nodup hch
  rw [pauli_x_eq_zero_of_act hu h0] at hs
  obtain ⟨w'', F', hs', hF'⟩ := spath_clear_of_nodup D.nodup hD hs
  rw [Set.indicator_empty] at hs'
  obtain ⟨V', hV', -, -, hfl⟩ := exists_achain_of_spath (pfill D σ T) (pfill D σ T).prog
    PFrame.idF _ _ (pfill D σ T).nodup (fun _ _ => ⟨rfl, rfl⟩) (spath_pfill D σ T hσ hs' A hA)
  refine ⟨V', ⟨PFrame.idF, idF_act _, fun _ _ => by simp [PFrame.idF], hV'⟩, fun l => ?_⟩
  rw [regRec_pfill]
  refine congrFun (regRec_congr_meas D.prog fun y hy ⟨q, hq⟩ => ?_) l
  rw [hfl (Sum.inl y.1, y.2) (mem_pprog.mpr (Or.inl ⟨y, hy, rfl⟩))]
  exact hF' y hy fun q' h' => nomatch hq.symm.trans h'

end QHam
