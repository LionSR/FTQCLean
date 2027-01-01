/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Universal.RegAmp
import FTQCLean.FT.Hamiltonian.Universal.Track

/-!
# The decoded record in the reference circuit

Let `E` be a circuit with a register `ι`, and `G` its reference circuit (`QHam.refC`). At the
configurations of the simulation of `G` whose record vanishes on the prefix, the record decoded
for `G` is, at the locations of `E`, the record decoded for `E` (`QHam.decR_inr`), and the decoded
values of the copies are the values of their codewords (`QHam.decQ_copy`).

## Main statements

* `QHam.regRec_append_mapP`: the record of a program at the end of another.
* `QHam.decR_inr`, `QHam.trkEnd_copy`, `QHam.decQ_copy`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.2 and Lemma 15.7 (p. 312).
-/

open Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MInj
  DistillTower

variable {Out : Type}

/-! ### Records of a program at the end of another -/

/-- The record read from a register, at one location. -/
theorem regRec_eq_true_iff {L Q : Type} [DecidableEq L] {P : List (L × Op Q)} {w : L → Bool}
    {s : L} : regRec P w s = true ↔ (∃ y ∈ P, y.1 = s ∧ ∃ q, y.2 = Op.meas q) ∧ w s = true :=
  ⟨regRec_eq_true, fun ⟨h, hw⟩ => (foldl_qupd_of_exists w s P 0 h).trans hw⟩

/-- **The record of a program at the end of another.** -/
theorem regRec_append_mapP {L Q L' Q' : Type} [DecidableEq L] [DecidableEq L'] {eL : L → L'}
    {e : Q → Q'} (hL : Function.Injective eL) (he : Function.Injective e) (Pre : List (L' × Op Q'))
    (P : List (L × Op Q)) (hoff : ∀ l, eL l ∉ Pre.map Prod.fst) (s : L' → Bool) (l : L) :
    regRec (Pre ++ mapP eL e he P) s (eL l) = regRec P (fun l => s (eL l)) l := by
  rw [Bool.eq_iff_iff, regRec_eq_true_iff, regRec_eq_true_iff]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, hy, hyl, q, hq⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact absurd (List.mem_map.mpr ⟨y, hy, hyl⟩) (hoff l)
    · obtain ⟨x, hx, rfl⟩ := (mem_mapP he).mp hy
      refine ⟨x, hx, hL hyl, ?_⟩
      obtain ⟨x₁, op⟩ := x
      cases op with
      | meas q => exact ⟨q, rfl⟩
      | prep _ => cases hq
      | cnot _ _ _ => cases hq
      | wait _ => cases hq
  · rintro ⟨y, hy, rfl, q, hq⟩
    refine ⟨(eL y.1, y.2.map e he), List.mem_append_right _ ((mem_mapP he).mpr ⟨y, hy, rfl⟩),
      rfl, e q, ?_⟩
    rw [hq]
    rfl

section Ref

variable {R : Type} [Fintype R] [DecidableEq R] {E : STower.Circuit Out} {ι : R → E.Q}

/-- The record of the reference circuit at the locations of `E`. -/
theorem regRec_refC (h : PrepFirstS (Set.range ι) E.prog) (s : (refC E ι).L → Bool) (l : E.L) :
    regRec (refC E ι).prog s (Sum.inr l) = regRec E.prog (fun l => s (Sum.inr l)) l :=
  (congrArg (fun P => regRec P s (Sum.inr l)) (refC_prog E ι)).trans
    (regRec_append_mapP Sum.inr_injective Sum.inl_injective _ _ (isTail_refC h).off s l)

/-- The record of the simulation of the reference circuit at the sites of the simulation of
`E`. -/
theorem recS_eSite (h : PrepFirstS (Set.range ι) E.prog) (σ : (refC E ι).L → ℕ)
    (p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q) (s : Site E.prog) :
    recS (refC E ι) σ p ((isTail_refC h).eSite s) =
      regRec (sft E).prog (recut h σ p).1 s := by
  refine (regRec_wfill (refS E ι) _ p.1 ((isTail_refC h).eSite s)).trans ?_
  refine (congrArg (fun P => regRec (L := (refS E ι).L) (Q := (refS E ι).Q) P
    (fun l => p.1 (Sum.inl l)) ((isTail_refC h).eSite s)) (refS_prog h)).trans ?_
  refine regRec_append_mapP (L := (sft E).L) (L' := (refS E ι).L) (isTail_refC h).eSite_injective
    (isTail_refC h).eFQ_injective _ _ (fun l hl => ?_) _ s
  obtain ⟨a, ha, hal⟩ := List.mem_map.mp hl
  exact not_isPre_eSite h l (hal ▸ isPre_of_mem_preP ha)

/-- The record vanishes on the prefix at the configurations of the embedding. -/
theorem recS_pre {σ : (refC E ι).L → ℕ} {p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q}
    (hp : recWt σ p ≠ 0) (s : Site (refC E ι).fixC.prog) (hs : IsPre s) :
    recS (refC E ι) σ p s = false := by
  classical
  by_contra hne
  exact hp (ite_eq_right fun h => hne (h s hs))

/-- The condition of the tracker of a program at the end of another. -/
theorem recZeroAt_pre {σ : (refC E ι).L → ℕ}
    {p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q} (hp : recWt σ p ≠ 0) :
    ∀ x ∈ bellProg E ι, RecZeroAt (refC E ι).fixC.prog (recS (refC E ι) σ p) x.1 ∧
      ∀ q, x.2 ≠ .meas q := by
  intro x hx
  obtain ⟨y, hy⟩ : ∃ y, x.1 = Sum.inl y := by
    obtain ⟨r, rfl | rfl | rfl⟩ := mem_bellProg.mp hx <;> exact ⟨_, rfl⟩
  refine ⟨⟨fun g => recS_pre hp _ ⟨y, hy⟩, fun k hk b g => recS_pre hp _ ⟨y, hk.trans hy⟩⟩, ?_⟩
  intro q hq
  obtain ⟨r, rfl | rfl | rfl⟩ := mem_bellProg.mp hx <;> cases hq

/-- **The decoded record at the locations of `E`.** -/
theorem decR_inr (h : PrepFirstS (Set.range ι) E.prog) {σ : (refC E ι).L → ℕ}
    {p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q} (hp : recWt σ p ≠ 0) (l : E.L) :
    decR (refC E ι) σ p (Sum.inr l) = regRec E.prog (decRecS E.prog E.had E.ph E.basis false
      (regRec (sft E).prog (recut h σ p).1)) l := by
  refine (regRec_refC h _ l).trans ?_
  refine congrArg (fun r => regRec E.prog r l) (funext fun l' => ?_)
  refine ((isTail_refC h).decRecS_tail (refC E ι).had (refC E ι).ph (refC E ι).basis false
    (recZeroAt_pre hp) l').trans ?_
  exact congrArg (fun r => decRecS E.prog E.had E.ph E.basis false r l')
    (funext fun s => recS_eSite h σ p s)

/-- **The tracked frames of the copies are trivial.** -/
theorem trkEnd_copy (h : PrepFirstS (Set.range ι) E.prog) {σ : (refC E ι).L → ℕ}
    {p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q} (hp : recWt σ p ≠ 0) (r : R) :
    (trkEnd (refC E ι) σ p).1.est (Sum.inr r) = 0 ∧
      (trkEnd (refC E ι) σ p).2.est (Sum.inr r) = 0 := by
  have hr : (Sum.inr r : E.Q ⊕ R) ∉ Set.range Sum.inl := fun ⟨q, hq⟩ => Sum.inl_ne_inr hq
  obtain ⟨h1, h2⟩ := (isTail_refC h).trackS_tail (refC E ι).had (refC E ι).ph (refC E ι).basis
    false (recZeroAt_pre hp)
  exact ⟨h1.off _ hr, h2.off _ hr⟩

/-- A nonzero value of the embedding: the record vanishes on the prefix, and the copies hold
codewords of `x`. -/
theorem of_embK_ne_zero {h : PrepFirstS (Set.range ι) E.prog} {σ : (refC E ι).L → ℕ}
    {x : R → Bool} {ξ : Cfg (sft E).L (sft E).Q → ℂ}
    {p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q} (hp : embK h σ x ξ p ≠ 0) :
    recWt σ p ≠ 0 ∧ (∀ r, Exact (cpW σ p r) (x r)) ∧ ξ (recut h σ p) ≠ 0 := by
  classical
  have h1 := left_ne_zero_of_mul hp
  refine ⟨left_ne_zero_of_mul h1, ?_, right_ne_zero_of_mul hp⟩
  by_contra hne
  exact right_ne_zero_of_mul h1 (ite_eq_right fun h => hne h.2)

/-- **The decoded value of a copy** is the value of its codeword. -/
theorem decQ_copy (h : PrepFirstS (Set.range ι) E.prog) {σ : (refC E ι).L → ℕ} {x : R → Bool}
    {ξ : Cfg (sft E).L (sft E).Q → ℂ} {p : Cfg (ftW (refC E ι) σ).L (ftW (refC E ι) σ).Q}
    (hp : embK h σ x ξ p ≠ 0) (r : R) :
    decQ (refC E ι) σ p (Sum.inr r) = F2.ofBool (x r) := by
  obtain ⟨h1, h2, -⟩ := of_embK_ne_zero hp
  have e : dec (dataWord (refC E ι) σ (Sum.inr r) p +
      (trkEnd (refC E ι) σ p).1.est (Sum.inr r)) = x r := by
    rw [(trkEnd_copy h h1 r).1, add_zero]
    exact (dec_of_syn (h2 r).1).trans (h2 r).2
  change (if _ then (1 : F2) else 0) = _
  rw [e]
  cases x r <;> rfl

end Ref

end QHam
