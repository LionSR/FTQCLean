/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysIdeal

/-!
# The physical circuit of the single-shot engine without faults: state and syndromes

Gottesman (`arXiv:1310.2984v3`, Sections 5–6) argues that, without faults, every live block of
the engine is in the code state the ideal circuit prescribes and that every syndrome measured is
trivial. This file proves both statements for the physical circuit
`SingleShotBlocks.Phys.Spec.circ`, with all faults zero and an arbitrary tape.

## Main statements

* `Spec.blockBits_xSt_add_mem`, `Spec.blockBits_zSt_add_mem`: in each picture, the bits of a live
  block after round `t` differ from the ideal point (`Spec.idealPt`) by a stabilizer of that
  picture.
* `Spec.physPt_eq_idealPt_add`: **the state invariant**: the point of a live block after round
  `t` is its ideal point plus an element of the stabilizer group `Spec.stab`.
* `Spec.record_circ_syn`: **every syndrome record of a run without faults is `0`**.

## Hypotheses

Beyond the data of the run: the pairs injected in one round use distinct blocks
(`Spec.InjDisj`, a consequence of the disjointness of the preparation slots of the tower); the
checks commute, `HX HZᵀ = 0`; and, for the syndromes, each pair code has both halves in the
kernel of the checks of their type (`Spec.PairSynFree`), which holds when the pair codes are
codes of pairs of code states, as in Gottesman's preparation of logical Bell pairs.

This file adds no restriction beyond the scope restriction of
`FTQCLean.FT.Tower.PhysCircuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–6.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc
open scoped Matrix

namespace SingleShotBlocks.Phys

/-- Every vector over `F2` is its own negative. -/
theorem self_add_self_F2 {ι : Type} (b : ι → F2) : b + b = 0 := by
  funext q
  exact CharTwo.add_self_eq_zero (b q)

theorem add_add_self_F2 {ι : Type} (a e : ι → F2) : a + e + a = e := by
  rw [add_comm a e, add_assoc, self_add_self_F2, add_zero]

theorem eq_add_add_F2 {ι : Type} (a b : ι → F2) : a = b + (a + b) := by
  rw [add_comm a b, ← add_assoc, self_add_self_F2, zero_add]

/-- The bookkeeping of one round of the state invariant in one picture: the old difference
`a + b`, the contributions `f k + g k` of the transversal `CNOT`s of the gates, `f' k e + g' k e`
of those of the links, and the extraction `e` lie in `S`. -/
theorem add_sum_ite_mem {ι κ κ' τ : Type} [Fintype κ] [Fintype κ'] [Fintype τ]
    {S : Submodule F2 (ι → F2)} (p : κ → Prop) [DecidablePred p] (p' : κ' → τ → Prop)
    [∀ k, DecidablePred (p' k)] {a b e : ι → F2} {f g : κ → ι → F2} {f' g' : κ' → τ → ι → F2}
    (hab : a + b ∈ S) (hfg : ∀ k, p k → f k + g k ∈ S)
    (hfg' : ∀ k c, p' k c → f' k c + g' k c ∈ S) (he : e ∈ S) :
    a + (∑ k, if p k then f k else 0) + (∑ k, ∑ c, if p' k c then f' k c else 0) + e +
      (b + ((∑ k, if p k then g k else 0) + ∑ k, ∑ c, if p' k c then g' k c else 0)) ∈ S := by
  have h1 : (∑ k, if p k then f k + g k else 0) =
      (∑ k, if p k then f k else 0) + ∑ k, if p k then g k else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  have h2 : (∑ k, ∑ c, if p' k c then f' k c + g' k c else 0) =
      (∑ k, ∑ c, if p' k c then f' k c else 0) + ∑ k, ∑ c, if p' k c then g' k c else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c _ => by split_ifs <;> simp
  have h : a + (∑ k, if p k then f k else 0) + (∑ k, ∑ c, if p' k c then f' k c else 0) + e +
      (b + ((∑ k, if p k then g k else 0) + ∑ k, ∑ c, if p' k c then g' k c else 0)) =
      (a + b) + (∑ k, if p k then f k + g k else 0) +
        (∑ k, ∑ c, if p' k c then f' k c + g' k c else 0) + e := by
    rw [h1, h2]
    abel
  rw [h]
  refine add_mem (add_mem (add_mem hab (sum_mem fun k _ => ?_))
    (sum_mem fun k _ => sum_mem fun c _ => ?_)) he
  · split_ifs with hk
    · exact hfg k hk
    · exact zero_mem _
  · split_ifs with hk
    · exact hfg' k c hk
    · exact zero_mem _

theorem add_add_mem_of_eq {ι : Type} {S : Submodule F2 (ι → F2)} {a b e : ι → F2} (hab : a = b)
    (he : e ∈ S) : a + e + b ∈ S := by
  rw [hab, add_add_self_F2]
  exact he

theorem ite_mem_of {M : Type} [AddCommMonoid M] [Module F2 M] {S : Submodule F2 M} {p : Prop}
    [Decidable p] {x : M}
    (h : p → x ∈ S) : (if p then x else 0) ∈ S := by
  split_ifs with hp
  · exact h hp
  · exact zero_mem _

theorem eq_add_add_add_F2 {ι : Type} {a b e : ι → F2} (h : b = a + e) (c : ι → F2) :
    a = b + c + c + e := by
  subst h
  funext q
  simp only [Pi.add_apply]
  generalize a q = x
  generalize e q = y
  generalize c q = z
  revert x y z
  decide

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ) [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-! ### The state invariant -/

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem idealPt_of_bornAt (ω : E.Lab → Bool) {t : ℕ} {i : Fin B} (h : E.BornAt t i) :
    E.idealPt ω t i = E.bornPt ω t i := by
  cases t <;> simp [idealPt, gateStep, h]

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem idealPt_succ_of_not_bornAt (ω : E.Lab → Bool) {t : ℕ} {i : Fin B}
    (h : ¬ E.BornAt (t + 1) i) :
    E.idealPt ω (t + 1) i = E.idealPt ω t i + E.cnotAdd (t + 1) (E.idealPt ω t) i := by
  simp [idealPt, gateStep, h]

omit [Fintype CX] [Fintype CZ] in
theorem blockBits_gateBody_x (ω : E.Lab → Bool) (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab)
    {i : Fin B} (hl : E.liveN t i = true) (hb : ¬ E.BornAt t i) :
    blockBits (run E.basis (E.gateBody t) 0 ω s) i = blockBits s i +
      (∑ k, if E.CnotAt t k ∧ (E.chain.gate k).anc₁ = i then
        blockBits s (E.chain.gate k).data else 0) +
      ∑ k, ∑ e : Fin B × Fin B, if E.LinkAt t k e ∧ e.2 = i then blockBits s e.1 else 0 :=
  E.blockBits_gateBody E.basis ω false (fun _ _ _ => rfl) t s hl hb

omit [Fintype CX] [Fintype CZ] in
theorem blockBits_gateBody_z (ω : E.Lab → Bool) (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab)
    {i : Fin B} (hl : E.liveN t i = true) (hb : ¬ E.BornAt t i) :
    blockBits (run (fun l => !E.basis l) (E.gateBody t) 0 ω s) i = blockBits s i +
      (∑ k, if E.CnotAt t k ∧ (E.chain.gate k).data = i then
        blockBits s (E.chain.gate k).anc₁ else 0) +
      ∑ k, ∑ e : Fin B × Fin B, if E.LinkAt t k e ∧ e.1 = i then blockBits s e.2 else 0 :=
  E.blockBits_gateBody (fun l => !E.basis l) ω true (fun _ _ _ => rfl) t s hl hb

theorem blockBits_xSt_succ (ω : E.Lab → Bool) {t : ℕ} (ht : t < T) {i : Fin B}
    (hl : E.liveN t i = true) :
    blockBits (E.xSt ω (t + 1)) i =
      blockBits (run E.basis (E.gateBody ⟨t, ht⟩) 0 ω (E.xSt ω t)) i + E.extX ω ⟨t, ht⟩ i := by
  rw [xSt, E.run_initSeg_roundsUpTo_succ _ _ ht, run_roundProg]
  exact E.blockBits_extSeg_x ω _ _ hl

theorem blockBits_zSt_succ (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (ω : E.Lab → Bool)
    {t : ℕ} (ht : t < T) {i : Fin B} (hl : E.liveN t i = true) :
    blockBits (E.zSt ω (t + 1)) i =
      blockBits (run (fun l => !E.basis l) (E.gateBody ⟨t, ht⟩) 0 ω (E.zSt ω t)) i +
        E.extZ ω ⟨t, ht⟩ i := by
  rw [zSt, E.run_initSeg_roundsUpTo_succ _ _ ht, run_roundProg]
  exact E.blockBits_extSeg_z hcomm ω _ _ hl

/-- **The state invariant in the `X` picture** (Gottesman `arXiv:1310.2984v3`, Sections 5–6):
after round `t`, the `X` bits of a live block differ from the `X` part of its ideal point by a
combination of the `X`-type checks. -/
theorem blockBits_xSt_add_mem (hd : E.InjDisj) (ω : E.Lab → Bool) :
    ∀ t, t < T → ∀ i, E.liveN t i = true →
      blockBits (E.xSt ω (t + 1)) i + Symp.x (E.idealPt ω t i) ∈
        LinearCode.ofGenerator E.HZ := by
  intro t
  induction t with
  | zero =>
    intro ht i hl
    have hb : E.BornAt 0 i := by simpa [liveN] using hl
    rw [E.blockBits_xSt_succ ω ht hl, E.blockBits_gateBody_bornAt_x hd ω _ _ hb]
    exact add_add_mem_of_eq (by rw [E.idealPt_of_bornAt ω hb]) (E.extX_mem ω _ i)
  | succ t ih =>
    intro ht i hl
    by_cases hb : E.BornAt (t + 1) i
    · rw [E.blockBits_xSt_succ ω ht hl, E.blockBits_gateBody_bornAt_x hd ω _ _ hb]
      exact add_add_mem_of_eq (by rw [E.idealPt_of_bornAt ω hb]) (E.extX_mem ω _ i)
    obtain ⟨t', he, hlt, -⟩ := E.liveN_pred_of_not_bornAt hl hb
    obtain rfl : t = t' := by omega
    rw [E.blockBits_xSt_succ ω ht hl, E.blockBits_gateBody_x ω ⟨t + 1, ht⟩ _ hl hb,
      E.idealPt_succ_of_not_bornAt ω hb, map_add, x_cnotAdd]
    refine add_sum_ite_mem _ _ (ih (by omega) i hlt) (fun k hk => ?_) (fun k e hk => ?_)
      (E.extX_mem ω _ i)
    · obtain ⟨t'', he', hlt', -⟩ :=
        E.liveN_pred_of_not_bornAt hk.1.2.1 (E.not_bornAt_of_cnotAt hk.1 _)
      obtain rfl : t = t'' := by simp only at he'; omega
      exact ih (by omega) _ hlt'
    · obtain ⟨t'', he', hlt', -⟩ :=
        E.liveN_pred_of_not_bornAt hk.1.2.2.1 (E.not_bornAt_of_linkAt hk.1 _)
      obtain rfl : t = t'' := by simp only at he'; omega
      exact ih (by omega) _ hlt'

/-- **The state invariant in the `Z` picture**: after round `t`, the `Z` bits of a live block
differ from the `Z` part of its ideal point by a combination of the `Z`-type checks. -/
theorem blockBits_zSt_add_mem (hd : E.InjDisj) (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (ω : E.Lab → Bool) :
    ∀ t, t < T → ∀ i, E.liveN t i = true →
      blockBits (E.zSt ω (t + 1)) i + Symp.z (E.idealPt ω t i) ∈
        LinearCode.ofGenerator E.HX := by
  intro t
  induction t with
  | zero =>
    intro ht i hl
    have hb : E.BornAt 0 i := by simpa [liveN] using hl
    rw [E.blockBits_zSt_succ hcomm ω ht hl, E.blockBits_gateBody_bornAt_z hd ω _ _ hb]
    exact add_add_mem_of_eq (by rw [E.idealPt_of_bornAt ω hb]) (E.extZ_mem ω _ i)
  | succ t ih =>
    intro ht i hl
    by_cases hb : E.BornAt (t + 1) i
    · rw [E.blockBits_zSt_succ hcomm ω ht hl, E.blockBits_gateBody_bornAt_z hd ω _ _ hb]
      exact add_add_mem_of_eq (by rw [E.idealPt_of_bornAt ω hb]) (E.extZ_mem ω _ i)
    obtain ⟨t', he, hlt, -⟩ := E.liveN_pred_of_not_bornAt hl hb
    obtain rfl : t = t' := by omega
    rw [E.blockBits_zSt_succ hcomm ω ht hl, E.blockBits_gateBody_z ω ⟨t + 1, ht⟩ _ hl hb,
      E.idealPt_succ_of_not_bornAt ω hb, map_add, z_cnotAdd]
    refine add_sum_ite_mem _ _ (ih (by omega) i hlt) (fun k hk => ?_) (fun k e hk => ?_)
      (E.extZ_mem ω _ i)
    · obtain ⟨t'', he', hlt', -⟩ :=
        E.liveN_pred_of_not_bornAt hk.1.2.2 (E.not_bornAt_of_cnotAt hk.1 _)
      obtain rfl : t = t'' := by simp only at he'; omega
      exact ih (by omega) _ hlt'
    · obtain ⟨t'', he', hlt', -⟩ :=
        E.liveN_pred_of_not_bornAt hk.1.2.2.2 (E.not_bornAt_of_linkAt hk.1 _)
      obtain rfl : t = t'' := by simp only at he'; omega
      exact ih (by omega) _ hlt'

/-- **The state invariant** (Gottesman `arXiv:1310.2984v3`, Sections 5–6): in a run without
faults, the point of a live block after round `t` is its ideal point plus a stabilizer of the code
of the blocks. The stabilizer depends on the preparation bits of the extraction ancillas. -/
theorem physPt_eq_idealPt_add (hd : E.InjDisj)
    (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (ω : E.Lab → Bool) {t : ℕ} (ht : t < T)
    {i : Fin B} (hl : E.liveN t i = true) :
    ∃ σ ∈ E.stab, physPt (E.xSt ω (t + 1)) (E.zSt ω (t + 1)) i = E.idealPt ω t i + σ := by
  refine ⟨physPt (E.xSt ω (t + 1)) (E.zSt ω (t + 1)) i + E.idealPt ω t i,
    E.mem_stab.2 ⟨?_, ?_⟩, eq_add_add_F2 _ _⟩
  · rw [map_add, physPt, Symp.x_mk]
    exact E.blockBits_xSt_add_mem hd ω t ht i hl
  · rw [map_add, physPt, Symp.z_mk]
    exact E.blockBits_zSt_add_mem hd hcomm ω t ht i hl

/-! ### The syndrome of a run without faults -/

/-- **The points without syndrome**: `X` parts annihilated by the `Z`-type checks `HX`, `Z` parts
by the `X`-type checks `HZ`. -/
def synFree : Submodule F2 (Symp Q F2) :=
  LinearMap.ker (E.HX.mulVecLin ∘ₗ Symp.x) ⊓ LinearMap.ker (E.HZ.mulVecLin ∘ₗ Symp.z)

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem mem_synFree {p : Symp Q F2} :
    p ∈ E.synFree ↔ E.HX *ᵥ Symp.x p = 0 ∧ E.HZ *ᵥ Symp.z p = 0 := by
  simp [synFree]

/-- **The codes of the pairs have no syndrome on either block**: the `X` words of every pair code
are annihilated blockwise by `HX`, the `Z` words (its dual) by `HZ`. -/
def PairSynFree : Prop :=
  ∀ c, (∀ y ∈ E.code c, E.HX *ᵥ (fun q => y (.inl q)) = 0 ∧ E.HX *ᵥ (fun q => y (.inr q)) = 0) ∧
    ∀ z ∈ (E.code c).dual, E.HZ *ᵥ (fun q => z (.inl q)) = 0 ∧ E.HZ *ᵥ (fun q => z (.inr q)) = 0

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem halfL_pairPt_mem (hc : E.PairSynFree) (ω : E.Lab → Bool) (c : Fin (Nt + Ni)) :
    halfL (E.pairPt ω c) ∈ E.synFree := by
  have h := BlockCSS.mem_cssPhase.1 (BlockCSS.encPoint_mem (E.enc c) fun o => bf (ω (E.lEP c o)))
  exact E.mem_synFree.2 ⟨((hc c).1 _ h.1).1, ((hc c).2 _ h.2).1⟩

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem halfR_pairPt_mem (hc : E.PairSynFree) (ω : E.Lab → Bool) (c : Fin (Nt + Ni)) :
    halfR (E.pairPt ω c) ∈ E.synFree := by
  have h := BlockCSS.mem_cssPhase.1 (BlockCSS.encPoint_mem (E.enc c) fun o => bf (ω (E.lEP c o)))
  exact E.mem_synFree.2 ⟨((hc c).1 _ h.1).2, ((hc c).2 _ h.2).2⟩

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem gateStep_mem (hc : E.PairSynFree) (ω : E.Lab → Bool) (t : ℕ) {p : Fin B → Symp Q F2}
    (hp : ∀ j, p j ∈ E.synFree) (i : Fin B) : E.gateStep ω t p i ∈ E.synFree := by
  unfold gateStep
  split_ifs
  · exact sum_mem fun c _ => ite_mem_of fun _ => add_mem
      (ite_mem_of fun _ => E.halfL_pairPt_mem hc ω c)
      (ite_mem_of fun _ => E.halfR_pairPt_mem hc ω c)
  · have hx : ∀ j, Symp.mk (Symp.x (p j)) 0 ∈ E.synFree := fun j =>
      E.mem_synFree.2 ⟨(E.mem_synFree.1 (hp _)).1, by simp⟩
    have hz : ∀ j, Symp.mk 0 (Symp.z (p j)) ∈ E.synFree := fun j =>
      E.mem_synFree.2 ⟨by simp, (E.mem_synFree.1 (hp _)).2⟩
    exact add_mem (hp i) (add_mem (sum_mem fun k _ => ite_mem_of fun _ => add_mem
      (ite_mem_of fun _ => hx _) (ite_mem_of fun _ => hz _)) (sum_mem fun k _ => sum_mem
      fun e _ => ite_mem_of fun _ => add_mem (ite_mem_of fun _ => hx _) (ite_mem_of fun _ => hz _)))

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
/-- **The ideal points have no syndrome.** -/
theorem idealPt_mem (hc : E.PairSynFree) (ω : E.Lab → Bool) (t : ℕ) (i : Fin B) :
    E.idealPt ω t i ∈ E.synFree := by
  induction t generalizing i with
  | zero => exact E.gateStep_mem hc ω 0 (fun _ => zero_mem _) i
  | succ t ih => exact E.gateStep_mem hc ω (t + 1) ih i

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] in
theorem mulVec_HX_eq_zero (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) {y : Q → F2}
    (hy : ∃ w : CZ → F2, w ᵥ* E.HZ = y) : E.HX *ᵥ y = 0 := by
  obtain ⟨w, rfl⟩ := hy
  funext a
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ q, E.HX a q * ∑ c, w c * E.HZ c q = ∑ c, w c * ∑ q, E.HX a q * E.HZ c q := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun q _ => by ring
    _ = 0 := sum_eq_zero fun c _ => by rw [hcomm a c, mul_zero]

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CZ] in
theorem mulVec_HZ_eq_zero (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) {y : Q → F2}
    (hy : ∃ w : CX → F2, w ᵥ* E.HX = y) : E.HZ *ᵥ y = 0 := by
  obtain ⟨w, rfl⟩ := hy
  funext b
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.zero_apply]
  calc ∑ q, E.HZ b q * ∑ c, w c * E.HX c q = ∑ c, w c * ∑ q, E.HX c q * E.HZ b q := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun q _ => by ring
    _ = 0 := sum_eq_zero fun c _ => by rw [hcomm c b, mul_zero]

/-- Before the extraction of round `t`, a live block has no `X` syndrome. -/
theorem mulVec_blockBits_gateBody_x (hd : E.InjDisj)
    (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (hc : E.PairSynFree) (ω : E.Lab → Bool)
    {t : ℕ} (ht : t < T) {i : Fin B} (hl : E.liveN t i = true) :
    E.HX *ᵥ blockBits (run E.basis (E.gateBody ⟨t, ht⟩) 0 ω (E.xSt ω t)) i = 0 := by
  rw [eq_add_add_add_F2 (E.blockBits_xSt_succ ω ht hl) (Symp.x (E.idealPt ω t i)),
    Matrix.mulVec_add, Matrix.mulVec_add,
    E.mulVec_HX_eq_zero hcomm
      (LinearCode.mem_ofGenerator.1 (E.blockBits_xSt_add_mem hd ω t ht i hl)),
    (E.mem_synFree.1 (E.idealPt_mem hc ω t i)).1,
    E.mulVec_HX_eq_zero hcomm (LinearCode.mem_ofGenerator.1 (E.extX_mem ω _ i)), add_zero, add_zero]

/-- Before the extraction of round `t`, a live block has no `Z` syndrome. -/
theorem mulVec_blockBits_gateBody_z (hd : E.InjDisj)
    (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (hc : E.PairSynFree) (ω : E.Lab → Bool)
    {t : ℕ} (ht : t < T) {i : Fin B} (hl : E.liveN t i = true) :
    E.HZ *ᵥ blockBits (run (fun l => !E.basis l) (E.gateBody ⟨t, ht⟩) 0 ω (E.zSt ω t)) i = 0 := by
  rw [eq_add_add_add_F2 (E.blockBits_zSt_succ hcomm ω ht hl) (Symp.z (E.idealPt ω t i)),
    Matrix.mulVec_add, Matrix.mulVec_add,
    E.mulVec_HZ_eq_zero hcomm
      (LinearCode.mem_ofGenerator.1 (E.blockBits_zSt_add_mem hd hcomm ω t ht i hl)),
    (E.mem_synFree.1 (E.idealPt_mem hc ω t i)).2,
    E.mulVec_HZ_eq_zero hcomm (LinearCode.mem_ofGenerator.1 (E.extZ_mem ω _ i)), add_zero, add_zero]

/-! ### Records of the whole program -/

omit [DecidableEq CX] [DecidableEq CZ] in
theorem exists_roundsUpTo_append {n m : ℕ} (h : n ≤ m) :
    ∃ X, E.roundsUpTo m = E.roundsUpTo n ++ X := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], (List.append_nil _).symm⟩
  | succ m _ ih =>
    obtain ⟨X, hX⟩ := ih
    exact ⟨X ++ _, by rw [roundsUpTo_succ, hX, List.append_assoc]⟩

/-- **The record of a label of the first `n` rounds** is final after those rounds. -/
theorem run_prog_r_of_mem (γ ω : E.Lab → Bool) {n : ℕ} (hn : n ≤ T) {l : E.Lab}
    (hl : l ∈ (E.initSeg ++ E.roundsUpTo n).map Prod.fst) :
    (run γ E.prog 0 ω 0).r l = (run γ (E.initSeg ++ E.roundsUpTo n) 0 ω 0).r l := by
  obtain ⟨X, hX⟩ := E.exists_roundsUpTo_append hn
  have hnd := E.nodup_prog
  have he : E.prog = (E.initSeg ++ E.roundsUpTo n) ++ (X ++ E.finalSeg) := by
    rw [prog, hX]
    simp only [List.append_assoc]
  rw [he] at hnd ⊢
  rw [run_append]
  refine run_r_of_notMem _ _ _ _ _ fun hl' => ?_
  rw [List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 l hl l hl' rfl

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The measurement of every ancilla of a live block is a label of its extraction. -/
theorem cellA_last_mem_extBlk (t : Fin T) (i : Fin B) (a : CX ⊕ CZ) :
    E.cellA t i a (lastStep E.xFirst.two_le) ∈ (E.extBlk t i).map Prod.fst := by
  have hs := E.xFirst.sched
  have hna : ¬ AncBusy (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (lastStep E.xFirst.two_le) a :=
    fun ⟨q, hq, he⟩ => by
      have := hs.last a q hq
      rw [he, lastStep_val] at this
      omega
  have hmem := mem_layer_anc (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i)
    (slotQubits t i) hna
  rw [extBlk, List.map_append, List.map_append]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [slotProg_eq_append hs]
  exact List.mem_map_of_mem (List.mem_append_right _ hmem)

omit [DecidableEq CX] [DecidableEq CZ] in
theorem mem_roundsUpTo_of_mem_extBlk {t : Fin T} {i : Fin B} (hl : E.live t i = true)
    {l : E.Lab} (h : l ∈ (E.extBlk t i).map Prod.fst) :
    l ∈ (E.initSeg ++ E.roundsUpTo (t + 1)).map Prod.fst := by
  rw [roundsUpTo_succ]
  simp only [t.isLt, ↓reduceDIte]
  rw [List.map_append, List.map_append]
  refine List.mem_append_right _ (List.mem_append_right _ ?_)
  rw [roundProg, List.map_append]
  refine List.mem_append_right _ ?_
  rw [extSeg, List.map_flatMap]
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by rw [ite_eq_left hl]; exact h⟩

theorem eq_false_of_bf_eq_zero {b : Bool} (h : bf b = 0) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

/-- **The `Z`-type syndrome records of a run without faults are zero** (Gottesman
`arXiv:1310.2984v3`, Section 5): the record of every check of `HX` of a live block. -/
theorem run_prog_r_synX (hd : E.InjDisj) (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (hc : E.PairSynFree) (ω : E.Lab → Bool) (t : Fin T) {i : Fin B} (hl : E.live t i = true)
    (c : CX) : (run E.basis E.prog 0 ω 0).r
      (E.cellA t i (.inl c) (lastStep E.xFirst.two_le)) = false := by
  have hmem := E.cellA_last_mem_extBlk t i (.inl c)
  rw [E.run_prog_r_of_mem _ ω t.isLt (E.mem_roundsUpTo_of_mem_extBlk hl hmem),
    E.run_initSeg_roundsUpTo_succ _ _ t.isLt, run_roundProg,
    (E.run_extSeg_local _ ω _ _ hl).2 _ hmem, E.run_extBlk]
  exact eq_false_of_bf_eq_zero
    (((slot_run_zero_x E.xFirst (E.slotLab_injective t i) (E.slotBasis t i) ω _).1 c).trans
      (congrFun (E.mulVec_blockBits_gateBody_x hd hcomm hc ω t.isLt hl) c))

/-- **The `X`-type syndrome records of a run without faults are zero**: the record of every
check of `HZ` of a live block. -/
theorem run_prog_r_synZ (hd : E.InjDisj) (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (hc : E.PairSynFree) (ω : E.Lab → Bool) (t : Fin T) {i : Fin B} (hl : E.live t i = true)
    (c : CZ) : (run (fun l => !E.basis l) E.prog 0 ω 0).r
      (E.cellA t i (.inr c) (lastStep E.xFirst.two_le)) = false := by
  have hmem := E.cellA_last_mem_extBlk t i (.inr c)
  rw [E.run_prog_r_of_mem _ ω t.isLt (E.mem_roundsUpTo_of_mem_extBlk hl hmem),
    E.run_initSeg_roundsUpTo_succ _ _ t.isLt, run_roundProg,
    (E.run_extSeg_local _ ω _ _ hl).2 _ hmem, E.run_extBlk]
  exact eq_false_of_bf_eq_zero
    (((slot_run_zero_z E.xFirst hcomm (E.slotLab_injective t i) (E.slotBasis t i) ω _).1 c).trans
      (congrFun (E.mulVec_blockBits_gateBody_z hd hcomm hc ω t.isLt hl) c))

theorem ext_zero_fst {Out : Type} (rdo : (E.Lab → Bool) → Out) :
    (CSSLine.ext fun l => ((0 : (E.circ rdo).L → Fault) l).1) = 0 := by
  funext y
  unfold CSSLine.ext
  split_ifs <;> rfl

theorem ext_zero_snd {Out : Type} (rdo : (E.Lab → Bool) → Out) :
    (CSSLine.ext fun l => ((0 : (E.circ rdo).L → Fault) l).2) = 0 := by
  funext y
  unfold CSSLine.ext
  split_ifs <;> rfl

/-- **Every syndrome record of the physical circuit without faults is zero** (Gottesman
`arXiv:1310.2984v3`, Section 5), for every tape: the records of the checks `HX` (from the `X`
picture) and `HZ` (from the `Z` picture) of every live block in every round. -/
theorem record_circ_syn (hd : E.InjDisj) (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (hc : E.PairSynFree) {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (ω : (E.circ rdo).L → Bool) (t : Fin T) {i : Fin B} (hl : E.live t i = true)
    (a : CX ⊕ CZ) (l : (E.circ rdo).L)
    (hla : l.1 = E.cellA t i a (lastStep E.xFirst.two_le)) :
    (E.circ rdo).record 0 ω l = false := by
  rw [E.record_circ, hla]
  rcases a with c | c
  · have hb : E.basis (E.cellA t i (.inl c) (lastStep E.xFirst.two_le)) = false :=
      ancBasis_of_end (rd := Sum.isLeft) (j := lastStep E.xFirst.two_le) (Sum.inl c : CX ⊕ CZ)
        (Or.inr (by rw [lastStep_val]; have := E.xFirst.two_le; omega))
        (Or.inl (by rw [lastStep_val]; have := E.xFirst.two_le; omega))
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [E.ext_zero_fst rdo]
    exact E.run_prog_r_synX hd hcomm hc _ t hl c
  · have hb : E.basis (E.cellA t i (.inr c) (lastStep E.xFirst.two_le)) = true :=
      ancBasis_of_end (rd := Sum.isLeft) (j := lastStep E.xFirst.two_le) (Sum.inr c : CX ⊕ CZ)
        (Or.inr (by rw [lastStep_val]; have := E.xFirst.two_le; omega))
        (Or.inl (by rw [lastStep_val]; have := E.xFirst.two_le; omega))
    simp only [hb, ↓reduceIte]
    rw [E.ext_zero_snd rdo]
    exact E.run_prog_r_synZ hd hcomm hc _ t hl c

end Spec

end SingleShotBlocks.Phys
