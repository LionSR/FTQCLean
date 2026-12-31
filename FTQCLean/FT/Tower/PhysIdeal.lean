/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysCircuitLaw
import FTQCLean.FT.HGPSingleShotProtocol
import FTQCLean.FT.HGPSingleShotTeleportPrep
import FTQCLean.FT.Tower.CSSPhase

/-!
# The physical circuit of the single-shot engine without faults: definitions

Gottesman (`arXiv:1310.2984v3`, Sections 5–6) argues that a run of the engine without faults
carries every live block in the code state the ideal circuit prescribes: the pairs of blocks are
prepared in the states of their codes, the transversal `CNOT` of a teleported gate acts on the
logical content, and syndrome extraction only adds stabilizers. This file sets up that statement
for the physical circuit `SingleShotBlocks.Phys.Spec.circ` of
`FTQCLean.FT.Tower.PhysCircuitLaw`, with all faults zero and an arbitrary tape; the statements
themselves are in `FTQCLean.FT.Tower.PhysIdealRec`.

## Contents

* `CSSTower.run_congr_supp`, `CSSTower.run_flatMap_local`, `CSSTower.run_zero_of_waits`: a run
  depends only on the qubits it acts on; a concatenation of programs on disjoint supports acts
  on each support as its own program; waits without faults do nothing.
* `Spec.physPt`: the point of block `i` (its `X` bits in the `X` picture and its `Z` bits in the
  `Z` picture); `Spec.stab`: the stabilizer group of the code of the blocks.
* `Spec.idealPt ω t i`: the ideal point, defined by the gate steps alone (`Spec.gateStep`): a
  block receiving a pair in round `t` holds the half of the point `Spec.pairPt ω c` prepared by
  the encoding network of its pair from the tape `ω`, and the transversal `CNOT` of a gate adds the
  `X` part of the data block to the first ancilla block and the `Z` part of the first ancilla block
  to the data block, and the transversal `CNOT` of a link the `X` part of its control to its target
  and the `Z` part of its target to its control.
* `Spec.blockBits_gateBody`, `Spec.blockBits_extSeg_x`, `Spec.blockBits_extSeg_z`: the effect of
  the gate segment and of the extraction segment of one round on the bits of a live block; the
  extraction adds `Spec.extX` (in the span of `HZ`) and `Spec.extZ` (in the span of `HX`).

This file adds no restriction beyond the scope restriction of
`FTQCLean.FT.Tower.PhysCircuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–6.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc

namespace CSSTower

section Local

variable {R L α : Type} [DecidableEq R] [DecidableEq L]

/-- **A run depends only on the incoming bits of the qubits it acts on**: two states that agree
on a set of qubits containing the supports of the program give runs agreeing on that set, and on
every record cell on which they agree. -/
theorem run_congr_supp (β : L → Bool) {P : List (L × Op R)} {V : R → Prop}
    (hP : ∀ x ∈ P, ∀ r ∈ x.2.supp, V r) (F : L → PF) (ω : L → Bool) {s s' : PSt R L}
    (h : ∀ r, V r → s.v r = s'.v r) :
    (∀ r, V r → (run β P F ω s).v r = (run β P F ω s').v r) ∧
      ∀ l, s.r l = s'.r l → (run β P F ω s).r l = (run β P F ω s').r l := by
  induction P generalizing s s' with
  | nil => exact ⟨h, fun _ hl => hl⟩
  | cons x P ih =>
    simp only [run_cons]
    have hx := hP x List.mem_cons_self
    have h' : ∀ r, V r → (step (β x.1) x.1 x.2 (F x.1) (ω x.1) s).v r =
        (step (β x.1) x.1 x.2 (F x.1) (ω x.1) s').v r := by
      intro r hr
      by_cases hm : r ∈ x.2.supp
      · exact step_v_congr_of_supp _ _ _ _ _ (fun r' hr' => h r' (hx r' hr')) hm
      · rw [BlockProg.step_v_of_notMem _ _ _ _ _ _ hm, BlockProg.step_v_of_notMem _ _ _ _ _ _ hm]
        exact h r hr
    obtain ⟨ih1, ih2⟩ := ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) h'
    refine ⟨ih1, fun l hl => ih2 l ?_⟩
    by_cases hlx : l = x.1
    · subst hlx
      exact step_r_congr_of_supp _ _ _ _ _ (fun r' hr' => h r' (hx r' hr')) hl
    · rw [BlockProg.step_r_of_ne _ _ _ _ _ _ hlx, BlockProg.step_r_of_ne _ _ _ _ _ _ hlx]
      exact hl

/-- **Programs on disjoint qubits run independently**: in a flattened family of programs acting
on pairwise disjoint sets of qubits, with distinct labels, the bits of the qubits of one member and
the records of its labels are those of that member run alone. -/
theorem run_flatMap_local (β : L → Bool) {l : List α} (hl : l.Nodup) (f : α → List (L × Op R))
    (sup : α → R → Prop) (hsup : ∀ a ∈ l, ∀ x ∈ f a, ∀ r ∈ x.2.supp, sup a r)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ r, sup a r → ¬ sup b r)
    (hn : ((l.flatMap f).map Prod.fst).Nodup) (F : L → PF) (ω : L → Bool) (s : PSt R L)
    {a : α} (ha : a ∈ l) :
    (∀ r, sup a r → (run β (l.flatMap f) F ω s).v r = (run β (f a) F ω s).v r) ∧
      ∀ y ∈ (f a).map Prod.fst, (run β (l.flatMap f) F ω s).r y = (run β (f a) F ω s).r y := by
  induction l generalizing s with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons, run_append]
    rw [List.flatMap_cons, List.map_append, List.nodup_append] at hn
    rw [List.nodup_cons] at hl
    by_cases hab : a = b
    · subst hab
      refine ⟨fun r hr => BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hrx => ?_,
        fun y hy => BlockProg.run_r_of_notMem _ _ _ _ _ fun hy' => ?_⟩
      · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
        have hca : c ≠ a := fun h => hl.1 (h ▸ hc)
        exact hdisj a List.mem_cons_self c (List.mem_cons_of_mem _ hc) hca.symm r hr
          (hsup c (List.mem_cons_of_mem _ hc) x hxc r hrx)
      · exact hn.2.2 y hy y hy' rfl
    · have ha' : a ∈ l := (List.mem_cons.1 ha).resolve_left hab
      obtain ⟨ih1, ih2⟩ := ih hl.2 (fun c hc => hsup c (List.mem_cons_of_mem _ hc))
        (fun c hc d hd => hdisj c (List.mem_cons_of_mem _ hc) d (List.mem_cons_of_mem _ hd))
        hn.2.1 (run β (f b) F ω s) ha'
      have hagree : ∀ r, sup a r → (run β (f b) F ω s).v r = s.v r := fun r hr =>
        BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hrx =>
          hdisj a ha b List.mem_cons_self hab r hr (hsup b List.mem_cons_self x hx r hrx)
      obtain ⟨c1, c2⟩ := run_congr_supp β (fun x hx r hr => hsup a ha x hx r hr) F ω hagree
      refine ⟨fun r hr => (ih1 r hr).trans (c1 r hr), fun y hy => (ih2 y hy).trans (c2 y ?_)⟩
      refine BlockProg.run_r_of_notMem _ _ _ _ _ fun hy' => hn.2.2 y hy' y ?_ rfl
      rw [List.map_flatMap]
      exact List.mem_flatMap.2 ⟨a, ha', hy⟩

/-- **Waits without faults are the identity.** -/
theorem run_zero_of_waits (β : L → Bool) {P : List (L × Op R)}
    (hP : ∀ x ∈ P, ∃ q, x.2 = .wait q) (ω : L → Bool) (s : PSt R L) : run β P 0 ω s = s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨q, hq⟩ := hP x List.mem_cons_self
    rw [run_cons, ih (fun y hy => hP y (List.mem_cons_of_mem _ hy))]
    obtain ⟨l, op⟩ := x
    simp only at hq
    subst hq
    refine PSt.ext (funext fun r => ?_) rfl
    simp only [step, Pi.zero_apply, Function.update_apply]
    split_ifs with h
    · subst h
      cases s.v r <;> rfl
    · rfl

/-- A flattened family of lists with at most one nonempty member is that member. -/
theorem flatMap_eq_of_nodup_mem {γ : Type} {l : List α} (hl : l.Nodup) (f : α → List γ) {a : α}
    (ha : a ∈ l) (hu : ∀ b ∈ l, b ≠ a → f b = []) : l.flatMap f = f a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons]
    rw [List.nodup_cons] at hl
    by_cases hab : b = a
    · subst hab
      rw [List.flatMap_eq_nil_iff.2 fun c hc =>
        hu c (List.mem_cons_of_mem _ hc) fun h => hl.1 (h ▸ hc), List.append_nil]
    · rw [hu b List.mem_cons_self hab, List.nil_append]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hab))
        fun c hc => hu c (List.mem_cons_of_mem _ hc)

end Local

end CSSTower

namespace SingleShotBlocks.Phys

/-- The bits of the data qubits of block `i` in a state of one picture, in `F2`. -/
def blockBits {B T : ℕ} {Q CX CZ L : Type} (s : PSt (Qubit B T Q CX CZ) L) (i : Fin B) :
    Q → F2 :=
  fun q => F2.ofBool (s.v (.inl (i, q)))

/-- **The point of block `i`**: its `X` bits in the `X` picture `sX` and its `Z` bits in the `Z`
picture `sZ`. -/
def physPt {B T : ℕ} {Q CX CZ L : Type} (sX sZ : PSt (Qubit B T Q CX CZ) L) (i : Fin B) :
    Symp Q F2 :=
  Symp.mk (blockBits sX i) (blockBits sZ i)

/-- The point of the first block of a pair. -/
def halfL {Q : Type} : Symp (Q ⊕ Q) F2 →ₗ[F2] Symp Q F2 :=
  LinearMap.funLeft F2 F2 (Sum.map Sum.inl Sum.inl)

/-- The point of the second block of a pair. -/
def halfR {Q : Type} : Symp (Q ⊕ Q) F2 →ₗ[F2] Symp Q F2 :=
  LinearMap.funLeft F2 F2 (Sum.map Sum.inr Sum.inr)

theorem x_halfL {Q : Type} (p : Symp (Q ⊕ Q) F2) (q : Q) :
    Symp.x (halfL p) q = Symp.x p (.inl q) := rfl

theorem z_halfL {Q : Type} (p : Symp (Q ⊕ Q) F2) (q : Q) :
    Symp.z (halfL p) q = Symp.z p (.inl q) := rfl

theorem x_halfR {Q : Type} (p : Symp (Q ⊕ Q) F2) (q : Q) :
    Symp.x (halfR p) q = Symp.x p (.inr q) := rfl

theorem z_halfR {Q : Type} (p : Symp (Q ⊕ Q) F2) (q : Q) :
    Symp.z (halfR p) q = Symp.z p (.inr q) := rfl

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### The arithmetic of the rounds -/

theorem eq_of_period_mul_add {a b r r' : ℕ} (hr : r < E.chain.period)
    (hr' : r' < E.chain.period) (h : E.chain.period * a + r = E.chain.period * b + r') :
    r = r' ∧ a = b := by
  have key : r = r' := by
    have := congrArg (· % E.chain.period) h
    rwa [add_comm, Nat.add_mul_mod_self_left, add_comm (E.chain.period * b),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at this
  refine ⟨key, Nat.eq_of_mul_eq_mul_left E.chain.period_pos (by omega)⟩

theorem exists_pairRound (c : Fin (Nt + Ni)) : ∃ m, E.pairRound c = E.chain.period * m := by
  induction c using Fin.addCases with
  | left k => exact ⟨E.chain.off + k, by simp [pairRound, E.chain.start_add_mul]⟩
  | right j => exact ⟨j, by simp [pairRound]⟩

theorem exists_of_bornAt {t : ℕ} {i : Fin B} (h : E.BornAt t i) :
    ∃ m, t = E.chain.period * m := by
  obtain ⟨c, rfl, -⟩ := h
  exact E.exists_pairRound c

theorem liveN_pred_of_not_bornAt {t : ℕ} {i : Fin B} (h : E.liveN t i = true)
    (hb : ¬ E.BornAt t i) :
    ∃ t', t = t' + 1 ∧ E.liveN t' i = true ∧ ¬ E.KillAt t i := by
  cases t with
  | zero => simp [liveN, hb] at h
  | succ t' =>
    have h' : E.liveN t' i = true ∧ ¬ E.KillAt (t' + 1) i := by
      simpa [liveN, hb] using h
    exact ⟨t', rfl, h'.1, h'.2⟩

theorem cnotAt_eq_of_cnotAt {t : ℕ} {k k' : Fin Nt} (h : E.CnotAt t k) (h' : E.CnotAt t k') :
    k = k' :=
  Fin.ext (E.eq_of_period_mul_add (a := k) (b := k') (r := 1) (r' := 1)
    (by have := E.chain.three_le_period; omega) (by have := E.chain.three_le_period; omega)
    (by have := h.1.trans h'.1.symm; omega)).2

theorem not_bornAt_of_cnotAt {t : ℕ} {k : Fin Nt} (h : E.CnotAt t k) (i : Fin B) :
    ¬ E.BornAt t i := by
  intro hb
  obtain ⟨m, hm⟩ := E.exists_of_bornAt hb
  have := E.eq_of_period_mul_add (a := E.chain.off + k) (b := m) (r := 1) (r' := 0)
    (by have := E.chain.three_le_period; omega) E.chain.period_pos
    (by rw [← E.chain.start_add_mul, h.1, hm]; rfl)
  omega

theorem not_readAt_of_cnotAt {t : ℕ} {k : Fin Nt} (h : E.CnotAt t k) (i : Fin B) :
    ¬ E.ReadAt t i := by
  rintro ⟨k', -, hk', -⟩
  have := E.eq_of_period_mul_add (a := k) (b := k') (r := 1) (r' := 2)
    (by have := E.chain.three_le_period; omega) (by have := E.chain.three_le_period; omega)
    (by have := h.1; omega)
  omega

theorem not_cnotAt_of_bornAt {t : ℕ} {i : Fin B} (h : E.BornAt t i) (k : Fin Nt) :
    ¬ E.CnotAt t k :=
  fun hk => E.not_bornAt_of_cnotAt hk i h

theorem not_bornAt_of_linkAt {t : ℕ} {k : Fin Nt} {e : Fin B × Fin B} (h : E.LinkAt t k e)
    (i : Fin B) : ¬ E.BornAt t i := by
  intro hb
  obtain ⟨m, hm⟩ := E.exists_of_bornAt hb
  have := E.eq_of_period_mul_add (a := E.chain.off + k) (b := m) (r := 3) (r' := 0)
    (by have := E.chain.four_le_period; omega) E.chain.period_pos
    (by rw [← E.chain.start_add_mul, h.1, hm]; rfl)
  omega

theorem not_readAt_of_linkAt {t : ℕ} {k : Fin Nt} {e : Fin B × Fin B} (h : E.LinkAt t k e)
    (i : Fin B) : ¬ E.ReadAt t i := by
  rintro ⟨k', -, hk', -⟩
  have := E.eq_of_period_mul_add (a := k) (b := k') (r := 3) (r' := 2)
    (by have := E.chain.four_le_period; omega) (by have := E.chain.three_le_period; omega)
    (by have := h.1; omega)
  omega

theorem not_linkAt_of_bornAt {t : ℕ} {i : Fin B} (h : E.BornAt t i) (k : Fin Nt)
    (e : Fin B × Fin B) : ¬ E.LinkAt t k e :=
  fun hk => E.not_bornAt_of_linkAt hk i h

theorem not_readAt_of_live {t : ℕ} {i : Fin B} (h : E.liveN t i = true)
    (hb : ¬ E.BornAt t i) : ¬ E.ReadAt t i := by
  obtain ⟨t', rfl, -, hk⟩ := E.liveN_pred_of_not_bornAt h hb
  rintro ⟨k, -, hk', hi⟩
  exact hk ⟨k, hk', hi⟩

/-! ### Stabilizers, pairs and ideal points -/


/-- **The stabilizers of the code of the blocks**: `X` parts in the row space of the `X`-type
checks `HZ`, `Z` parts in the row space of the `Z`-type checks `HX`. -/
def stab : Submodule F2 (Symp Q F2) :=
  CircuitMemory.sumStab (LinearCode.ofGenerator E.HZ) (LinearCode.ofGenerator E.HX)

theorem mem_stab {σ : Symp Q F2} :
    σ ∈ E.stab ↔ Symp.x σ ∈ LinearCode.ofGenerator E.HZ ∧
      Symp.z σ ∈ LinearCode.ofGenerator E.HX :=
  Iff.rfl

/-- **The point prepared by the encoding network of pair `c`** from the tape `ω`
(`SingleShotBlocks.BlockCSS.encPoint`). -/
noncomputable def pairPt (ω : E.Lab → Bool) (c : Fin (Nt + Ni)) : Symp (Q ⊕ Q) F2 :=
  BlockCSS.encPoint (E.enc c) fun o => F2.ofBool (ω (E.lEP c o))

/-- The point a block receives in round `t`: the half of the point of its pair. -/
noncomputable def bornPt (ω : E.Lab → Bool) (t : ℕ) (i : Fin B) : Symp Q F2 :=
  ∑ c, if E.pairRound c = t then
    (if E.pairFst c = i then halfL (E.pairPt ω c) else 0) +
      (if E.pairSnd c = i then halfR (E.pairPt ω c) else 0) else 0

/-- **The transversal `CNOT`s of round `t` on points**: for the transversal `CNOT` of a gate, the
first ancilla block receives the `X` part of the data block, the data block the `Z` part of the
first ancilla block; for the transversal `CNOT` `e` of a link, the target `e.2` receives the `X`
part of the control `e.1`, the control the `Z` part of the target. -/
noncomputable def cnotAdd (t : ℕ) (p : Fin B → Symp Q F2) (i : Fin B) : Symp Q F2 :=
  (∑ k, if E.CnotAt t k then
    (if (E.chain.gate k).anc₁ = i then Symp.mk (Symp.x (p (E.chain.gate k).data)) 0 else 0) +
      (if (E.chain.gate k).data = i then Symp.mk 0 (Symp.z (p (E.chain.gate k).anc₁)) else 0)
    else 0) +
  ∑ k, ∑ e : Fin B × Fin B, if E.LinkAt t k e then
    (if e.2 = i then Symp.mk (Symp.x (p e.1)) 0 else 0) +
      (if e.1 = i then Symp.mk 0 (Symp.z (p e.2)) else 0)
    else 0

/-- **The gate step of round `t` on points**: a block receiving a pair holds its half, every other
block moves by the transversal `CNOT`. -/
noncomputable def gateStep (ω : E.Lab → Bool) (t : ℕ) (p : Fin B → Symp Q F2) (i : Fin B) :
    Symp Q F2 :=
  if E.BornAt t i then E.bornPt ω t i else p i + E.cnotAdd t p i

/-- **The ideal point of block `i` after round `t`** (Gottesman `arXiv:1310.2984v3`, Sections 5–6):
the gate steps of the rounds up to `t`, without the extraction. -/
noncomputable def idealPt (ω : E.Lab → Bool) : ℕ → Fin B → Symp Q F2
  | 0 => E.gateStep ω 0 0
  | t + 1 => E.gateStep ω (t + 1) (idealPt ω t)

theorem x_cnotAdd (t : ℕ) (p : Fin B → Symp Q F2) (i : Fin B) :
    Symp.x (E.cnotAdd t p i) = (∑ k, if E.CnotAt t k ∧ (E.chain.gate k).anc₁ = i then
      Symp.x (p (E.chain.gate k).data) else 0) +
      ∑ k, ∑ e : Fin B × Fin B, if E.LinkAt t k e ∧ e.2 = i then Symp.x (p e.1) else 0 := by
  rw [cnotAdd, map_add, map_sum, map_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    by_cases h1 : E.CnotAt t k <;> by_cases h2 : (E.chain.gate k).anc₁ = i <;>
      by_cases h3 : (E.chain.gate k).data = i <;> simp [h1, h2, h3]
  · refine sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : E.LinkAt t k e <;> by_cases h2 : e.2 = i <;> by_cases h3 : e.1 = i <;>
      simp [h1, h2, h3]

theorem z_cnotAdd (t : ℕ) (p : Fin B → Symp Q F2) (i : Fin B) :
    Symp.z (E.cnotAdd t p i) = (∑ k, if E.CnotAt t k ∧ (E.chain.gate k).data = i then
      Symp.z (p (E.chain.gate k).anc₁) else 0) +
      ∑ k, ∑ e : Fin B × Fin B, if E.LinkAt t k e ∧ e.1 = i then Symp.z (p e.2) else 0 := by
  rw [cnotAdd, map_add, map_sum, map_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    by_cases h1 : E.CnotAt t k <;> by_cases h2 : (E.chain.gate k).anc₁ = i <;>
      by_cases h3 : (E.chain.gate k).data = i <;> simp [h1, h2, h3]
  · refine sum_congr rfl fun k _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h1 : E.LinkAt t k e <;> by_cases h2 : e.2 = i <;> by_cases h3 : e.1 = i <;>
      simp [h1, h2, h3]

/-- The transversal `CNOT`s of the round of the transversal `CNOT` of gate `k` on points. -/
theorem cnotAdd_of_cnotAt {t : ℕ} {k : Fin Nt} (hc : E.CnotAt t k) (p : Fin B → Symp Q F2)
    (i : Fin B) : E.cnotAdd t p i =
      (if (E.chain.gate k).anc₁ = i then Symp.mk (Symp.x (p (E.chain.gate k).data)) 0
        else 0) +
      (if (E.chain.gate k).data = i then Symp.mk 0 (Symp.z (p (E.chain.gate k).anc₁))
        else 0) := by
  rw [cnotAdd, sum_eq_zero fun k' _ => sum_eq_zero fun e _ =>
      ite_eq_right fun h => absurd h (E.not_linkAt_of_cnotAt hc), add_zero,
    sum_eq_single k (fun k' _ hk' => ite_eq_right fun h => hk' (E.cnotAt_eq_of_cnotAt h hc))
      (by simp), ite_eq_left hc]

/-- The transversal `CNOT`s of the round of the link `e` of step `k` on points. -/
theorem cnotAdd_of_linkAt {t : ℕ} {k : Fin Nt} {e : Fin B × Fin B} (hk : E.LinkAt t k e)
    (p : Fin B → Symp Q F2) (i : Fin B) : E.cnotAdd t p i =
      (if e.2 = i then Symp.mk (Symp.x (p e.1)) 0 else 0) +
        (if e.1 = i then Symp.mk 0 (Symp.z (p e.2)) else 0) := by
  rw [cnotAdd, sum_eq_zero fun k' _ => ite_eq_right fun h => absurd hk (E.not_linkAt_of_cnotAt h),
    zero_add, sum_eq_single k (fun k' _ hk' => sum_eq_zero fun e' _ =>
      ite_eq_right fun h => hk' (E.linkAt_unique h hk).1) (by simp),
    sum_eq_single e (fun e' _ he' => ite_eq_right fun h => he' (E.linkAt_unique h hk).2)
      (by simp), ite_eq_left hk]

/-- The point a block receives is the half of the point of its pair. -/
theorem bornPt_eq (ω : E.Lab → Bool) {c : Fin (Nt + Ni)} {i : Fin B}
    (hi : E.pairFst c = i ∨ E.pairSnd c = i) :
    E.bornPt ω (E.pairRound c) i =
      if E.pairFst c = i then halfL (E.pairPt ω c) else halfR (E.pairPt ω c) := by
  rw [bornPt, sum_eq_single c]
  · have hne := E.pairFst_ne_pairSnd c
    rcases hi with rfl | rfl
    · simp [Ne.symm hne]
    · simp [hne]
  · intro c' _ hc'
    by_cases hr : E.pairRound c' = E.pairRound c
    · exact absurd (E.pairRound_injective hr) hc'
    · simp [hr]
  · simp

/-! ### The states of the two pictures -/

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-- The `X` picture without faults after the initial preparation and the first `n` rounds. -/
noncomputable def xSt (ω : E.Lab → Bool) (n : ℕ) : PSt (Qubit B T Q CX CZ) E.Lab :=
  run E.basis (E.initSeg ++ E.roundsUpTo n) 0 ω 0

/-- The `Z` picture without faults after the initial preparation and the first `n` rounds. -/
noncomputable def zSt (ω : E.Lab → Bool) (n : ℕ) : PSt (Qubit B T Q CX CZ) E.Lab :=
  run (fun l => !E.basis l) (E.initSeg ++ E.roundsUpTo n) 0 ω 0

theorem run_initSeg_roundsUpTo_succ (γ : E.Lab → Bool) (ω : E.Lab → Bool) {n : ℕ} (h : n < T)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    run γ (E.initSeg ++ E.roundsUpTo (n + 1)) 0 ω s =
      run γ (E.roundProg ⟨n, h⟩) 0 ω (run γ (E.initSeg ++ E.roundsUpTo n) 0 ω s) := by
  rw [roundsUpTo_succ]
  simp only [h, ↓reduceDIte]
  rw [← List.append_assoc, run_append]

/-- The gate step of a round: read-outs, injections, transversal `CNOT`s of the gate and of the
link, waits. -/
noncomputable def gateBody (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  E.readSeg t ++ E.injSeg t ++ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t

theorem run_roundProg (γ ω : E.Lab → Bool) (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    run γ (E.roundProg t) 0 ω s = run γ (E.extSeg t) 0 ω (run γ (E.gateBody t) 0 ω s) := by
  rw [roundProg, run_append]
  rfl

/-! ### The segments of a round -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem pairEmb_inl (c : Fin (Nt + Ni)) (q : Q) :
    (E.pairEmb c (.inl q) : Qubit B T Q CX CZ) = .inl (E.pairFst c, q) := rfl

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem pairEmb_inr (c : Fin (Nt + Ni)) (q : Q) :
    (E.pairEmb c (.inr q) : Qubit B T Q CX CZ) = .inl (E.pairSnd c, q) := rfl

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
/-- The qubits of the read-out measurements of round `t` are qubits of the blocks read in that
round. -/
theorem supp_measSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.measSeg t)
    {r : Qubit B T Q CX CZ} (hr : r ∈ x.2.supp) : ∃ i q, E.ReadAt t i ∧ r = .inl (i, q) := by
  simp only [measSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    simp only [Op.supp, List.mem_singleton] at hr
    exact ⟨i, q, h, hr⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
/-- The qubits of the injection program of a pair are the qubits of its two blocks. -/
theorem supp_inj {c : Fin (Nt + Ni)} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ encProg (E.enc c) (E.pairEmb c) (E.lEP c) (fun pr => E.lEC c pr.val) ++
      waitProg (E.lI c) (E.pairEmb c) (univ : Finset (Q ⊕ Q)).toList)
    {r : Qubit B T Q CX CZ} (hr : r ∈ x.2.supp) : ∃ o, r = E.pairEmb c o := by
  rcases List.mem_append.1 hx with hx | hx
  · rw [encProg] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
      simp only [Op.supp, List.mem_singleton] at hr
      exact ⟨o, hr⟩
    · obtain ⟨pr, -, rfl⟩ := List.mem_map.1 hx
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with hr | hr
      · exact ⟨_, hr⟩
      · exact ⟨_, hr⟩
  · obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
    simp only [Op.supp, List.mem_singleton] at hr
    exact ⟨o, hr⟩

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem supp_injSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.injSeg t)
    {r : Qubit B T Q CX CZ} (hr : r ∈ x.2.supp) :
    ∃ c o, E.pairRound c = t ∧ r = E.pairEmb c o := by
  simp only [injSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨c, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨o, ho⟩ := E.supp_inj hx hr
    exact ⟨c, o, h, ho⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem cnotSeg_eq_cnotProg {t : Fin T} {k : Fin Nt} (hk : E.CnotAt t k) :
    E.cnotSeg t = cnotProg (fun q => E.cellD t (E.chain.gate k).data q E.gateJ)
      (fun q => .inl ((E.chain.gate k).data, q)) (fun q => .inl ((E.chain.gate k).anc₁, q))
      (fun _ h => (E.chain.gate k).data_ne_anc₁ (Prod.mk.inj (Sum.inl.inj h)).1)
      (univ : Finset Q).toList := by
  rw [cnotSeg, flatMap_eq_of_nodup_mem (List.nodup_finRange Nt) _ (List.mem_finRange k)
    fun k' _ hk' => ite_eq_right fun h => hk' (E.cnotAt_eq_of_cnotAt h hk)]
  exact ite_eq_left hk

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem cnotSeg_eq_nil {t : Fin T} (h : ∀ k, ¬ E.CnotAt t k) : E.cnotSeg t = [] :=
  List.flatMap_eq_nil_iff.2 fun k _ => ite_eq_right (h k)

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem wait_of_mem_gwaitSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.gwaitSeg t) : ∃ r, x.2 = .wait r := by
  simp only [gwaitSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, rfl⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] in
/-- **The injections act pair by pair**: the bits of a qubit of a pair injected in round `t`
are those its own encoding network writes. -/
theorem run_injSeg_v (γ ω : E.Lab → Bool) (t : Fin T)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) {c : Fin (Nt + Ni)} (hc : E.pairRound c = t)
    (o : Q ⊕ Q) : (run γ (E.injSeg t) 0 ω s).v (E.pairEmb c o) =
      (run γ (encProg (E.enc c) (E.pairEmb c) (E.lEP c) (fun pr => E.lEC c pr.val)) 0 ω s).v
        (E.pairEmb c o) := by
  have hsup : ∀ a ∈ List.finRange (Nt + Ni),
      ∀ x ∈ (if E.pairRound a = t then
        encProg (E.enc a) (E.pairEmb a) (E.lEP a) (fun pr => E.lEC a pr.val) ++
          waitProg (E.lI a) (E.pairEmb a) (univ : Finset (Q ⊕ Q)).toList else []),
      ∀ r ∈ x.2.supp, E.pairRound a = t ∧ ∃ o, r = E.pairEmb a o := by
    intro a _ x hx r hr
    split_ifs at hx with h
    · exact ⟨h, E.supp_inj hx hr⟩
    · simp at hx
  have hdisj : ∀ a ∈ List.finRange (Nt + Ni), ∀ b ∈ List.finRange (Nt + Ni), a ≠ b →
      ∀ r, (E.pairRound a = t ∧ ∃ o, r = E.pairEmb a o) →
        ¬ (E.pairRound b = t ∧ ∃ o, r = E.pairEmb b o) := by
    rintro a - b - hab r ⟨ha, -⟩ ⟨hb, -⟩
    exact hab (E.pairRound_injective (ha.trans hb.symm))
  have h := run_flatMap_local γ (List.nodup_finRange (Nt + Ni)) _ _ hsup hdisj
    (E.nodup_injSeg t) 0 ω s (List.mem_finRange c)
  rw [injSeg, h.1 _ ⟨hc, o, rfl⟩, ite_eq_left hc, run_append,
    run_zero_of_waits _ (fun x hx => ?_)]
  obtain ⟨o', -, rfl⟩ := List.mem_map.1 hx
  exact ⟨_, rfl⟩

omit [Fintype CX] [Fintype CZ] in
/-- **The boundary waits without faults are the identity**: the read-out segment of round `t`
runs without faults as its read-out measurements. -/
theorem run_readSeg_zero (γ ω : E.Lab → Bool) (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    run γ (E.readSeg t) 0 ω s = run γ (E.measSeg t) 0 ω s := by
  rw [readSeg, run_append, run_zero_of_waits _ (P := E.bwSeg t) ?_]
  intro x hx
  obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
  split_ifs at hx
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, rfl⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] in
/-- The read-outs and injections of round `t` leave the blocks that are neither read nor
receive a pair. -/
theorem run_readInj_v (γ ω : E.Lab → Bool) (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab)
    {j : Fin B} (hj : ¬ E.ReadAt t j) (hj' : ¬ E.BornAt t j) (q : Q) :
    (run γ (E.readSeg t ++ E.injSeg t) 0 ω s).v (.inl (j, q)) = s.v (.inl (j, q)) := by
  rw [run_append, run_readSeg_zero, ← run_append]
  refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => ?_
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i', q'', hi', he⟩ := E.supp_measSeg hx hr
    simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    exact hj (he.1 ▸ hi')
  · obtain ⟨c, o, hc, he⟩ := E.supp_injSeg hx hr
    refine hj' ⟨c, hc, ?_⟩
    rcases o with o | o <;>
      simp only [pairEmb_inl, pairEmb_inr, Sum.inl.injEq, Prod.mk.injEq] at he
    · exact Or.inl he.1.symm
    · exact Or.inr he.1.symm

omit [Fintype CX] [Fintype CZ] in
/-- **A transversal `CNOT`** from block `a` to block `c` without faults, in the picture `γ` in
which it has basis `b`, on the bit of qubit `q` of block `i`: the target gains the control for
`b = false`, the control gains the target for `b = true`. -/
theorem bf_run_cnotProg_block (γ ω : E.Lab → Bool) (b : Bool)
    (hγ : ∀ t i q, γ (E.cellD t i q E.gateJ) = b) (t : Fin T) {a c : Fin B} (hac : a ≠ c)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) (i : Fin B) (q : Q) :
    F2.ofBool ((run γ (cnotProg (fun q => E.cellD t a q E.gateJ) (fun q => .inl (a, q))
      (fun q => .inl (c, q)) (fun _ h => hac (Prod.mk.inj (Sum.inl.inj h)).1)
      (univ : Finset Q).toList) 0 ω s).v (.inl (i, q))) = F2.ofBool (s.v (.inl (i, q))) +
      if (if b then a else c) = i then F2.ofBool (s.v (.inl (if b then c else a, q))) else 0 := by
  rw [← toF_apply, toF_run_cnotProg γ ω _ _ _ _ b (fun q _ => hγ _ _ _) (fun q _ q' _ he => by
      cases b <;> simp_all [cnotSrc, cnotDst]), sum_map_toList,
    sum_eq_single q (fun q' _ hq' => by cases b <;> simp [cnotDst, hq']) (by simp), toF_apply]
  cases b <;> simp only [cnotDst, cnotSrc, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq,
    Prod.mk.injEq, and_true, toF_apply]

omit [Fintype CX] [Fintype CZ] in
/-- **The gate step on a live block receiving no pair**, in the picture `γ` in which the
transversal `CNOT`s have basis `b`: the block moves by the transversal `CNOT` of the gate and by
that of the link (the target gains the control for `b = false`, the control gains the target for
`b = true`). -/
theorem blockBits_gateBody (γ ω : E.Lab → Bool) (b : Bool)
    (hγ : ∀ t i q, γ (E.cellD t i q E.gateJ) = b) (t : Fin T)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) {i : Fin B} (hl : E.liveN t i = true)
    (hb : ¬ E.BornAt t i) :
    blockBits (run γ (E.gateBody t) 0 ω s) i = blockBits s i +
      (∑ k, if E.CnotAt t k ∧
          (if b then (E.chain.gate k).data else (E.chain.gate k).anc₁) = i then
        blockBits s (if b then (E.chain.gate k).anc₁ else (E.chain.gate k).data) else 0) +
      ∑ k, ∑ e : Fin B × Fin B, if E.LinkAt t k e ∧ (if b then e.1 else e.2) = i then
        blockBits s (if b then e.2 else e.1) else 0 := by
  funext q
  simp only [Pi.add_apply, Finset.sum_apply, ite_apply, Pi.zero_apply, blockBits]
  rw [gateBody, run_append, run_zero_of_waits _ (fun x hx => E.wait_of_mem_gwaitSeg hx),
    run_append, run_append]
  have hi := E.run_readInj_v γ ω t s (E.not_readAt_of_live hl hb) hb q
  by_cases hk : ∃ k, E.CnotAt t k
  · obtain ⟨k, hk⟩ := hk
    have hnl : ∀ k' e, ¬ E.LinkAt t k' e := fun k' e => E.not_linkAt_of_cnotAt hk
    rw [E.linkSeg_eq_nil hnl, run_nil,
      sum_eq_zero fun k' _ => sum_eq_zero fun e _ => ite_eq_right fun h => hnl k' e h.1,
      add_zero, sum_eq_single k (fun k' _ hk' => ite_eq_right fun h =>
        hk' (E.cnotAt_eq_of_cnotAt h.1 hk)) (by simp), E.cnotSeg_eq_cnotProg hk,
      E.bf_run_cnotProg_block γ ω b hγ t, hi]
    congr 1
    have hs := fun j => E.run_readInj_v γ ω t s (E.not_readAt_of_cnotAt hk j)
      (E.not_bornAt_of_cnotAt hk j) q
    simp only [hk, true_and, hs]
  · simp only [not_exists] at hk
    rw [E.cnotSeg_eq_nil hk, run_nil, sum_eq_zero fun k _ => ite_eq_right fun h => hk k h.1,
      add_zero]
    by_cases hl' : ∃ k e, E.LinkAt t k e
    · obtain ⟨k, e, hke⟩ := hl'
      rw [sum_eq_single k (fun k' _ hk' => sum_eq_zero fun e' _ => ite_eq_right fun h =>
          hk' (E.linkAt_unique h.1 hke).1) (by simp),
        sum_eq_single e (fun e' _ he' => ite_eq_right fun h => he' (E.linkAt_unique h.1 hke).2)
          (by simp), E.linkSeg_eq hke, E.bf_run_cnotProg_block γ ω b hγ t, hi]
      congr 1
      have hs := fun j => E.run_readInj_v γ ω t s (E.not_readAt_of_linkAt hke j)
        (E.not_bornAt_of_linkAt hke j) q
      simp only [hke, true_and, hs]
    · simp only [not_exists] at hl'
      rw [E.linkSeg_eq_nil hl', run_nil,
        sum_eq_zero fun k _ => sum_eq_zero fun e _ => ite_eq_right fun h => hl' k e h.1,
        add_zero, hi]

omit [Fintype CX] [Fintype CZ] in
/-- **The gate step in the `X` picture on a qubit of a pair injected in round `t`**: the bit its
encoding network writes. -/
theorem bf_run_gateBody_pair_x (ω : E.Lab → Bool) (t : Fin T)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) {c : Fin (Nt + Ni)} (hc : E.pairRound c = t)
    (o : Q ⊕ Q) :
    F2.ofBool ((run E.basis (E.gateBody t) 0 ω s).v (E.pairEmb c o)) = Symp.x (E.pairPt ω c) o := by
  rw [gateBody, run_append, run_zero_of_waits _ (fun x hx => E.wait_of_mem_gwaitSeg hx),
    run_append, E.linkSeg_eq_nil (E.not_linkAt_of_bornAt ⟨c, hc, Or.inl rfl⟩), run_nil,
    run_append, E.cnotSeg_eq_nil (E.not_cnotAt_of_bornAt ⟨c, hc, Or.inl rfl⟩), run_nil,
    run_append, E.run_injSeg_v _ ω t _ hc o, ← toF_apply,
    toF_run_encProg_x _ _ _ (E.encBasis c)]
  rfl

omit [Fintype CX] [Fintype CZ] in
/-- **The gate step in the `Z` picture on a qubit of a pair injected in round `t`**. -/
theorem bf_run_gateBody_pair_z (ω : E.Lab → Bool) (t : Fin T)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) {c : Fin (Nt + Ni)} (hc : E.pairRound c = t)
    (o : Q ⊕ Q) :
    F2.ofBool ((run (fun l => !E.basis l) (E.gateBody t) 0 ω s).v (E.pairEmb c o)) =
      Symp.z (E.pairPt ω c) o := by
  rw [gateBody, run_append, run_zero_of_waits _ (fun x hx => E.wait_of_mem_gwaitSeg hx),
    run_append, E.linkSeg_eq_nil (E.not_linkAt_of_bornAt ⟨c, hc, Or.inl rfl⟩), run_nil,
    run_append, E.cnotSeg_eq_nil (E.not_cnotAt_of_bornAt ⟨c, hc, Or.inl rfl⟩), run_nil,
    run_append, E.run_injSeg_v _ ω t _ hc o, ← toF_apply,
    toF_run_encProg_z _ _ _ (E.encBasis c)]
  rfl

omit [Fintype CX] [Fintype CZ] in
theorem blockBits_gateBody_bornAt_x (ω : E.Lab → Bool) (t : Fin T)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) {i : Fin B} (hb : E.BornAt t i) :
    blockBits (run E.basis (E.gateBody t) 0 ω s) i = Symp.x (E.bornPt ω t i) := by
  obtain ⟨c, hc, hi⟩ := hb
  rw [← hc, E.bornPt_eq ω hi]
  funext q
  rcases hi with rfl | rfl
  · rw [ite_eq_left rfl, x_halfL]
    exact E.bf_run_gateBody_pair_x ω t s hc (.inl q)
  · rw [ite_eq_right (E.pairFst_ne_pairSnd c), x_halfR]
    exact E.bf_run_gateBody_pair_x ω t s hc (.inr q)

omit [Fintype CX] [Fintype CZ] in
theorem blockBits_gateBody_bornAt_z (ω : E.Lab → Bool) (t : Fin T)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) {i : Fin B} (hb : E.BornAt t i) :
    blockBits (run (fun l => !E.basis l) (E.gateBody t) 0 ω s) i =
      Symp.z (E.bornPt ω t i) := by
  obtain ⟨c, hc, hi⟩ := hb
  rw [← hc, E.bornPt_eq ω hi]
  funext q
  rcases hi with rfl | rfl
  · rw [ite_eq_left rfl, z_halfL]
    exact E.bf_run_gateBody_pair_z ω t s hc (.inl q)
  · rw [ite_eq_right (E.pairFst_ne_pairSnd c), z_halfR]
    exact E.bf_run_gateBody_pair_z ω t s hc (.inr q)

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The qubits of the extraction of a block: its data qubits and its ancillas of the round. -/
theorem supp_extBlk_blockQ {t : Fin T} {i : Fin B} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.extBlk t i) {r : Qubit B T Q CX CZ} (hr : r ∈ x.2.supp) :
    (∃ q, r = .inl (i, q)) ∨ ∃ a, r = .inr (t, i, a) := by
  have hidle : ∀ J, ∀ x ∈ E.idleStep t i J, ∀ r ∈ x.2.supp, ∃ q, r = .inl (i, q) := by
    intro J x hx r hr
    unfold idleStep at hx
    split_ifs at hx
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      simp only [Op.supp, List.mem_singleton] at hr
      exact ⟨q, hr⟩
    · simp at hx
  rw [extBlk] at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨J, -, hJ⟩ := List.mem_flatMap.1 hx
      exact Or.inl (hidle J x hJ r hr)
    · obtain ⟨j, -, hj⟩ := mem_progUpTo _ _ _ _ hx
      rcases mem_supp_of_mem_layer hj hr with ⟨a, he⟩ | ⟨q, he⟩
      · exact Or.inr ⟨a, he.symm⟩
      · exact Or.inl ⟨q, he.symm⟩
  · obtain ⟨J, -, hJ⟩ := List.mem_flatMap.1 hx
    exact Or.inl (hidle _ x hJ r hr)

/-- **The extraction of a block is its slot**: the idle steps are waits. -/
theorem run_extBlk (γ ω : E.Lab → Bool) (t : Fin T) (i : Fin B)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    run γ (E.extBlk t i) 0 ω s = run γ (slotProg (cssH E.HX E.HZ) (cssτ E.τX E.τZ)
      (E.slotLab t i) (slotQubits t i)) 0 ω s := by
  have hw : ∀ J, ∀ x ∈ E.idleStep t i J, ∃ r, x.2 = .wait r := by
    intro J x hx
    unfold idleStep at hx
    split_ifs at hx
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, rfl⟩
    · simp at hx
  rw [extBlk, run_append, run_append,
    run_zero_of_waits γ (P := (List.range (E.slot i * E.S₀)).flatMap (E.idleStep t i))
      (fun x hx => by obtain ⟨J, -, hJ⟩ := List.mem_flatMap.1 hx; exact hw _ x hJ),
    run_zero_of_waits γ (P := (List.range (E.s * E.S₀ - (E.slot i + 1) * E.S₀)).flatMap
      fun J => E.idleStep t i ((E.slot i + 1) * E.S₀ + J))
      (fun x hx => by obtain ⟨J, -, hJ⟩ := List.mem_flatMap.1 hx; exact hw _ x hJ)]

/-- **The extraction acts block by block.** -/
theorem run_extSeg_local (γ ω : E.Lab → Bool) (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab)
    {i : Fin B} (hl : E.live t i = true) :
    (∀ q, (run γ (E.extSeg t) 0 ω s).v (.inl (i, q)) =
      (run γ (E.extBlk t i) 0 ω s).v (.inl (i, q))) ∧
    ∀ y ∈ (E.extBlk t i).map Prod.fst,
      (run γ (E.extSeg t) 0 ω s).r y = (run γ (E.extBlk t i) 0 ω s).r y := by
  have hsup : ∀ a ∈ List.finRange B, ∀ x ∈ (if E.live t a = true then E.extBlk t a else []),
      ∀ r ∈ x.2.supp, E.live t a = true ∧ ((∃ q, r = .inl (a, q)) ∨ ∃ c, r = .inr (t, a, c)) := by
    intro a _ x hx r hr
    split_ifs at hx with h
    · exact ⟨h, E.supp_extBlk_blockQ hx hr⟩
    · simp at hx
  have hdisj : ∀ a ∈ List.finRange B, ∀ b ∈ List.finRange B, a ≠ b →
      ∀ r : Qubit B T Q CX CZ,
        (E.live t a = true ∧ ((∃ q, r = .inl (a, q)) ∨ ∃ c, r = .inr (t, a, c))) →
        ¬ (E.live t b = true ∧ ((∃ q, r = .inl (b, q)) ∨ ∃ c, r = .inr (t, b, c))) := by
    rintro a - b - hab r ⟨-, ⟨q, rfl⟩ | ⟨c, rfl⟩⟩ ⟨-, ⟨q', h⟩ | ⟨c', h⟩⟩
    · exact hab (Prod.mk.inj (Sum.inl.inj h)).1
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hab (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1
  have h := run_flatMap_local γ (List.nodup_finRange B) _ _ hsup hdisj (E.nodup_extSeg t) 0 ω s
    (List.mem_finRange i)
  rw [ite_eq_left hl] at h
  exact ⟨fun q => h.1 _ ⟨hl, Or.inl ⟨q, rfl⟩⟩, h.2⟩

/-- The stabilizer the extraction of block `i` in round `t` adds in the `X` picture: the
combination of the `X`-type checks with the preparation bits of their ancillas. -/
def extX (ω : E.Lab → Bool) (t : Fin T) (i : Fin B) : Q → F2 :=
  fun q => ∑ c, E.HZ c q * F2.ofBool (ω (E.cellA t i (.inr c) (firstStep E.evenOrder.two_le)))

/-- The stabilizer the extraction of block `i` in round `t` adds in the `Z` picture. -/
def extZ (ω : E.Lab → Bool) (t : Fin T) (i : Fin B) : Q → F2 :=
  fun q => ∑ c, E.HX c q * F2.ofBool (ω (E.cellA t i (.inl c) (firstStep E.evenOrder.two_le)))

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CX] in
theorem extX_mem (ω : E.Lab → Bool) (t : Fin T) (i : Fin B) :
    E.extX ω t i ∈ LinearCode.ofGenerator E.HZ :=
  LinearCode.mem_ofGenerator.2 ⟨fun c => F2.ofBool (ω (E.cellA t i (.inr c)
    (firstStep E.evenOrder.two_le))), funext fun q => by
      simp [extX, Matrix.vecMul, dotProduct, mul_comm]⟩

omit [DecidableEq CX] [DecidableEq CZ] [Fintype CZ] in
theorem extZ_mem (ω : E.Lab → Bool) (t : Fin T) (i : Fin B) :
    E.extZ ω t i ∈ LinearCode.ofGenerator E.HX :=
  LinearCode.mem_ofGenerator.2 ⟨fun c => F2.ofBool (ω (E.cellA t i (.inl c)
    (firstStep E.evenOrder.two_le))), funext fun q => by
      simp [extZ, Matrix.vecMul, dotProduct, mul_comm]⟩

/-- **The extraction in the `X` picture** adds the stabilizer `extX` to a live block. -/
theorem blockBits_extSeg_x (ω : E.Lab → Bool) (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab)
    {i : Fin B} (hl : E.live t i = true) :
    blockBits (run E.basis (E.extSeg t) 0 ω s) i = blockBits s i + E.extX ω t i := by
  funext q
  rw [blockBits, (E.run_extSeg_local _ ω t s hl).1 q, E.run_extBlk]
  exact (slot_run_zero_x_of_evenOrder E.evenOrder (E.slotLab_injective t i)
    (E.slotBasis t i) ω s).2 q

/-- **The extraction in the `Z` picture** adds the stabilizer `extZ` to a live block. -/
theorem blockBits_extSeg_z (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (ω : E.Lab → Bool)
    (t : Fin T) (s : PSt (Qubit B T Q CX CZ) E.Lab) {i : Fin B} (hl : E.live t i = true) :
    blockBits (run (fun l => !E.basis l) (E.extSeg t) 0 ω s) i = blockBits s i + E.extZ ω t i := by
  funext q
  rw [blockBits, (E.run_extSeg_local _ ω t s hl).1 q, E.run_extBlk]
  exact (slot_run_zero_z_of_evenOrder E.evenOrder hcomm (E.slotLab_injective t i)
    (E.slotBasis t i) ω s).2 q

end Spec

end SingleShotBlocks.Phys
