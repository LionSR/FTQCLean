/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedFaultSupport
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Identity slots in a serial addressed schedule

A fixed set of sites is live throughout the stage. Each tick runs one
addressed gate and an identity on every other live site. The order of
operations within a tick places the active gate first.

A replacement of one identity can be absorbed into the next touching
gate, or into the last touching gate if no later one exists. This is
equality of the entire matrix for a fixed environment index.
-/

open Matrix ManyBody
open scoped Kronecker

namespace FTQCLean.AddressedIdle

open AddressedFaultSupport (Gate eval eval_append)

variable {S G : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]

/-- A physical identity with one declared wire available to its replacement. -/
def identity (s : S) : Gate X where
  ports := {s}
  op := 1
  unitary := one_mem _
  supported := one_mem _

/-- Each wire in the fixed live set has exactly one slot per tick. -/
def idleSites (live : Finset S) (g : Gate X) : Finset S := live \ g.ports

/-- Choose an order for the disjoint slots, with the active gate first. -/
noncomputable def clock (live : Finset S) (gs : List (Gate X)) : List (Gate X) :=
  gs.flatMap fun g => g :: ((idleSites live g).toList.map fun s => identity s)

theorem eval_clock (live : Finset S) (gs : List (Gate X)) :
    eval (clock live gs) = eval gs := by
  have idles (wires : List S) : eval (wires.map fun s => identity (X := X) s) = 1 := by
    induction wires with
    | nil => rfl
    | cons s wires ih =>
      change eval (wires.map fun t => identity t) * (identity (X := X) s).op = 1
      rw [ih, Matrix.one_mul]
      rfl
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change eval ((g :: (idleSites live g).toList.map fun s => identity s) ++ clock live gs) =
      eval (g :: gs)
    rw [eval_append, eval, idles, ih, Matrix.one_mul, eval]

/-- Distinct ticks on the same wire are distinct fault locations.
Membership in the fixed live set rules out moving past allocation or discard. -/
structure Slot (live : Finset S) (address : G → Gate X) (gs : List G) where
  tick : Fin gs.length
  wire : S
  idle : wire ∈ idleSites live (address gs[tick.val])

/-- The chronological tick matrix with precisely the selected identity
replaced. All live wires and outputs remain in the configuration type. -/
noncomputable def Slot.run {live : Finset S} {address : G → Gate X} {gs : List G}
    (j : Slot live address gs) (E : Matrix (Config X) (Config X) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  let g := address gs[j.tick.val]
  let localTick := ((idleSites live g).toList.foldl
    (fun U s => (if s = j.wire then E else 1) * U) g.op)
  eval (clock live ((gs.drop (j.tick.val + 1)).map address)) * localTick *
    eval (clock live ((gs.take j.tick.val).map address))

private theorem fold_idle (wires : List S) (s : S) (E U : Matrix (Config X) (Config X) ℂ)
    (h : s ∉ wires) :
    wires.foldl (fun V t => (if t = s then E else 1) * V) U = U := by
  induction wires with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.mem_cons, not_or] at h
    simpa only [List.foldl_cons, ite_eq_right (Ne.symm h.1), Matrix.one_mul] using ih h.2

private theorem fold_fault (wires : List S) (s : S) (E U : Matrix (Config X) (Config X) ℂ)
    (hn : wires.Nodup) (hs : s ∈ wires) :
    wires.foldl (fun V t => (if t = s then E else 1) * V) U = E * U := by
  induction wires with
  | nil => simp at hs
  | cons t ts ih =>
    rw [List.nodup_cons] at hn
    rcases List.mem_cons.mp hs with rfl | hs
    · simpa only [List.foldl_cons, eq_self, ite_true] using fold_idle ts s E (E * U) hn.1
    · have hne : t ≠ s := fun h => hn.1 (h.symm ▸ hs)
      simpa only [List.foldl_cons, ite_eq_right hne, Matrix.one_mul] using ih hn.2 hs

/-- Erase all ideal identities, retaining the fault immediately after its tick's
active gate. This also gives the no-fault equality by setting the replacement to one. -/
theorem Slot.run_eq {live : Finset S} {address : G → Gate X} {gs : List G}
    (j : Slot live address gs) (E : Matrix (Config X) (Config X) ℂ) :
    j.run E = eval ((gs.drop (j.tick.val + 1)).map address) * E *
      eval ((gs.take (j.tick.val + 1)).map address) := by
  dsimp only [Slot.run]
  rw [eval_clock, eval_clock, fold_fault _ _ _ _ (Finset.nodup_toList _)]
  · rw [List.take_succ_eq_append_getElem j.tick.isLt, List.map_append, eval_append]
    simp [eval, Matrix.mul_assoc]
  · exact Finset.mem_toList.mpr j.idle

/-- Even when the clock contains a named idle, leaving it ideal has
exactly the original stage matrix. -/
theorem Slot.run_one {live : Finset S} {address : G → Gate X} {gs : List G}
    (j : Slot live address gs) : j.run 1 = eval (gs.map address) := by
  rw [j.run_eq, Matrix.mul_one, ← eval_append, ← List.map_append, List.take_append_drop]

/-- A local operator commutes through a chronological gap that omits its wire. -/
theorem commute_gap (address : G → Gate X) (gap : List G) {s : S}
    {E : Matrix (Config X) (Config X) ℂ} (hE : E ∈ ManyBody.supportedOperators X {s})
    (hd : ∀ g ∈ gap, s ∉ (address g).ports) :
    Commute (eval (gap.map address)) E := by
  induction gap with
  | nil => exact Commute.one_left _
  | cons g tail ih =>
    have ht := ih fun v hv => hd v (List.mem_cons_of_mem _ hv)
    have hg : Disjoint (address g).ports {s} := by simpa using hd g List.mem_cons_self
    exact ht.mul_left (commute_of_mem_supportedOperators_of_disjoint (address g).supported hE hg)

/-- One supported replacement of a real gate in the original stage. -/
structure Replacement (address : G → Gate X) (gs : List G) where
  before : List G
  gate : G
  after : List G
  cut : gs = before ++ gate :: after
  op : Matrix (Config X) (Config X) ℂ
  supported : op ∈ ManyBody.supportedOperators X (address gate).ports

/-- Run the original addressed stage with only this gate replaced. -/
def Replacement.run {address : G → Gate X} {gs : List G} (r : Replacement address gs) :
    Matrix (Config X) (Config X) ℂ :=
  eval (r.after.map address) * r.op * eval (r.before.map address)

/-- Split a chronological list at the first addressed use of a wire. -/
theorem exists_first_touch (address : G → Gate X) (gs : List G) (s : S)
    (h : ∃ g ∈ gs, s ∈ (address g).ports) :
    ∃ pre g post, gs = pre ++ g :: post ∧ s ∈ (address g).ports ∧
      ∀ v ∈ pre, s ∉ (address v).ports := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    by_cases hg : s ∈ (address g).ports
    · exact ⟨[], g, gs, rfl, hg, by simp⟩
    · obtain ⟨v, hv, ht⟩ := h
      have hv' : v ∈ gs := (List.mem_cons.mp hv).resolve_left (fun he => hg (he ▸ ht))
      obtain ⟨pre, w, post, hcut, hw, hpre⟩ := ih ⟨v, hv', ht⟩
      exact ⟨g :: pre, w, post, congrArg (List.cons g) hcut, hw, by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hg
        · exact hpre u hu⟩

/-- Absorb an idle replacement at a cut into the first subsequent touching
gate, or into the last preceding touch if there is no subsequent one.
Only the ports of the absorbing gate are used. -/
theorem relocate (address : G → Gate X) (pre post : List G) {s : S}
    {E : Matrix (Config X) (Config X) ℂ} (hE : E ∈ ManyBody.supportedOperators X {s})
    (ht : ∃ g ∈ pre ++ post, s ∈ (address g).ports) :
    ∃ r : Replacement address (pre ++ post),
      r.run = eval (post.map address) * E * eval (pre.map address) := by
  by_cases later : ∃ g ∈ post, s ∈ (address g).ports
  · obtain ⟨gap, g, after, hcut, hg, hd⟩ := exists_first_touch address post s later
    let r : Replacement address (pre ++ post) :=
      ⟨pre ++ gap, g, after, by rw [hcut, List.append_assoc], (address g).op * E,
        mul_mem (address g).supported
          (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr hg) hE)⟩
    refine ⟨r, ?_⟩
    simp only [r, Replacement.run, List.map_append, eval_append]
    rw [hcut, List.map_append, eval_append, List.map_cons, eval]
    simp only [Matrix.mul_assoc, (commute_gap address gap hE hd).eq]
  · have prev : ∃ g ∈ pre.reverse, s ∈ (address g).ports := by
      obtain ⟨g, hm, hg⟩ := ht
      exact ⟨g, List.mem_reverse.mpr ((List.mem_append.mp hm).resolve_right
        (fun h => later ⟨g, h, hg⟩)), hg⟩
    obtain ⟨revGap, g, revBefore, hcut, hg, hd⟩ := exists_first_touch address pre.reverse s prev
    have hpre : pre = revBefore.reverse ++ g :: revGap.reverse := by
      simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using
        congrArg List.reverse hcut
    let r : Replacement address (pre ++ post) :=
      ⟨revBefore.reverse, g, revGap.reverse ++ post, by rw [hpre, List.append_assoc]; rfl,
        E * (address g).op, mul_mem
          (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr hg) hE)
              (address g).supported⟩
    refine ⟨r, ?_⟩
    have hgap := commute_gap address revGap.reverse hE (fun v hv => hd v (List.mem_reverse.mp hv))
    simp only [r, Replacement.run, List.map_append, eval_append]
    rw [hpre, List.map_append, eval_append, List.map_cons, eval]
    simpa only [Matrix.mul_assoc] using
      congrArg (fun M => eval (post.map address) * M *
        ((address g).op * eval (revBefore.reverse.map address))) hgap.eq

/-- Any declared idle on a wire that the stage touches has an exact physical
gate replacement in that same stage. No addition to the gate's ports is needed. -/
theorem Slot.relocate {live : Finset S} {address : G → Gate X} {gs : List G}
    (j : Slot live address gs) {E : Matrix (Config X) (Config X) ℂ}
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (ht : ∃ g ∈ gs, j.wire ∈ (address g).ports) :
    ∃ r : Replacement address gs, r.run = j.run E := by
  let n := j.tick.val + 1
  have hsplit : gs.take n ++ gs.drop n = gs := List.take_append_drop n gs
  obtain ⟨r, hr⟩ := AddressedIdle.relocate address (gs.take n) (gs.drop n) hE (hsplit.symm ▸ ht)
  exact ⟨⟨r.before, r.gate, r.after, hsplit.symm.trans r.cut, r.op, r.supported⟩,
    hr.trans (j.run_eq E).symm⟩

/-- An unused live wire carries its fault to the output unchanged as a
local operator. Its output boundary still determines what is observable. -/
theorem Slot.run_untouched {live : Finset S} {address : G → Gate X} {gs : List G}
    (j : Slot live address gs) {E : Matrix (Config X) (Config X) ℂ}
    (hE : E ∈ ManyBody.supportedOperators X {j.wire}) (hu : ∀ g ∈ gs, j.wire ∉ (address g).ports) :
    j.run E = E * eval (gs.map address) := by
  rw [j.run_eq, Matrix.mul_assoc, ← Matrix.mul_assoc,
    (commute_gap address _ hE (fun g hg => hu g (List.mem_of_mem_drop hg))).eq, Matrix.mul_assoc,
    ← eval_append, ← List.map_append, List.take_append_drop]

/-- A held register may carry a disturbance all the way to an output
boundary when the other register is the only one that is addressed.
The suffix may include the amplitude operator for a fixed readout. -/
theorem spectator_boundary {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (before after : Matrix A A ℂ) (E : Matrix B B ℂ) :
    (after ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ E) *
        (before ⊗ₖ (1 : Matrix B B ℂ)) =
      ((1 : Matrix A A ℂ) ⊗ₖ E) * ((after * before) ⊗ₖ (1 : Matrix B B ℂ)) := by
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end FTQCLean.AddressedIdle
