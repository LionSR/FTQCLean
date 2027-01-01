/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Capacity
import FTQCLean.Machine.Schedule

/-!
# Transport accounting for `AtomArray.Machine`

We use the machine's actual validity checks, timing, emitted circuit and branch matrices.
A valid schedule supplies a list of links that bounds Schmidt-rank growth for **every**
measurement record. Its capacity depends on displacements and gate spans, without a model
relating travel to elapsed nanoseconds.
-/

open Finset Matrix

namespace AtomArray.Transport

variable {ι : Type} [Fintype ι] [DecidableEq ι] {params : Params}
  {p q s : ι → Point} {E F : List Link} {m m' : FlatCircuit ι}

/-- Every measurement record of the emitted circuit obeys the same cut bounds. -/
def AllBranches (p q : ι → Point) (E : List Link) (m : FlatCircuit ι) : Prop :=
  ∀ r, Acts p q E (m.branchOp r)

theorem AllBranches.append (h : AllBranches p q E m) (h' : AllBranches q s F m') :
    AllBranches p s (E ++ F) (m ++ m') := by
  intro r
  rw [FlatCircuit.branchOp_append]
  exact (h _).comp (h' _)

/-- Single-site gates and single-site measurements, including postselection. -/
theorem AllBranches.local (p : ι → Point) (hm : ∀ g ∈ m, g.support.card ≤ 1) :
    AllBranches p p [] m := by
  induction m with
  | nil => exact fun _ ↦ Acts.one p
  | cons g m ih =>
    have hg := hm g List.mem_cons_self
    have ht := ih fun i hi ↦ hm i (List.mem_cons_of_mem _ hi)
    intro r
    cases g with
    | gate g =>
      rw [FlatCircuit.branchOp]
      exact (Acts.single p g.isSupportedOn_toMatrix hg).comp (ht _)
    | mpp P =>
      rw [FlatCircuit.branchOp]
      exact (Acts.single p (P.isSupportedOn_measProj _) hg).comp (ht _)

private theorem pulse_branches (p : ι → Point) {ps : List (ι × ι)}
    (hd : (ps.flatMap fun a ↦ [a.1, a.2]).Nodup) :
    AllBranches p p (pulseLinks p ps) (emitRydberg ps) := by
  induction ps with
  | nil => exact fun _ ↦ Acts.one p
  | cons a ps ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hd
    have hne := hd.1.1
    unfold emitRydberg
    simp only [List.filterMap_cons, dite_eq_left hne]
    intro r
    rw [FlatCircuit.branchOp]
    exact (Acts.cz p hne).comp (ih hd.2.2 _)

/-- A move contributes one link per atom. A Rydberg pulse contributes one per CZ. -/
noncomputable def stepLinks (c : Conf ι) : Op ι → List Link
  | .move q _ => moveLinks c.pos q
  | .rydberg ps => pulseLinks c.pos ps
  | _ => []

/-- A move contributes twice the largest coordinate displacement, a matching once its
largest coordinate span. -/
noncomputable def stepBudget (c : Conf ι) : Op ι → ℕ
  | .move q _ => 2 * reach (moveLinks c.pos q)
  | .rydberg ps => reach (pulseLinks c.pos ps)
  | _ => 0

theorem next_injective {c : Conf ι} {op : Op ι} (hp : Function.Injective c.pos)
    (hs : 0 < params.minSep) (hv : (Machine params ι).valid c op = true) :
    Function.Injective (Conf.pos ((Machine params ι).next c op)) := by
  cases op with
  | move q ns =>
    change Function.Injective q
    intro a b he
    by_contra hne
    simp only [Machine, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hab := hv.2 a b hne
    simp only [nonCrossingPairB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, he] at hab
    omega
  | _ => exact hp

/-- The Raman checker only permits instructions with singleton or empty support. -/
theorem raman_support {c : Conf ι} {gs : List (CliffordGate ι)}
    (hv : (Machine params ι).valid c (.raman gs) = true) :
    ∀ g ∈ gs.map CircuitInstr.gate, g.support.card ≤ 1 := by
  simp only [Machine, Bool.and_eq_true, List.all_eq_true] at hv
  intro i hi
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hi
  have hg' := hv.1 g hg
  cases g with
  | pauli P => exact of_decide_eq_true (show decide (P.weight ≤ 1) = true from hg')
  | _ => simp [isSingleQubitRaman] at hg' ⊢

/-- The interacting pairs of one step. Transport and measurements
act separately on each site when the site labels are held fixed. -/
def matchingPairs : Op ι → List (ι × ι)
  | .rydberg ps => ps
  | _ => []

/-- Rank cost in any auxiliary placement of the atom labels. This
also covers movement, whose emitted quantum operation is identity. -/
theorem emitted_branches {c : Conf ι} {op : Op ι}
    (hv : (Machine params ι).valid c op = true) (p : ι → Point) :
    AllBranches p p (pulseLinks p (matchingPairs op)) ((Machine params ι).emit c op) := by
  cases op with
  | move | wait => exact fun _ ↦ Acts.one p
  | rydberg ps =>
    simp only [Machine, validRydbergB, Bool.and_eq_true] at hv
    exact pulse_branches p (nodupB_sound hv.1.1)
  | raman gs => exact AllBranches.local _ (raman_support hv)
  | measure qs =>
    refine AllBranches.local _ ?_
    change ∀ g ∈ qs.map (fun i ↦ CircuitInstr.mpp (Pauli.Z i)), g.support.card ≤ 1
    simp [GenPauli.support_Z]

theorem step_spec {c : Conf ι} {op : Op ι} (hp : Function.Injective c.pos)
    (hq : Function.Injective (Conf.pos ((Machine params ι).next c op)))
    (hv : (Machine params ι).valid c op = true) :
    Capacity (stepLinks c op) (Fintype.card ι) (stepBudget c op) ∧
    AllBranches c.pos (Conf.pos ((Machine params ι).next c op)) (stepLinks c op)
      ((Machine params ι).emit c op) := by
  have hb := emitted_branches hv c.pos
  cases op with
  | move q ns =>
    exact ⟨capacity_move hp (q := q) hq, fun _ ↦ Acts.move c.pos q⟩
  | rydberg ps =>
    simp only [Machine, validRydbergB, Bool.and_eq_true] at hv
    have hd := nodupB_sound hv.1.1
    exact ⟨capacity_pulse hp hd, hb⟩
  | raman | measure | wait => exact ⟨Capacity.nil _, hb⟩

/-- All links along the trajectory, in execution order. -/
noncomputable def links (params : Params) (c : Conf ι) : List (Op ι) → List Link
  | [] => []
  | op :: ops => stepLinks c op ++ links params ((Machine params ι).next c op) ops

/-- Cumulative displacement and interaction budget, in units of integer trap spacing. -/
noncomputable def budget (params : Params) (c : Conf ι) : List (Op ι) → ℕ
  | [] => 0
  | op :: ops => stepBudget c op + budget params ((Machine params ι).next c op) ops

omit [Fintype ι] [DecidableEq ι] in
theorem flatten_step (m : Moment ι) (ms : MomentCircuit ι) :
    MomentCircuit.flatten (if m.isEmpty then ms else m :: ms) = m ++ ms.flatten := by
  cases m <;> simp

/-- **Branch accounting for any successful run.** The assumption on minimum separation
ensures distinct final sites at every move. No speed assumption is used. -/
theorem run_spec {c : Conf ι} {σ : List (Op ι)} {tr : Trace (Machine params ι)}
    (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params ι) c σ = some tr) :
    Function.Injective (Conf.pos tr.finalConf) ∧
    Capacity (links params c σ) (Fintype.card ι) (budget params c σ) ∧
    AllBranches c.pos (Conf.pos tr.finalConf) (links params c σ) tr.moments.flatten := by
  induction σ generalizing c tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    exact ⟨hp, Capacity.nil _, fun _ ↦ Acts.one c.pos⟩
  | cons op ops ih =>
    obtain ⟨hv, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
    have hq := next_injective hp hs hv
    obtain ⟨hc, hm⟩ := step_spec hp hq hv
    obtain ⟨hf, hc', hm'⟩ := ih hq hr'
    simp only [flatten_step, links, budget]
    exact ⟨hf, hc.append hc', hm.append hm'⟩

end AtomArray.Transport
