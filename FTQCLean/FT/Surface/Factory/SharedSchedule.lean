/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.PrivateTape

/-!
# The joint law of the scheduled trees

There is one private record for each of the 8k reserved physical
trees. All rows of a block see the same result. Computing the
complete adaptive output on this smaller space agrees with drawing
a factory only on demand. Keeping only positive private weights
retains the physical path law and all positive-weight failures.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Sweep.Latency.Concurrent

variable {K r n k m t : ℕ} {Y : Type} [DecidableEq Y]

theorem eval_known (D : Rows m) (v : ℕ → Patch m) (P : Controller (n + 1) 1 Y t)
    (o : ℕ) (ψ : Vector n m) (y : Y) :
    eval (known D v) P o ψ y =
      P.eval (fun i _ a => a.actual ((D (o + i.val)).device.site (v (o + i.val)))) ψ y := by
  induction P generalizing o ψ with
  | output => rfl
  | step c a next ih =>
    rw [eval_step, OnDemand.request_eq, Controller.eval]
    simp only [ih, known, Draw.at_point, Fin.val_zero, add_zero,
      Fin.val_succ, Nat.succ_add, Nat.add_succ]

variable {Ω : Type} [DecidableEq (Locations K r n k)]
    (path : Ω → Finset (Locations K r n k))
    (L : Raw.Marks Ω (Locations K r n k) (K + 1))

/-- The classified root records before substituting a fallback. -/
noncomputable def reports (ω : Ω) : Draw (Fin (8 * k) → Option (Patch (K + 1))) :=
  Draw.all fun j => (factory path L j).tree.report ω

noncomputable def fill (R : Fin (8 * k) → Option (Patch m)) (j : Fin (8 * k)) :=
  (R j).getD (resetZero m)

theorem forget (ω : Ω) :
    (reports path L ω).map fill = Draw.all fun j => (factory path L j).tree.sample ω := by
  simp_rw [← Plant.forget]
  rfl

abbrev Observation := Draw.Observed (reports path L)

noncomputable def physical : Schedule (Observation path L) (K + 1)
    (steps n (Timing.ticks K r) k) 1 :=
  fun i _ t =>
    let ω := Draw.seed (reports path L) t
    let R := Draw.observed (reports path L) t
    (hardware (register path L i) ω).site (fill R (group i))

noncomputable def lookup (n W : ℕ) (R : Fin (8 * k) → Patch m) (i : ℕ) :=
  if h : i < steps n W k then R (group ⟨i, h⟩) else resetZero m

theorem lookup_at {W : ℕ} (R : Fin (8 * k) → Patch m) (i : Fin (steps n W k)) :
    lookup n W R i.val = R (group i) :=
  dite_eq_left i.isLt

variable (hn : 0 < n) (P : Logical.Circuit n Y k)

/-- Prepared alternatives use the same private record when their
loads are in the same block. No two such loads occur on one path. -/
theorem shared (ω : Ω) (ψ : Vector n (K + 1)) (y : Y) :
    (reports path L ω).expect (fun R =>
      (compile hn (Timing.ticks K r) P).eval
        (fun i _ a => a.actual ((hardware (register path L i) ω).site (fill R (group i)))) ψ y) =
      run (rows path L ω) hn (Timing.ticks K r) (P.compile selectSite) 0 ψ y := by
  let W := Timing.ticks K r
  let S := fun j => (factory path L j).tree.sample ω
  have eq (i : Fin (steps n W k)) : (rows path L ω i.val).supply = S (group i) :=
    congrArg Row.supply (rows_at path L ω i)
  have fresh : Future n W k 0 (m := K + 1) (lookup n W) := fun R i _ => lookup_at R i
  refine Eq.trans ?_ ((scheduled path L hn P ω).shared S eq _ fresh ψ y)
  unfold S
  rw [← forget path L ω]
  change _ = (reports path L ω).expect fun R =>
    run (known (rows path L ω) (lookup n W (fill R))) hn W (P.compile selectSite) 0 ψ y
  apply congrArg (Draw.expect _)
  funext R
  rw [run_eq, eval_known]
  have same : (fun i : Fin (steps n W k) =>
      (hardware (register path L i) ω).site (fill R (group i))) =
      fun i => (rows path L ω (0 + i.val)).device.site (lookup n W (fill R) (0 + i.val)) := by
    funext i
    rw [Nat.zero_add, lookup_at (W := W) (fill R) i, rows_at path L ω i]
    rfl
  exact congrArg (fun s : Fin (steps n W k) → Site (K + 1) =>
    (compile hn W P).eval (fun i _ a => a.actual (s i)) ψ y) same

/-- Every observed private record has positive conditional weight in
each component. No success, goodness or physical rate is assumed. -/
theorem component (t : Observation path L) (j : Fin (8 * k)) :
    0 < ((factory path L j).tree.report (Draw.seed (reports path L) t)).weight (t.val.snd j) := by
  exact Draw.all_pos (fun i => (factory path L i).tree.report (Draw.seed (reports path L) t))
    t.val.snd t.property j

theorem good (t : Observation path L)
    (ok : ¬ Grid.Bad (grid path L) (Draw.seed (reports path L) t)) :
    ∀ i c, (physical path L i c t).Good := by
  intro i c
  have h := (grid path L i c).good (fun e => ok ⟨i, c, e⟩)
  rw [← Plant.forget] at h
  exact h (t.val.snd (group i)) (component path L t (group i))

variable [Fintype Ω]

/-- The actual output on one joint law, with no copies of unused
private records and without postselecting on any success event. -/
theorem recorded_eq (μ : Ω → ℝ) (ψ : Logical.State n) :
    (compile hn (Timing.ticks K r) P).physical (physical path L)
        (Draw.weightAt (reports path L) μ) (encode (K + 1) ψ) =
      output path L hn P μ ψ := by
  let S := reports path L
  let onTape : Schedule (Draw.Joint S) (K + 1) (steps n (Timing.ticks K r) k) 1 :=
    fun i _ t => (hardware (register path L i) t.fst).site (fill ((S t.fst).value t.snd) (group i))
  funext y
  refine (Draw.sum_observed S μ (fun t =>
    (compile hn (Timing.ticks K r) P).run onTape t (encode (K + 1) ψ) y)).trans ?_
  rw [Fintype.sum_sigma, output]
  refine sum_congr rfl fun ω _ => ?_
  rw [← shared path L hn P ω, Draw.expect, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Draw.law, mul_assoc]
  rfl

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory
