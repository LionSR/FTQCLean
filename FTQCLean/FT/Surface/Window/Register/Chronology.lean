/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Device

/-!
# At each round boundary the stored state is the paired port

For every history the answer is available at the start of the
last physical layer, before the feedback mask is applied.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Patch P X Z) (plus : Bool) (d : ℕ)


variable (e : G.Registers plus d ↪ (P → Slots d)) (r : Tape P X Z)

private theorem quiet_layers {i u v : ℕ} (uv : u ≤ v) (hv : v ≤ 21)
    (skip : ∀ a, u ≤ a → a < v → a ≠ 10 ∧ a ≠ 20) :
    (G.device plus d e r).run (i * 21 + v) = (G.device plus d e r).run (i * 21 + u) := by
  induction v, uv using Nat.le_induction with
  | base => rfl
  | succ v h ih =>
    obtain ⟨a, b⟩ := skip v h (by omega)
    have m : (i * 21 + v) % 21 = v := by omega
    have eq : G.arrive plus d r (i * 21 + v) = id := by
      funext s
      simp [arrive, m, a, b]
    have unchanged : (G.device plus d e r).next (i * 21 + v) = id := by
      simp only [device, eq, Function.comp_id]
      funext w
      by_cases hw : ∃ s, e s = w
      · obtain ⟨s, rfl⟩ := hw
        exact e.injective.extend_apply _ _ _
      exact Function.extend_apply' _ _ _ hw
    rw [← Nat.add_assoc, Controller.run, unchanged, id_eq]
    exact ih (by omega) (fun x hx hy => skip x hx (by omega))

theorem scan_prefix (i : ℕ) (hi : i ≤ Fintype.card P + 1) :
    (G.device plus d e r).run (i * 21) =
      e ((List.range i).foldl (G.cycleAt plus d r) (G.initial plus d)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < Fintype.card P + 1 := hi
    have first := G.quiet_layers plus d e r (i := i) (u := 0) (v := 10)
      (by decide) (by decide) (by intros; omega)
    have second := G.quiet_layers plus d e r (i := i) (u := 11) (v := 20)
      (by decide) (by decide) (by intros; omega)
    rw [Nat.succ_mul, show i * 21 + 21 = i * 21 + 20 + 1 by omega, Controller.run, second,
      show i * 21 + 11 = i * 21 + 10 + 1 by omega, Controller.run, first, add_zero, ih h.le,
      update, update, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have a : (i * 21 + 10) / 21 = i := by omega
    have b : (i * 21 + 20) / 21 = i := by omega
    have c : (i * 21 + 10) % 21 = 10 := by omega
    have f : (i * 21 + 20) % 21 = 20 := by omega
    simp [arrive, a, b, c, f, h, cycleAt, accept]

theorem corrected :
    G.answer plus d e ((G.device plus d e r).run ((Fintype.card P + 1) * 21)) =
      G.decision plus d r := by
  rw [scan_prefix _ _ _ _ _ _ le_rfl]
  exact e.injective.extend_apply _ _ _

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
