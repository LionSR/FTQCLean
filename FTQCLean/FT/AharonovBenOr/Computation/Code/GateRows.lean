/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Rectangle

/-!
# Gate handoff for physical row faults, with measured circuit resources
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem guarded_timed (r : ℕ) (g : W.letters) : (h.guarded r g).Timed := by
  let _ := h.universal.fan_in
  exact ⟨parallel_timed (passes_timed h.repairTime r) W.arity, h.timed g⟩

theorem guarded_size (r : ℕ) (g : W.letters) :
    (h.guarded r g).events.length =
      Fintype.card W.arity * ((r + 1) * h.recovery.events.length) +
        (h.procedure g).events.length := by
  let _ := h.universal.fan_in
  rw [guarded, rectangle, Net.events, List.length_append, (parallel_runs _ _).size, passes_size]

theorem guarded_time (r : ℕ) (g : W.letters) :
    (h.guarded r g).ticks = (r + 1) * h.recovery.ticks + (h.procedure g).ticks := by
  rw [guarded, rectangle, Net.ticks, parallel_time, passes_time]

theorem guarded_space (r : ℕ) (g : W.letters) :
    (h.guarded r g).space = max (Fintype.card W.arity * h.recovery.space)
      (h.procedure g).space := by
  rw [guarded, rectangle, Net.space, parallel_space, passes_space]

def gateRows (r : ℕ) (g : W.letters) := schedule (h.guarded r g) (h.guarded_timed r g)

theorem physical_gate (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) :
    let z := h.gateRows r g
    ∀ (F : Finset z.net.Live), F.card ≤ k →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      blocks ((z.operate (z.flags F) d).op i) ∈
        (cut h.code k).through (Clean W.arity) (Clean W.arity) Y := by
  intro z F hn d i
  let V := (cut h.code k).through (Clean W.arity) (Clean W.arity) Y
  refine Submodule.span_induction (p := fun M _ => blocks M ∈ V)
    (fun _ hm => h.gate_branch g hr hq hg hn hm) V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a)
    (operated_branch _ (h.guarded_timed r g) F d i)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
