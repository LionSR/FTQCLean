/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Active
import FTQCLean.FT.AharonovBenOr.Computation.Code.GateRows

/-!
# Charged physical schedule with joint noise on each struck row
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

def armedRows (g : W.letters) := schedule (h.armed g) (h.armed_timed g)

theorem armed_size (g : W.letters) :
    (h.armed g).events.length =
      Fintype.card W.arity * h.reserved.events.length + (h.step g).events.length := by
  let _ := h.universal.fan_in
  rw [armed, rectangle, Net.events, List.length_append, (parallel_runs _ _).size]

theorem armed_time (g : W.letters) :
    (h.armed g).ticks = h.reserved.ticks + (h.step g).ticks := by
  rw [armed, rectangle, Net.ticks, parallel_time]

theorem armed_space (g : W.letters) :
    (h.armed g).space = max (Fintype.card W.arity * h.reserved.space) (h.step g).space := by
  rw [armed, rectangle, Net.space, parallel_space]

theorem armed_physical (g : W.letters) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) :
    let z := h.armedRows g
    ∀ (F : Finset z.net.Live), F.card ≤ 1 →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      blocks ((z.operate (z.flags F) d).op i) ∈
        rectangleSpace h.code ℓ (F.card * ℓ) Y := by
  intro z F hn d i
  let V := rectangleSpace h.code ℓ (F.card * ℓ) Y
  refine Submodule.span_induction (p := fun M _ => blocks M ∈ V)
    (fun _ hm => h.armed_step g hl hq hg hn hm) V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a)
    (operated_branch _ (h.armed_timed g) F d i)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
