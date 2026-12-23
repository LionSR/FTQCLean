/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Discard
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Blank

/-!
# Timed replacements at the two-spread bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

open Target

variable (h : Definition20 (alphabet W) W S q ℓ)

theorem admission (hq : 2 * ℓ ≤ q) (hc : n = 0 ∨ k = 1) :
    n = 0 ∨ (k + 1) * ℓ ≤ q := hc.imp_right (fun e => by rw [e]; exact hq)

local instance oneRow : Nonempty one.Carrier := ⟨()⟩

def waiting (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) :
    Station (alphabet W).clocked h.code ℓ
      (Submodule.span ℂ (Set.range (Alphabet.idle Q).op)) := by
  let _ := h.sites
  refine Station.lastTick (station h hl hq h.hold_timed ?_)
  intro n k hn hk hc M hm
  exact h.hold_step_at hl (by omega) hk (admission hq hc)
    (single_op_mem (1 : Act Q one one)) hn hm

def stations (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (g : (alphabet W).clocked.Symbol) :
    Station (alphabet W).clocked h.code ℓ (alphabetSpace (alphabet W).clocked g) := by
  let _ := h.sites
  let _ := h.universal.fan_in
  have hk : ℓ ≤ q := by omega
  rcases g with _ | (u | _ | _ | _)
  · exact waiting h hl hq
  · change Station _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single u.val.val).op))
    refine station (B := W.arity) (A := W.arity) h hl hq (h.armed_timed u) ?_
    intro n k hn hr hc M hm
    exact h.armed_step_at u hl hk hr (admission hq hc) (single_op_mem u.val.val) hn hm
  · exact waiting h hl hq
  · let x := loadWord (A := one) (Q := Q) (fun _ => W.blank)
    change Station _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single x).op))
    refine station (B := one) (A := start) h hl hq h.startWide_timed ?_
    intro n k hn hr _ M hm
    exact limit_read hr (h.startWide_step hn hk (single_op_mem x) hm)
  exact disposal h hk

theorem station_tail (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (t : ℕ) :
    WaitTail ((stations h hl hq none).make t) := by
  let _ := h.sites
  exact tail_parallel (tail_delay (alphabet W) S t) one

def prepared (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) :
    Prepared W h.code 0 ℓ :=
  let _ := clockedFinite hf
  Recipes.prepare (W := W) (fun g => (stations h hl hq g).toTile) (station_tail h hl hq)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
