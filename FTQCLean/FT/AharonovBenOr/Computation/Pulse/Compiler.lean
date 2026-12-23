/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Local
import FTQCLean.FT.AharonovBenOr.Computation.Input.Compiler

/-!
# Installing the charged book and both noisy panels on one physical clock
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open Target

theorem Careful.widen {L : Reader G S m} (h : Careful L c)
    (i : Fin m ↪ Fin n) : Careful (L.widen i) c := by
  intro a ha hb
  have he : L.body.fired (a ∘ i) = 0 := by
    change (L.body.index i).fired a = 0 at ha
    rw [Net.fired, Net.events_index, List.filter_map, List.length_map] at ha
    exact ha
  rw [Reader.widen, Net.path_index]
  exact h _ he ((tally_index i a).trans hb)

structure Valid (Y : InputCompiler W S 1) (h : Definition20 (alphabet W) W S q ℓ)
    (w : ℕ) : Prop where
  bound : Bounded (alphabet W).clocked w
  large : 2 ≤ w
  gates : Holds Y.book h.code ℓ
  input : Careful Y.loader h.code
  output : Consistent Y.reader h.code 1
  align : Y.book.Aligned (counterpart W)

variable (h : Definition20 (alphabet W) W S q ℓ)
    (D : Control (alphabet W).clocked) (hf : W.letters.Finite)
    (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

def library : InputCompiler W S 1 := by
  let _ := h.sites
  let L := prepared h hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  have hs : 1 ≤ m := by
    have hp : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr h.sites
    unfold m Reader.slots
    omega
  exact ⟨⟨m, L.time, L.width, L.matched hm, Reader.install h.decode b h.readSpread.choose W.blank,
    hs, L.time_pos, L.width_pos, L.schedule hm h.ports⟩,
    (Reader.install (h.loader D) L.count (h.loader_time D) W.blank).widen (widen hb)⟩

theorem library_valid (hd : D.Acts h.code W.blank) :
    ∃ w, Valid (library h D hf hl hq) h w := by
  let _ := h.sites
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let b := Reader.slots (h.loader D) L.count
  let m := Reader.slots h.decode b
  have hb : b ≤ m := by unfold m Reader.slots; omega
  have hm : L.count ≤ m := le_trans (by unfold b Reader.slots; omega) hb
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  exact ⟨max w 2, fun g => (hw g).trans (le_max_left _ _), le_max_right _ _,
    prepared_holds h hl hq hf hm, (careful_install h D L.count (by omega) hd).widen (widen hb),
    h.cool_install b hq, L.aligned hm⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
