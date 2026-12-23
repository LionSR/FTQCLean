/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Packed

/-!
# A single circuit choosing a bank for any raw classical input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable [DecidableEq J] [Fintype J] [Nonempty S]

def memory (x : Q) (t : ℕ) (ht : 0 < t) : Relay x t := (plan_at t ht).some.relay x

theorem memory_charge (x : Q) (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ Stored.ceiling) :
    Charge (memory x t ht).alarm δ (256 * δ) :=
  (memory x t ht).alarm_charge ((plan_at t ht).some.stable x hδ h1) hδ h1

/-- Selection applies to every candidate preparation, following
computation and terminal. The ordered choice of a candidate is
used only in the comparison. The executed circuit contains a
measured selector in each column, with one control memory per
column for exactly the duration of preparation. -/
theorem connected_input (x : Q) (hg : G.Bounded w)
    (u : Net G J C (grid Q S)) (v : Net G J (grid Q S) B) (a : Net G J B R)
    (hn : (original u v a).events.Nodup) (ht : (original u v a).Timed) :
    let z := memory x u.ticks u.ticks_pos
    let r := (finished z u v a).packed
    let φ := projection z u hg (prefix_once u v a hn) v a
    r.Numbered ∧ r.Timed ∧ r.ticks = (original u v a).ticks + 1 ∧
    r.space ≤ (original u v a).space +
      Fintype.card S * (Stored.allowance u.ticks + (1 + Fintype.card Q)) ∧
    r.events.length ≤ (original u v a).events.length +
      Fintype.card S * (Stored.allowance u.ticks + 1) ∧
    Fintype.card (side (grid z.pins S) C) ≤
      Fintype.card C + Fintype.card S * Stored.allowance u.ticks ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → 0 < tolerance Q w η ∧ Converts φ (tolerance Q w η) η) ∧
    ∀ (b : Wire S Q) (y : Wire C Q) F K,
      r.Accounts ((menu G x).intact _) (fun i => decide (i ∈ F)) K →
      ∃ M, ((chosenRun u x b v).thenDo a).Accounts (G.intact J)
        (fun j => decide (j ∈ φ F)) M ∧ M.map (Entrance.density y) =
          K.map (Entrance.density (Sum.elim (z.coding S b) y :
            Wire (side (grid z.pins S) C) Q)) := by
  intro z r φ
  have hh := finished_time z u v a ht rfl
  refine ⟨Net.packed_numbered (finished_once z u v a hn), (Net.packed_timed _).mpr hh.1,
    (Net.packed_ticks _).trans hh.2, (Net.packed_space _).trans_le (finished_space z u v a),
    (Net.packed_length _).trans_le (finished_size z u v a), board_pins z S, ?_,
    fun b y F _ hk => packed_result z u hg (prefix_once u v a hn) b v a F hk y⟩
  intro η hp he
  have h := tolerance_pos Q w hp
  exact ⟨h, rate z u hg _ hp he (memory_charge x _ h.le (tolerance_small Q w η)) v a⟩

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
