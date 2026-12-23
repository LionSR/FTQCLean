/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Reduce
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeCompiler

/-!
# The supplied code at the printed two-spread bound for one physical level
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

variable (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)

include hf hl hq in
theorem one_level :
    ∃ (m d p w : ℕ) (P : Book (alphabet W).clocked S m),
      0 < m ∧ 0 < d ∧ 0 < p ∧ P.Schedule d p ∧ P.Aligned (counterpart W) ∧
      ∀ (J : Type) [DecidableEq J] (A B : Ports) (u : Net (alphabet W).clocked J A B),
        u.events.Nodup →
        ∃ z : J → Rule J m w, ∀ a : Record J m,
          2 * paid (flags z a) u.events.toFinset ≤ strikes a u.events.toFinset ∧
          ∀ M ∈ (P.grow u).path a, ∀ i,
            (compareBlocks h.code h.recovery B).op i * M * h.code.columns A ∈
              u.path (flags z a) := by
  let _ := h.sites
  let _ := clockedFinite hf
  let L := prepared h hf hl hq
  let m := L.count + 1
  have hm : L.count ≤ m := Nat.le_succ _
  obtain ⟨w, hw⟩ := finite_width (G := (alphabet W).clocked)
  refine ⟨m, L.time, L.width, w, L.matched hm, Nat.succ_pos _, L.time_pos, L.width_pos,
    L.schedule hm h.ports, L.aligned hm, ?_⟩
  intro J _ A B u hn
  let t := trace W.blank hl (prepared_holds h hl hq hf hm) hw u hn (fun _ => Rule.zero)
  refine ⟨t.marks, fun a => ⟨(Nat.le_add_right _ _).trans (t.calm a), ?_⟩⟩
  exact fun _ hM i => t.reduce h.corrects hl.le (by omega) a _ (fun _ _ => rfl) hM i

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
