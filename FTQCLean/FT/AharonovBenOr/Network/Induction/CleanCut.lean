/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Volume
import FTQCLean.FT.AharonovBenOr.Network.Induction.TwoPass
import FTQCLean.FT.AharonovBenOr.Foundation.Certificates

/-!
# Clean subcircuits are determined by their own locations

The same slot labelling drives every subcircuit. A disjoint pair of
windows cannot both contain the one allowed mark. Unused labels
and faults outside a subcircuit do not affect its path subspace.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {J : Type} {m : ℕ}

theorem serial_mono {U U' : Space Q C B} {V V' : Space Q B A}
    (hu : U ≤ U') (hv : V ≤ V') : serial U V ≤ serial U' V' := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  exact serial_mem (hu hm) (hv hn)

namespace Net

def Clear (u : Net G J A B) (h : J → Bool) := ∀ j ∈ u.events, h j = false

theorem path_clear (u : Net G J A B) {h : J → Bool} (hu : u.Clear h) :
    u.path h = u.path (fun _ => false) := by
  induction u with
  | gate j g =>
    have hj := hu j (List.mem_singleton_self j)
    simp only [path, hj]
  | thenDo u v a b =>
    have ha := a (fun i hi => hu i (List.mem_append_left _ hi))
    have hb := b (fun i hi => hu i (List.mem_append_right _ hi))
    simp only [path, ha, hb]
  | both u v a b =>
    have ha := a (fun i hi => hu i (List.mem_append_left _ hi))
    have hb := b (fun i hi => hu i (List.mem_append_right _ hi))
    simp only [path, ha, hb]
  | wires u i o a => exact congrArg (route o i) (a hu)

theorem one_window_clear (u : Net G (Fin m) A B) (v : Net G (Fin m) C D)
    (hd : (u.events ++ v.events).Nodup) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    u.Clear h ∨ v.Clear h := by
  rw [tally_eq_filter_card] at ht
  by_cases hu : u.Clear h
  · exact Or.inl hu
  right
  unfold Clear at hu
  push Not at hu
  obtain ⟨j, hj, hj'⟩ := hu
  intro i hi
  by_contra hi'
  have he := Finset.card_le_one.mp ht
    j (mem_filter.mpr ⟨mem_univ j, Bool.eq_true_of_not_eq_false hj'⟩)
    i (mem_filter.mpr ⟨mem_univ i, Bool.eq_true_of_not_eq_false hi'⟩)
  exact (List.nodup_append.mp hd).2.2 _ hj _ hi he

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
