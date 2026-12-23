/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Evaluate
import FTQCLean.FT.AharonovBenOr.Network.Channel.Paired

/-!
# One event, one linear factor

Differences can be pushed to the selected gate even when all the other
replacements are linear combinations. Distinct occurrence names are
essential to the step for a parallel or a sequential composition.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Net

theorem evaluate_sub {u : Net G J A B} {d e f : Patch G J} {i : J}
    (hu : u.events.Nodup) (hi : i ∈ u.events) (hf : f i = d i - e i)
    (he : ∀ j, j ≠ i → e j = d j) (hd : ∀ j, j ≠ i → f j = d j) :
    u.evaluate f = u.evaluate d - u.evaluate e := by
  have st {X Y : Ports} (v : Net G J X Y) (hv : i ∉ v.events) :
      v.evaluate f = v.evaluate d ∧ v.evaluate e = v.evaluate d :=
    ⟨evaluate_eq fun j hj => hd j (fun h => hv (h ▸ hj)),
      evaluate_eq fun j hj => he j (fun h => hv (h ▸ hj))⟩
  induction u with
  | gate j g =>
    have hj : i = j := by simpa [events] using hi
    subst j
    exact congrFun hf g
  | thenDo u v ih jh =>
    obtain ⟨au, av, sep⟩ := List.nodup_append.mp hu
    simp only [events, List.mem_append] at hi
    simp only [evaluate]
    rcases hi with hi | hi
    · obtain ⟨h₁, h₂⟩ := st v (fun h => sep _ hi _ h rfl)
      rw [ih au hi, h₁, h₂, LinearMap.comp_sub]
    · obtain ⟨h₁, h₂⟩ := st u (fun h => sep _ h _ hi rfl)
      rw [jh av hi, h₁, h₂, LinearMap.sub_comp]
  | both u v ih jh =>
    obtain ⟨au, av, sep⟩ := List.nodup_append.mp hu
    simp only [events, List.mem_append] at hi
    simp only [evaluate]
    rcases hi with hi | hi
    · obtain ⟨h₁, h₂⟩ := st v (fun h => sep _ hi _ h rfl)
      rw [ih au hi, h₁, h₂]
      exact LinearMap.congr_fun (map_sub weaving _ _) _
    · obtain ⟨h₁, h₂⟩ := st u (fun h => sep _ h _ hi rfl)
      rw [jh av hi, h₁, h₂]
      exact map_sub (weaving _) _ _
  | wires u a b ih =>
    simp only [evaluate]
    rw [ih hu hi, map_sub]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
