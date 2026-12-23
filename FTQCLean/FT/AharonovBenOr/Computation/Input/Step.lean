/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Panel
import FTQCLean.FT.AharonovBenOr.Network.Basis.Step

/-!
# Removing the physical input panel by clean logical comparison
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

variable [Nonempty A]

variable {h : J × Fin m → Bool}

theorem source_step (hl : SourceFit L c radius e h β) (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ serial (grouping ((P.grow u).path h))
      (accepted c radius x β) := by
  let W := serial (grouping ((P.grow u).path h)) (accepted c radius x β)
  rw [step, Net.path] at hm
  refine Submodule.span_induction (p := fun T _ => bundle T ∈ W)
    ?_ ?_ ?_ ?_ (serial_reassociate _ _ _ hm)
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    exact serial_mem (blocks_mem ht) (source_input hl hn)
  · exact W.zero_mem
  · exact fun _ _ _ _ ha hb => W.add_mem ha hb
  · exact fun a _ _ ha => W.smul_mem a ha

theorem loaded_step (hl : Loads L c k radius) (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ serial (grouping ((P.grow u).path h))
      (accepted c radius x (Book.promote k h ∘ e)) :=
  source_step (hl.source e h) u hm

theorem Corrects.loaded_reduce [Nonempty Q] (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h) (basis (duplicate x) (h ∘ L.below e)))
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M ∈
      serial (u.path (Book.promote k h)) (basis x (Book.promote k h ∘ e)) := by
  rw [compare_bundle]
  let f := (l.fit (Classical.arbitrary Q) h u).compose
    (accepted_fit c radius x (Book.promote k h ∘ e))
  exact f.remove (fun j => hc.use_reads hk (i j)) (fun _ => code_writes c radius)
    (loaded_step hl u hm)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
