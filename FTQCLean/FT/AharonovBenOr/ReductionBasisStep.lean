/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisPanel
import FTQCLean.FT.AharonovBenOr.ReductionReadStep

/-!
# Composing the external input with a noisy working period

This cut uses the actual output support of the loader. The input
mask of the next gate may overlap it. The splice proof absorbs
both marks at the common wire.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in9Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

variable [Nonempty A]

def step (P : Book G S m) (L : Reader G S m) (e : A ↪ J) (u : Net G J A B) :
    Net G (J × Fin m) (grid A S) (grid B S) :=
  (L.panel e).net.thenDo (P.grow u)

variable {h : J × Fin m → Bool}

theorem step_bundle (hl : L.Writes c k) (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ serial (grouping ((P.grow u).path h)) (admitted c x (Book.promote k h ∘ e)) := by
  let W := serial (grouping ((P.grow u).path h)) (admitted c x (Book.promote k h ∘ e))
  rw [step, Net.path] at hm
  refine Submodule.span_induction (p := fun T _ => bundle T ∈ W)
    ?_ ?_ ?_ ?_ (serial_reassociate _ _ _ hm)
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    exact serial_mem (blocks_mem ht) (panel_input hl hn)
  · exact W.zero_mem
  · exact fun _ _ _ _ ha hb => W.add_mem ha hb
  · exact fun a _ _ ha => W.smul_mem a ha

theorem step_reduce (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (u : Net G J A B) {M : Act Q (grid B S) start}
    (hm : M ∈ serial ((step P L e u).path h) (basis (duplicate x) (h ∘ L.below e)))
    (i : (c.read B).Index) :
    (c.read B).op i * M ∈
      serial (u.path (Book.promote k h)) (basis x (Book.promote k h ∘ e)) := by
  rw [read_bundle]
  let f := (l.fit c.letter h u).compose (basisFit c x (Book.promote k h ∘ e))
  exact f.remove (fun j => c.reads (i j)) (fun _ => c.writes) (step_bundle hl u hm)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
