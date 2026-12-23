/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.LoaderBranch
import FTQCLean.FT.AharonovBenOr.Network.Basis.Widen
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PhysicalReader

/-!
# A loader contract stated on the columns of the actual addressed panel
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

def Loads (L : Reader G S m) (c : Code Q S) (k : ℕ) (radius : ℕ := k) :=
  ∀ h, tally h ≤ k → ∀ T ∈ L.body.path h, ∀ (x : Wire S Q) (a : Q),
    Off (h ∘ L.last) x (fun _ => a) → T * loadWord x ∈ blanks c a radius

namespace Loads

theorem install_loads {u : Script G S S} {L : Reader G S m}
    (hu : L.body.forget = u)
    (h : ∀ {n : ℕ} {s : Finset S}, s.card + n ≤ k → ∀ {T}, Branch u n T →
      ∀ {x : Wire S Q} {a : Q}, (∀ i ∉ s, x i = a) → T * loadWord x ∈ blanks c a radius) :
    Loads L c k radius := by
  intro b hb T ht x a hx
  rw [Net.path_eq_span_histories _ _ L.once] at ht
  let V := blanks c a radius
  refine Submodule.span_induction (p := fun M _ => M * loadWord x ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, i, rfl⟩
    have hn := (L.shared b).trans hb
    have ht := L.body.run_branch b d i
    rw [hu] at ht
    refine h (s := L.damaged b) (by omega) ht ?_
    intro j hj
    exact hx j (by simpa [Reader.damaged] using hj)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact V.add_mem hm hn
  · intro z M _ hm
    rw [Matrix.smul_mul]
    exact V.smul_mem z hm

end Loads

open Target

theorem Definition20.physical_loader {W : SetUp Q}
    (h : Definition20 (alphabet W) W S q 1) (D : Control (alphabet W).clocked)
    [Nonempty S] (m : ℕ) (hq : k ≤ q) (hd : D.Acts h.code W.blank) :
    Loads (Reader.install (h.loader D) m (h.loader_time D) W.blank) h.code k := by
  refine Loads.install_loads (u := h.loader D) ?_ ?_
  · change ((Script.place (h.loader D) _).index (Reader.bodySlot (h.loader D) m)).forget = _
    rw [Net.forget_index, Script.place_forget]
  intro n s hn M hm x a hx
  exact h.loader_branch D hd hq hn hm hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
