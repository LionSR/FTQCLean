/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.ExternalColumn
import FTQCLean.FT.AharonovBenOr.Network.Basis.Panel

/-!
# Accepting external columns at the one-level cut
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

local instance emptyLoaderPanel : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

def accepted (c : Code Q S) (k : ℕ) (x : Wire A Q) (β : A → Bool) :
    Space (words S Q) A start :=
  (cut c k).through (Clean start) β (basis x β)

def accepted_fit (c : Code Q S) (k : ℕ) (x : Wire A Q) (β : A → Bool) :
    Fits (cut c k) (basis x β) (accepted c k x β) :=
  ⟨Clean start, β, right_clean _, basis_left _ _, le_rfl⟩

variable {h : J × Fin m → Bool} {z : Wire (grid A S) Q}

def SourceFit (L : Reader G S m) (c : Code Q S) (radius : ℕ) (e : A ↪ J)
    (h : J × Fin m → Bool) (β : A → Bool) :=
  ∀ i, β i = false → ∀ T ∈ L.body.path (h ∘ Prod.mk (e i)), ∀ (x : Wire S Q) (a : Q),
    Off ((h ∘ Prod.mk (e i)) ∘ L.last) x (fun _ => a) → T * loadWord x ∈ blanks c a radius

theorem Loads.source (hl : Loads L c k radius) (e : A ↪ J) (h : J × Fin m → Bool) :
    SourceFit L c radius e h (Book.promote k h ∘ e) := by
  intro i hi
  apply hl
  simpa only [Function.comp_apply, Book.promote, decide_eq_false_iff_not, not_lt] using hi

theorem source_word (hl : SourceFit L c radius e h β) (hz : Off (h ∘ L.below e) z (duplicate x))
    {M : Act (words S Q) A A}
    (hm : M ∈ bankSpan (fun i => L.body.path (h ∘ Prod.mk (e i)))) :
    M * loadWord (collect A S Q z) ∈ accepted c radius x β := by
  let W := accepted c radius x β
  let y := collect A S Q z
  refine Submodule.span_induction (p := fun T _ => T * loadWord y ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨H, hh, rfl⟩
    have key (i : A) : ∃ E : Mat (words S Q) Q,
        (β i = false → (cut c radius).write E) ∧
        ∀ a, H i a (y i) = E a (x i) := by
      by_cases hb : β i = false
      · obtain ⟨E, he, hj⟩ :=
          blank_column (hl i hb _ (hh i) (y i) (x i) (fun j hj => hz (i, j) hj))
        exact ⟨E, fun _ => he, hj⟩
      exact ⟨Matrix.of (fun a _ => H i a (y i)), fun hg => (hb hg).elim, fun _ => rfl⟩
    choose E he hj using key
    exact bank_column c radius x _ (E := E) he hj
  · rw [Matrix.zero_mul]
    exact W.zero_mem
  · intro A B _ _ ha hb
    rw [Matrix.add_mul]
    exact W.add_mem ha hb
  · intro a A _ ha
    rw [Matrix.smul_mul]
    exact W.smul_mem a ha

theorem loaded_word (hl : Loads L c k radius) (hz : Off (h ∘ L.below e) z (duplicate x))
    {M : Act (words S Q) A A}
    (hm : M ∈ bankSpan (fun i => L.body.path (h ∘ Prod.mk (e i)))) :
    M * loadWord (collect A S Q z) ∈ accepted c radius x (Book.promote k h ∘ e) :=
  source_word (hl.source e h) hz hm

variable [Nonempty A]

theorem source_input (hl : SourceFit L c radius e h β) {M : Act Q (grid A S) start}
    (hm : M ∈ serial ((L.panel e).net.path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ accepted c radius x β := by
  let W := accepted c radius x β
  refine Submodule.span_induction (p := fun N _ => bundle N ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    refine Submodule.span_induction (p := fun K _ => blocks T * bundle K ∈ W) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨y, hy, rfl⟩
      rw [bundle_word]
      exact source_word hl (fun i hi => (hy i hi).symm)
        ((L.panel e).span h (L.panel_once e) (blocks_mem ht))
    · rw [show bundle (0 : Act Q (grid A S) start) = 0 from rfl, Matrix.mul_zero]
      exact W.zero_mem
    · intro D E _ _ hd he
      rw [show bundle (D + E) = bundle D + bundle E from rfl, Matrix.mul_add]
      exact W.add_mem hd he
    · intro a D _ hd
      rw [show bundle (a • D) = a • bundle D from rfl, Matrix.mul_smul]
      exact W.smul_mem a hd
  · exact W.zero_mem
  · exact fun _ _ _ _ ha hb => W.add_mem ha hb
  · exact fun a _ _ ha => W.smul_mem a ha

theorem loaded_input (hl : Loads L c k radius) {M : Act Q (grid A S) start}
    (hm : M ∈ serial ((L.panel e).net.path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ accepted c radius x (Book.promote k h ∘ e) :=
  source_input (hl.source e h) hm

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
