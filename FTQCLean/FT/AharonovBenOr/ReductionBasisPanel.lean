/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisBundle

/-!
# An entire bank of external loaders

At a healthy parent the prepared column is supplied by the physical
loader. At a damaged parent the column can be arbitrary. The same
draw determines both the incoming discrepancies and loader marks.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in8Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def duplicate (x : Wire A Q) : Wire (grid A S) Q := fun i => x i.1

def admitted (c : Coding Q S) (x : Wire A Q) (β : A → Bool) :
    Space (words S Q) A start :=
  c.cut.through (Clean start) β (basis x β)

def basisFit (c : Coding Q S) (x : Wire A Q) (β : A → Bool) :
    Fits c.cut (basis x β) (admitted c x β) :=
  ⟨Clean start, β, right_clean _, basis_left _ _, le_rfl⟩

variable {h : J × Fin m → Bool} {z : Wire (grid A S) Q}

theorem panel_word (hl : L.Writes c k) (hz : Off (h ∘ L.below e) z (duplicate x))
    {M : Act (words S Q) A A}
    (hm : M ∈ bankSpan (fun i => L.body.path (h ∘ Prod.mk (e i)))) :
    M * loadWord (collect A S Q z) ∈ admitted c x (Book.promote k h ∘ e) := by
  let W := admitted c x (Book.promote k h ∘ e)
  let y := collect A S Q z
  refine Submodule.span_induction (p := fun T _ => T * loadWord y ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨H, hh, rfl⟩
    have key (i : A) : ∃ E : Mat (words S Q) Q,
        (Book.promote k h (e i) = false → c.cut.write E) ∧
        ∀ a, H i a (y i) = E a (x i) := by
      by_cases hb : Book.promote k h (e i) = false
      · have ht : tally (h ∘ Prod.mk (e i)) ≤ k := by
          simpa only [Book.promote, decide_eq_false_iff_not, not_lt] using hb
        obtain ⟨E, he, hj⟩ := hl _ ht _ (hh i) (y i) (x i) (fun j hj => hz (i, j) hj)
        exact ⟨E, fun _ => he, hj⟩
      exact ⟨Matrix.of (fun a _ => H i a (y i)), fun hg => (hb hg).elim, fun _ => rfl⟩
    choose E he hj using key
    exact writer_word c x _ (E := E) he hj
  · rw [Matrix.zero_mul]
    exact W.zero_mem
  · intro A B _ _ ha hb
    rw [Matrix.add_mul]
    exact W.add_mem ha hb
  · intro a A _ ha
    rw [Matrix.smul_mul]
    exact W.smul_mem a ha

variable [Nonempty A]

theorem panel_input (hl : L.Writes c k) {M : Act Q (grid A S) start}
    (hm : M ∈ serial ((L.panel e).net.path h)
      (basis (duplicate x) (h ∘ L.below e))) :
    bundle M ∈ admitted c x (Book.promote k h ∘ e) := by
  let W := admitted c x (Book.promote k h ∘ e)
  refine Submodule.span_induction (p := fun N _ => bundle N ∈ W) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨T, ht, N, hn, rfl⟩
    rw [bundle_mul]
    refine Submodule.span_induction (p := fun K _ => blocks T * bundle K ∈ W) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨y, hy, rfl⟩
      rw [bundle_word]
      exact panel_word hl (fun i hi => (hy i hi).symm)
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

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
