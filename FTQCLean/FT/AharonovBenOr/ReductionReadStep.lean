/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReadTerminal

/-!
# One step of terminal level reduction

Project the front circuit onto one logical report, contract the
expanded old tail, then contract the new physical decoders. This
keeps the same marks at every internal boundary.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

theorem serial_reassociate (X : Space Q D C) (Y : Space Q C B) (Z : Space Q B A) :
    serial (serial X Y) Z ≤ serial X (serial Y Z) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  let T := serial X (serial Y Z)
  refine Submodule.span_induction (p := fun m _ => m * N ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [Matrix.mul_assoc]
    exact serial_mem ha (serial_mem hb hn)
  · rw [Matrix.zero_mul]
    exact T.zero_mem
  · intro a b _ _ ha hb
    rw [Matrix.add_mul]
    exact T.add_mem ha hb
  · intro c a _ ha
    rw [Matrix.smul_mul]
    exact T.smul_mem c ha

namespace Terminal

variable {v : Terminal G J B} {R : Reader G S m} [Nonempty B]
    {h : J × Fin m → Bool} {W : Space Q (grid B S) (grid A S)}

theorem pull_layer (l : P.LocalRule c.cut k) (hr : R.Correct c k)
    (hw : Fits c.cut U (grouping W)) {x y : Wire (grid B S) Q}
    (hx : Populated ((v.expand P R).emerge h W) x)
    (hy : Off (h ∘ (v.expand P R).marks) x y) :
    ∃ a, Populated (v.emerge (Book.promote k h) U) a ∧
      Off (Book.promote k h ∘ v.marks) a (voted R.vote y) := by
  rcases v with ⟨_ | t, e⟩
  · exact Reader.restrict_last (e := e) (h := h) hw hr hx hy
  change Populated (serial (serial ((R.panel e).net.path h) ((P.grow t).path h)) W) x at hx
  let hw' := ((l.fit c.letter h t).compose hw).restrict (grouping_serial _)
  exact Reader.restrict_last (e := e) (h := h) hw' hr (hx.mono (serial_reassociate _ _ _)) hy

theorem Records.more [DecidableEq O] (l : P.LocalRule c.cut k) (hc : c.Margin)
    (hr : R.Correct c k) {u : Net G J A B} {f g : Wire B Q → O}
    (hu : v.Records u (Book.promote k h) f g) :
    (v.expand P R).Records (P.grow u) h (f ∘ c.classicalRead B) (g ∘ voted R.vote) := by
  obtain ⟨e, he⟩ := Book.LocalRule.prepared l h u f hu.ready
  refine ⟨Or.inl (e.report_stable hc he), ?_⟩
  intro z x hx y hy
  obtain ⟨a, ha, hb⟩ := pull_layer (v := v) l hr (e.project hc he z) hx hy
  exact hu.report z a ha _ hb

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
