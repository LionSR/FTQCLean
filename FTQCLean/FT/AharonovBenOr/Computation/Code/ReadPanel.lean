/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReadOutput
import FTQCLean.FT.AharonovBenOr.Network.Read.Step

/-!
# Peeling the decoder layer while retaining all old fault marks
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

variable [Nonempty B] {e : B ↪ J}

theorem last_panel {W : Space Q (grid B S) (grid A S)}
    (hw : Fits (cut c ρ) U (grouping W)) (hr : Consistent R c k ρ)
    {h : J × Fin m → Bool} {x y : Wire (grid B S) Q}
    (hx : Populated (serial ((R.panel e).net.path h) W) x)
    (hy : Off (h ∘ R.below e) x y) :
    ∃ a, Populated U a ∧ Off (Book.promote k h ∘ e) a (voted R.vote y) := by
  let Z := fun i => R.body.path (h ∘ Prod.mk (e i))
  have hsub := (R.panel e).span h (R.panel_once e)
  have hs : serial (grouping ((R.panel e).net.path h)) (grouping W) ≤
      serial (bankSpan Z) (grouping W) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact serial_mem (hsub hm) hn
  refine contract_output (W := Z) hw ?_
    ((populated_group hx).mono ((grouping_serial _).trans hs)) hy
  intro i hi
  apply hr (h ∘ Prod.mk (e i))
  simpa only [Function.comp_apply, Book.promote, decide_eq_false_iff_not, not_lt] using hi

variable {v : Terminal G J B} {h : J × Fin m → Bool}

theorem read_panel [Nonempty Q] (l : P.LocalRule (cut c ρ) k) (hr : Consistent R c k ρ)
    (hw : Fits (cut c ρ) U (grouping W)) {x y : Wire (grid B S) Q}
    (hx : Populated ((v.expand P R).emerge h W) x)
    (hy : Off (h ∘ (v.expand P R).marks) x y) :
    ∃ a, Populated (v.emerge (Book.promote k h) U) a ∧
      Off (Book.promote k h ∘ v.marks) a (voted R.vote y) := by
  rcases v with ⟨_ | t, e⟩
  · exact last_panel (e := e) (h := h) hw hr hx hy
  change Populated (serial (serial ((R.panel e).net.path h) ((P.grow t).path h)) W) x at hx
  let hw' := ((l.fit (Classical.arbitrary Q) h t).compose hw).restrict (grouping_serial _)
  exact last_panel (e := e) (h := h) hw' hr (hx.mono (serial_reassociate _ _ _)) hy

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
