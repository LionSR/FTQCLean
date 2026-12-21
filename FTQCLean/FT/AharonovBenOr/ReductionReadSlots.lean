/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReadParallel

/-!
# The last layer at a decoding boundary

A slot allocated to a child report is disjoint from every physical
operation. It can become a circuit at the next level. If it never
does, it consumes neither a gate nor a noise variable.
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

structure Reader (G : Alphabet Q) (S : Ports) (m : ℕ) where
  body : Net G (Fin m) S S
  last : S ↪ Fin m
  fresh : ∀ i, last i ∉ body.events
  once : body.events.Nodup
  timed : body.Timed
  vote : Wire S Q → Q

namespace Reader

variable {R : Reader G S m} {e : B ↪ J}

def Correct (R : Reader G S m) (c : Coding Q S) (k : ℕ) : Prop :=
  ∀ h, tally h ≤ k → Decodes c R.vote (h ∘ R.last) (R.body.path h)

def below (R : Reader G S m) (e : B ↪ J) : grid B S ↪ (J × Fin m) where
  toFun x := (e x.1, R.last x.2)
  inj' _ _ h :=
    Prod.ext (e.injective (Prod.mk.inj h).1) (R.last.injective (Prod.mk.inj h).2)

variable [Nonempty B]

def panel (R : Reader G S m) (e : B ↪ J) :
    Panel R.body (fun i => Prod.mk (e i)) := Panel.assemble R.body _

theorem panel_once (R : Reader G S m) (e : B ↪ J) : (R.panel e).net.events.Nodup :=
  (R.panel e).once R.once (fun _ _ _ _ h =>
    ⟨e.injective (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)

theorem panel_fresh (R : Reader G S m) (e : B ↪ J) (i : grid B S) :
    R.below e i ∉ (R.panel e).net.events := by
  intro hh
  obtain ⟨j, a, ha, he⟩ := (R.panel e).loc _ hh
  have he' : a = R.last i.2 := (Prod.mk.inj he).2
  exact R.fresh _ (he' ▸ ha)

theorem restrict_last {W : Space Q (grid B S) (grid A S)}
    (hw : Fits c.cut U (grouping W)) (hr : R.Correct c k)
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
  refine hw.contract_readout (W := Z) ?_
    ((populated_group hx).mono ((grouping_serial _).trans hs)) hy
  intro i hi
  apply hr (h ∘ Prod.mk (e i))
  simpa only [Function.comp_apply, Book.promote, decide_eq_false_iff_not, not_lt] using hi

end Reader

end

end FTQCLean.AharonovBenOr.LevelReduction
