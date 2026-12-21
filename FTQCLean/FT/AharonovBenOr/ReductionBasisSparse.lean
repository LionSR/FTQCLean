/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisTimeline

/-!
# Good histories with genuine external inputs and outputs

Both ends are part of the same recursive substitution. The mark
on a reserved daughter enters both the next loader's hypothesis
and the parent's count. There is no measure on these marks here.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in17Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}


open SupportedChannel

variable [Nonempty S] [Nonempty A] [Nonempty B] [Finite O] [DecidableEq O]
    {D : Companion G}

theorem sparse_joint (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j)) :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    ∀ (ht : (v.finish b).Timed) (d : (v.timeline b ht).Noise (flatten m r a)),
      born (f ∘ R.ballot r B) (((v.timeline b ht).operate (flatten m r a) d).map
        (density (repetition S r x))) = expected u x f := by
  intro v b ht d
  obtain ⟨K, T, hk, ht', hk', hm, he⟩ := v.factor b ht _ d
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  rw [he, hv.output_before hb (b.response_le _ hk') hm ht']
  obtain ⟨_, _, _, hw, hs⟩ := hu
  exact (lifted_joint hs hp hk').output l hl hw ha hk hs x f

theorem sparse_replaced (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k)
    (hp : P.Aligned D) {u : Net G J A B} (hu : Completed D u)
    (e : A ↪ J) (o : B ↪ J) (x : Wire A Q) (f : Wire B Q → O)
    {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware G (sites m r J)) :
    let v := (Terminal.root G o).compile P R r
    let b := compile P L r e u
    born (f ∘ R.ballot r B) (((v.finish b).run (flatten m r a) d).map
      (density (repetition S r x))) = expected u x f := by
  intro v b
  obtain ⟨_, _, _, hw, hs⟩ := hu
  have hv := Terminal.sparse l hc hr u o f ha
  have hb := compile_prefixed P L r e u (flatten m r a)
  exact (Terminal.replaced_before hv hb d _).trans
    ((lifted_local hs hp d).output l hl hw ha (b.run_tp _ d) hs x f)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
