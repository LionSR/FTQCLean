/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Net
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Point

/-!
# Joint linear comparison after changing the external alphabet

Clean first gates act on the designated basis symbols. Struck
first gates may act on the entire original input port. Tensor
composition extends this argument to jointly damaged layers.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Net

open InputMap

theorem prime_full (u : Net G J A B) (p : Plan Q A) (h : J → Bool) (x : Wire A Q) :
    (u.primeInputs p).full ((alphabet G).intact _) h ≤
      Point.copies x (value p x) (u.full (G.intact _) h) := by
  induction u with
  | gate j g =>
    change (if h j then ⊤ else Submodule.span ℂ {(first (G.gate g) p).adjoint.map}) ≤
      Point.copies x (value p x) (if h j then ⊤ else Submodule.span ℂ {(G.gate g).adjoint.map})
    split
    · exact fun L _ => Point.any x _ L
    apply Submodule.span_le.mpr
    rintro _ rfl
    exact ⟨_, Submodule.subset_span rfl, fun X => first_pull (G.gate g) p X x⟩
  | thenDo u v hu _ =>
    rw [primeInputs, full, prime_none]
    refine paired_le fun L hl R hr => ?_
    obtain ⟨M, hm, he⟩ := hu p x hl
    exact ⟨_, full_seq hm hr, fun X => he (R X)⟩
  | both u v hu hv =>
    rw [primeInputs, full]
    refine paired_le fun L hl R hr => ?_
    obtain ⟨M, hm, he⟩ := hu _ (x ∘ Sum.inl) hl
    obtain ⟨N, hn, hf⟩ := hv _ (x ∘ Sum.inr) hr
    cases p <;> exact ⟨_, full_both hm hn, Point.Matches.both he hf⟩
  | wires u i o hu =>
    rw [primeInputs, full]
    rintro _ ⟨L, hl, rfl⟩
    obtain ⟨M, hm, he⟩ := hu _ (x ∘ i.symm) hl
    cases p <;> exact ⟨_, full_wires i o hm, Point.Matches.route i o he⟩

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
