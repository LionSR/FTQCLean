/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Span

/-!
# Retaining the cut before the terminal reader

Only the prefix is tested at one basis point. The later channel
must preserve trace on all inputs, as needed by the readout lemma.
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

def ReaderCut (h : J → Bool) :
    {A B : Ports} → Net G J A B → Pull Q A B → Prop
  | _, _, .thenDo u v, L =>
    ∃ X ∈ u.full (G.intact _) h, ∃ Y ∈ v.full (G.intact _) h,
      Y 1 = 1 ∧ L = X.comp Y
  | _, _, .gate _ _, _ => True
  | _, _, .both _ _, _ => True
  | _, _, .wires _ _ _, _ => True

structure AtInput (u : Net G J A B) (h : J → Bool) (x : Wire A Q) (L : Pull Q A B) :
    Prop where
  mem : L ∈ u.full (G.intact _) h
  norm : L 1 x x = 1
  cut : u.ReaderCut h L

theorem at_input (u : Net G J A B) (p : Plan Q A) (x : Wire A Q) {h : J → Bool}
    {M : Device Q A B} (ha : (u.primeInputs p).Accounts ((alphabet G).intact _) h M) :
    ∃ R, u.AtInput h (value p x) R ∧ Point.Matches x (value p x) M.adjoint.map R := by
  have hn (R : Pull Q A B) (he : Point.Matches x (value p x) M.adjoint.map R) :
      R 1 (value p x) (value p x) = 1 := by
    rw [← he, pull_one _ ha.tp, Matrix.one_apply_eq]
  obtain ⟨R, hr, he⟩ := prime_full u p h x ha.mem
  cases u with
  | thenDo u v =>
    obtain ⟨X, Y, hx, hy, rfl⟩ := ha.stages
    obtain ⟨T, ht, he'⟩ := prime_full u p h x hx.mem
    have hm := hy.mem
    rw [prime_none] at hm
    have eq : Point.Matches x (value p x) (Y.comp X).adjoint.map (T.comp Y.adjoint.map) := by
      intro Z
      rw [pull_comp]
      exact he' _
    exact ⟨_, ⟨full_seq ht hm, hn _ eq, T, ht, _, hm, pull_one _ hy.tp, rfl⟩, eq⟩
  | _ => exact ⟨R, ⟨hr, hn R he, True.intro⟩, he⟩

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
