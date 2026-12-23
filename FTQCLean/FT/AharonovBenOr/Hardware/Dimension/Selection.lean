/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Population
import FTQCLean.FT.AharonovBenOr.Network.Read.Terminal

/-!
# Projecting a readout event before the terminal operation

A tail only has to report the value on the support of the preceding
path. Insensitivity is required on its damaged wires, or follows from
their absence when every mark is clean.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

open SupportedChannel

namespace Adapter

variable {a : Adapter Q T} {U : Space Q B A} {V : Space T B A}
    [DecidableEq O] {f : Wire B Q → O}

theorem selection (h : Fits a.cut U V)
    (hf : Insensitive U h.output f) (z : O) {M : Act T B A}
    (hm : M ∈ V) :
    test (f ∘ a.output) z * M ∈
      a.cut.through h.input h.output (selected f z U) := by
  let W := a.cut.through h.input h.output (selected f z U)
  let D : Act T B B := test (f ∘ a.output) z
  refine Submodule.span_induction (p := fun (N : Act T B A) _ => D * N ∈ W)
    ?_ ?_ ?_ ?_ (h.inside hm)
  · rintro _ ⟨L, R, G, hl, hr, hg, rfl⟩
    have he : D * (bank R * G) = bank R * (test f z * G) := by
      refine test_through (f := f ∘ a.output) ?_
      intro x y b hx hy
      exact hf _ _ ⟨G, hg, b, hy⟩ (Adapter.agree hr hx)
    rw [← Matrix.mul_assoc, he]
    exact a.cut.factor hl hr (selected_mem _ _ hg)
  · rw [Matrix.mul_zero]
    exact W.zero_mem
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact W.add_mem hx hy
  · intro a X _ hx
    rw [Matrix.mul_smul]
    exact W.smul_mem _ hx

def project (h : Fits a.cut U V) (hf : Insensitive U h.output f) (z : O) :
    Fits a.cut (selected f z U) (selected (f ∘ a.output) z V) where
  input := h.input
  output := h.output
  before := RightClosed.selected h.before f z
  after := LeftClosed.selected h.after hf z
  inside := by
    rintro _ ⟨M, hm, rfl⟩
    exact selection h hf z hm

variable (a)

def restrict_event {u : Net G J A B} {h : J → Bool}
    (hf : Stable (u.path h) f ∨ ∀ j, h j = false) (z : O) :
    Fits a.cut (selected f z (u.path h)) (selected (f ∘ a.output) z ((u.guard a).path h)) :=
  project (a.fit u h) (by
    rcases hf with hs | hh
    · exact hs _ (a.fit u h).after
    rw [funext hh, fit_clean]
    exact insensitive_clean _ _) z

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
