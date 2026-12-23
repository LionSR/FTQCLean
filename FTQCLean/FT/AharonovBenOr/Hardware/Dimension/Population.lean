/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Fault
import FTQCLean.FT.AharonovBenOr.Network.Read.Projection

/-!
# The physical support of a guarded path

Every populated large-register output has a populated small-register
report. On a damaged wire this uses closure under arbitrary matrices,
including a replacement that returns the fallback letter.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

variable {a : Adapter Q T} {β : B → Bool} {U : Space Q B A} {V : Space T B A}

theorem Adapter.agree {R : B → Mat T Q} (hr : Allows a.cut.write β R)
    {x : Wire B T} {y : Wire B Q} (hx : bank R x y ≠ 0) :
    Off β y (a.output x) := by
  intro i hi
  have hn := bank_nonzero hx i
  have he : R i = Matrix.basisInclusion a.embed := hr i hi
  rw [he, Matrix.basisInclusion, Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hn
  have hy : x i = a.embed (y i) := by
    by_contra h
    exact hn (ite_eq_right h)
  exact (congrArg a.report hy |>.trans (a.report_embed _)).symm

theorem Adapter.population (h : Fits a.cut U V) {x : Wire B T}
    (hx : Populated V x) : Populated U (a.output x) := by
  obtain ⟨M, hm, z, hz⟩ := hx
  suffices ∀ N ∈ a.cut.through h.input h.output U, N x z ≠ 0 → Populated U (a.output x)
    from this M (h.inside hm) hz
  intro N hn
  induction hn using Submodule.span_induction with
  | mem N hn =>
    obtain ⟨L, R, P, _, hr, hp, rfl⟩ := hn
    intro he
    rw [Matrix.mul_apply] at he
    obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero he
    have h' := left_ne_zero_of_mul hb
    rw [Matrix.mul_apply] at h'
    obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero h'
    exact LeftClosed.populate h.after ⟨P, hp, b, right_ne_zero_of_mul hy⟩
      (Adapter.agree hr (left_ne_zero_of_mul hy))
  | zero => simp
  | add M N _ _ ih jh =>
    intro he
    by_cases hm : M x z = 0
    · apply jh
      simpa only [Matrix.add_apply, hm, zero_add] using he
    exact ih hm
  | smul c N _ ih =>
    exact fun he => ih (right_ne_zero_of_mul (show c * N x z ≠ 0 from he))

theorem Adapter.fit_clean (a : Adapter Q T) (u : Net G J A B) :
    (a.fit u (fun _ => false)).output = Clean B := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => exact hv
  | both u v hu hv =>
    funext i
    cases i with
    | inl i => exact congrFun hu i
    | inr i => exact congrFun hv i
  | wires u i o hu => exact funext fun j => congrFun hu (o j)

end

end FTQCLean.AharonovBenOr.LevelReduction
