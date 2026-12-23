/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Signal

/-!
# The signal invariant for arbitrary complex superpositions of fault branches
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

theorem entry_span {D : Set (Act Q B A)} {M : Act Q B A}
    (hm : M ∈ Submodule.span ℂ D) {b : Wire A Q} {c : Wire B Q} (h : M c b ≠ 0) :
    ∃ T ∈ D, T c b ≠ 0 := by
  by_contra! h₀
  apply h
  refine Submodule.span_induction (p := fun N _ => N c b = 0)
    (fun T hT => h₀ T hT) rfl ?_ ?_ hm
  · intro U V _ _ hU hV
    rw [Matrix.add_apply, hU, hV, add_zero]
  · intro z U _ hU
    rw [Matrix.smul_apply, hU, smul_zero]

theorem pass_support (h : J → Bool) (u : Circuit x J A B)
    {p : A → Prop} {b : Wire A Q} {c : Wire B Q} (hb : Carries a p b)
    {M : Act Q B A} (hm : M ∈ u.path h) (he : M c b ≠ 0) : Carries a (pass h u p) c := by
  induction u with
  | gate j g =>
    intro i hi
    have hj := hi.1
    rw [Net.path, hj, ite_eq_right (by decide)] at hm
    obtain ⟨_, ⟨e, rfl⟩, h⟩ := entry_span hm he
    have hs := (SupportedChannel.compute (Op.value x g)).support e b c h
    rw [hs]
    exact Op.correct x g hb hi.2 i
  | thenDo u v hu hv =>
    obtain ⟨_, ⟨Y, hY, X, hX, rfl⟩, hh⟩ := entry_span hm he
    rw [Matrix.mul_apply] at hh
    obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hh
    exact hv (hu hb hX (right_ne_zero_of_mul hz)) hY (left_ne_zero_of_mul hz)
  | @both A B C D u v hu hv =>
    obtain ⟨_, ⟨X, hX, Y, hY, rfl⟩, hh⟩ := entry_span hm he
    change X (c ∘ Sum.inl) (b ∘ Sum.inl) * Y (c ∘ Sum.inr) (b ∘ Sum.inr) ≠ 0 at hh
    rintro (i | i) hi
    · exact hu (p := p ∘ Sum.inl) (fun j => hb (.inl j)) hX (left_ne_zero_of_mul hh) i hi
    exact hv (p := p ∘ Sum.inr) (fun j => hb (.inr j)) hY (right_ne_zero_of_mul hh) i hi
  | wires u i o hu =>
    obtain ⟨T, ht, rfl⟩ := hm
    intro j hj
    have hh := hu (p := p ∘ i.symm) (b := move _ i b) (c := move _ o c)
      (fun l => hb (i.symm l)) ht he (o j) hj
    simpa only [move, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using hh

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
