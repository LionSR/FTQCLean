/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Absorb

/-!
# Measuring a single selector while routing coherent candidate registers
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

def pin (x a : Q) : Q ≃ Q := Equiv.swap x a

theorem pin_select (x a : Q) : pin x a x = a := Equiv.swap_apply_left x a

def decode (x : Q) : (Q × Wire Q Q) ≃ Wire (side one Q) Q where
  toFun p := Sum.elim (fun _ => p.1) (move Q (pin x p.1) p.2)
  invFun v := (v (.inl ()), (move Q (pin x (v (.inl ())))).symm (v ∘ Sum.inr))
  left_inv p := Prod.ext rfl ((move Q (pin x p.1)).symm_apply_apply _)
  right_inv v := by
    funext j
    rcases j with i | i
    · rfl
    exact congrFun ((move Q (pin x (v (.inl ())))).apply_symm_apply (v ∘ Sum.inr)) i

/-- Each Kraus index records just the control. Every coherent
superposition of candidate words is routed without measuring it. -/
def router (x : Q) : Device Q (side one Q) Q where
  Index := Q
  op a := Matrix.of fun y b => if decode x (a, y) = b then 1 else 0

theorem router_tp (x : Q) : (router x).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext i j
  change (∑ a : Q, ((router x).op a)ᴴ * (router x).op a) i j = _
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, router, Matrix.of_apply,
    apply_ite (star : ℂ → ℂ), star_one, star_zero]
  let g (z : Wire (side one Q) Q) : ℂ :=
    (if z = i then 1 else 0) * (if z = j then 1 else 0)
  have he := Equiv.sum_comp (decode x) g
  rw [Fintype.sum_prod_type] at he
  refine he.trans ?_
  simp [g, Matrix.one_apply, eq_comm]

def slice (x a : Q) (M : Act Q Q (side one Q)) : Act Q Q Q :=
  Matrix.of fun y v => M y (decode x (a, v))

theorem pure_slice (x a : Q) {M : Act Q Q (side one Q)}
    (hm : M ∈ Submodule.span ℂ (Set.range (router x).op)) :
    ∃ c : ℂ, slice x a M = c • (1 : Act Q Q Q) := by
  refine Submodule.span_induction (p := fun M _ => ∃ c : ℂ, slice x a M = c • 1)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨i, rfl⟩
    change Q at i
    refine ⟨if i = a then 1 else 0, ?_⟩
    ext y v
    simp [slice, router, (decode x).injective.eq_iff, Matrix.one_apply, ite_and]
    split_ifs <;> rfl
  · exact ⟨0, by ext; simp [slice]⟩
  · rintro L R _ _ ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, show slice x a L + slice x a R = _ by rw [hc, hd, add_smul]⟩
  rintro c L _ ⟨d, hd⟩
  exact ⟨c * d, show c • slice x a L = _ by rw [hd, mul_smul]⟩

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
