/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.LocalizedFactors
import FTQCLean.FT.AharonovBenOr.Computation.Code.FirstLayer

/-!
# Charging input errors and faults to the same spread budget
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem neighborhood_mono (a : B → O) (K : Device Q X B) (he : k ≤ n) :
    neighborhood a k K ≤ neighborhood a n K := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, hs, h⟩
  exact ⟨s, fun i => (hs i).trans he, h⟩

variable [Nonempty Q] {u : Script G A B} {p : A → J} {a : B → O}
    {E : Act Q A X} {K : Device Q X B} {M : Act Q B A}

theorem Spread.banked (h : Spread q ℓ p a E u) (hg : Eᴴ * E = 1)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hm : Branch u n M) (L : A → Mat Q Q) (w : A → ℕ)
    (hl : ∀ i, w i = 0 → L i = 1) (hw : n + ∑ i, w i ≤ b) (hb : b * ℓ ≤ q) :
    M * (bank L * E) ∈ neighborhood a (b * ℓ) K := by
  obtain ⟨c, hc, hy⟩ := first_layer hm L w hl
  rw [← Matrix.mul_assoc]
  have hle := Nat.mul_le_mul_right ℓ (hc.trans hw)
  exact neighborhood_mono a K hle (h.encoded hg hK (hle.trans hb) hy)

theorem Spread.input (h : Spread q ℓ p a E u) (hg : Eᴴ * E = 1)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hm : Branch u n M) (hk : n + k ≤ b) (hb : b * ℓ ≤ q)
    {T : Act Q A X} (ht : T ∈ neighborhood (oneBlock A) k (KrausFamily.single E)) :
    M * T ∈ neighborhood a (b * ℓ) K := by
  let U := neighborhood a (b * ℓ) K
  refine Submodule.span_induction (p := fun R _ => M * R ∈ U) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨s, hs, d, e, _, rfl⟩
    rw [KrausFamily.single_op, patch_factor]
    exact h.banked hg hK hm _ (expense s)
      (fun i hi => factors_off _ _ _ i (expense_zero hi))
      (by rw [expense_sum]; exact (Nat.add_le_add_left (Limited.card hs) n).trans hk) hb
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact U.add_mem hx hy
  intro c x _ hx
  rw [Matrix.mul_smul]
  exact U.smul_mem _ hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
