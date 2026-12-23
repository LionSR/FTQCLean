/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Induction
import FTQCLean.FT.AharonovBenOr.Network.Channel.Pure

/-!
# Turning a quantum path inclusion into exact output probabilities

Trace preservation fixes the total squared Kraus coefficient.
This step is essential even for a pure ideal circuit. The conclusion
concerns the family summed over all outcomes, with no postselection.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

section Line

variable {I J : Type} [Fintype I] [Fintype J]

theorem line_factor (K : KrausFamily I J) (M : Matrix J I ℂ)
    (h : ∀ i, ∃ a : ℂ, K.op i = a • M) :
    ∃ z : ℂ, K.effect = z • (Mᴴ * M) ∧
      ∀ ρ, K.map ρ = z • (M * ρ * Mᴴ) := by
  choose a ha using h
  refine ⟨∑ i, star (a i) * a i, ?_, ?_⟩
  · rw [KrausFamily.effect, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  intro ρ
  rw [KrausFamily.map_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

theorem line_agreement [DecidableEq I] (x : I) {K L : KrausFamily I J}
    (hk : K.IsTP) (hl : L.IsTP) (M : Matrix J I ℂ)
    (hK : ∀ i, ∃ a : ℂ, K.op i = a • M) (hL : ∀ i, ∃ a : ℂ, L.op i = a • M) :
    K.map = L.map := by
  obtain ⟨a, ha, h₁⟩ := line_factor K M hK
  obtain ⟨b, hb, h₂⟩ := line_factor L M hL
  rw [KrausFamily.isTP_iff_effect_eq_one, ha] at hk
  rw [KrausFamily.isTP_iff_effect_eq_one, hb] at hl
  have he := congrArg (fun T : Matrix I I ℂ => T x x) hk
  have hf := congrArg (fun T : Matrix I I ℂ => T x x) hl
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at he hf
  have hn := right_ne_zero_of_mul (he ▸ (one_ne_zero : (1 : ℂ) ≠ 0) :
    a * (Mᴴ * M) x x ≠ 0)
  have hab := mul_right_cancel₀ hn (he.trans hf.symm)
  exact LinearMap.ext fun ρ => (h₁ ρ).trans (by rw [hab, h₂])

end Line

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J : Type}
    {P : Book G S m} {c : Coding Q S}

/-- Equality as linear maps, including action on off-diagonal matrix units.
The input circuit contains only isometries and other single-line families. -/
theorem Book.LocalRule.exact_map (h : P.LocalRule c.cut k) (u : Net G J A B)
    (hp : u.Simple) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (ha : ∀ j, Labels.Sparse k (a j)) :
    (P.decoded c r u a d).map = u.ideal.map := by
  obtain ⟨T, ht⟩ := u.simple_thin hp
  exact line_agreement (fun _ => c.letter) (P.decoded_tp _ _ _ _ _) u.ideal_tp T
    (fun i => ht _ (h.sparse_path _ u a d ha i)) (fun i => ht _ (u.ideal_mem i))

theorem Book.LocalRule.actual_born (h : P.LocalRule c.cut k) (u : Net G J A B)
    (hp : u.Simple) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (ha : ∀ j, Labels.Sparse k (a j)) {O : Type} [DecidableEq O] (f : Wire B Q → O)
    (ρ : Act Q A A) :
    SupportedChannel.born (f ∘ c.outcome r B)
        ((P.execute r u a d).map ((c.load r A).map ρ)) =
      SupportedChannel.born f (u.ideal.map ρ) := by
  rw [← c.born_unpack, ← h.exact_map u hp a d ha, Book.decoded,
    KrausFamily.map_comp, KrausFamily.map_comp]

end

end FTQCLean.AharonovBenOr.LevelReduction
