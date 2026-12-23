/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Accumulation

/-!
# From the marginal spread test to the whole Kraus path space

Different histories can have different exceptional sets. The conclusion
is membership in their linear span. It does not choose one exceptional
set for a coherent sum.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def Limited (a : B → O) (n : ℕ) (s : Finset B) : Prop := by
  classical
  exact ∀ i, (s.filter (fun j => a j = i)).card ≤ n

def neighborhood (a : B → O) (n : ℕ) (K : Device Q X B) : Space Q B X :=
  Submodule.span ℂ {M | ∃ s : Finset B, Limited a n s ∧
    ∃ d b j, M = patch (siteSplit Q s) d b (K.op j)}

variable {u : Script G A B} {p : A → J} {a : B → O} {E : Act Q A X}
    {D : Device Q X A} {K : Device Q X B}

theorem probe_support [Nonempty Q] {L : Device Q X B}
    (h : Deviation a (fun _ => n) (probe L) (probe K)) (j : L.Index) :
    L.op j ∈ neighborhood a n K := by
  obtain ⟨s, hs, hh⟩ := h
  refine marginal_support _ ((probe_test _ _ _).mp hh) ?_ j
  exact fun d b i => Submodule.subset_span ⟨s, hs, d, b, i, rfl⟩

theorem Spread.branch [Nonempty Q] (h : Spread q ℓ p a E u)
    (hD : D.IsTP)
    (hin : Deviation p (fun _ => s) (probe D) (probe (KrausFamily.single E)))
    (hclean : (u.ideal.comp D).map = (u.ideal.comp (KrausFamily.single E)).map)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hb : (s + n) * ℓ ≤ q) {M : Act Q B A} (hm : Branch u n M) (j : D.Index) :
    M * D.op j ∈ neighborhood a (n * ℓ) K := by
  let ht := h.choose
  obtain ⟨F, rfl, hf⟩ := scheduled_branch ht hm
  let W := neighborhood a (F.card * ℓ) K
  refine Submodule.span_induction (p := fun P _ => P * D.op j ∈ W) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨e, i, rfl⟩
    have he := h.accumulate ht hD hin hclean F hb e
    dsimp only at he
    rw [probe_congr hK] at he
    exact probe_support he (i, j)
  · simp
  · intro M N _ _ hM hN
    rw [Matrix.add_mul]
    exact W.add_mem hM hN
  intro c M _ hM
  rw [Matrix.smul_mul]
  exact W.smul_mem c hM

theorem Spread.encoded [Nonempty Q] (h : Spread q ℓ p a E u) (hg : Eᴴ * E = 1)
    (hK : (u.ideal.comp (KrausFamily.single E)).map = K.map)
    (hb : n * ℓ ≤ q) {M : Act Q B A} (hm : Branch u n M) :
    M * E ∈ neighborhood a (n * ℓ) K := by
  have ht : (KrausFamily.single E).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  exact h.branch ht (.refl p (fun _ => 0) _) rfl hK (by rwa [zero_add]) hm ()

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
