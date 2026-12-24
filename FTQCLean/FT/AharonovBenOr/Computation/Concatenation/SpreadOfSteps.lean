/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Marginals
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Split
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerProcedures

/-!
# The spread clause for corrected steps

Every noisy run of a procedure that ends with recovery is a channel
whose operators have few faults, followed by a noisy recovery. This
gives the spread condition of Definition 20 of Aharonov and Ben-Or from
an algebraic condition on the operators with few faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r : ℕ}

namespace ComputationCode

open scoped ComplexOrder

/-- The noisy runs of `u` are runs of `w` with few faults followed by noisy runs of `z`. -/
def Splits (u : Script G A C) (w : Script G A B) (z : Script G B C) : Prop :=
  ∃ (hu : u.Timed) (hz : z.Timed), u.ideal.map = z.ideal.map ∘ₗ w.ideal.map ∧
    ∀ (a : Fin u.events.length → Bool) (d : (schedule u hu).Noise a),
      ∃ (n : ℕ) (K : Device Q A B) (b : Fin z.events.length → Bool)
        (e : (schedule z hz).Noise b), K.IsTP ∧ (∀ i, K.op i ∈ histories w n) ∧
        ((schedule u hu).operate a d).map = (((schedule z hz).operate b e).comp K).map ∧
        n + (schedule z hz).net.fired b = (schedule u hu).net.fired a

theorem splits_two [Nonempty Q] {w : Script G A B} {z : Script G B C} (hw : w.Timed)
    (hz : z.Timed) : Splits (w.thenDo z) w z := by
  refine ⟨⟨hw, hz⟩, hz, LinearMap.ext fun M => KrausFamily.map_comp _ _ M, fun a d => ?_⟩
  obtain ⟨b, e, _, _, ⟨x, rfl⟩, ⟨y, rfl⟩, h, hf⟩ := Recast.schedule_split w z hw hz a ⟨d, rfl⟩
  exact ⟨_, _, e, y, (schedule w hw).operate_tp b x, operate_histories w hw b x,
    h.trans (LinearMap.ext fun M => (KrausFamily.map_comp _ _ M).symm), hf⟩

theorem histories_comp {w : Script G A B} {z : Script G B C} {n l : ℕ} {M : Act Q C B}
    {N : Act Q B A} (hm : M ∈ histories z l) (hn : N ∈ histories w n) :
    M * N ∈ histories (w.thenDo z) (n + l) := by
  refine mul_spans ?_ hm hn
  intro M hm N hn
  exact Submodule.subset_span ⟨n, l, N, M, rfl, hn, hm, rfl⟩

theorem Splits.before [Nonempty Q] {y : Script G D A} {u : Script G A C} {w : Script G A B}
    {z : Script G B C} (hy : y.Timed) (h : Splits u w z) :
    Splits (y.thenDo u) (y.thenDo w) z := by
  obtain ⟨hu, hz, hi, h⟩ := h
  refine ⟨⟨hy, hu⟩, hz, ?_, fun a d => ?_⟩
  · refine LinearMap.ext fun M => ?_
    change (u.ideal.comp y.ideal).map M = z.ideal.map ((w.ideal.comp y.ideal).map M)
    rw [KrausFamily.map_comp, KrausFamily.map_comp, hi]
    rfl
  obtain ⟨b, e, _, _, ⟨x, rfl⟩, ⟨x', rfl⟩, he, hf⟩ :=
    Recast.schedule_split y u hy hu a ⟨d, rfl⟩
  obtain ⟨n, K, b', e', hK, hh, hm, hn⟩ := h e x'
  refine ⟨_, K.comp ((schedule y hy).operate b x), b', e', hK.comp ((schedule y hy).operate_tp b x),
    fun i => histories_comp (hh i.1) (operate_histories y hy b x i.2), ?_, ?_⟩
  · rw [he, hm]
    refine LinearMap.ext fun M => ?_
    simp only [LinearMap.comp_apply, KrausFamily.map_comp]
  rw [← hf, ← hn, Nat.add_assoc]

variable {c : Code Q S} {v : Script H S S} {z : Script G (region S r B) F}
  {w : Script G A (region S r B)} {u : Script G A F} {p : F → B} {W : Act Q F B}
  {E : Act Q A X} {V : Act Q B X}

/-- A procedure that ends with a perfect reading is exact if the reading is. -/
theorem Finish.performs (hz : Finish c v r z p W) (hE : Eᴴ * E = 1)
    (hV : (W * V)ᴴ * (W * V) = 1)
    (h : ∀ M, Branch w 0 M → ∀ i,
      (repeatedRead c v r B).op i * (M * E) ∈ Submodule.span ℂ {V}) :
    Performs (w.thenDo z) E (W * V) := by
  refine exact_channel (z.ideal_tp.comp w.ideal_tp) hE hV fun ⟨i, j⟩ => ?_
  exact Eq.subst (motive := (· ∈ Submodule.span ℂ {W * V})) (Matrix.mul_assoc _ _ _).symm
    (reads_clean (V := V) (hz.reads _ (z.ideal_mem i)) (T := w.ideal.op j * E)
      (h _ (ideal_branch w j)))

/-- The printed spread clause of a procedure that ends with a perfect reading. At most `N` faults
and damaged input sites per block are counted; `ℓ` bounds the sites of `N` output blocks. -/
theorem Finish.stepwise [Nonempty Q] [Fintype J] (hz : Finish c v r z p W) (hs : Splits u w z)
    (hE : Eᴴ * E = 1) (hV : (W * V)ᴴ * (W * V) = 1) {N ℓ : ℕ}
    (hN : 0 < N) (hl : ∀ D : Finset B, D.card ≤ N → (blockSites p D).card ≤ ℓ) (hl₀ : 0 < ℓ)
    (partIn : A → J) (partOut : F → O)
    (h : ∀ (f n : ℕ) (s : Finset A), f + n ≤ N → s.card ≤ Fintype.card J * f →
      ∀ M, Branch w n M → ∀ T ∈ hurt Q (fun a => decide (a ∈ s)), ∀ i,
        (repeatedRead c v r B).op i * (M * (T * E)) ∈ Submodule.span ℂ {V}) :
    StepwiseSpread (N * ℓ) ℓ partIn partOut E u := by
  classical
  obtain ⟨hu, hzt, hi, hs⟩ := hs
  refine ⟨hu, ?_⟩
  intro z₀ R τ hτ hτ₁ σ hσ hσ₁ base f hdev F j hj hb bounds _ d
  have hcard : f + (insert j F).card ≤ N := by
    rw [card_insert_of_notMem hj]
    have h₁ : ℓ ≤ N * ℓ := Nat.le_mul_of_pos_left ℓ hN
    have h₂ : (f + F.card + 1) * ℓ ≤ N * ℓ := by
      rw [Nat.succ_mul]
      exact (Nat.le_sub_iff_add_le h₁).mp hb
    exact Nat.le_of_mul_le_mul_right h₂ hl₀
  obtain ⟨s, hsb, hout⟩ := hdev
  have hsc : s.card ≤ Fintype.card J * f := by
    rw [card_eq_sum_card_fiberwise (f := partIn) (t := univ) fun _ _ => mem_univ _]
    refine (sum_le_card_nsmul _ _ f fun j _ => ?_).trans (by rw [smul_eq_mul, card_univ])
    convert hsb j
  obtain ⟨n, K, b, e, hK, hh, hm, hn⟩ := hs (z₀.flags (insert j F)) d
  have hf : z₀.net.fired (z₀.flags (insert j F)) = (insert j F).card :=
    ledger_count z₀ (schedule_once u hu) _
  rw [hf] at hn
  have hKi (T : Act Q A A) (hT : T ∈ hurt Q fun a => decide (a ∈ s)) (j) (i) :
      (repeatedRead c v r B).op i * (K.op j * (T * E)) ∈ Submodule.span ℂ {V} := by
    rw [← Matrix.mul_assoc]
    refine span_between (fun M hM => ?_) (hh j)
    rw [Matrix.mul_assoc]
    exact h f n s (by omega) hsc M hM T hT i
  obtain ⟨D, hD, he⟩ := hz.noisy hzt hK hE hV hKi hσ hτ hout b e
  refine ⟨blockSites p D, fun o => ((card_filter_le _ _).trans (hl D (by omega))).trans
    (Nat.le_add_left _ _), ?_⟩
  refine (congrArg (outside _) ((ref_congr hm σ).trans (ref_comp _ _ σ))).trans
    (he.trans (congrArg _ ?_))
  have hc : ((z.ideal.comp w.ideal).comp (KrausFamily.single E)).map =
      (KrausFamily.single (W * V)).map := by
    refine LinearMap.ext fun M => ?_
    rw [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single]
    refine hz.performs (w := w) hE hV (fun M hM l => ?_) M
    have h₁ := h 0 0 ∅ (Nat.zero_le _) (Nat.zero_le _) M hM 1 (one_hurt _) l
    rwa [Matrix.one_mul] at h₁
  have hu' : u.ideal.map = (z.ideal.comp w.ideal).map :=
    hi.trans (LinearMap.ext fun M => (KrausFamily.map_comp _ _ M).symm)
  rw [ref_congr hu', ← ref_comp, ref_congr hc]

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
