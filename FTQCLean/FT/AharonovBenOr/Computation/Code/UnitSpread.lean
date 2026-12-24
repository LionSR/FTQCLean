/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Locality
import FTQCLean.FT.AharonovBenOr.Computation.Code.SingleFault

/-!
# Spread one for codes that correct one error

For `q = ℓ = 1` the spread condition of Definition 17 of Aharonov and Ben-Or concerns runs on
undamaged inputs with exactly one faulty location. It says that the output agrees with the
faultless one outside one site of each block, and this site may depend on the location and on the
noise, but not on the outcomes of the measurements in the circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B X R : Ports} {G : Alphabet Q} {J O : Type}

open scoped ComplexOrder

theorem Limited.empty (s : B → O) (n : ℕ) : Limited s n ∅ := by
  classical
  intro i
  simp

theorem eq_of_outside {ρ σ : Act Q (side A R) (side A R)}
    (h : outside (∅ : Finset A) ρ = outside ∅ σ) : ρ = σ := by
  ext x y
  obtain ⟨⟨a, r⟩, rfl⟩ := (split A R Q).symm.surjective x
  obtain ⟨⟨b, r'⟩, rfl⟩ := (split A R Q).symm.surjective y
  obtain ⟨⟨d, a⟩, rfl⟩ := (apart Q (∅ : Finset A)).symm.surjective a
  obtain ⟨⟨d', b⟩, rfl⟩ := (apart Q (∅ : Finset A)).symm.surjective b
  have : Subsingleton (BadPart Q (∅ : Finset A)) :=
    ⟨fun x y => funext fun i => absurd i.property (notMem_empty _)⟩
  let _ : Unique (BadPart Q (∅ : Finset A)) := ⟨⟨d⟩, fun _ => Subsingleton.elim _ _⟩
  have := congrFun (congrFun h (a, r)) (b, r')
  simp only [outside, Fintype.sum_unique] at this
  rwa [Subsingleton.elim d default, Subsingleton.elim d' default]

/-- The printed spread condition for `q = ℓ = 1`, from the runs with exactly one faulty gate. -/
theorem spread_of_hits [Nonempty Q] {u : Script G A B} (ht : u.Timed) {E : Act Q A X}
    {V : Act Q B X} (hu : Performs u E V) (p : A → J) (s : B → O)
    (h : ∀ L, Net.Hit u L → ∃ t : Finset B, Limited s 1 t ∧
      ∀ M ∈ seenBy Q (fun b => b ∉ t), Eᴴ * L M * E = Vᴴ * M * V) :
    StepwiseSpread 1 1 p s E u := by
  classical
  refine ⟨ht, ?_⟩
  intro z R ρ _ _ σ _ _ base f hdev F j hj hb bounds _ d
  have hf : f = 0 ∧ F = ∅ := by
    rw [mul_one, Nat.sub_self, Nat.le_zero, Nat.add_eq_zero_iff, card_eq_zero] at hb
    exact hb
  obtain ⟨rfl, rfl⟩ := hf
  have hσ : σ = base := by
    obtain ⟨t, hn, hout⟩ := hdev
    have he : t = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.mp hne
      have h₁ := card_eq_zero.mp (Nat.le_zero.mp (hn (p a)))
      exact notMem_empty a (h₁ ▸ mem_filter.mpr ⟨ha, rfl⟩)
    subst he
    exact eq_of_outside hout
  subst hσ
  have hcount : z.net.fired (z.flags (insert j ∅)) = 1 := by
    rw [ledger_count z (schedule_once u ht), insert_empty_eq, card_singleton]
  have hh : Net.Hit u (z.operate (z.flags (insert j ∅)) d).adjoint.map := by
    have h₁ := (Net.timeline_spec (Script.place u le_rfl)
      ((Script.place_timed u le_rfl).mpr ht)).hit (z.operate_hit hcount d)
    rwa [← Net.hit_forget, Script.place_forget] at h₁
  obtain ⟨t, hl, hm⟩ := h _ hh
  refine ⟨t, fun o => (hl o).trans (Nat.le_add_left _ _), ?_⟩
  have hc : withReference u.ideal base = withReference (KrausFamily.single V) ρ := by
    rw [← ref_comp, ref_congr hu.channel]
  rw [hc]
  refine (congrArg (outside t) (ref_comp _ _ ρ).symm).trans ?_
  refine outside_agree (fun M hM => ?_) ρ
  have hs (T : Act Q A X) (N : Act Q A A) :
      (KrausFamily.single T).adjoint.map N = Tᴴ * N * T := by
    rw [pull_sum]
    change (∑ _ : Unit, sandwich T T) N = _
    rw [Fintype.sum_unique, sandwich_apply]
  have hs' (T : Act Q B X) (N : Act Q B B) :
      (KrausFamily.single T).adjoint.map N = Tᴴ * N * T := by
    rw [pull_sum]
    change (∑ _ : Unit, sandwich T T) N = _
    rw [Fintype.sum_unique, sandwich_apply]
  rw [pull_comp, hs, hs']
  exact hm M hM

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
