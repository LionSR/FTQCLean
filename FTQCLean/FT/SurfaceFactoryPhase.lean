/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRegisterLogical
import FTQCLean.Codes.Quantum.ReedMuller

/-!
# The accepted amplitudes in a 15-to-1 T factory

The five-qubit circuit uses the fifteen nonzero four-bit columns of
the Hamming matrix. Each column controls a parity into the target.
Conjugating the injected T by X reverses its sign up to a global phase.
For any fixed measurement transcript, an imperfect input contributes
an arbitrary diagonal factor on that parity. Translating the four check
bits cancels the target dependence of at most two such factors.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

abbrev Four := Fin 4 → ZMod 2
abbrev Label := {u : Fin 4 → ZMod 2 // u ≠ 0}

theorem label_card : Fintype.card Label = 15 := QRM15.card

def query (u : Label) (t : F2) (x : Four) := 1 + t + x ⬝ᵥ u.val

private theorem simplex (x : Four) : (fun u : Label => x ⬝ᵥ u.val) ∈ QRM15.C_X := by
  rw [QRM15.C_X_eq_dual_binaryHammingCode, binaryHammingCode, LinearCode.dual_ofCheck,
    LinearCode.mem_ofGenerator]
  exact ⟨x, rfl⟩

private theorem weight (x : Label → F2) : ∑ u, (x u).val = hammingNorm x := by
  rw [hammingNorm, Finset.card_filter]
  refine sum_congr rfl fun u _ => ?_
  rcases F2.eq_zero_or_eq_one (x u) with h | h <;> simp [h, ZMod.val_one]

theorem query_weight (t : F2) (x : Four) :
    (∑ u, (query u t x).val) % 8 = if t = 0 then 7 else 0 := by
  rw [weight (fun u => query u t x)]
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · simp only [query, add_zero, ↓reduceIte]
    exact QRM15.hammingNorm_one_add_mod_eight _ (simplex x)
  · simpa [query, F2.add_self] using QRM15.hammingNorm_mod_eight _ (simplex x)

private theorem phase8 : tPhase ^ 8 = 1 := by
  rw [show 8 = (2 * 2) * 2 from rfl, pow_mul, pow_mul, pow_two tPhase, tPhase_mul_self,
    Complex.I_sq]
  norm_num

private theorem phase_mod (k : ℕ) : tPhase ^ k = tPhase ^ (k % 8) := by
  conv_lhs => rw [← Nat.mod_add_div k 8, pow_add, pow_mul, phase8, one_pow, mul_one]

theorem query_phase (t : F2) (x : Four) :
    ∏ u, tPhase ^ (query u t x).val = tPhase ^ 7 * tPhase ^ t.val := by
  rw [prod_pow_eq_pow_sum, phase_mod, query_weight]
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · simp
  · rw [show (1 : F2).val = 1 from rfl, ← pow_add, phase8]
    simp

private theorem one_entry (u : Label) : ∃ i, u.val i = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp u.property
  exact ⟨i, (ZMod.two_ne_zero_iff_eq_one _).1 hi⟩

private theorem shift_two (u v : Label) :
    ∃ d : Four, d ⬝ᵥ u.val = 1 ∧ d ⬝ᵥ v.val = 1 := by
  obtain ⟨i, hi⟩ := one_entry u
  obtain ⟨j, hj⟩ := one_entry v
  rcases F2.eq_zero_or_eq_one (v.val i) with hv | hv
  · rcases F2.eq_zero_or_eq_one (u.val j) with hu | hu
    · exact ⟨Pi.single i 1 + Pi.single j 1, by
        simp [add_dotProduct, single_dotProduct, hi, hj, hv, hu]⟩
    · exact ⟨Pi.single j 1, by simp [single_dotProduct, hu, hj]⟩
  · exact ⟨Pi.single i 1, by simp [single_dotProduct, hi, hv]⟩

theorem shift {E : Finset Label} (h : #E ≤ 2) :
    ∃ d : Four, ∀ u ∈ E, d ⬝ᵥ u.val = 1 := by
  by_cases hx : #E = 2
  · obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp hx
    obtain ⟨d, hu, hv⟩ := shift_two u v
    exact ⟨d, by simp [hu, hv]⟩
  by_cases hy : #E = 1
  · obtain ⟨u, rfl⟩ := card_eq_one.mp hy
    obtain ⟨d, hu, _⟩ := shift_two u u
    exact ⟨d, by simp [hu]⟩
  have hz : #E = 0 := by omega
  exact ⟨0, by simp [card_eq_zero.mp hz]⟩

abbrev Factors := Label → F2 → ℂ

/-- The idealized noisy amplitudes before measuring the four X checks.
An overall branch scalar is kept outside this expression. -/
noncomputable def amplitude (f : Factors) (t : F2) (x : Four) : ℂ :=
  ∏ u, (tPhase ^ (query u t x).val * f u (query u t x))

theorem amplitude_eq (f : Factors) (t : F2) (x : Four) :
    amplitude f t x = tPhase ^ 7 * tPhase ^ t.val * ∏ u, f u (query u t x) := by
  rw [amplitude, prod_mul_distrib, query_phase]

theorem clean_amplitude (t : F2) (x : Four) :
    amplitude 1 t x = tPhase ^ 7 * tPhase ^ t.val := by
  simp [amplitude_eq]

/-- Projection onto four pluses gives the T ray for any two disturbed
inputs. The scalar may vanish, in which case the branch has zero mass. -/
theorem accepted {E : Finset Label} (h : #E ≤ 2) (f : Factors)
    (clean : ∀ u ∉ E, f u = 1) :
    ∃ c : ℂ, ∀ t : F2, ∑ x, amplitude f t x = c * tPhase ^ t.val := by
  let r := fun t x => ∏ u, f u (query u t x)
  obtain ⟨d, hd⟩ := shift h
  have hr : ∑ x, r 1 x = ∑ x, r 0 x := by
    rw [← Equiv.sum_comp (Equiv.addRight d) (r 1)]
    refine sum_congr rfl fun x _ => prod_congr rfl fun u _ => ?_
    by_cases hu : u ∈ E
    · change f u (query u 1 (x + d)) = _
      simp [query, add_dotProduct, hd u hu, F2.add_self, add_comm]
    · simp [clean u hu]
  refine ⟨tPhase ^ 7 * ∑ x, r 0 x, fun t => ?_⟩
  simp_rw [amplitude_eq]
  rw [← Finset.mul_sum]
  have ht : ∑ x, r t x = ∑ x, r 0 x := by
    rcases F2.eq_zero_or_eq_one t with rfl | rfl
    · rfl
    · exact hr
  change tPhase ^ 7 * tPhase ^ t.val * ∑ x, r t x = _
  rw [ht, mul_right_comm]

end LatticeSurgery.Seam.Parallel.Register.Factory
