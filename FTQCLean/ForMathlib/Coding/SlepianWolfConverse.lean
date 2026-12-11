/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.SlepianWolf
import FTQCLean.ForMathlib.Coding.EntropyCalculus
import FTQCLean.ForMathlib.Coding.ChannelConverse

/-!
# The Slepian–Wolf theorem (converse)

Any pair of encoders `e₁ : Aⁿ → Fin K₁`, `e₂ : Bⁿ → Fin K₂` with a joint decoder of error
probability `Pₑ` satisfies, with `n` the block length,

* `log K₁ ≥ n H(X | Y) - log 2 - Pₑ n log (|A| |B|)` (`DiscreteEntropy.sw_converse_fst`),
* `log K₂ ≥ n H(Y | X) - log 2 - Pₑ n log (|A| |B|)` (`DiscreteEntropy.sw_converse_snd`),
* `log (K₁ K₂) ≥ n H(X, Y) - log 2 - Pₑ n log (|A| |B|)` (`DiscreteEntropy.sw_converse_sum`),

where `H(X | Y) = H(X, Y) - H(Y)`.  Together with `DiscreteEntropy.slepian_wolf_rates` this
identifies the Slepian–Wolf rate region.

The common tool is Fano's inequality for a source observed through a map,
`DiscreteEntropy.H_le_ent_add_fano`: `H(ω) ≤ H(G ω) + log 2 + Pₑ log |Ω|` for any estimator
of `ω` from `G ω`.
-/

open Finset Real

namespace DiscreteEntropy

section Fano

variable {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq Ω] [DecidableEq S] {r : Ω → ℝ}

/-- **Fano's inequality for an observed source.** If `ω` is estimated by `g (G ω)` with error
probability `Pₑ`, then `H(ω) ≤ H(G ω) + log 2 + Pₑ log |Ω|`. -/
theorem H_le_ent_add_fano (hr0 : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (G : Ω → S) (g : S → Ω)
    (hΩ : 2 ≤ Fintype.card Ω) :
    H r ≤ ent r G + log 2 +
      (∑ ω, r ω * (if g (G ω) ≠ ω then 1 else 0)) * log (Fintype.card Ω) := by
  set q : Ω × S → ℝ := fun x => if G x.1 = x.2 then r x.1 else 0 with hq
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    simp only [hq]
    split_ifs
    · exact hr0 _
    · exact le_rfl
  have hq1 : ∑ x, q x = 1 := by
    rw [Fintype.sum_prod_type, ← hr1]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hq, sum_ite_eq, mem_univ, ↓reduceIte]
  have hHq : H q = H r := by
    rw [H, H, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hq, apply_ite negMulLog, negMulLog_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have hsnd : snd q = law r G := by
    funext s
    rw [snd, law, sum_filter]
  have herr : err q g = ∑ ω, r ω * (if g (G ω) ≠ ω then 1 else 0) := by
    rw [err, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (G ω)]
    · simp only [hq, ↓reduceIte, ne_eq, mul_ite, mul_one, mul_zero, eq_comm (a := ω)]
    · intro s _ hs
      simp only [hq, Ne.symm hs, ↓reduceIte, ite_self]
    · intro h
      exact absurd (mem_univ _) h
  have hF := fano hq0 hq1 g hΩ
  rw [hHq, hsnd, herr] at hF
  set P := ∑ ω, r ω * (if g (G ω) ≠ ω then 1 else 0)
  have hP0 : 0 ≤ P := sum_nonneg fun ω _ => mul_nonneg (hr0 ω) (by split_ifs <;> norm_num)
  have hcard : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hΩ
  have hlog : log ((Fintype.card Ω : ℝ) - 1) ≤ log (Fintype.card Ω) :=
    log_le_log (by linarith) (by linarith)
  have := binEntropy_le_log_two (p := P)
  have := mul_le_mul_of_nonneg_left hlog hP0
  rw [ent]
  linarith

end Fano

section Converse

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq A] [DecidableEq B]
  [DecidableEq ι] {p : A × B → ℝ}

omit [DecidableEq A] [DecidableEq B] in
/-- The entropy of `n` independent pairs is `n H(X, Y)`. -/
theorem H_pairLaw (hp1 : ∑ z, p z = 1) :
    H (pairLaw (ι := ι) p) = Fintype.card ι * H p := by
  have h : H (pairLaw (ι := ι) p) = H (fun w : ι → A × B => ∏ _i : ι, p (w _i)) := by
    rw [H, H, ← (Equiv.arrowProdEquivProdArrow ι (fun _ => A) (fun _ => B)).sum_comp]
    refine sum_congr rfl fun w _ => ?_
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, pairLaw]
  rw [h, H_pi (fun _ => p) fun _ => hp1, sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq A] in
/-- The entropy of `n` independent copies of `Y` is `n H(Y)`. -/
theorem ent_pairLaw_snd (hp1 : ∑ z, p z = 1) :
    ent (pairLaw (ι := ι) p) (fun z => z.2) = Fintype.card ι * H (margY p) := by
  have hlaw : law (pairLaw (ι := ι) p) (fun z => z.2) = iid (margY p) := by
    funext y
    rw [law, ← sum_pairLaw_snd y, sum_filter, Fintype.sum_prod_type, sum_comm]
    refine (sum_eq_single y ?_ ?_).trans ?_
    · intro b _ hb
      simp only [hb, ↓reduceIte, sum_const_zero]
    · intro h
      exact absurd (mem_univ _) h
    · simp only [↓reduceIte]
  rw [ent, hlaw]
  exact (H_pi (fun _ => margY p) fun _ => sum_margY hp1).trans (by
    rw [sum_const, card_univ, nsmul_eq_mul])

omit [DecidableEq B] in
/-- The entropy of `n` independent copies of `X` is `n H(X)`. -/
theorem ent_pairLaw_fst (hp1 : ∑ z, p z = 1) :
    ent (pairLaw (ι := ι) p) (fun z => z.1) = Fintype.card ι * H (margX p) := by
  have hlaw : law (pairLaw (ι := ι) p) (fun z => z.1) = iid (margX p) := by
    funext x
    rw [law, ← sum_pairLaw_fst x, sum_filter, Fintype.sum_prod_type]
    refine (sum_eq_single x ?_ ?_).trans ?_
    · intro b _ hb
      simp only [hb, ↓reduceIte, sum_const_zero]
    · intro h
      exact absurd (mem_univ _) h
    · simp only [↓reduceIte]
  rw [ent, hlaw]
  exact (H_pi (fun _ => margX p) fun _ => sum_margX hp1).trans (by
    rw [sum_const, card_univ, nsmul_eq_mul])

omit [DecidableEq A] [DecidableEq B] in
theorem log_card_pairs :
    log (Fintype.card ((ι → A) × (ι → B))) =
      Fintype.card ι * log (Fintype.card A * Fintype.card B) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ← mul_pow, Nat.cast_pow,
    Nat.cast_mul, log_pow]

/-- Entropy of a map into a finite set is at most the log of its size. -/
theorem ent_le_log_card {Ω T : Type*} [Fintype Ω] [Fintype T] [DecidableEq T] [Nonempty T]
    {r : Ω → ℝ} (hr0 : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (F : Ω → T) :
    ent r F ≤ log (Fintype.card T) :=
  H_le_log_card (law_nonneg hr0 F) (by rw [sum_law, hr1])

/-- Subadditivity of entropy for two maps. -/
theorem ent_pair_le {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {r : Ω → ℝ} (hr0 : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (F : Ω → X)
    (G : Ω → Y) : ent r (fun ω => (F ω, G ω)) ≤ ent r F + ent r G := by
  have h := ent_submod hr0 hr1 (fun _ => ()) F G
  have e1 : ent r (fun ω => ((), F ω, G ω)) = ent r (fun ω => (F ω, G ω)) :=
    ent_eq_of_factor hr0 (fun x => ((), x)) (fun x => x.2) (fun _ => rfl) (fun _ => rfl)
  have e2 : ent r (fun ω => ((), F ω)) = ent r F :=
    ent_eq_of_factor hr0 (fun x => ((), x)) (fun x => x.2) (fun _ => rfl) (fun _ => rfl)
  have e3 : ent r (fun ω => ((), G ω)) = ent r G :=
    ent_eq_of_factor hr0 (fun x => ((), x)) (fun x => x.2) (fun _ => rfl) (fun _ => rfl)
  have e0 : ent r (fun _ : Ω => ()) = 0 := ent_const hr1 ()
  rw [e1, e2, e3, e0, add_zero] at h
  exact h

variable {K₁ K₂ : ℕ}

/-- The error probability of a Slepian–Wolf code. -/
noncomputable def swErr (p : A × B → ℝ) (e₁ : (ι → A) → Fin K₁) (e₂ : (ι → B) → Fin K₂)
    (d : Fin K₁ × Fin K₂ → (ι → A) × (ι → B)) : ℝ :=
  ∑ z, pairLaw p z * (if d (e₁ z.1, e₂ z.2) ≠ z then 1 else 0)

/-- **Slepian–Wolf converse, sum rate.** `n H(X, Y) ≤ log (K₁ K₂) + log 2 + Pₑ n log(|A||B|)`. -/
theorem sw_converse_sum (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (e₁ : (ι → A) → Fin K₁) (e₂ : (ι → B) → Fin K₂)
    (d : Fin K₁ × Fin K₂ → (ι → A) × (ι → B))
    (hΩ : 2 ≤ Fintype.card ((ι → A) × (ι → B))) :
    Fintype.card ι * H p ≤ log (K₁ * K₂) + log 2 +
      swErr p e₁ e₂ d * (Fintype.card ι * log (Fintype.card A * Fintype.card B)) := by
  have : Nonempty (Fin K₁) := ⟨⟨0, hK₁⟩⟩
  have : Nonempty (Fin K₂) := ⟨⟨0, hK₂⟩⟩
  have hF := H_le_ent_add_fano (pairLaw_nonneg hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => (e₁ z.1, e₂ z.2)) d hΩ
  rw [H_pairLaw hp1, log_card_pairs] at hF
  have hG := ent_le_log_card (pairLaw_nonneg (ι := ι) hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => (e₁ z.1, e₂ z.2))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hG
  rw [swErr]
  linarith

/-- **Slepian–Wolf converse, first rate.**
`n (H(X, Y) - H(Y)) ≤ log K₁ + log 2 + Pₑ n log(|A||B|)`. -/
theorem sw_converse_fst (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hK₁ : 0 < K₁) (e₁ : (ι → A) → Fin K₁) (e₂ : (ι → B) → Fin K₂)
    (d : Fin K₁ × Fin K₂ → (ι → A) × (ι → B))
    (hΩ : 2 ≤ Fintype.card ((ι → A) × (ι → B))) :
    Fintype.card ι * (H p - H (margY p)) ≤ log K₁ + log 2 +
      swErr p e₁ e₂ d * (Fintype.card ι * log (Fintype.card A * Fintype.card B)) := by
  have : Nonempty (Fin K₁) := ⟨⟨0, hK₁⟩⟩
  have hF := H_le_ent_add_fano (pairLaw_nonneg hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => (e₁ z.1, z.2)) (fun s => d (s.1, e₂ s.2)) hΩ
  rw [H_pairLaw hp1, log_card_pairs] at hF
  dsimp only at hF
  have hsub := ent_pair_le (pairLaw_nonneg (ι := ι) hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => e₁ z.1) (fun z => z.2)
  have h1 := ent_le_log_card (pairLaw_nonneg (ι := ι) hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => e₁ z.1)
  rw [Fintype.card_fin] at h1
  rw [ent_pairLaw_snd hp1] at hsub
  rw [swErr]
  linarith

/-- **Slepian–Wolf converse, second rate.**
`n (H(X, Y) - H(X)) ≤ log K₂ + log 2 + Pₑ n log(|A||B|)`. -/
theorem sw_converse_snd (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (hK₂ : 0 < K₂) (e₁ : (ι → A) → Fin K₁) (e₂ : (ι → B) → Fin K₂)
    (d : Fin K₁ × Fin K₂ → (ι → A) × (ι → B))
    (hΩ : 2 ≤ Fintype.card ((ι → A) × (ι → B))) :
    Fintype.card ι * (H p - H (margX p)) ≤ log K₂ + log 2 +
      swErr p e₁ e₂ d * (Fintype.card ι * log (Fintype.card A * Fintype.card B)) := by
  have : Nonempty (Fin K₂) := ⟨⟨0, hK₂⟩⟩
  have hF := H_le_ent_add_fano (pairLaw_nonneg hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => (z.1, e₂ z.2)) (fun s => d (e₁ s.1, s.2)) hΩ
  rw [H_pairLaw hp1, log_card_pairs] at hF
  dsimp only at hF
  have hsub := ent_pair_le (pairLaw_nonneg (ι := ι) hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => z.1) (fun z => e₂ z.2)
  have h2 := ent_le_log_card (pairLaw_nonneg (ι := ι) hp0) (sum_pairLaw hp1)
    (fun z : (ι → A) × (ι → B) => e₂ z.2)
  rw [Fintype.card_fin] at h2
  rw [ent_pairLaw_fst hp1] at hsub
  rw [swErr]
  linarith

end Converse

end DiscreteEntropy
