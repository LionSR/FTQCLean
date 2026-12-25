/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivRates
import FTQCLean.FT.Hamiltonian.UnivSupport

/-!
# Lemma 15.7 for one level of the scheduled tower with magic states

Gottesman's Lemma 15.7 for one level of the tower with injected magic states, scheduled and
filled with waits (`QHam.jlevelW`), in the form in which `QHam.HamModel.levelReduction` states it
for one level of the Clifford simulation: the fault-path operators of the level `n + 1`, grouped
by their bad locations at the level `n`, sum to the evolution, are locally bounded with the
rates of one level reduction, and, for Pauli faults, the level `n` with faults on the bad
locations has the outcome distribution of the level `n + 1`.

## Main definitions

* `QHam.levelJW`: the fault-path operators of the level `n`, eq. (15.67).

## Main statements

* `QHam.sum_levelJW`, `QHam.sum_superset_levelJW`: eqs. (15.63) and (15.69)-(15.71).
* `QHam.isLocallyBounded_levelJW`: eqs. (15.64)-(15.66), with explicit rates.
* `QHam.exists_bornLawI_jbadW`: Lemma 14.5 for one level with its waits.
* `QHam.FFHamModel.levelReduction_jlevelW`: Lemma 15.7 for a Hamiltonian model with
  feed-forward on the level `n + 1`.

**Scope restriction (regularity and bath):** `QHam.FFHamModel.levelReduction_jlevelW` is stated
for the models `QHam.FFHamModel`, whose terms are continuous during each time step and whose
Hamiltonian of the bath is a bounded operator; Definition 15.2 assumes neither. The statements for
any weight on fault paths and `QHam.exists_bornLawI_jbadW` carry no such restriction.

**Book erratum:** as in `QHam.HamModel.levelReduction`, the rate is not the book's
`C(A, t + 1) (2 e p) ^ (t + 1)`; the rates of the level `n` are `(a c ^ 2, (1 + ω) (1 + 259274 c)
- 1)` with `a = QHam.rateA`, under the smallness condition `a c ≤ 1`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eqs. (15.63)-(15.71), with Lemma 14.5 and Section 13.3.
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower MTower MInj CoherentTower NonMarkovianModel
  NonMarkovianLimit

universe u

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The fault-path operators of the level `n`** (eq. (15.67)): `W' Ω` is the sum of the
fault-path operators of the level `n + 1` over the fault paths whose bad locations at the level
`n` are exactly those of `Ω`. -/
noncomputable def levelJW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (n : ℕ) {E : Type u} [AddCommMonoid E]
    (Wt : Finset (jlevelW M (n + 1)).B.L → E) (Ω : Finset (jlevelW M n).B.L) : E :=
  ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ

/-- **Eq. (15.63)**: the operators `W' Ω` sum to the sum of the fault-path operators. -/
theorem sum_levelJW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (n : ℕ) {E : Type u} [AddCommMonoid E]
    (Wt : Finset (jlevelW M (n + 1)).B.L → E) : ∑ Ω, levelJW M n Wt Ω = ∑ Φ, Wt Φ :=
  sum_fiberwise univ (jbadW (jlevelW M n) (jtimeW M n)) Wt

/-- **Eqs. (15.69)-(15.71)**: the sum of the operators `W' Ω` over the sets containing `S` is
the sum of the fault-path operators whose bad locations contain `S`. -/
theorem sum_superset_levelJW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (n : ℕ) {E : Type u}
    [AddCommMonoid E] (Wt : Finset (jlevelW M (n + 1)).B.L → E) (S : Finset (jlevelW M n).B.L) :
    ∑ Ω with S ⊆ Ω, levelJW M n Wt Ω =
      ∑ Φ with S ⊆ jbadW (jlevelW M n) (jtimeW M n) Φ, Wt Φ := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (s := univ.filter fun Φ => S ⊆ jbadW (jlevelW M n) (jtimeW M n) Φ)
    (t := univ.filter fun Ω => S ⊆ Ω) (g := jbadW (jlevelW M n) (jtimeW M n))
    (fun Φ hΦ => by simpa using hΦ) Wt)
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [levelJW, filter_filter]
  refine sum_congr (ext fun Φ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩

/-- **Eqs. (15.64)-(15.66) for one level, explicit constants**: the rates `(c, ω)` at the level
`n + 1` give the rates `(a c², (1 + ω) (1 + 259274 c) - 1)` at the level `n`, with
`a = QHam.rateA`, if `a c ≤ 1`. -/
theorem isLocallyBounded_levelJW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {E : Type u}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hac : rateA * c ≤ 1)
    (hW : IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω)) :
    IsLocallyBounded (levelJW M n Wt)
      (rate2 (jlevelW M n) (rateA * c ^ 2) ((1 + ω) * (1 + 259274 * c) - 1)) :=
  isLocallyBounded_jbadW M n Wt hc hω hac hW

/-- **Lemma 14.5 for one level with its waits**: the circuit of the record `κ` at the level
`n + 1`, with Pauli faults confined to `Φ`, has the outcome distribution of the circuit of `κ`
at the level `n` with Pauli faults confined to the bad locations of `Φ`. -/
theorem exists_bornLawI_jbadW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (κ : A.C.L → Bool) (n : ℕ) {Φ : Finset (jlevelW M (n + 1)).B.L}
    {F : (jlevelW M (n + 1)).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : (jlevelW M n).B.L → Fault,
      (∀ l, l ∉ jbadW (jlevelW M n) (jtimeW M n) Φ → G l = 0) ∧
        bornLawI (((jlevelW M n).toI σ).slice κ) ((jlevelW M n).toI σ).inp G =
          bornLawI (((jlevelW M (n + 1)).toI σ).slice κ) ((jlevelW M (n + 1)).toI σ).inp F := by
  obtain ⟨G₁, hG₁, e₁⟩ :=
    exists_bornLawI_fillW (jlevelW M n).next (isSched_injTime M n) hσ κ F
  obtain ⟨G₂, hG₂, e₂⟩ := exists_bornLawI_jbad (jlevelW M n) (SMagic.jgood_levelW M n) hσ κ
    (Φ := Φ.image (wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n))))
    (F := G₁) fun l hl => hG₁ l fun x hx => hF x fun hxΦ => hl (mem_image.mpr ⟨x, hxΦ, hx⟩)
  exact ⟨G₂, hG₂, e₂.trans e₁⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 15.7 for one level of the scheduled tower with magic states.** For a Hamiltonian
model with feed-forward on the level `n + 1`, with coupling terms of norm at most `η` and at
most `m` of them at each location, the operators `W' Ω` of the level `n` sum to the evolution
(eq. (15.63)) and, if `a m η ≤ 1`, are locally bounded with the rates
`(a (m η)², (1 + m η) (1 + 259274 m η) - 1)` (eqs. (15.64)-(15.66)); see the erratum in the
module docstring. -/
theorem FFHamModel.levelReduction_jlevelW {𝓜 : Type} [SMagic 𝓜 A R] (M : 𝓜) (n : ℕ)
    {σ : Matrix (R → F2) (R → F2) ℂ} {r : ℕ}
    (Mh : FFHamModel ((jlevelW M (n + 1)).toI σ) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) (hac : rateA * (m * η) ≤ 1) :
    (∑ Ω, levelJW M n Mh.W Ω = Mh.evolution) ∧
      IsLocallyBounded (levelJW M n Mh.W)
        (rate2 (jlevelW M n) (rateA * ((m : ℝ) * η) ^ 2)
          ((1 + (m : ℝ) * η) * (1 + 259274 * ((m : ℝ) * η)) - 1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hq : 0 ≤ (m : ℝ) * η := by positivity
  refine ⟨(sum_levelJW M n Mh.W).trans Mh.sum_W, ?_⟩
  refine isLocallyBounded_levelJW M n Mh.W hq hq hac (isLocallyBounded_of_le
    (Mh.isLocallyBounded_W hη) (fun l => by positivity)
    fun l => ?_)
  have e : rate2 (jlevelW M (n + 1)) (m * η) (m * η) l = m * η := by
    unfold rate2; split_ifs <;> rfl
  rw [e]
  gcongr
  exact_mod_cast hm l

end QHam
