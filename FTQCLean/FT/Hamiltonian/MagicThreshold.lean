/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompiledDistilled
import FTQCLean.FT.Hamiltonian.MagicCausal
import FTQCLean.FT.Hamiltonian.MagicDistill
import FTQCLean.FT.Hamiltonian.MagicSupport

/-!
# Theorem 15.5 in the Hamiltonian model for universal circuits

The threshold theorem for the Hamiltonian model of Definition 15.2 on the towers with magic
states: circuits of Clifford gates and `T` gates, the `T` gates performed by magic-state
injection with classically controlled corrections, the magic states distilled inside the tower.

The proof assembles the earlier files. The evolution is the sum of the fault-path operators
(`QHam.FFHamModel.sum_W`), locally bounded with the rate `m η` (`isLocallyBounded_W`). At a
configuration, a fault-path operator is that of the circuit of the record decoded from the
register (`W_apply`), so a nonzero component gives this record positive probability under Pauli
faults in the path (`QHam.HamModel.recDistI_pos_of_W`), hence the logical record positive
probability at the level `0` under faults in the bad set of the path
(`QHam.exists_level0_of_recDistI_pos`). If the bad set contains no malignant set, the outcome is
one of the ideal circuit. The other paths have small total norm: grouped by their bad set they
are locally bounded with two rates (`QHam.isLocallyBounded_jpush`), and the malignant sets cost
`(1 + c_n) ^ N (1 + malCost r ω_n) ^ K - 1` (`QHam.norm_sum_malSet_le`).

## Main definitions

* `QHam.wrongProbFF`: the probability of the outcomes of ideal probability zero, in a state of a
  level with feed-forward.

## Main statements

* `QHam.wrongProbFF_le_of_good`: the outcomes of ideal probability zero come from the fault
  paths with a bad set that is not good.
* `QHam.wrongProbFF_inj_le`: raw magic states injected at every level, without distillation.
* `QHam.wrongProbFF_distill_le`: magic states distilled by `r` rounds inside the tower.
* `QHam.word_distilled_wrongProbFF_le`: words of Clifford and `T` gates, an explicit bound at
  every number of rounds and every level.
* `QHam.exists_distilled_word_of_ffHamModel`: Theorem 15.5 in the Hamiltonian model for words
  over a universal gate set.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309), Lemma 15.6 and Lemma 15.7
(p. 312); Sections 13.2 and 13.4-13.5 for the magic states.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The probability of an impossible outcome with feed-forward**: the total weight, in a
state `Ψ` of a level `lv`, of the configurations whose outcome (the readout of the logical
record decoded from the register) has probability `0` in the distribution `ideal`. -/
noncomputable def wrongProbFF {A : FCircuit Out} (ideal : Out → ℝ) (lv : ILevel A)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) : ℝ :=
  ∑ p with ideal (A.C.readout (lv.dec (regRec lv.B.prog p.1))) = 0, ‖Ψ p‖ ^ 2

section Tower

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- A normalized register state `ψ` placed on the qubits `ι`, with `|0⟩` on every other qubit, is
normalized. -/
theorem sum_norm_isoM {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {ι : R → Q} (hι : Function.Injective ι) {ψ : (R → F2) → ℂ}
    (hψ : IsDensity (vecMulVec ψ (star ψ))) : ∑ y, ‖(isoM ι *ᵥ ψ) y‖ ^ 2 = 1 := by
  have h := (isDensity_embed hι hψ).trace_eq
  rw [embed_vecMulVec, Matrix.trace_vecMulVec] at h
  rw [← re_dotProduct_star', h, Complex.one_re]

/-- **The initial state has the norm of the bath state**: a normalized register state `ψ` placed
on the qubits `ι`, with `|0⟩` on every other qubit, the empty record and the bath state `h₀`. -/
theorem norm_vec_isoM {L Q R : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    [Fintype R] [DecidableEq R] {ι : R → Q} (hι : Function.Injective ι) {ψ : (R → F2) → ℂ}
    (hψ : IsDensity (vecMulVec ψ (star ψ))) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (h₀ : H) :
    ‖(vec 0 (isoM ι *ᵥ ψ) h₀ : StateSp (Cfg L Q) H)‖ = ‖h₀‖ := by
  have h1 := QRead.norm_vec_zero (L := L) (isoM ι *ᵥ ψ) h₀
  rw [sum_norm_isoM hι hψ, one_mul] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

omit [DecidableEq Out] in
/-- **The impossible outcomes come from the fault paths with a bad set that is not good.** Let
the register of magic states be in a unit vector `ψ`, and let `good` be a property of the sets
of locations of the level `0` such that, for every logical record `κ`, Pauli faults confined to
a good set give `κ` positive probability only if the outcome of `κ` has nonzero probability in
`ideal`. Then, for a Hamiltonian model with feed-forward of the level `n`, the probability of an
outcome of `ideal`-probability zero is at most the squared norm of the sum of the fault-path
operators whose bad set at the level `0` is not good, times `‖h₀‖ ^ 2`. -/
theorem wrongProbFF_le_of_good (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevel M n).toI (vecMulVec ψ (star ψ))) H r) (ideal : Out → ℝ)
    (good : Finset (jlevel M 0).B.L → Prop) [DecidablePred good]
    (hgood : ∀ (κ : A.C.L → Bool) (Ω₀ : Finset (jlevel M 0).B.L)
      (G : (jlevel M 0).B.L → Fault), good Ω₀ → (∀ l, l ∉ Ω₀ → G l = 0) →
      0 < bornLawI (((jlevel M 0).toI (vecMulVec ψ (star ψ))).slice κ)
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))).inp G κ → ideal (A.C.readout κ) ≠ 0)
    (h₀ : H) :
    wrongProbFF ideal ((jlevel M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀)) ≤
      (‖∑ Ω with ¬ good (jbadTo M n Ω), Mh.W Ω‖ * ‖h₀‖) ^ 2 := by
  have hσ := isDensity_pure hψ
  have hg : IGood A ((jlevel M n).toI (vecMulVec ψ (star ψ))) := (jgood_level M n).igood hσ
  have hzero : ∀ p : Cfg ((jlevel M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevel M n).toI (vecMulVec ψ (star ψ))).B.Q,
      ideal (A.C.readout (((jlevel M n).toI (vecMulVec ψ (star ψ))).dec
        (regRec (jlevel M n).B.prog p.1))) = 0 →
        ∀ Ω, good (jbadTo M n Ω) → Mh.W Ω (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀) p = 0 := by
    intro p hp Ω hΩ
    by_contra hne
    rw [Mh.W_apply hg Ω _ p] at hne
    obtain ⟨F, hF, hpos⟩ := (Mh.slice _).recDistI_pos_of_W _ Ω h₀ p hne
    have e2 : ((jlevel M n).toI (vecMulVec ψ (star ψ))).inp =
        vecMulVec (isoM (jlevel M n).ι *ᵥ ψ) (star (isoM (jlevel M n).ι *ᵥ ψ)) :=
      embed_vecMulVec _ _
    have hpos' : 0 < recDistI (((jlevel M n).toI (vecMulVec ψ (star ψ))).slice
        (((jlevel M n).toI (vecMulVec ψ (star ψ))).dec (regRec (jlevel M n).B.prog p.1)))
        ((jlevel M n).toI (vecMulVec ψ (star ψ))).inp F (regRec (jlevel M n).B.prog p.1) := by
      rw [e2]
      exact hpos
    obtain ⟨G, hG, hG0⟩ := exists_level0_of_recDistI_pos M hσ n hF _ hpos'
    exact hgood _ _ G hΩ hG hG0 hp
  have hev : ∀ p : Cfg ((jlevel M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevel M n).toI (vecMulVec ψ (star ψ))).B.Q,
      ideal (A.C.readout (((jlevel M n).toI (vecMulVec ψ (star ψ))).dec
        (regRec (jlevel M n).B.prog p.1))) = 0 →
        Mh.evolution (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀) p =
          (∑ Ω with ¬ good (jbadTo M n Ω), Mh.W Ω) (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀) p := by
    intro p hp
    have hsplit : Mh.evolution = (∑ Ω with ¬ good (jbadTo M n Ω), Mh.W Ω) +
        ∑ Ω with good (jbadTo M n Ω), Mh.W Ω := by
      let : DecidablePred fun Ω : Finset ((jlevel M n).toI (vecMulVec ψ (star ψ))).B.L =>
          good (jbadTo M n Ω) := fun Ω => ‹DecidablePred good› (jbadTo M n Ω)
      rw [← Mh.sum_W]
      exact (sum_filter_not_add_sum_filter _ _ _).symm
    rw [hsplit, _root_.add_apply, PiLp.add_apply, add_eq_left]
    have e : (∑ Ω with good (jbadTo M n Ω), Mh.W Ω) (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀) =
        ∑ Ω with good (jbadTo M n Ω), Mh.W Ω (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀) :=
      _root_.sum_apply _ _ _
    rw [e, QCoh.sum_apply']
    exact sum_eq_zero fun Ω hΩ => hzero p hp Ω (mem_filter.mp hΩ).2
  have hnorm : ‖(vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀ :
      StateSp (Cfg ((jlevel M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevel M n).toI (vecMulVec ψ (star ψ))).B.Q) H)‖ ≤ ‖h₀‖ :=
    (norm_vec_isoM (jgood_level M n).inj hσ h₀).le
  unfold wrongProbFF
  refine (sum_congr rfl fun p hp => by rw [hev p (mem_filter.mp hp).2]).trans_le ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  rw [← PiLp.norm_sq_eq_of_L2]
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

omit [DecidableEq Out] in
/-- **The impossible outcomes come from the fault paths with a bad set in `q`**, the form of
`QHam.wrongProbFF_le_of_good` with the fault paths grouped by their bad set at the level `0`:
if Pauli faults confined to a set outside `q` give a logical record positive probability only
when its outcome has nonzero probability in `ideal`, and the grouped fault-path operators with a
bad set in `q` sum to an operator of norm at most `b`, the probability of an outcome of
`ideal`-probability zero is at most `(b ‖h₀‖) ^ 2`. -/
theorem wrongProbFF_le_of_bad (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevel M n).toI (vecMulVec ψ (star ψ))) H r) (ideal : Out → ℝ)
    (q : Finset (jlevel M 0).B.L → Prop) [hq : DecidablePred q]
    (hgood : ∀ (κ : A.C.L → Bool) (Ω₀ : Finset (jlevel M 0).B.L)
      (G : (jlevel M 0).B.L → Fault), ¬ q Ω₀ → (∀ l, l ∉ Ω₀ → G l = 0) →
      0 < bornLawI (((jlevel M 0).toI (vecMulVec ψ (star ψ))).slice κ)
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))).inp G κ → ideal (A.C.readout κ) ≠ 0)
    (h₀ : H) {b : ℝ} (hb : ‖∑ Ω₀ with q Ω₀, jpush M n Mh.W Ω₀‖ ≤ b) :
    wrongProbFF ideal ((jlevel M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀)) ≤ (b * ‖h₀‖) ^ 2 := by
  refine (wrongProbFF_le_of_good M n hψ Mh ideal (fun Ω₀ => ¬ q Ω₀) hgood h₀).trans ?_
  have e : ∑ Ω with ¬ ¬ q (jbadTo M n Ω), Mh.W Ω = ∑ Ω₀ with q Ω₀, jpush M n Mh.W Ω₀ := by
    refine Eq.trans ?_ (sum_jpush M n Mh.W q).symm
    exact sum_congr (filter_congr fun Ω _ => not_not) fun _ _ => rfl
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) 2

omit [DecidableEq Out] [Fintype R] [DecidableEq R] in
/-- A weight locally bounded with nonnegative rates is locally bounded with larger rates. -/
theorem isLocallyBounded_of_le {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {E : Type*}
    [SeminormedAddCommGroup E] {W : Finset Loc → E} {p p' : Loc → ℝ}
    (hW : IsLocallyBounded W p) (hp : ∀ l, 0 ≤ p l) (hle : ∀ l, p l ≤ p' l) :
    IsLocallyBounded W p' := fun S =>
  (hW S).trans (Finset.prod_le_prod₀ (fun l _ => hp l) fun l _ => hle l)

omit [DecidableEq Out] [DecidableEq R] in
/-- The product of `1` plus the two rates of a level is at most `(1 + c) ^ N (1 + ω) ^ K`, with
`N` the number of locations and `K` the number of register qubits. -/
theorem prod_one_add_rate2_le (lv : JLevel A R) (hinj : Function.Injective lv.wl) {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 ≤ ω) :
    ∏ l, (1 + rate2 lv c ω l) ≤ (1 + c) ^ Fintype.card lv.B.L * (1 + ω) ^ Fintype.card R := by
  classical
  have h : ∀ l, 1 + rate2 lv c ω l ≤
      (1 + c) * if l ∈ univ.image lv.wl then 1 + ω else 1 := by
    intro l
    unfold rate2
    split_ifs with h1 h2 h2
    · nlinarith
    · exact absurd (mem_image.mpr (h1.imp fun r hr => ⟨mem_univ r, hr⟩)) h2
    · obtain ⟨r, -, hr⟩ := mem_image.mp h2
      exact absurd ⟨r, hr⟩ h1
    · rw [mul_one]
  refine (Finset.prod_le_prod₀ (fun l _ => by unfold rate2; split_ifs <;> linarith)
    fun l _ => h l).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const,
    card_image_of_injective _ hinj, card_univ]

omit [DecidableEq Out] in
/-- **The fault paths of a Hamiltonian model with feed-forward of the level `n`, grouped by their
bad set at the level `0`, are locally bounded** with the rates `(cAmp n (m η), wAmp n (m η)
(m η))`, for coupling terms of norm at most `η`, at most `m` of them at each location, and `m η`
at most half the threshold. -/
theorem isLocallyBounded_jpush_W (M : MagicIn A R) (n : ℕ) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) {r : ℕ} (Mh : FFHamModel ((jlevel M n).toI σ) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) (hlt : cohS * (m * η) ≤ 1 / 2) :
    IsLocallyBounded (jpush M n Mh.W)
      (rate2 (jlevel M 0) (cAmp n (m * η)) (wAmp n (m * η) (m * η))) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hq : 0 ≤ (m : ℝ) * η := by positivity
  refine isLocallyBounded_jpush M n Mh.W hq hq hlt (isLocallyBounded_of_le
    (Mh.isLocallyBounded_W ((jgood_level M n).igood hσ) hη) (fun l => by positivity)
    fun l => ?_)
  have : rate2 (jlevel M n) (m * η) (m * η) l = m * η := by unfold rate2; split_ifs <;> rfl
  rw [this]
  gcongr
  exact_mod_cast hm l

/-- **The Hamiltonian model on the tower with raw magic states injected at every level.** For a
Hamiltonian model with feed-forward of the level `n`, with coupling terms of norm at most `η`,
at most `m` of them at each location, and `m η` at most half the threshold `1 / 10484640`, an
outcome that the circuit on the register `ψ` never gives has probability at most
`(((1 + c_n) ^ N (1 + 38 m η) ^ K - 1) ‖h₀‖) ^ 2`, with `c_n = cAmp n (m η)`, `N` the number of
locations of the circuit and `K` the number of register qubits. The second factor does not
decrease with the level: the raw magic states are as noisy as the physical locations. -/
theorem wrongProbFF_inj_le (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevel M n).toI (vecMulVec ψ (star ψ))) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) (hlt : cohS * (m * η) ≤ 1 / 2)
    (h₀ : H) :
    wrongProbFF (A.adaptLaw (embed M.ι (vecMulVec ψ (star ψ))))
        ((jlevel M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevel M n).ι *ᵥ ψ) h₀)) ≤
      (((1 + cAmp n (m * η)) ^ Fintype.card A.C.L * (1 + 38 * (m * η)) ^ Fintype.card R - 1) *
        ‖h₀‖) ^ 2 := by
  have hσ := isDensity_pure hψ
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hq : 0 ≤ (m : ℝ) * η := by positivity
  have hS := cohS_pos
  have hc : 0 ≤ cAmp n (m * η) := by rw [cAmp_eq]; positivity
  have hw0 : 0 ≤ wAmp n (m * η) (m * η) := wAmp_nonneg n hq hq
  have hw : wAmp n (m * η) (m * η) ≤ 38 * (m * η) := by
    have h1 := wAmp_le n hq hlt hq
    have h2 : (m : ℝ) * η ≤ 1 / 36 := by
      rw [cohS_eq] at hlt
      linarith
    nlinarith
  refine (wrongProbFF_le_of_good M n hψ Mh _ (fun Ω₀ => Ω₀ = ∅) (fun κ Ω₀ G hΩ hG hpos => ?_)
    h₀).trans ?_
  · subst hΩ
    have hG0 : G = 0 := funext fun l => hG l (notMem_empty l)
    subst hG0
    exact (adaptLaw_pos_of_level0 M hσ κ hpos).ne'
  have hB : ‖∑ Ω with ¬ jbadTo M n Ω = ∅, Mh.W Ω‖ ≤
      (1 + cAmp n (m * η)) ^ Fintype.card A.C.L * (1 + 38 * (m * η)) ^ Fintype.card R - 1 := by
    have e : ∑ Ω with ¬ jbadTo M n Ω = ∅, Mh.W Ω = ∑ Ω with ¬ Ω = ∅, jpush M n Mh.W Ω :=
      (sum_jpush M n Mh.W fun Ω => ¬ Ω = ∅).symm
    rw [e]
    have h := NonMarkovianThreshold.norm_sum_nonempty_le
      (isLocallyBounded_jpush_W M n hσ Mh hη hm hlt)
    simp only [← Finset.ne_empty_iff_nonempty, ne_eq] at h
    refine h.trans (sub_le_sub_right ((prod_one_add_rate2_le _ (jgood_level M 0).wlinj hc
      hw0).trans ?_) 1)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (by positivity)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) 2

end Tower

section Distilled

variable [Finite Out] {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MagicIn A Rm)

/-- **The Hamiltonian model on the tower with magic states distilled inside the tower.** For the
level `n` of the tower of the composite of `A` and `r`-round factories, on raw magic states
`|T⟩`, and a Hamiltonian model with feed-forward with coupling terms of norm at most `η`, at
most `m` of them at each location, `m η` at most half the threshold `1 / 10484640`: an outcome
that `A` never gives on perfect magic states has probability at most
`(((1 + c_n) ^ N (1 + malCost r (38 m η)) ^ K - 1) ‖h₀‖) ^ 2`, with `c_n = cAmp n (m η)`, `N` the
number of locations of the composite and `K` the number of magic qubits of `A`. -/
theorem wrongProbFF_distill_le (r n : ℕ) {k : ℕ}
    (Mh : FFHamModel ((jlevel (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) (hlt : cohS * (m * η) ≤ 1 / 2)
    (h₀ : H) :
    wrongProbFF (A.adaptLaw (embed M.ι sigmaT))
        ((jlevel (compMagic A M (Fac.depth r)) n).toI sigmaT)
        (Mh.evolution (vec 0 (isoM (jlevel (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)) ≤
      (((1 + cAmp n (m * η)) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
        (1 + malCost r (38 * (m * η))) ^ Fintype.card Rm - 1) * ‖h₀‖) ^ 2 := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hq : 0 ≤ (m : ℝ) * η := by positivity
  have hS := cohS_pos
  have hc : 0 ≤ cAmp n (m * η) := by rw [cAmp_eq]; positivity
  have hw0 : 0 ≤ wAmp n (m * η) (m * η) := wAmp_nonneg n hq hq
  have hw : wAmp n (m * η) (m * η) ≤ 38 * (m * η) := by
    have h1 := wAmp_le n hq hlt hq
    have h2 : (m : ℝ) * η ≤ 1 / 36 := by
      rw [cohS_eq] at hlt
      linarith
    nlinarith
  refine wrongProbFF_le_of_bad (compMagic A M (Fac.depth r)) n (ψ := tT) sum_norm_tT Mh _
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
    (hq := fun Φ : Finset (compW A M (Fac.depth r)).C.L => inferInstance)
    (fun κ Ω₀ G hΩ hG hpos => (comp_adaptLaw_pos_of_level0 A M _
      (fun S hS hSΩ => hΩ ⟨S, hS, hSΩ⟩) hG κ hpos).ne') h₀ ?_
  refine (norm_sum_malSet_le A M r hc hw0
    (isLocallyBounded_jpush_W _ n isDensity_sigmaT Mh hη hm hlt)).trans
    (sub_le_sub_right ?_ 1)
  have h0 := malCost_nonneg r hw0
  gcongr
  exact malCost_mono r hw0 hw

end Distilled

section Words

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Hamiltonian model on words of Clifford and `T` gates, at every number of rounds and
every level.** For a word `gl` over the gate set of Clifford gates and `T`, `T†` on the register
`ι`, realized with `T` by injection and the magic states distilled by `r` rounds at the level
`n` of the tower (`CDist.dlev`), and a Hamiltonian model with feed-forward with coupling terms
of norm at most `η`, at most `m` at each location, `m η ≤ 1 / 20969280`: an outcome that the
measurement of the word applied to `|0…0⟩` never gives has probability at most
`(((1 + (c m η) ^ (2 ^ n) / c) ^ N (1 + (7980 m η) ^ (2 ^ r) / 210) ^ k - 1) ‖h₀‖) ^ 2`, with
`c = 10484640`, `k` the length of the word and `N = 20 · 15 ^ r k + 4 k + 2 |ι|`. -/
theorem word_distilled_wrongProbFF_le (gl : List (RGate ι)) (r n : ℕ) {k : ℕ}
    (Mh : FFHamModel ((dlev gl r n).toI sigmaT) H k) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) (hlt : m * η ≤ 1 / 20969280)
    (h₀ : H) :
    wrongProbFF (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
        ((dlev gl r n).toI sigmaT)
        (Mh.evolution (vec 0 (isoM (dlev gl r n).ι *ᵥ tT) h₀)) ≤
      (((1 + (10484640 * (m * η)) ^ 2 ^ n / 10484640) ^ locB r gl.length (Fintype.card ι) *
        (1 + (7980 * (m * η)) ^ 2 ^ r / 210) ^ gl.length - 1) * ‖h₀‖) ^ 2 := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hq : 0 ≤ (m : ℝ) * η := by positivity
  have hlt' : cohS * (m * η) ≤ 1 / 2 := by rw [cohS_eq]; linarith
  rw [← adaptLaw_ccirc_word]
  refine (wrongProbFF_distill_le (ccirc gl.get) (cmag gl.get) r n Mh hη hm hlt' h₀).trans ?_
  have hc : cAmp n (m * η) = (10484640 * (m * η)) ^ 2 ^ n / 10484640 := by
    rw [cAmp_eq, cohS_eq]
  have hmal : malCost r (38 * (m * η)) ≤ (7980 * (m * η)) ^ 2 ^ r / 210 := by
    have h := malCost_le r (ω := 38 * (m * η)) (by positivity) (by linarith)
    have e : (210 : ℝ) * (38 * (m * η)) = 7980 * (m * η) := by ring
    rwa [e] at h
  have hmal0 := malCost_nonneg r (ω := 38 * (m * η)) (by positivity)
  have hN : Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι) := by
    have h1 : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L =
        Fintype.card (TIdx gl.get × (Fac.depth r).Lv) +
          Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L :=
      Fintype.card_sum
    have h2 := card_compW_ccirc_le gl.get r
    omega
  have hK : Fintype.card (TIdx gl.get) ≤ gl.length := by
    simpa using card_TIdx_le gl.get
  have hX : 1 ≤ 1 + cAmp n (m * η) := by rw [hc]; linarith [show (0 : ℝ) ≤
    (10484640 * (m * η)) ^ 2 ^ n / 10484640 by positivity]
  have hY : 1 ≤ 1 + malCost r (38 * (m * η)) := by linarith
  have hb : (1 + cAmp n (m * η)) ^ Fintype.card (comp (ccirc gl.get) (cmag gl.get)
      (Fac.depth r)).C.L * (1 + malCost r (38 * (m * η))) ^ Fintype.card (TIdx gl.get) ≤
      (1 + (10484640 * (m * η)) ^ 2 ^ n / 10484640) ^ locB r gl.length (Fintype.card ι) *
        (1 + (7980 * (m * η)) ^ 2 ^ r / 210) ^ gl.length := by
    rw [← hc]
    refine mul_le_mul (pow_le_pow_right₀ hX hN) ((pow_le_pow_left₀ (by linarith)
      (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hK)) (by positivity)
      (by positivity)
  have h1 : (1 : ℝ) ≤ (1 + cAmp n (m * η)) ^ Fintype.card (comp (ccirc gl.get) (cmag gl.get)
      (Fac.depth r)).C.L * (1 + malCost r (38 * (m * η))) ^ Fintype.card (TIdx gl.get) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX) (one_le_pow₀ hY)
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) 2

/-- For `0 ≤ x < 1`, `(1 + x ^ (2 ^ r) / a) ^ K` is at most `1 + ε` for some `r`: the
doubly exponential decay of the rate beats any fixed number `K` of locations. -/
theorem exists_one_add_pow_two_pow_le {x a ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ)
    (hε : 0 < ε) : ∃ r : ℕ, (1 + x ^ 2 ^ r / a) ^ K ≤ 1 + ε := by
  have h1 : Filter.Tendsto (fun r : ℕ => x ^ 2 ^ r) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have h2 : Filter.Tendsto (fun r : ℕ => (1 + x ^ 2 ^ r / a) ^ K) Filter.atTop
      (nhds ((1 + 0 / a) ^ K)) := ((h1.div_const a).const_add 1).pow K
  rw [zero_div, add_zero, one_pow] at h2
  exact (h2.eventually (ge_mem_nhds (by linarith))).exists

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for words over a universal gate
set** (Gottesman, Theorem 15.5, p. 309, with Definition 15.2, p. 308). Let the coupling of
system and bath be a sum of terms of norm at most `η`, each acting during a time step on the
qubits of one location of the step and the bath, at most `m` of them at each location, with
`m η ≤ 1 / 20969280`. For every word `gl` of Clifford gates and `T`, `T†` and every accuracy
`0 < δ ≤ 1` there are a number of rounds of distillation `r` and a level `n` such that the
fault-tolerant circuit has at most `450 ^ n (20 · 15 ^ r k + 4 k + 2 |ι|)` locations (`k` the
length of the word) and, for every Hamiltonian model with feed-forward of this circuit, with any
bath and any Hamiltonian of the bath, the final state gives an outcome that the measurement of
the word applied to `|0…0⟩` never gives with probability at most `(δ ‖h₀‖) ^ 2`. The evolution is
unitary (`QHam.FFHamModel.evolution_mem_unitary`).

**Scope restriction (relative to Theorem 15.5):**
* the conclusion bounds the probability of the outcomes of ideal probability zero, not the
  statistical distance to the ideal distribution; for a word whose ideal distribution has full
  support it says nothing;
* the circuits are exact words of Clifford gates and `T`, `T†`; the approximation of arbitrary
  gates is the Solovay-Kitaev theorem, not composed here;
* the fault-tolerant simulation is the Steane tower with injection and 15-to-1 distillation
  `CDist.dlev`; the raw magic states are perfect `|T⟩` on the input qubits of the factories at
  the physical level, each followed by a wait location and its encoders, which are coupled to
  the bath: a faulty preparation of the raw states is modelled by these locations only;
* the numbers `r` and `n` are not given in closed form; `QHam.word_distilled_wrongProbFF_le`
  bounds the error at every `r` and `n`, from which a polylogarithmic overhead follows;
* the controller is noiseless and instantaneous and a location is scheduled after the locations
  of smaller rank (`QHam.FFHamModel`); the schedule is given as data and the coupling acts on a
  qubit only during the steps in which a location acts on it, as in `QHam.HamModel`: a waiting
  qubit is coupled to the bath only where the circuit has a wait location;
* the bath is any complete inner product space with a pure initial state `h₀`; the Hamiltonian
  of the bath and the coupling terms are bounded, self-adjoint and continuous in time during
  each time step; the cells of the record are noiseless, as in Definition 15.2;
* the threshold is `η ≤ 1 / (20969280 m)`, explicit and not optimized. -/
theorem exists_distilled_word_of_ffHamModel (gl : List (RGate ι)) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η ≤ 1 / 20969280) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r n : ℕ, Fintype.card (dlev gl r n).B.L ≤ 450 ^ n * locB r gl.length (Fintype.card ι) ∧
      ∀ (k : ℕ) (Mh : FFHamModel ((dlev gl r n).toI sigmaT) H k),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) →
        (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) → ∀ h₀ : H,
        wrongProbFF
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          ((dlev gl r n).toI sigmaT)
          (Mh.evolution (vec 0 (isoM (dlev gl r n).ι *ᵥ tT) h₀)) ≤ (δ * ‖h₀‖) ^ 2 := by
  have hq : 0 ≤ (m : ℝ) * η := by positivity
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 7980 * (m * η)) (a := 210)
    (by positivity) (by linarith) gl.length (ε := δ / 3) (by positivity)
  obtain ⟨n, hn⟩ := exists_one_add_pow_two_pow_le (x := 10484640 * (m * η)) (a := 10484640)
    (by positivity) (by linarith) (locB r gl.length (Fintype.card ι)) (ε := δ / 3)
    (by positivity)
  refine ⟨r, n, card_dlevel_le gl.get r n, fun k Mh hη hm h₀ => ?_⟩
  refine (word_distilled_wrongProbFF_le gl r n Mh hη hm hlt h₀).trans ?_
  have h1 : (1 : ℝ) ≤ (1 + (10484640 * (m * η)) ^ 2 ^ n / 10484640) ^
      locB r gl.length (Fintype.card ι) := one_le_pow₀ (by
        linarith [show (0 : ℝ) ≤ (10484640 * (m * η)) ^ 2 ^ n / 10484640 by positivity])
  have h2 : (1 : ℝ) ≤ (1 + (7980 * (m * η)) ^ 2 ^ r / 210) ^ gl.length := one_le_pow₀ (by
    linarith [show (0 : ℝ) ≤ (7980 * (m * η)) ^ 2 ^ r / 210 by positivity])
  have hb : (1 + (10484640 * (m * η)) ^ 2 ^ n / 10484640) ^ locB r gl.length (Fintype.card ι) *
      (1 + (7980 * (m * η)) ^ 2 ^ r / 210) ^ gl.length - 1 ≤ δ := by
    nlinarith
  exact pow_le_pow_left₀ (mul_nonneg (by nlinarith) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) 2

end Words

end QHam
