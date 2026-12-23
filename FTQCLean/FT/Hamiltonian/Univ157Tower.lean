/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Univ157Glue
import FTQCLean.FT.Hamiltonian.UnivRates

/-!
# Lemma 15.7 for `n` levels of concatenation of a universal circuit

The iteration of Lemma 15.7 (Gottesman, eqs. (15.91)-(15.96)) for a circuit with classical
feed-forward that consumes magic states: the circuits of Section 13.2, which are universal. The
circuit `A` has a register of magic states at `M`; the level `n` of its scheduled tower injects
them at every level (`QHam.jlevelW`). There is one decoder with junk from the level `n` to the
circuit, one isometry for every logical record (`QHam.exists_towerFFDecoder`), glued to one
isometry for the circuit with its feed-forward (`QHam.ctrlD`). It depends on the circuit and `n`
only. Every locally bounded family of fault-path operators of the level `n`
(`QHam.IsFFFaultFamily`) is decoded to a locally bounded family of the circuit, with the rate
`N (a p) ^ (2 ^ n)` at the ordinary locations and `O(p)` at the first locations on the magic
states, whose encoding is not protected; total operators keep their norms and the distribution of
the logical record.

## Main statements

* `QHam.exists_towerFFDecoder`: the decoder of `n` levels, for all fault paths, all records and all
  states of the magic register.
* `QHam.exists_uniformTowerReduction_univ`: **Lemma 15.7 for `n` levels of concatenation of a
  universal circuit, one decoder for all fault paths, all families and all rates.**
* `QHam.exists_uniformTowerReduction_univ_ham`: the same for the Hamiltonian models with
  feed-forward.

Restricted relative to the book: the gadgets of the Steane code with magic states injected at every
level; a controller without noise and delay; the rate constants are not explicit; the locations on
the magic states keep a rate linear in `p` (they are purified by the distillation that is a part of
the circuit `A`, `QHam.exists_level_statDist_word_of_isFFFaultFamily`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3: Theorem 15.5, Lemmas 15.6 and 15.7 (p. 312), eqs. (15.59)-(15.67) and
(15.91)-(15.96); Section 13.2.
-/

open Matrix Finset

open scoped ComplexOrder

universe u

namespace QHam

open QCoh QRead CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower QFF MInj QIn

/-- **The decoder of `n` levels of the tower of a universal circuit** (Gottesman, Lemma 15.7
iterated, eqs. (15.91)-(15.96), with Section 13.2): one family of isometries with junk, one for
every logical record, for all fault paths and all states of the magic register. The input `σ` of the
register does not enter the decoder. -/
theorem exists_towerFFDecoder {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] (M : MagicIn A R) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (A.C.L → Bool) → ((Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
        (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ))),
      ∀ σ : Matrix (R → F2) (R → F2) ℂ,
        IsFFDecoder ((jlevelW M n).toI σ) ((jlevel M 0).toI σ) (inpR (jlevelW M n).ι)
          (inpR (jlevel M 0).ι) (jbadToW M n) (fun κ => towerRecW M κ n) J Dec := by
  choose J hJ D hD using fun κ => exists_towerSliceDecoder M (0 : Matrix (R → F2) (R → F2) ℂ) κ n
  exact ⟨_, inferInstance, sigD D, fun σ =>
    ⟨fun κ => IsRegDecoder.sigD (F := ((jlevelW M n).toI σ).slice κ)
      (E := ((jlevel M 0).toI σ).slice κ) (D := D) κ (hD κ), fun κ r => roK_eq_towerRecW M κ n r⟩⟩

/-- **Lemma 15.7 for `n` levels of concatenation of a universal circuit, with one decoder for all
fault paths** (Gottesman, p. 312, eqs. (15.59)-(15.67), iterated as in eqs. (15.91)-(15.96); magic
states and feed-forward as in Section 13.2). There are constants `a, b ≥ 1` such that for every
circuit `A` with classical feed-forward that consumes magic states at `M`, and every level `n`,
there is a decoder from the level `n` of the scheduled tower to `A`, which depends on `A`, `M` and
`n` only, with the following property. Let `W` be a locally bounded family of fault-path operators
of the level `n` with the rate `p`, from any state `φ` of the register, `a p ≤ 1` and `c ≤ 1`,
`c = N (a p) ^ (2 ^ n)`, `N` the number of locations of `A` with its waiting steps. Then

* the decoded family is a locally bounded family of fault-path operators of `A` from the state `φ`
  of the magic states, ideal outside the bad locations, with the rate `c` at the ordinary locations
  and `b (2 p + c)` at the first locations on the magic states;
* for every controller that reads the record through a causal map `g` (the identity for the circuit
  itself) the total operator of the decoded family has the norm of the total operator of `W` and
  the same distribution of the logical record, at every initial state of the bath. -/
theorem exists_uniformTowerReduction_univ : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      (n : ℕ), ∃ (J : Type) (_ : Fintype J)
        (Dec : (A.C.L → Bool) → ((Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
          (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ))),
        ∀ {σ : Matrix (R → F2) (R → F2) ℂ}, IsDensity σ →
        ∃ hDec : IsFFDecoder ((jlevelW M n).toI σ) ((jlevel M 0).toI σ) (inpR (jlevelW M n).ι)
          (inpR (jlevel M 0).ι) (jbadToW M n) (fun κ => towerRecW M κ n) J Dec,
        ∀ {H₀ : Type u} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type u}
          [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : (R → F2) → ℂ}
          {W : (A.C.L → Bool) → Finset (jlevelW M n).B.L →
            H₀ →L[ℂ] StateSp (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H} {p : ℝ},
          IsFFFaultFamily ((jlevelW M n).toI σ) (inpR (jlevelW M n).ι φ) W (fun _ => p) →
          0 ≤ p → p ≤ 1 → a * p ≤ 1 →
          (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * p) ^ 2 ^ n ≤ 1 →
          IsFFFaultFamily ((jlevel M 0).toI σ) (inpR (jlevel M 0).ι φ) (hDec.fam W)
              (rate2 (jlevel M 0) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * p) ^ 2 ^ n)
                (b * (2 * p + (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * p) ^ 2 ^ n))) ∧
            ∀ g, IsCausalMap A g → ∀ h₀ : H₀,
              ‖(∑ Ω, ffFam ((jlevel M 0).toI σ) g (hDec.fam W) Ω) h₀‖ =
                  ‖(∑ Φ, ffFam ((jlevelW M n).toI σ) g W Φ) h₀‖ ∧
                ∀ κ, outDistQ (fun y => (((jlevel M 0).toI σ).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI σ) g (hDec.fam W) Ω) h₀) κ =
                  outDistQ (fun y => (((jlevelW M n).toI σ).withCtrl g).dec
                      (regRec (jlevelW M n).B.prog y.1))
                    ((∑ Φ, ffFam ((jlevelW M n).toI σ) g W Φ) h₀) κ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, fun {Out A R} _ _ M n => ?_⟩
  obtain ⟨J, hJ, Dec, hD⟩ := exists_towerFFDecoder M n
  refine ⟨J, hJ, Dec, fun {σ} hσ => ⟨hD σ, ?_⟩⟩
  intro H₀ _ _ H _ _ φ W p hW hp hp1 hap hN
  have hg' := (jgood_levelW M n).igood hσ
  have hg := (jgood_level M 0).igood hσ
  refine ⟨⟨fun κ Ω h₀ => (hD σ).fam_mem (φ := φ) hW.mem κ Ω h₀, fun g hc => ?_⟩, fun g hc h₀ =>
    ⟨(hD σ).norm_sum_ffFam_fam hg' hg hc W h₀, (hD σ).outDistQ_sum_ffFam_fam hg' hg hc W h₀⟩⟩
  refine (hD σ).isLocallyBounded_fam hg' hg hc W ?_
  have hW' : IsLocallyBounded (ffFam ((jlevelW M n).toI σ) g W) (rate2 (jlevelW M n) p p) := by
    refine isLocallyBounded_of_le (hW.bound g hc) (fun l => hp) fun l => ?_
    unfold rate2
    split_ifs <;> exact le_rfl
  have h := hab M n _ hp hp hp1 hap hN hW'
  rw [two_mul]
  exact h

/-! ### Hamiltonian models -/

section Ham

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Out : Type} {A : FCircuit Out}

/-- **The evolution of a model with feed-forward from the register `φ` of norm one** preserves the
norm of the state of the bath. -/
theorem norm_evolution_vec {lv : ILevel A} (hg : IGood A lv) {r : ℕ} (Mh : FFHamModel lv H r)
    {φ : (lv.B.Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) (h₀ : H) :
    ‖Mh.evolution (vec 0 φ h₀)‖ = ‖h₀‖ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have e : Mh.evolution (vec 0 φ h₀) = 0 := PiLp.ext fun _ => Subsingleton.elim _ _
    rw [e, Subsingleton.elim h₀ 0, norm_zero, norm_zero]
  · have h1 := QRead.norm_vec_zero (L := lv.B.L) φ h₀
    rw [hφ, one_mul] at h1
    rw [ContinuousLinearMap.norm_map_of_mem_unitary (Mh.evolution_mem_unitary hg)]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- The total operator with feed-forward of the family of a model has the distribution of the
logical record of the evolution of the model. -/
theorem outDistQ_sum_ffFam_ham {lv : ILevel A} (hg : IGood A lv) {r : ℕ}
    (Mh : FFHamModel lv H r) (φ : (lv.B.Q → F2) → ℂ) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) (h₀ : H) (κ : A.C.L → Bool) :
    outDistQ (fun y => (lv.withCtrl g).dec (regRec lv.B.prog y.1))
        ((∑ Φ, ffFam lv g (Mh.fam φ) Φ) h₀) κ =
      outDistQ (fun y => (lv.withCtrl g).dec (regRec lv.B.prog y.1))
        ((Mh.withCtrl g hc).evolution (vec 0 φ h₀)) κ := by
  rw [Mh.sum_ffFam_fam hg φ hc]

end Ham

/-- **Lemma 15.7 for `n` levels of concatenation of a universal circuit in the Hamiltonian noise
model** (Definition 15.2 with feed-forward, `QHam.FFHamModel`), with one decoder for all fault
paths and all models: with coupling terms of norm at most `η`, at most `m` of them at each
location, and the magic states in the pure state `ψ`, the decoded family is ideal outside the bad
locations, it has the rate `c = N (a m η) ^ (2 ^ n)` at the ordinary locations and
`b (2 m η + c)` at the first locations on the magic states, and for every causal controller its
total operator maps every state `h₀` of the bath to a state of norm `‖h₀‖` with the distribution of
the logical record of the evolution of the model. -/
theorem exists_uniformTowerReduction_univ_ham : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      (n : ℕ), ∃ (J : Type) (_ : Fintype J)
        (Dec : (A.C.L → Bool) → ((Cfg (jlevelW M n).B.L (jlevelW M n).B.Q → ℂ) →ₗ[ℂ]
          (Cfg (jlevel M 0).B.L (jlevel M 0).B.Q × J → ℂ))),
        ∀ {ψ : (R → F2) → ℂ}, ∑ τ, ‖ψ τ‖ ^ 2 = 1 →
        ∃ hDec : IsFFDecoder ((jlevelW M n).toI (vecMulVec ψ (star ψ)))
          ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevelW M n).ι)
          (inpR (jlevel M 0).ι) (jbadToW M n) (fun κ => towerRecW M κ n) J Dec,
        ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
          (Mh : FFHamModel ((jlevelW M n).toI (vecMulVec ψ (star ψ))) H r) {η : ℝ} {m : ℕ},
          (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
          (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ m) → m * η ≤ 1 → a * (m * η) ≤ 1 →
          (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n ≤ 1 →
          IsFFFaultFamily ((jlevel M 0).toI (vecMulVec ψ (star ψ))) (inpR (jlevel M 0).ι ψ)
              (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ)))
              (rate2 (jlevel M 0)
                ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n)
                (b * (2 * (m * η) +
                  (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * (m * η)) ^ 2 ^ n))) ∧
            ∀ g (hc : IsCausalMap A g) (h₀ : H),
              ‖(∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                  (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h₀‖ = ‖h₀‖ ∧
                ∀ κ, outDistQ (fun y =>
                    (((jlevel M 0).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevel M 0).B.prog y.1))
                    ((∑ Ω, ffFam ((jlevel M 0).toI (vecMulVec ψ (star ψ))) g
                      (hDec.fam (Mh.fam (inpR (jlevelW M n).ι ψ))) Ω) h₀) κ =
                  outDistQ (fun y =>
                    (((jlevelW M n).toI (vecMulVec ψ (star ψ))).withCtrl g).dec
                      (regRec (jlevelW M n).B.prog y.1))
                    ((Mh.withCtrl g hc).evolution (vec 0 (inpR (jlevelW M n).ι ψ) h₀)) κ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_uniformTowerReduction_univ.{u}
  refine ⟨a, b, ha, hb, fun {Out A R} _ _ M n => ?_⟩
  obtain ⟨J, hJ, Dec, hD⟩ := hab M n
  refine ⟨J, hJ, Dec, fun {ψ} hψ => ?_⟩
  have hσ : IsDensity (vecMulVec ψ (star ψ)) := QIn.isDensity_pure hψ
  obtain ⟨hDec, h⟩ := hD hσ
  refine ⟨hDec, ?_⟩
  intro H _ _ _ r Mh η m hη hm h1 hap hN
  have hg' := (jgood_levelW M n).igood hσ
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have h2 : ∑ y, ‖(isoM (jlevelW M n).ι *ᵥ ψ) y‖ ^ 2 = 1 := by
    have h3 := (isDensity_embed (jgood_levelW M n).inj hσ).trace_eq
    rw [embed_vecMulVec, Matrix.trace_vecMulVec] at h3
    rw [← re_dotProduct_star', h3, Complex.one_re]
  have hW := Mh.isFFFaultFamily_fam (φ := inpR (jlevelW M n).ι ψ) hg' h2 hη hm
  obtain ⟨h3, h4⟩ := h hW (by positivity) h1 hap hN
  refine ⟨h3, fun g hc h₀ => ⟨((h4 g hc h₀).1).trans ?_, fun κ => ((h4 g hc h₀).2 κ).trans ?_⟩⟩
  · exact (congrArg norm (Mh.sum_ffFam_fam hg' _ hc h₀)).trans
      (norm_evolution_vec (igood_withCtrl hg' hc) _ h2 h₀)
  · exact outDistQ_sum_ffFam_ham hg' Mh (inpR (jlevelW M n).ι ψ) hc h₀ κ

end QHam
