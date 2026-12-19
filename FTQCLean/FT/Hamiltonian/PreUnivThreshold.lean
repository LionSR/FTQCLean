/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivThreshold
import FTQCLean.FT.Hamiltonian.PreRecord
import FTQCLean.FT.Hamiltonian.PreUnivLevel

/-!
# Theorem 15.5 for Clifford + `T` words with every qubit coupled before its first location

`QHam.exists_threshold_word_hamiltonian` couples a qubit of the scheduled tower of a word to the
bath only between its first and its last location. This file proves the same statement on the
levels with their prewaits (`QHam.jlevelP`), in which every qubit except the register qubits of
the raw magic states is coupled to the bath from time `0` to its last location
(`QHam.preCoupled_iff`).

A fault path of the level with its prewaits is grouped by its part at the locations of the level
(`QHam.preW`): Pauli faults at the prewaits act on qubits that are prepared later and do not
change the outcome distribution of a logical record (`QHam.recDistI_pfill`), so the level
reduction of `FTQCLean.FT.Hamiltonian.UnivSupport` applies to that part, and the rates are needed
only at the locations of the level (`QHam.isLocallyBounded_preW`).

## Remaining restrictions

* A qubit is not coupled to the bath after its last location, typically its measurement: the
  bath could then read the outcome (see the module docstring of
  `FTQCLean.FT.Hamiltonian.UnivThreshold`).
* A register qubit, which receives a raw magic state, is coupled only from its first location,
  the wait of the raw state: no preparation follows a coupling before it, which would act on the
  raw state at a number of steps that grows with the level, while the rates of
  `QHam.exists_rates_jpushW` allow one location of the raw state there.
* A level with no location keeps no prewait.

## Main definitions

* `QHam.FFSimulatesWrongPre`: a level with its prewaits simulates a distribution in the
  Hamiltonian model, up to impossible outcomes.

## Main statements

* `QHam.wrongProbFF_le_of_goodP`, `QHam.wrongProbFF_le_of_badP`: the impossible outcomes come
  from the fault paths whose part at the locations of the level has a bad set that is not good.
* `QHam.exists_wrongProbFF_distillP_le`: the bound at every number of rounds and every level.
* `QHam.exists_threshold_word_hamiltonian_pre`: Theorem 15.5 for words, with the probability of
  an impossible outcome as the measure of the error, every qubit but the register qubits coupled
  from time `0`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312); Sections 13.2 and 13.4-13.5 for magic states.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

section Support

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **From a record of the level `n` with its prewaits to the circuit.** If the circuit of the
logical record decoded from a physical record `ρ` of the level with its prewaits gives `ρ`
positive probability with Pauli faults confined to `Φ`, then the circuit of this logical record,
with Pauli faults confined to the bad set in the circuit of the part of `Φ` at the locations of
the level, gives the logical record positive probability. -/
theorem exists_level0_of_recDistI_posP (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) {Φ : Finset (jlevelP M n).B.L}
    {F : (jlevelP M n).B.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) (ρ : (jlevelP M n).B.L → Bool)
    (h : 0 < recDistI (((jlevelP M n).toI σ).slice (((jlevelP M n).toI σ).dec ρ))
      ((jlevelP M n).toI σ).inp F ρ) :
    ∃ G : (jlevel M 0).B.L → Fault, (∀ l, l ∉ jbadToW M n Φ.toLeft → G l = 0) ∧
      0 < bornLawI (((jlevel M 0).toI σ).slice (((jlevelP M n).toI σ).dec ρ))
        ((jlevel M 0).toI σ).inp G (((jlevelP M n).toI σ).dec ρ) := by
  set κ := ((jlevelW M n).toI σ).dec fun l => ρ (Sum.inl l)
  have hg := jgood_levelW M n
  have hrec := recDistI_pfill (((jlevelW M n).toI σ).slice κ) (jtimeW M n) (jlevelW M n).preT
    (isSched_jtimeW M n) (jlevelW M n).range_subset_preT (hg.pf κ) ((jlevelW M n).toI σ).inp F
    fun l => ρ (Sum.inl l)
  have hpos : 0 < recDistI (((jlevelW M n).toI σ).slice κ) ((jlevelW M n).toI σ).inp
      (fun l => F (Sum.inl l)) (fun l => ρ (Sum.inl l)) := by
    refine lt_of_lt_of_le ?_ (le_of_eq hrec)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun ρ' _ => ?_) (mem_univ ρ))
    · split_ifs with hc
      exacts [h, absurd rfl hc]
    · split_ifs
      · exact recDistI_nonneg (pfill (((jlevelW M n).toI σ).slice κ) (jtimeW M n)
          (jlevelW M n).preT) ((hg.igood hσ).inp.psd) F ρ'
      · exact le_rfl
  exact exists_level0_of_recDistI_posW M hσ n (Φ := Φ.toLeft) (F := fun l => F (Sum.inl l))
    (fun s hs => hF _ fun h' => hs (mem_toLeft.mpr h')) _ hpos

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The impossible outcomes come from the fault paths whose part at the locations of the level
has a bad set in the circuit that is not good.** As `QHam.wrongProbFF_le_of_goodW`, on the
level `n` with its prewaits: the faults at the prewaits are not counted. -/
theorem wrongProbFF_le_of_goodP (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevelP M n).toI (vecMulVec ψ (star ψ))) H r) (ideal : Out → ℝ)
    (good : Finset (jlevel M 0).B.L → Prop) [DecidablePred good]
    (hgood : ∀ (κ : A.C.L → Bool) (Ω₀ : Finset (jlevel M 0).B.L)
      (G : (jlevel M 0).B.L → Fault), good Ω₀ → (∀ l, l ∉ Ω₀ → G l = 0) →
      0 < bornLawI (((jlevel M 0).toI (vecMulVec ψ (star ψ))).slice κ)
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))).inp G κ → ideal (A.C.readout κ) ≠ 0)
    (h₀ : H) :
    wrongProbFF ideal ((jlevelP M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀)) ≤
      (‖∑ Ω with ¬ good (jbadToW M n Ω.toLeft), Mh.W Ω‖ * ‖h₀‖) ^ 2 := by
  have hσ := isDensity_pure hψ
  have hg : IGood A ((jlevelP M n).toI (vecMulVec ψ (star ψ))) := (jgood_levelP M n).igood hσ
  have hzero : ∀ p : Cfg ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.Q,
      ideal (A.C.readout (((jlevelP M n).toI (vecMulVec ψ (star ψ))).dec
        (regRec (jlevelP M n).B.prog p.1))) = 0 →
        ∀ Ω, good (jbadToW M n Ω.toLeft) →
          Mh.W Ω (vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀) p = 0 := by
    intro p hp Ω hΩ
    by_contra hne
    rw [Mh.W_apply hg Ω _ p] at hne
    obtain ⟨F, hF, hpos⟩ := (Mh.slice _).recDistI_pos_of_W _ Ω h₀ p hne
    have e2 : ((jlevelP M n).toI (vecMulVec ψ (star ψ))).inp =
        vecMulVec (isoM (jlevelP M n).ι *ᵥ ψ) (star (isoM (jlevelP M n).ι *ᵥ ψ)) :=
      embed_vecMulVec _ _
    have hpos' : 0 < recDistI (((jlevelP M n).toI (vecMulVec ψ (star ψ))).slice
        (((jlevelP M n).toI (vecMulVec ψ (star ψ))).dec (regRec (jlevelP M n).B.prog p.1)))
        ((jlevelP M n).toI (vecMulVec ψ (star ψ))).inp F (regRec (jlevelP M n).B.prog p.1) := by
      rw [e2]
      exact hpos
    obtain ⟨G, hG, hG0⟩ := exists_level0_of_recDistI_posP M hσ n hF _ hpos'
    exact hgood _ _ G hΩ hG hG0 hp
  have hev : ∀ p : Cfg ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.Q,
      ideal (A.C.readout (((jlevelP M n).toI (vecMulVec ψ (star ψ))).dec
        (regRec (jlevelP M n).B.prog p.1))) = 0 →
        Mh.evolution (vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀) p =
          (∑ Ω with ¬ good (jbadToW M n Ω.toLeft), Mh.W Ω)
            (vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀) p := by
    intro p hp
    have hsplit : Mh.evolution = (∑ Ω with ¬ good (jbadToW M n Ω.toLeft), Mh.W Ω) +
        ∑ Ω with good (jbadToW M n Ω.toLeft), Mh.W Ω := by
      let : DecidablePred fun Ω : Finset ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.L =>
          good (jbadToW M n Ω.toLeft) := fun Ω => ‹DecidablePred good› (jbadToW M n Ω.toLeft)
      rw [← Mh.sum_W]
      exact (sum_filter_not_add_sum_filter _ _ _).symm
    rw [hsplit, _root_.add_apply, PiLp.add_apply, add_eq_left]
    have e : (∑ Ω with good (jbadToW M n Ω.toLeft), Mh.W Ω)
          (vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀) =
        ∑ Ω with good (jbadToW M n Ω.toLeft), Mh.W Ω (vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀) :=
      _root_.sum_apply _ _ _
    rw [e, QCoh.sum_apply']
    exact sum_eq_zero fun Ω hΩ => hzero p hp Ω (mem_filter.mp hΩ).2
  have hnorm : ‖(vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀ :
      StateSp (Cfg ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.L
        ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.Q) H)‖ ≤ ‖h₀‖ := by
    have h1 := QRead.norm_vec_zero (L := ((jlevelP M n).toI (vecMulVec ψ (star ψ))).B.L)
      (isoM (jlevelP M n).ι *ᵥ ψ) h₀
    have h2 : ∑ y, ‖(isoM (jlevelP M n).ι *ᵥ ψ) y‖ ^ 2 = 1 := by
      have h3 := (isDensity_embed (jgood_levelP M n).inj hσ).trace_eq
      rw [embed_vecMulVec, Matrix.trace_vecMulVec] at h3
      rw [← re_dotProduct_star', h3, Complex.one_re]
    rw [h2, one_mul] at h1
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1).le
  unfold wrongProbFF
  refine (sum_congr rfl fun p hp => by rw [hev p (mem_filter.mp hp).2]).trans_le ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
  rw [← PiLp.norm_sq_eq_of_L2]
  gcongr
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

/-- **The impossible outcomes come from the fault paths with a bad set that is not good**, on
the level `n` with its prewaits: as `QHam.wrongProbFF_le_of_badW`, with the fault-path operators
grouped by their part at the locations of the level, then by its bad set in the circuit. -/
theorem wrongProbFF_le_of_badP (M : MagicIn A R) (n : ℕ) {ψ : (R → F2) → ℂ}
    (hψ : ∑ τ, ‖ψ τ‖ ^ 2 = 1) {r : ℕ}
    (Mh : FFHamModel ((jlevelP M n).toI (vecMulVec ψ (star ψ))) H r) (ideal : Out → ℝ)
    (q : Finset (jlevel M 0).B.L → Prop) [DecidablePred q]
    (hgood : ∀ (κ : A.C.L → Bool) (Ω₀ : Finset (jlevel M 0).B.L)
      (G : (jlevel M 0).B.L → Fault), ¬ q Ω₀ → (∀ l, l ∉ Ω₀ → G l = 0) →
      0 < bornLawI (((jlevel M 0).toI (vecMulVec ψ (star ψ))).slice κ)
        ((jlevel M 0).toI (vecMulVec ψ (star ψ))).inp G κ → ideal (A.C.readout κ) ≠ 0)
    (h₀ : H) {b : ℝ} (hb : ‖∑ Ω₀ with q Ω₀, jpushW M n (preW Mh.W) Ω₀‖ ≤ b) :
    wrongProbFF ideal ((jlevelP M n).toI (vecMulVec ψ (star ψ)))
        (Mh.evolution (vec 0 (isoM (jlevelP M n).ι *ᵥ ψ) h₀)) ≤ (b * ‖h₀‖) ^ 2 := by
  refine (wrongProbFF_le_of_goodP M n hψ Mh ideal (fun Ω₀ => ¬ q Ω₀) hgood h₀).trans ?_
  have e : ∑ Ω with ¬ ¬ q (jbadToW M n Ω.toLeft), Mh.W Ω =
      ∑ Ω₀ with q Ω₀, jpushW M n (preW Mh.W) Ω₀ := by
    rw [sum_jpushW M n (preW Mh.W) q, sum_preW Mh.W fun Φ => q (jbadToW M n Φ)]
    exact sum_congr (filter_congr fun Ω _ => not_not) fun _ _ => rfl
  rw [e]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) 2

end Support

section Simulates

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A level with its prewaits simulates `ideal` in the Hamiltonian model with coupling
strength `η`, up to impossible outcomes of probability `δ`** (Definition 15.2 with one coupling
term per qubit). For every continuous self-adjoint Hamiltonian `HB` of the bath and every
continuous self-adjoint coupling `g q` of each qubit `q` to the bath with `‖g q s‖ ≤ η`, there
is a Hamiltonian model with feed-forward of the level `lv` with its prewaits along the schedule
`τ`, with the bath `HB`, in which the coupling at every time is the sum of the `g q` over the
coupled qubits (`QHam.PreCoupled`, `QHam.preCoupled_iff`), such that from the register state
`φ₀` and every normalized state of the bath the outcomes of `ideal`-probability zero have total
probability at most `δ`.

Restricted relative to Definition 15.2: a qubit is not coupled after its last location; a
register qubit is not coupled before its first location; a level with no location has no
prewait. -/
def FFSimulatesWrongPre {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
    (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (φ₀ : ((lv.pfillW τ).B.Q → F2) → ℂ) (ideal : Out → ℝ) (η δ : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
    (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc (lv.pfillW τ).B.L H (∅ : Finset (lv.pfillW τ).B.Q)) → Continuous HB →
    ∀ (g : (lv.pfillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.pfillW τ).B.L (lv.pfillW τ).B.Q) H),
      (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (lv.pfillW τ).B.L H {q}) →
      (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : FFHamModel ((lv.pfillW τ).toI σ) H (Fintype.card (lv.pfillW τ).B.Q - 1),
        M.time = ptime lv.B.prog τ lv.preT ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with PreCoupled lv τ j q, g q (j + s)) ∧
        ∀ h₀ : H, ‖h₀‖ = 1 →
          wrongProbFF ideal ((lv.pfillW τ).toI σ) (M.evolution (vec 0 φ₀ h₀)) ≤ δ

end Simulates

universe u

/-- **The Hamiltonian model on the scheduled tower with its prewaits, at every number of rounds
and every level.** As `QHam.exists_wrongProbFF_distillW_le`, on the level `n` with its
prewaits, with at most two coupling terms at every location of the level and none required at
the prewaits; the constants `a`, `b` and the bound are the same. -/
theorem exists_wrongProbFF_distillP_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [DecidableEq Out] [Finite Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModel ((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l : (jlevelW (compMagic A M (Fac.depth r)) n).B.L,
        locCount Mh.cloc Mh.steps (some (Sum.inl l)) ≤ 2) →
      2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H,
        wrongProbFF (A.adaptLaw (embed M.ι sigmaT))
            ((jlevelP (compMagic A M (Fac.depth r)) n).toI sigmaT)
            (Mh.evolution
              (vec 0 (isoM (jlevelP (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)) ≤
          (((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) * ‖h₀‖) ^ 2 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, fun A M r n k Mh η hη hm h2η ha2 hN h₀ => ?_⟩
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have h2η0 : 0 ≤ 2 * η := by positivity
  have hW : IsLocallyBounded (preW Mh.W)
      (rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η)) := by
    refine isLocallyBounded_of_le (isLocallyBounded_preW
      (Mh.isLocallyBounded_W ((jgood_levelP _ n).igood isDensity_sigmaT) hη))
      (fun l => by positivity) fun l => ?_
    have e : rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η) l = 2 * η := by
      unfold rate2; split_ifs <;> rfl
    rw [e]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0
  have hP := hab (compMagic A M (Fac.depth r)) n (preW Mh.W) h2η0 h2η0 h2η ha2 hN hW
  have hc : 0 ≤ N₀ * (a * (2 * η)) ^ 2 ^ n := by positivity
  have hω : 0 ≤ b * (2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n) := by positivity
  have hB := norm_sum_malSet_le A M r hc hω hP
  have e : 2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n =
      4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n := by ring
  rw [e] at hB
  exact @wrongProbFF_le_of_badP _ _ _ _ _ _ _ _ _ (compMagic A M (Fac.depth r)) n tT
    sum_norm_tT _ Mh _
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
    (fun Φ : Finset (compW A M (Fac.depth r)).C.L => inferInstance)
    (fun κ Ω₀ G hΩ hG hpos => (comp_adaptLaw_pos_of_level0 A M _
      (fun S hS hSΩ => hΩ ⟨S, hS, hSΩ⟩) hG κ hpos).ne') h₀ _ hB

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with every
qubit coupled before its first location** (Gottesman, Theorem 15.5, p. 309, in the model of
Definition 15.2). As `QHam.exists_threshold_word_hamiltonian`, with the same threshold, the same
levels and the same size bound, on the levels with their prewaits: every qubit of the level but
the register qubits is coupled to the bath from time `0` to its last location, a register qubit
from its first location to its last (`QHam.preCoupled_iff`).

Restrictions with respect to the book's statement:

* a qubit is not coupled to the bath after its last location, typically its measurement: the
  bath could then read the outcome (see the module docstring of
  `FTQCLean.FT.Hamiltonian.UnivThreshold`);
* a register qubit, which receives a raw magic state, is not coupled before its first location,
  the wait of the raw state; a level with no location has no prewait;
* the size bound counts the locations of the level without its prewaits;
* the other restrictions of `QHam.exists_threshold_word_hamiltonian`: the error is the
  probability of the impossible outcomes, exact words with perfect raw magic states, `r` and `n`
  not in closed form, a noiseless controller and noiseless record cells, a pure initial state of
  the bath, bounded continuous Hamiltonians. -/
theorem exists_threshold_word_hamiltonian_pre : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesWrongPre H (wlev gl r n) (wtim gl r n) sigmaT
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_wrongProbFF_distillP_le.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  have hηa : 2 * (a * (2 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hηb : 3360 * (b * (4 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hb0 : 0 < b := by linarith
  set ε : ℝ := min 1 δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith [min_le_left 1 δ]
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith [min_le_right 1 δ]
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 1 / 2) (a := 210) (by norm_num)
    (by norm_num) (Fintype.card (TIdx gl.get)) hε0
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hx0 : 0 ≤ a * (2 * η) := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => N₀ * (a * (2 * η)) ^ 2 ^ n) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (a * (2 * η)) ^ 2 ^ n) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 (by linarith)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    simpa using h1.const_mul N₀
  have hpow : Filter.Tendsto (fun n : ℕ => (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ N)
      Filter.atTop (nhds 1) := by
    simpa using (hlim.const_add 1).pow N
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (((hpow.eventually (ge_mem_nhds (by linarith : 1 < 1 + ε))).and
    (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (840 * b))))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  refine ⟨r, n, ?_, ?_⟩
  · refine (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
        locB r gl.length (Fintype.card ι) := by
      have := card_compW_ccirc_le gl.get r
      omega
    exact Nat.pow_le_pow_left h 2
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ :=
    exists_ffHamModelP F isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη0 hgη
  refine ⟨Mh, h1, h2, h5, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n Mh h3 (fun l => h4 (Sum.inl l)) (by nlinarith)
    (by linarith) hn3 h₀).trans ?_
  set c := N₀ * (a * (2 * η)) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  have hω0 : 0 ≤ b * (4 * η + c) := by positivity
  have hω : 210 * (b * (4 * η + c)) ≤ 1 / 2 := by nlinarith
  have hmal := malCost_le r hω0 (by linarith)
  have hmal0 := malCost_nonneg r hω0
  have hmal' : malCost r (b * (4 * η + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    hmal.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _)
      (by norm_num))
  have hQ : (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) :=
    one_le_pow₀ (by linarith)
  have hPQ : (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) - 1
      ≤ 3 * ε := by
    have := mul_le_mul hn1 hQ (by linarith) (by linarith)
    nlinarith
  have hPQ0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^
      Fintype.card (TIdx gl.get) - 1 := by nlinarith
  rw [hh₀, mul_one]
  nlinarith

end QHam
