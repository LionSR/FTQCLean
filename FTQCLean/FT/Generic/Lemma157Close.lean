/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianThreshold
import FTQCLean.FT.Generic.Lemma157Slices
import FTQCLean.FT.Noise.HamiltonianKit

/-!
# Lemma 15.7 step by step: closeness of all coherent families of a rate

Gottesman, Section 15.8.3. Lemma 15.7 takes a family of fault-path operators of a simulation to one
of the simulated circuit, with another bath, the same outcome distribution and a new rate. Hence a
bound on the outcome distributions of all families of the simulated circuit with the new rate, for
all baths, gives the same bound for all families of the simulation with the old rate. This file
states the bound as a property of a circuit and a rate, and gives the steps: a decoder whose bad
locations are those with a fault in their block, and one level of a fault-tolerant protocol.

## Main definitions

* `Kit.ACircuit.CohClose`: every family of fault-path operators with the rate `p`, for every bath,
  has an outcome distribution within `ε` of `τ`.
* `Kit.blkBad`: the blocks with a fault.
* `HamNoise.kitInput`: the initial state of the computer in a Hamiltonian model.

## Main statements

* `Kit.isLocallyBounded_blkBad`: blocks of at most `n` locations have the rate `(1 + p) ^ n - 1`.
* `Kit.ACircuit.CohClose.of_blkBad`, `Kit.ACircuit.CohClose.compile`: the two steps.
* `Kit.ACircuit.cohClose_of_isPure`: a circuit with one noiseless run.
* `Kit.ACircuit.CohClose.statDist_of_hamModel`, `Kit.ACircuit.CohClose.statDist_of_hamNoise`:
  Hamiltonian noise and a mixed state of the bath; the second for the general model
  `HamNoise.HamModel` on the data of the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.61)-(15.67), (15.97)-(15.104); Definition 15.2.
-/

open Finset

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel

namespace Kit

/-! ### The blocks with a fault -/

section Blocks

variable {L₁ L₂ : Type} [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]

/-- **The blocks with a fault**: the block of `j` consists of the locations `blk j`. -/
def blkBad (blk : L₂ → List L₁) (Φ : Finset L₁) : Finset L₂ :=
  univ.filter fun j => ∃ y ∈ blk j, y ∈ Φ

omit [Fintype L₁] [DecidableEq L₂] in
theorem mem_blkBad {blk : L₂ → List L₁} {Φ : Finset L₁} {j : L₂} :
    j ∈ blkBad blk Φ ↔ ∃ y ∈ blk j, y ∈ Φ := by
  simp [blkBad]

/-- **The rate of the blocks with a fault**: for disjoint blocks of at most `n ≥ 1` locations and a
family locally bounded with the rate `q`, the sums over the fault paths with the same blocks with a
fault are locally bounded with the rate `(1 + q) ^ n - 1`. -/
theorem isLocallyBounded_blkBad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {blk : L₂ → List L₁} (hd : ∀ j j' y, y ∈ blk j → y ∈ blk j' → j = j') {n : ℕ} (hn1 : 1 ≤ n)
    (hn : ∀ j, (blk j).length ≤ n) {W : Finset L₁ → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded (fun Ω => ∑ Φ with blkBad blk Φ = Ω, W Φ) fun _ => (1 + q) ^ n - 1 := by
  classical
  let f : L₁ → L₂ ⊕ L₁ := fun y => if h : ∃ j, y ∈ blk j then .inl h.choose else .inr y
  have hf : ∀ j y, f y = .inl j ↔ y ∈ blk j := by
    intro j y
    by_cases h : ∃ j, y ∈ blk j
    · have hc : f y = .inl h.choose := dite_eq_left h
      rw [hc, Sum.inl.injEq]
      exact ⟨fun h' => h' ▸ h.choose_spec, fun h' => hd _ _ y h.choose_spec h'⟩
    · have hc : f y = .inr y := dite_eq_right h
      rw [hc]
      exact iff_of_false Sum.inr_ne_inl fun h' => h ⟨j, h'⟩
  have hfib : ∀ b, #{a | f a = b} ≤ n := by
    rintro (j | y)
    · refine (card_le_card (t := (blk j).toFinset) fun a ha => ?_).trans
        ((List.toFinset_card_le _).trans (hn j))
      exact List.mem_toFinset.2 ((hf j a).1 (mem_filter.1 ha).2)
    · refine (card_le_one.2 fun a ha a' ha' => ?_).trans hn1
      have h : ∀ a, f a = .inr y → a = y := by
        intro a ha
        by_cases h : ∃ j, a ∈ blk j
        · obtain ⟨j, hj⟩ := h
          exact absurd (((hf j a).2 hj).symm.trans ha) Sum.inl_ne_inr
        · exact Sum.inr_injective ((dite_eq_right h : f a = .inr a).symm.trans ha)
      exact (h a (mem_filter.1 ha).2).trans (h a' (mem_filter.1 ha').2).symm
  refine isLocallyBounded_levelWeight (AddMonoidHom.id E) (fun _ => le_rfl) fun S => ?_
  have h := norm_sum_subset_image_le f hq hW hfib (S.map ⟨Sum.inl, Sum.inl_injective⟩) ∅ (by simp)
  rw [card_empty, pow_zero, one_mul, card_map] at h
  rw [prod_const]
  refine le_of_eq_of_le (congrArg norm (sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl)) h
  constructor
  · refine fun h => ⟨empty_subset _, fun b hb => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hb
    obtain ⟨y, hy, hyΦ⟩ := mem_blkBad.1 (h hj)
    exact mem_image.2 ⟨y, hyΦ, (hf j y).2 hy⟩
  · refine fun h j hj => ?_
    obtain ⟨y, hyΦ, hy⟩ := mem_image.1 (h.2 (mem_map_of_mem _ hj))
    exact mem_blkBad.2 ⟨y, (hf j y).1 hy, hyΦ⟩

end Blocks

namespace ACircuit

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] [Fintype Out] [DecidableEq Out]

/-- **Every coherent family of the rate `p` is within `ε` of `τ`**: for every bath and every
locally bounded family of fault-path operators of the circuit with the rate `p`, the outcome
distribution, from every state of the bath on which the total operator is normalized, is within
statistical distance `ε` of `τ`. -/
def CohClose (C : ACircuit A n B M Out) (p : ℝ) (τ : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H₀ H : Type w) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Wt : Finset (Fin (n + 2)) → H₀ →L[ℂ] StateSp (C.Rec × (B → Lb)) H),
    IsSpanFamily C.runSpan Wt p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 → ‖(∑ Φ, Wt Φ) h₀‖ = 1 →
      statDist (outDistQ C.readR ((∑ Φ, Wt Φ) h₀)) τ ≤ ε

variable {C : ACircuit A n B M Out} {p q ε : ℝ} {τ : Out → ℝ}

/-- A smaller rate. -/
theorem CohClose.anti (h : CohClose.{w} C q τ ε) (hp : 0 ≤ p) (hpq : p ≤ q) :
    CohClose.{w} C p τ ε :=
  fun H₀ H _ _ _ _ Wt hW => h H₀ H Wt (hW.mono hp hpq)

/-- **A step of Lemma 15.7** with a decoder whose bad locations are those with a fault in their
block, for disjoint blocks of at most `m` locations. -/
theorem CohClose.of_blkBad {n' : ℕ} {B' M' : Type} [Fintype B'] [DecidableEq B']
    {C' : ACircuit A n' B' M' Out} {J : Type} [Fintype J]
    {blk : Fin (n + 2) → List (Fin (n' + 2))}
    {Dec : (C'.Rec × (B' → Lb) → ℂ) →ₗ[ℂ] ((C.Rec × (B → Lb)) × J → ℂ)}
    (hDec : IsSpanDecoder C'.runSpan C.runSpan (blkBad blk) C'.readR C.readR J Dec)
    (hd : ∀ j j' y, y ∈ blk j → y ∈ blk j' → j = j') {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ j, (blk j).length ≤ m) (hp : 0 ≤ p) (h : CohClose.{w} C ((1 + p) ^ m - 1) τ ε) :
    CohClose.{w} C' p τ ε := by
  intro H₀ H _ _ _ _ Wt hW h₀ h1 hn
  have hF := hDec.isSpanFamily hW.mem (isLocallyBounded_blkBad hd hm1 hm hp hW.bound)
  have h2 := h _ _ _ hF h₀ h1 ((hDec.norm_sum_spanFam Wt h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_spanFam Wt h₀)] at h2

/-- **A step of Lemma 15.7 for one level of a fault-tolerant protocol.** -/
theorem CohClose.compile [Inhabited Lb] {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    [Finite Sc] [Fintype Rb] [DecidableEq Rb] {K : Kit A A W Sc Rb} {t : ℕ}
    (hK : K.IsFT t) (hp : 0 ≤ p) (hsmall : (1 + 4 * p) ^ K.recSize t ≤ 2)
    (h : CohClose.{w} C (truncRate (K.recSize t) t p) τ ε) :
    CohClose.{w} (K.compile C) p τ ε := by
  classical
  obtain ⟨_⟩ := nonempty_fintype Sc
  intro H₀ H _ _ _ _ Wt hW h₀ h1 hn
  have hDec := isSpanDecoder_runDec (C := C) hK
  have h2 := h _ _ _ (isSpanFamily_oneLevel hK hp hsmall hW) h₀ h1
    ((hDec.norm_sum_spanFam Wt h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_spanFam Wt h₀)] at h2

/-- **The last step** (Gottesman, eqs. (15.97)-(15.104)): for a circuit with one noiseless run,
every coherent family of the rate `p` is within `e (2 + 3 e)` of the ideal outcome distribution,
`e = (1 + p) ^ T - 1`, `T` the number of locations. -/
theorem cohClose_of_isPure [Fintype M] [DecidableEq M] (hC : C.IsPure) :
    CohClose.{w} C p C.cm.ideal
      (((1 + p) ^ (n + 2) - 1) * (2 + 3 * ((1 + p) ^ (n + 2) - 1))) := by
  intro H₀ H _ _ _ _ Wt hW h₀ h1 hn
  have h := hW.statDist_le (f := C.readR) C.cm.isProbDist_ideal
    (fun ξ hξ ξ' hξ' => hC.exists_gramQ_eq hξ hξ') h1 hn
  rwa [Fintype.card_fin] at h

/-- **Hamiltonian noise** (Gottesman, Definition 15.2 and Lemma 15.7): if every coherent family of
the rate `m η` is within `ε` of `τ`, then for every Hamiltonian model of the circuit with coupling
terms of norm at most `η` and at most `m` of them at each location, and every mixed state of the
bath, the outcome distribution is within `ε` of `τ`. -/
theorem CohClose.statDist_of_hamModel {η : ℝ} {m : ℕ} (h : CohClose.{w} C (m * η) τ ε) {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    (Mh : C.HamModel H r) (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) {ι : Type}
    (ρ : BathMixture H ι) :
    statDist (ρ.law fun h => outDistQ C.readR (Mh.evolution (Mh.initI h))) τ ≤ ε := by
  have hn : (ρ.avg fun h => ‖(∑ Φ, Mh.fam Φ) h‖ ^ 2) = 1 := by
    simp only [BathMixture.avg, Mh.norm_sum_fam_apply, ρ.norm_vec, one_pow, mul_one]
    exact ρ.hasSum_w.tsum_eq
  have hW := Mh.isSpanFamily_fam hη hm
  have h1 := h (PureBath ι H) (PureBath ι H) (fun Φ => ampl ι (Mh.fam Φ))
    ⟨fun Φ f => ampl_mem_span (hW.mem Φ) f, isLocallyBounded_ampl hW.bound⟩ ρ.purify
    ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  have h2 := h1 (ρ.norm_ampl_purify_eq_one hn)
  simp only [Mh.sum_fam_apply] at h2
  exact h2

/-- **The initial state of the computer in a Hamiltonian model** (Definition 15.2): the cells of
the outcomes in the state `b`, the systems in the input state of the circuit. -/
noncomputable def _root_.HamNoise.kitInput (C : ACircuit A n B M Out) (b : C.Rec) :
    C.Rec × (B → Lb) → ℂ :=
  fun x => if x.1 = b then C.input x.2 else 0

/-- **Hamiltonian noise in the general model** (Gottesman, Definition 15.2 and Lemma 15.7): if
every coherent family of the rate `m η` is within `ε` of `τ`, then for every Hamiltonian model on
the data of the circuit, continuous during each time step, with coupling terms of norm at most `η`
and at most `m` of them at each location, and every mixed state of the bath, the outcome
distribution is within `ε` of `τ`. -/
theorem CohClose.statDist_of_hamNoise {η : ℝ} {m : ℕ} (h : CohClose.{w} C (m * η) τ ε)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
    {b : C.Rec} {Mh : HamNoise.HamModel (HamNoise.kitData C b) H r} (hM : Mh.IsStepwise)
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) {ι : Type} (ρ : BathMixture H ι) :
    statDist (ρ.law fun h => outDistQ C.readR
      (Mh.evolution (tensV (HamNoise.kitInput C b) h))) τ ≤ ε := by
  have h1 := h.statDist_of_hamModel ((HamNoise.ofKit C H r).symm ⟨b, Mh, hM⟩) hη hm ρ
  rwa [← HamNoise.evolution_ofKit, Equiv.apply_symm_apply] at h1

end ACircuit

end Kit

end HilbertMB
