/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryTolerant
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.FT.Threshold.Noise.NoisyCircuit
import FTQCLean.FT.Tower.CSS.Circuits.QuantumTowerBookkeeping

/-!
# Rounds of distillation under local stochastic noise

A round of distillation of `BS5Fac.FCirc.distill` fails only with at least two bad inputs: two of
the seven inputs `|Y⟩` of a round for `|Y⟩`, two of the thirty inputs of a round for `|A⟩`. If the
bad inputs are local stochastic with the rate `y` for the kind `|Y⟩` and `a` for the kind `|A⟩`, the
bad outputs are local stochastic with the rates `49 y² / 2` and `225 (a + y)² / 2`
(`BS5Fac.magRate`). For raw states of rate at most `1/250` these rates tend to zero doubly
exponentially (`BS5Fac.magRate_le`).

The file also states the semantic half: Pauli operators on the raw states that leave no bad slot of
the circuit do not change the outcome distribution (`BS5Fac.sum_recDistI_roundsU`).

## Main statements

* `BS5Fac.isLocalStochastic_badR`: the bad slots of the word after `r` rounds are local stochastic.
* `BS5Fac.magRate_le`: the rates after `r` rounds.
* `BS5Fac.sum_recDistI_roundsU`: faults that the factories correct.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.4 and 14.1.
-/

open Finset Matrix
open CSSTower (pmat toF)
open CSSInput (recDistI rebase)

namespace BS5Fac

/-! ### Images of local stochastic noise -/

section Image

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The image of local stochastic noise** under a map of sets of locations is local stochastic
with the rates `q` when the probability that the image contains a set is at most the product of the
rates `q` on it. -/
theorem isLocalStochastic_image {w : Finset α → ℝ} {p : α → ℝ} (h : IsLocalStochastic w p)
    (g : Finset α → Finset β) {q : β → ℝ}
    (hq : ∀ S, ∑ Φ with S ⊆ g Φ, w Φ ≤ ∏ b ∈ S, q b) :
    IsLocalStochastic (fun Ψ => ∑ Φ with g Φ = Ψ, w Φ) q where
  nonneg _ := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := by
    rw [← h.sum_eq_one]
    exact sum_fiberwise_of_maps_to (g := g) (fun _ _ => mem_univ _) w
  sum_superset_le S := by
    refine le_of_eq_of_le ?_ (hq S)
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_congr (filter_congr fun Φ _ => by simp) fun _ _ => rfl

omit [DecidableEq α] in
/-- The composition of two images. -/
theorem image_image {γ : Type} [DecidableEq γ] (w : Finset α → ℝ)
    (g : Finset α → Finset β) (g' : Finset β → Finset γ) (Ω : Finset γ) :
    ∑ Ψ with g' Ψ = Ω, ∑ Φ with g Φ = Ψ, w Φ = ∑ Φ with g' (g Φ) = Ω, w Φ := by
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_congr (filter_congr fun Φ _ => by simp) fun _ _ => rfl

end Image

/-! ### The rates of the rounds -/

/-- **The rates of the bad outputs `|Y⟩` and `|A⟩` after `r` rounds** from raw states of the rate
`ω`. -/
noncomputable def magRate : ℕ → ℝ → ℝ × ℝ
  | 0, ω => (ω, ω)
  | r + 1, ω => (49 / 2 * (magRate r ω).1 ^ 2, 225 / 2 * ((magRate r ω).2 + (magRate r ω).1) ^ 2)

theorem magRate_nonneg : ∀ (r : ℕ) {ω : ℝ}, 0 ≤ ω → 0 ≤ (magRate r ω).1 ∧ 0 ≤ (magRate r ω).2
  | 0, _, h => ⟨h, h⟩
  | _ + 1, _, _ => ⟨by simp only [magRate]; positivity, by simp only [magRate]; positivity⟩

/-- One step for rational bounds of the rates. -/
theorem magRate_step {r : ℕ} {ω Y A Y' A' : ℝ} (hω : 0 ≤ ω)
    (h : (magRate r ω).1 ≤ Y ∧ (magRate r ω).2 ≤ A) (hY : 49 / 2 * Y ^ 2 ≤ Y')
    (hA : 225 / 2 * (A + Y) ^ 2 ≤ A') :
    (magRate (r + 1) ω).1 ≤ Y' ∧ (magRate (r + 1) ω).2 ≤ A' := by
  obtain ⟨h1, h2⟩ := magRate_nonneg r hω
  simp only [magRate]
  exact ⟨le_trans (by gcongr; exact h.1) hY, le_trans (by gcongr; exacts [h.2, h.1]) hA⟩

/-- Five rounds bring raw states of rate at most `1/250` to rates at most `1/900`. -/
theorem magRate_five {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ 1 / 250) :
    (magRate 5 ω).1 ≤ 1 / 900 ∧ (magRate 5 ω).2 ≤ 1 / 900 := by
  have h1 := magRate_step (r := 0) (Y' := 1 / 2500) (A' := 9 / 1250) h0 ⟨hω, hω⟩ (by norm_num)
    (by norm_num)
  have h2 := magRate_step (Y' := 1 / 250000) (A' := 13 / 2000) h0 h1 (by norm_num) (by norm_num)
  have h3 := magRate_step (Y' := 1 / 1000000) (A' := 3 / 625) h0 h2 (by norm_num) (by norm_num)
  have h4 := magRate_step (Y' := 1 / 1000000) (A' := 13 / 5000) h0 h3 (by norm_num) (by norm_num)
  exact magRate_step h0 h4 (by norm_num) (by norm_num)

/-- **After five rounds the rates decrease doubly exponentially.** -/
theorem magRate_le {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ 1 / 250) (r : ℕ) :
    (magRate (5 + r) ω).1 ≤ 1 / 450 * (1 / 2) ^ 2 ^ r ∧
      (magRate (5 + r) ω).2 ≤ 1 / 450 * (1 / 2) ^ 2 ^ r := by
  induction r with
  | zero => exact ⟨(magRate_five h0 hω).1.trans (by norm_num),
      (magRate_five h0 hω).2.trans (by norm_num)⟩
  | succ r ih =>
    have e : ((1 : ℝ) / 2) ^ 2 ^ (r + 1) = ((1 / 2) ^ 2 ^ r) ^ 2 := by rw [pow_succ 2 r, pow_mul]
    have hp : (0 : ℝ) ≤ ((1 / 2) ^ 2 ^ r) ^ 2 := by positivity
    refine magRate_step (r := 5 + r) h0 ih ?_ ?_ <;> rw [e] <;> nlinarith

/-! ### The bad slots -/

section Slots

variable {Out : Type}

open BS5Tower (cellBad)

/-- The rates `y` on the slots `|Y⟩` and `a` on the slots `|A⟩`. -/
def slotRate (F : FCirc Out) (p : ℝ × ℝ) : F.S → ℝ := Sum.elim (fun _ => p.1) fun _ => p.2

/-- The total rate of the inputs of a round. -/
theorem sum_cells (F : FCirc Out) (p : ℝ × ℝ) (s : F.S) :
    ∑ t ∈ F.cells s, slotRate F.distill p t = slotRate F (7 * p.1, 15 * (p.2 + p.1)) s := by
  rw [FCirc.cells, sum_filter]
  change ∑ t : F.DY ⊕ F.DA, (if F.parD t = s then
    Sum.elim (fun _ => p.1) (fun _ => p.2) t else 0) = _
  rcases s with y | a
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, FCirc.parD, slotRate, Sum.elim_inl,
      Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero, add_zero]
    rw [sum_comm]
    simp
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, FCirc.parD, slotRate, Sum.elim_inl,
      Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sum_const_zero, zero_add]
    rw [sum_comm, sum_comm (t := (univ : Finset (Fin 15)))]
    simp
    ring

/-- **The bad rounds are local stochastic**: a round is bad with two bad inputs, and the inputs of
different rounds are different. -/
theorem isLocalStochastic_cellBad (F : FCirc Out) {w : Finset F.distill.S → ℝ} {p : ℝ × ℝ}
    (h : IsLocalStochastic w (slotRate F.distill p)) :
    IsLocalStochastic (fun Ψ => ∑ Φ with cellBad F.cells (fun _ => 1) Φ = Ψ, w Φ)
      (slotRate F (49 / 2 * p.1 ^ 2, 225 / 2 * (p.2 + p.1) ^ 2)) := by
  refine isLocalStochastic_image h _ fun S => ?_
  refine (h.sum_le_prod_of_disjoint_witness S (fun s => (F.cells s).powersetCard 2)
    (fun Φ => S ⊆ cellBad F.cells (fun _ => 1) Φ) fun Φ hΦ => ?_).trans ?_
  · have h1 : ∀ s, ∃ T, s ∈ S → T ⊆ Φ ∩ F.cells s ∧ #T = 2 := fun s => by
      by_cases hs : s ∈ S
      · obtain ⟨T, h1, h2⟩ := exists_subset_card_eq
          (show 2 ≤ #(Φ ∩ F.cells s) from (mem_filter.mp (hΦ hs)).2)
        exact ⟨T, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h => absurd h hs⟩
    choose T hT using h1
    refine ⟨T, fun s hs => ⟨mem_powersetCard.mpr ⟨(hT s hs).1.trans inter_subset_right,
      (hT s hs).2⟩, (hT s hs).1.trans inter_subset_left⟩, fun s hs t ht hst => ?_⟩
    exact (F.cells_disjoint s t hst).mono ((hT s hs).1.trans inter_subset_right)
      ((hT t ht).1.trans inter_subset_right)
  · refine prod_le_prod₀ (fun s _ => sum_nonneg fun T _ => prod_nonneg fun t _ => h.rate_nonneg t)
      fun s _ => (CSSTower.sum_powersetCard_two_le_sq _ _).trans (le_of_eq ?_)
    rw [sum_cells]
    rcases s with y | a <;> simp only [slotRate, Sum.elim_inl, Sum.elim_inr] <;> ring

/-- **The bad slots after `r` rounds are local stochastic**, when the bad raw states are. -/
theorem isLocalStochastic_badR {ω : ℝ} : ∀ (r : ℕ) (F : FCirc Out)
    {w : Finset (FCirc.rounds r F).S → ℝ}, IsLocalStochastic w (fun _ => ω) →
      IsLocalStochastic (fun Ψ => ∑ Φ with FCirc.badR r F Φ = Ψ, w Φ) (slotRate F (magRate r ω))
  | 0, F, w, h => by
    have e : (fun Ψ => ∑ Φ with FCirc.badR 0 F Φ = Ψ, w Φ) = w := funext fun Ψ => by
      exact (sum_filter _ _).trans ((sum_ite_eq' univ Ψ w).trans (ite_eq_left (mem_univ _)))
    rw [e]
    exact h.mono fun s => by rcases s with s | s <;> exact le_rfl
  | r + 1, F, w, h => by
    have h1 := isLocalStochastic_cellBad F (isLocalStochastic_badR r F.distill h)
    have e : (fun Ψ => ∑ Φ with FCirc.badR (r + 1) F Φ = Ψ, w Φ) = fun Ω =>
        ∑ Ψ with cellBad F.cells (fun _ => 1) Ψ = Ω, ∑ Φ with FCirc.badR r F.distill Φ = Ψ, w Φ :=
      funext fun Ω => (image_image w (FCirc.badR r F.distill) _ Ω).symm
    rw [e]
    exact h1

/-- **The probability of a bad slot** of the word after `5 + r` rounds from raw states of rate at
most `1/250`. -/
theorem sum_badR_le {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ 1 / 250) (r : ℕ) (F : FCirc Out)
    {w : Finset (FCirc.rounds (5 + r) F).S → ℝ} (h : IsLocalStochastic w fun _ => ω) :
    ∑ Φ with FCirc.badR (5 + r) F Φ ≠ ∅, w Φ ≤
      Fintype.card F.S * (1 / 450 * (1 / 2) ^ 2 ^ r) := by
  have h1 := (isLocalStochastic_badR (5 + r) F h).sum_nonempty_le
  rw [sum_fiberwise_eq_sum_filter] at h1
  refine le_trans (le_of_eq (sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl))
    (h1.trans ?_)
  · simp
  · obtain ⟨h2, h3⟩ := magRate_le h0 hω r
    refine (sum_le_card_nsmul univ _ _ fun s _ => ?_).trans_eq
      (by rw [card_univ, nsmul_eq_mul])
    rcases s with s | s
    · exact h2
    · exact h3

end Slots

/-! ### Faults that the factories correct -/

/-- **A circuit with slots with `r` rounds of distillation in front of every slot**, as a universal
circuit on exact raw magic states. -/
noncomputable def roundsU {Out : Type} {F : FCirc Out} (hF : F.WF) (r : ℕ) : BS5Tower.UCirc Out :=
  (FCirc.rounds r F).toU (FCirc.WF.rounds r hF)

variable {Out : Type} [DecidableEq Out] {F : FCirc Out} (hF : F.WF) {P : Out → ℝ}
  (hT : F.Tol (fun B => B = ∅) P)

include hT

/-- **Faults on the raw states that the factories correct** (Gottesman, Section 13.4): Pauli
operators on the qubits that act on raw states leaving no bad slot of the circuit, and on qubits
that the circuit prepares, do not change the outcome distribution, which is that of the circuit on
exact magic states. -/
theorem sum_recDistI_roundsU (r : ℕ) {B : Finset (FCirc.rounds r F).S}
    (hB : FCirc.badR r F B = ∅) (a b : (roundsU hF r).C.Q → Bool)
    (hab : ∀ s, s ∉ B → a ((FCirc.rounds r F).sq s) = false ∧ b ((FCirc.rounds r F).sq s) = false)
    (y : Out) :
    ∑ κ, (if (roundsU hF r).C.readout κ = y then
      recDistI (rebase (roundsU hF r).C ((roundsU hF r).bas κ))
        (pmat (toF a) (toF b) * (roundsU hF r).ρ * (pmat (toF a) (toF b))ᴴ) 0 κ else 0) =
      P y := by
  have hW : (FCirc.rounds r F).WF := FCirc.WF.rounds r hF
  set w := (FCirc.rounds r F).pauliW a b (FCirc.rounds r F).w0
  have hT : (FCirc.rounds r F).lawOn (fun _ => false) w y =
      P y * ∑ σ, ‖(FCirc.rounds r F).inVec w σ‖ ^ 2 :=
    FCirc.Tol.rounds r hT B hB (fun _ => false) w
      (fun s hs => FCirc.pauliW_of_eq_false _ _ (hab s hs).1 (hab s hs).2) y
  have hn : ∑ σ, ‖(FCirc.rounds r F).inVec w σ‖ ^ 2 = 1 := by
    rw [FCirc.sum_norm_inVec_sq, ← FCirc.sum_norm_inVec_w0_sq (FCirc.rounds r F),
      FCirc.sum_norm_inVec_sq]
    exact prod_congr rfl fun s _ => FCirc.sum_norm_pauliW_sq _ _ _ _ s
  rw [hn, mul_one] at hT
  rw [← hT, ← FCirc.sum_recDistI_toU (FCirc.rounds r F) hW]
  refine sum_congr rfl fun κ _ => if_congr Iff.rfl ?_ rfl
  refine Eq.trans ?_ ((congrArg (fun v => recDistI (rebase (roundsU hF r).C ((roundsU hF r).bas κ))
    (vecMulVec v (star v)) 0 κ)
      (FCirc.pmat_mulVec_inVec (FCirc.rounds r F) a b (FCirc.rounds r F).w0)).trans ?_)
  · exact congrArg (fun ρ => recDistI (rebase (roundsU hF r).C ((roundsU hF r).bas κ)) ρ 0 κ)
      (mul_vecMulVec_star_mul_conjTranspose _ _)
  · exact recDistI_pauli_firstPrep (rebase (roundsU hF r).C ((roundsU hF r).bas κ))
      ((FCirc.rounds r F).offSlots a) ((FCirc.rounds r F).offSlots b)
      (fun q hq => hW.fresh q (hq.elim (FCirc.notMem_of_offSlots _)
        (FCirc.notMem_of_offSlots _))) ((FCirc.rounds r F).inVec w) κ

/-- **The ideal law of a circuit with its factories.** -/
theorem bornLaw_roundsU (r : ℕ) (y : Out) : (roundsU hF r).bornLaw y = P y := by
  have h := sum_recDistI_roundsU hF hT r (B := ∅) (FCirc.badR_empty r _) 0 0
    (fun _ _ => ⟨rfl, rfl⟩) y
  have h2 : pmat (toF (0 : (roundsU hF r).C.Q → Bool)) (toF (0 : (roundsU hF r).C.Q → Bool)) =
      1 := by
    ext s t
    simp [CSSTower.pmat_apply, Matrix.one_apply]
  rw [← h]
  refine sum_congr rfl fun κ _ => if_congr Iff.rfl ?_ rfl
  rw [h2, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

end BS5Fac
