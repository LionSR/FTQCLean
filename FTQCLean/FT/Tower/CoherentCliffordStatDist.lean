/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordTower

/-!
# Theorem 15.5 as a statistical distance for the coherent quantum Clifford tower

`FTQCLean.FT.Tower.CoherentCliffordTower` proves Theorem 15.5 for coherent non-Markovian noise on
the concatenated Steane tower of quantum Clifford circuits (`QCoh.exists_level_wrongProbQ`), in
the form "the outcomes that the ideal circuit never produces have small probability". This file
turns it into the book's statement, **a statistical distance to the ideal outcome distribution**,
and isolates exactly what Lemma 15.7 must provide in operator form for circuits with random
outcomes.

## Main statements

* `QCoh.sum_abs_outDistQ_add_sub_le`: a perturbation `B` of a state `G` moves its outcome
  distribution (through any readout) by at most `‖B‖ (2 ‖G‖ + ‖B‖)` in `ℓ¹`.
* `QCoh.statDist_outDistQ_le_of_factor`: if the good part `G` of a normalized final state
  `G + B` has an outcome distribution proportional to `P` (`κ P`) and `‖B‖ ≤ ε`, the outcome
  distribution is within statistical distance `ε (2 + 3 ε)` of `P`.
* `QCoh.QNoise.IsIsometric`, `QCoh.QNoise.norm_evolution_initVec`: coherent noise whose location
  operators are isometric on the states with a clear cell (the purified, unitary model of
  Section 15.8.2) preserves the norm of the initial state; `QCoh.rotNoise_isIsometric`: the
  coherent over-rotations of `QCoh.rotNoise` are an instance.
* `QCoh.goodOp`, `QCoh.badOp`, `QCoh.goodOp_initVec_apply_eq_zero` (**Lemma 15.7 in support form**,
  exported): the good part of the fault-path expansion of the level-`L` circuit (eq. (15.67)
  with `Ω = ∅`) has no component on registers whose decoded outcome is impossible for `C`.
* `QCoh.DecodesIdeal` (**Lemma 15.7 in operator form, read out**): the decoded good part is the
  ideal output tensored with junk, as seen by the readout: its outcome distribution is `κ` times
  the ideal one, `κ = ‖junk‖ ^ 2`.
* `QCoh.statDist_tower_le_of_decodesIdeal` (**Theorem 15.5 as a statistical distance, from the
  operator form of Lemma 15.7**): for every Clifford circuit, every level and every isometric
  coherent noise below the threshold `1 / 10484640` for which the decoded good part is ideal
  tensored with junk, the outcome distribution is within `ε (2 + 3 ε)` of the ideal one,
  `ε = (1 + p_L) ^ T - 1`.
* `QCoh.decodesIdeal_of_det`: the operator form holds when the ideal outcome is deterministic.
* `QCoh.statDist_tower_le_det`, `QCoh.exists_level_statDist_le_det`,
  `QCoh.exists_level_polylog_statDist_det` (**Theorem 15.5 as a statistical distance, with the
  polylogarithmic overhead, for every Clifford computation with a deterministic answer**): the
  statistical distance is at most `ε ^ 2`; no hypothesis beyond the noise model.
* `QCoh.prob_compl_le_of_det_event`: for every Clifford circuit, every event that has ideal
  probability `1` fails with probability at most `ε ^ 2 ‖h₀‖ ^ 2` (no isometry needed).
* `QCoh.phaseMinus_rot_statDist`: the concrete circuit `S² H |0⟩` measured in the `X` basis
  under coherent over-rotations of every angle `|θ| < 1 / 10484640`.

## What remains for random outcomes

`QCoh.DecodesIdeal` is not proved for circuits whose ideal outcome is random. The good part is a
coherent superposition, over the good fault paths, of Pauli-fault circuits sharing the bath, and
the cross terms between different fault patterns are controlled only by their support
(`QCoh.QNoise.bornLaw_pos_of_pathOp_ne_zero`). `FTQCLean.FT.Tower.CoherentCliffordFrames` reduces
`DecodesIdeal` to a property of the ideal tower alone (the Gram form of the \*-decoder), proved
there at level `0` for every circuit and at every level for deterministic circuits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2 (eqs. (15.33)-(15.38)), Section 15.8.3 (Theorem 15.5, Lemmas 15.6, 15.7,
eqs. (15.59)-(15.67), (15.97)-(15.104)).
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### Outcome distributions of states and their perturbations -/

section Dist

variable {X : Type} [Fintype X] {H : Type*} [NormedAddCommGroup H]
variable {Out : Type} [DecidableEq Out]

/-- **The outcome distribution of a state** `Ψ` of computer and bath read out through `f`: the
Born rule for the computational-basis measurement of the configuration, followed by the
classical readout `f`. -/
noncomputable def outDistQ (f : X → Out) (Ψ : StateSp X H) (o : Out) : ℝ :=
  ∑ p with f p = o, ‖Ψ p‖ ^ 2

theorem outDistQ_nonneg (f : X → Out) (Ψ : StateSp X H) (o : Out) : 0 ≤ outDistQ f Ψ o :=
  sum_nonneg fun _ _ => by positivity

theorem sum_outDistQ [Fintype Out] (f : X → Out) (Ψ : StateSp X H) :
    ∑ o, outDistQ f Ψ o = ‖Ψ‖ ^ 2 := by
  unfold outDistQ
  rw [sum_fiberwise univ f fun p => ‖Ψ p‖ ^ 2, ← PiLp.norm_sq_eq_of_L2]

theorem isProbDist_outDistQ [Fintype Out] (f : X → Out) {Ψ : StateSp X H} (hΨ : ‖Ψ‖ = 1) :
    IsProbDist (outDistQ f Ψ) where
  nonneg := outDistQ_nonneg f Ψ
  sum_eq_one := by rw [sum_outDistQ, hΨ, one_pow]

/-- `|‖a + b‖² - ‖a‖²| ≤ ‖b‖ (2 ‖a‖ + ‖b‖)`. -/
theorem abs_norm_add_sq_sub_le (a b : H) :
    |‖a + b‖ ^ 2 - ‖a‖ ^ 2| ≤ ‖b‖ * (2 * ‖a‖ + ‖b‖) := by
  have h1 : |‖a + b‖ - ‖a‖| ≤ ‖b‖ := by
    simpa using abs_norm_sub_norm_le (a + b) a
  have h2 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have e : ‖a + b‖ ^ 2 - ‖a‖ ^ 2 = (‖a + b‖ - ‖a‖) * (‖a + b‖ + ‖a‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a + b‖ + ‖a‖)]
  exact mul_le_mul h1 (by linarith) (by positivity) (norm_nonneg _)

/-- Cauchy–Schwarz for the componentwise norms of two states. -/
theorem sum_norm_mul_norm_le (Ψ Φ : StateSp X H) : ∑ p, ‖Ψ p‖ * ‖Φ p‖ ≤ ‖Ψ‖ * ‖Φ‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun p => ‖Ψ p‖) fun p => ‖Φ p‖
  rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2, ← mul_pow] at h
  exact abs_le_of_sq_le_sq' h (by positivity) |>.2

/-- **A perturbation moves the outcome distribution by at most `‖B‖ (2 ‖G‖ + ‖B‖)`** in `ℓ¹`,
whatever the readout. -/
theorem sum_abs_outDistQ_add_sub_le [Fintype Out] (f : X → Out) (G B : StateSp X H) :
    ∑ o, |outDistQ f (G + B) o - outDistQ f G o| ≤ ‖B‖ * (2 * ‖G‖ + ‖B‖) := by
  have e : ∀ o, outDistQ f (G + B) o - outDistQ f G o =
      ∑ p with f p = o, (‖G p + B p‖ ^ 2 - ‖G p‖ ^ 2) := fun o => by
    unfold outDistQ
    rw [← sum_sub_distrib]
    rfl
  calc ∑ o, |outDistQ f (G + B) o - outDistQ f G o|
        ≤ ∑ o, ∑ p with f p = o, |‖G p + B p‖ ^ 2 - ‖G p‖ ^ 2| := by
        refine sum_le_sum fun o _ => ?_
        rw [e]
        exact abs_sum_le_sum_abs _ _
    _ = ∑ p, |‖G p + B p‖ ^ 2 - ‖G p‖ ^ 2| :=
        sum_fiberwise univ f fun p => |‖G p + B p‖ ^ 2 - ‖G p‖ ^ 2|
    _ ≤ ∑ p, ‖B p‖ * (2 * ‖G p‖ + ‖B p‖) :=
        sum_le_sum fun p _ => abs_norm_add_sq_sub_le (G p) (B p)
    _ = 2 * ∑ p, ‖B p‖ * ‖G p‖ + ∑ p, ‖B p‖ ^ 2 := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => by ring
    _ ≤ 2 * (‖B‖ * ‖G‖) + ‖B‖ ^ 2 := by
        rw [← PiLp.norm_sq_eq_of_L2]
        gcongr
        exact sum_norm_mul_norm_le B G
    _ = ‖B‖ * (2 * ‖G‖ + ‖B‖) := by ring

/-- **The statistical distance from a factorized good part.** If the final state `G + B` is
normalized, `‖B‖ ≤ ε`, and the outcome distribution of the good part `G` is `κ P` for a
probability distribution `P` (the decoded good part is the ideal output tensored with junk of
norm `√κ`), then the outcome distribution of `G + B` is within statistical distance
`ε (2 + 3 ε)` of `P`. -/
theorem statDist_outDistQ_le_of_factor [Fintype Out] (f : X → Out) {G B : StateSp X H}
    (hn : ‖G + B‖ = 1) {ε : ℝ} (hB : ‖B‖ ≤ ε) {P : Out → ℝ} (hP : IsProbDist P) {κ : ℝ}
    (hG : ∀ o, outDistQ f G o = κ * P o) :
    totalVariationDistance (outDistQ f (G + B)) P ≤ ε * (2 + 3 * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hB
  have hG1 : ‖G‖ ≤ 1 + ε := by
    have h := norm_sub_le (G + B) B
    rw [add_sub_cancel_right, hn] at h
    linarith
  have hκ : κ = ‖G‖ ^ 2 := by
    have h := sum_outDistQ f G
    simp only [hG, ← mul_sum, hP.sum_eq_one, mul_one] at h
    exact h
  have h1 := sum_abs_outDistQ_add_sub_le f G B
  have h2 : ∑ o, |κ * P o - P o| = |‖G + B‖ ^ 2 - ‖G‖ ^ 2| := by
    have e : ∀ o, |κ * P o - P o| = |κ - 1| * P o := fun o => by
      rw [← sub_one_mul, abs_mul, abs_of_nonneg (hP.nonneg o)]
    rw [sum_congr rfl fun o _ => e o, ← mul_sum, hP.sum_eq_one, mul_one, hκ, hn, one_pow,
      abs_sub_comm]
  have h3 := abs_norm_add_sq_sub_le G B
  have hb : ‖B‖ * (2 * ‖G‖ + ‖B‖) ≤ ε * (2 * (1 + ε) + ε) := by
    gcongr
  simp only [totalVariationDistance_eq_half_mul]
  calc 1 / 2 * ∑ o, |outDistQ f (G + B) o - P o|
        ≤ 1 / 2 * ∑ o, (|outDistQ f (G + B) o - outDistQ f G o| + |κ * P o - P o|) := by
        gcongr with o
        rw [← hG o]
        exact abs_sub_le _ _ _
    _ = 1 / 2 * (∑ o, |outDistQ f (G + B) o - outDistQ f G o| + ∑ o, |κ * P o - P o|) := by
        rw [sum_add_distrib]
    _ ≤ 1 / 2 * (ε * (2 * (1 + ε) + ε) + ε * (2 * (1 + ε) + ε)) := by
        rw [h2]
        gcongr
        · exact h1.trans hb
        · exact h3.trans hb
    _ = ε * (2 + 3 * ε) := by ring

/-- For a normalized state, the statistical distance to the point distribution at `o` is the
probability of the other outcomes. -/
theorem statDist_outDistQ_point [Fintype Out] (f : X → Out) {Ψ : StateSp X H} (hΨ : ‖Ψ‖ = 1)
    (o : Out) :
    totalVariationDistance (outDistQ f Ψ) (PauliFrame.pointDistOn o) = ∑ p with f p ≠ o, ‖Ψ p‖ ^
        2 := by
  rw [BitTower.statDist_pointDistOn_eq (isProbDist_outDistQ f hΨ)]
  have hsplit : ∑ p, ‖Ψ p‖ ^ 2 = outDistQ f Ψ o + ∑ p with f p ≠ o, ‖Ψ p‖ ^ 2 :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [← PiLp.norm_sq_eq_of_L2, hΨ, one_pow] at hsplit
  linarith

end Dist

/-! ### Isometric coherent noise preserves the norm -/

section Isometric

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The cells outside `S` are clear in `Ψ`: every configuration with a written cell outside `S`
has a zero component. -/
def ClearOff (S : L → Prop) (Ψ : StateSp (Cfg L Q) H) : Prop :=
  ∀ p : Cfg L Q, ∀ l', ¬ S l' → p.1 l' = true → Ψ p = 0

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] [InnerProductSpace ℂ H] in
theorem ClearOff.add {S : L → Prop} {Ψ Ψ' : StateSp (Cfg L Q) H} (h : ClearOff S Ψ)
    (h' : ClearOff S Ψ') : ClearOff S (Ψ + Ψ') := fun p l' hl hp => by
  rw [PiLp.add_apply, h p l' hl hp, h' p l' hl hp, add_zero]

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] [InnerProductSpace ℂ H] in
theorem ClearOff.zero (S : L → Prop) : ClearOff (H := H) (Q := Q) S 0 := fun _ _ _ _ => rfl

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] [InnerProductSpace ℂ H] in
theorem ClearOff.sum {ι : Type*} (s : Finset ι) {S : L → Prop} {Ψ : ι → StateSp (Cfg L Q) H}
    (h : ∀ i ∈ s, ClearOff S (Ψ i)) : ClearOff S (∑ i ∈ s, Ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ClearOff.zero (H := H) (Q := Q) S
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **A location writes only its own cell**: it maps a state clear outside `S` to a state clear
outside `S` and its cell. -/
theorem clearOff_slotOp (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H)
    {S : L → Prop} {Ψ : StateSp (Cfg L Q) H} (hΨ : ClearOff S Ψ) :
    ClearOff (fun l' => S l' ∨ l' = l) (slotOp l M E Ψ) := by
  intro p l' hl hp
  rw [slotOp_apply]
  refine sum_eq_zero fun y _ => ?_
  have hne : l' ≠ l := fun h => hl (Or.inr h)
  rw [hΨ (Function.update p.1 l false, y) l' (fun h => hl (Or.inl h))
    (by change Function.update p.1 l false l' = true; rw [Function.update_of_ne hne]; exact hp),
    map_zero, smul_zero]

/-- **A location with Kraus operators of an instrument and an isometry on the bath is isometric on
the states whose cell is clear.** -/
theorem norm_slotOp_eq (l : L) {M : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hM : ∑ b, (M b)ᴴ * M b = ((1 : ℝ) : ℂ) • 1) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    ‖slotOp (H := H) l M (fun _ => ContinuousLinearMap.id ℂ H) Ψ‖ = ‖Ψ‖ := by
  have hsq : ‖slotOp (H := H) l M (fun _ => ContinuousLinearMap.id ℂ H) Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [slotOp_apply, ContinuousLinearMap.id_apply]
    rw [sum_update_split l, sum_update_split l (fun s => ∑ y, ‖Ψ (s, y)‖ ^ 2)]
    refine sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · have e : ∀ b, Function.update (Function.update s l b) l false = s := fun b => by
        rw [Function.update_idem, ← hs, Function.update_eq_self]
      simp only [Function.update_self, e]
      rw [sum_norm_sq_mulVec hM, one_mul, Fintype.sum_bool]
      have h0 : ∑ y, ‖Ψ (Function.update s l true, y)‖ ^ 2 = 0 :=
        sum_eq_zero fun y _ => by
          rw [hΨ _ (Function.update_self _ _ _), norm_zero]
          norm_num
      rw [h0, zero_add]
      congr 1
      rw [← hs, Function.update_eq_self]
    · rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem initVec_clearOff (h₀ : H) : ClearOff (Q := Q) (fun _ : L => False) (initVec L Q h₀) := by
  intro p l' _ hp
  rw [initVec, vec_apply]
  split_ifs with h
  · rw [h] at hp
    exact absurd hp (by simp)
  · simp
  · rfl

end Isometric

section IsometricNoise

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Isometric coherent noise** (the purified, unitary model of Section 15.8.2): every location
operator preserves the norm of the states whose cell is clear (the states it can act on). -/
def QNoise.IsIsometric {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) : Prop :=
  ∀ l (Ψ : StateSp (Cfg D.L D.Q) H), (∀ p : Cfg D.L D.Q, p.1 l = true → Ψ p = 0) →
    ‖N.V l Ψ‖ = ‖Ψ‖

/-- The actual location operator of a location of the program writes only its own cell. -/
theorem QNoise.clearOff_V {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q) {x : D.L × Op D.Q}
    (hx : x ∈ D.prog) {S : D.L → Prop} {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : ClearOff S Ψ) :
    ClearOff (fun l' => S l' ∨ l' = x.1) (N.V x.1 Ψ) := by
  obtain ⟨A, hA⟩ := N.ideal x hx
  obtain ⟨n, M, E, -, hME⟩ := N.local_fault x hx
  have e : N.V x.1 = N.G x.1 + (N.V x.1 - N.G x.1) := by abel
  rw [e, _root_.add_apply, hME, hA, FunLike.coe_sum, Finset.sum_apply]
  exact (clearOff_slotOp _ _ _ hΨ).add (ClearOff.sum _ fun i _ => clearOff_slotOp _ _ _ hΨ)

/-- **Isometric coherent noise preserves the norm of every input with a clear register.** -/
theorem norm_evolution_of_clear {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hN : N.IsIsometric) {v : StateSp (Cfg D.L D.Q) H} (hv : ClearOff (fun _ => False) v) :
    ‖N.evolution v‖ = ‖v‖ := by
  have key : ∀ P : List (D.L × Op D.Q), (P.map Prod.fst).Nodup → (∀ x ∈ P, x ∈ D.prog) →
      ClearOff (fun l => l ∈ P.map Prod.fst) ((P.map fun x => N.V x.1).reverse.prod v) ∧
        ‖(P.map fun x => N.V x.1).reverse.prod v‖ = ‖v‖ := by
    intro P
    induction P using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨fun p l' _ hp => hv p l' id hp, ?_⟩
      rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self]
    | append_singleton P x ih =>
      intro hnd hsub
      have hnd' : (P.map Prod.fst).Nodup := by
        rw [List.map_append] at hnd
        exact (List.nodup_append.mp hnd).1
      have hx : x.1 ∉ P.map Prod.fst := by
        rw [List.map_append] at hnd
        intro h
        exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
      obtain ⟨hc, hn⟩ := ih hnd' fun y hy => hsub y (List.mem_append_left _ hy)
      have hxp : x ∈ D.prog := hsub x (List.mem_append_right _ (List.mem_singleton_self _))
      have e : ((P ++ [x]).map fun x => N.V x.1).reverse.prod =
          N.V x.1 * (P.map fun x => N.V x.1).reverse.prod := by simp
      rw [e]
      change ClearOff _ (N.V x.1 _) ∧ ‖N.V x.1 _‖ = _
      refine ⟨fun p l' hl hp => ?_, ?_⟩
      · refine N.clearOff_V hxp hc p l' (fun h => hl ?_) hp
        rcases h with h | h
        · exact List.mem_map.mpr (by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
                                     exact ⟨y, List.mem_append_left _ hy, rfl⟩)
        · exact List.mem_map.mpr ⟨x, List.mem_append_right _ (List.mem_singleton_self _), h.symm⟩
      · exact (hN x.1 _ fun p hp => hc p x.1 hx hp).trans hn
  have h := (key D.prog D.nodup fun _ h => h).2
  rwa [QNoise.evolution, evolS_apply]

/-- **Isometric coherent noise preserves the norm of the initial state.** -/
theorem QNoise.norm_evolution_initVec {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (hN : N.IsIsometric) (h₀ : H) : ‖N.evolution (initVec D.L D.Q h₀)‖ = ‖h₀‖ :=
  (norm_evolution_of_clear N hN fun p l' _ hp => initVec_clearOff h₀ p l' id hp).trans
    (norm_initVec _ _ h₀)

/-- **The coherent over-rotations are isometric noise**: every location of `rotNoise` is the
ideal instrument followed by the unitary `exp(-i θ Z)`, with the bath idle. -/
theorem rotNoise_isIsometric (D : STower.Circuit Out) (θ : ℝ) :
    (rotNoise (H := H) D θ).IsIsometric := by
  intro l Ψ hΨ
  change ‖slotOp l (fun b => zRot θ (opQ (opOf D l)) * idealK D (l, opOf D l) b)
    (fun _ => ContinuousLinearMap.id ℂ H) Ψ‖ = ‖Ψ‖
  refine norm_slotOp_eq l ?_ hΨ
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (zRot θ _)ᴴ, zRot_conj_mul, Matrix.one_mul]
  exact sum_idealK_conj D _

end IsometricNoise

/-! ### The good and the bad part of the tower -/

section GoodBad

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The outcome read from a configuration of a circuit: the readout of the record of its
register. -/
def readQ (D : STower.Circuit Out) (p : Cfg D.L D.Q) : Out :=
  D.readout (regRec D.prog p.1)

/-- **The good part of the fault-path expansion** of the level-`L` circuit: the fault paths whose
level-`0` fault path is empty (eq. (15.67) with `Ω = ∅`, before decoding). -/
noncomputable def goodOp (C : STower.Circuit Out) (L : ℕ) {q : ℝ}
    (N : QNoise (towerS C L) H q) : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H :=
  ∑ Φ with cbadS C L Φ = ∅, N.pathOp Φ

/-- The bad part of the fault-path expansion: the fault paths with a nonempty level-`0` fault
path. -/
noncomputable def badOp (C : STower.Circuit Out) (L : ℕ) {q : ℝ}
    (N : QNoise (towerS C L) H q) : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H :=
  ∑ Φ with ¬ cbadS C L Φ = ∅, N.pathOp Φ

variable [Nontrivial H]

theorem evolution_eq_goodOp_add_badOp (C : STower.Circuit Out) (L : ℕ) {q : ℝ}
    (N : QNoise (towerS C L) H q) : N.evolution = goodOp C L N + badOp C L N := by
  rw [← N.sum_pathOp_and_isLocallyBounded.1]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- **The bad part is small** (eqs. (15.97)-(15.102)): `‖bad‖ ≤ (1 + p_L) ^ T - 1`. -/
theorem norm_badOp_le (C : STower.Circuit Out) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : QNoise (towerS C L) H q₀) :
    ‖badOp C L N‖ ≤ (1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1 :=
  norm_sum_cbadS_ne_le C hq₀ hsmall hth L N.pathOp N.sum_pathOp_and_isLocallyBounded.2

omit [Nontrivial H] in
/-- **Lemma 15.7 in support form**: the good part has no component on the registers whose
decoded outcome the ideal circuit never produces. -/
theorem goodOp_initVec_apply_eq_zero [DecidableEq Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q : ℝ} (N : QNoise (towerS C L) H q) (h₀ : H)
    (p : Cfg (towerS C L).L (towerS C L).Q) (hp : C.bornLaw 0 (readQ (towerS C L) p) = 0) :
    goodOp C L N (initVec _ _ h₀) p = 0 := by
  rw [goodOp, FunLike.coe_sum, Finset.sum_apply, sum_apply']
  refine sum_eq_zero fun Φ hΦ => ?_
  by_contra hne
  obtain ⟨F, hF, hpos⟩ := N.bornLaw_pos_of_pathOp_ne_zero Φ h₀ p hne
  rw [bornLaw_eq_of_cbadS_eq_empty C hC L Φ F hF (mem_filter.mp hΦ).2] at hpos
  exact lt_irrefl _ (hp ▸ hpos)

/-- The norm of the bad part of the final state. -/
theorem norm_badOp_initVec_le (C : STower.Circuit Out) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : QNoise (towerS C L) H q₀) (h₀ : H) :
    ‖badOp C L N (initVec _ _ h₀)‖ ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖ := by
  refine ((badOp C L N).le_opNorm _).trans ?_
  rw [norm_initVec]
  gcongr
  exact norm_badOp_le C L hq₀ hsmall hth N

end GoodBad

/-! ### Theorem 15.5 as a statistical distance -/

section StatDist

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- **Lemma 15.7 in operator form, as seen by the readout**: the decoded good part `G` of the
level-`L` simulation of `C` is the ideal output of `C` tensored with junk on syndrome and bath.
After the readout (the decoder of the tower followed by that of `C`), this says that the outcome
distribution of `G` is `κ` times the ideal outcome distribution of `C` (`κ = ‖junk‖ ^ 2`). -/
def DecodesIdeal (C D : STower.Circuit Out) (G : StateSp (Cfg D.L D.Q) H) : Prop :=
  ∃ κ : ℝ, ∀ o, outDistQ (readQ D) G o = κ * C.bornLaw 0 o

variable [Nontrivial H]

/-- **Theorem 15.5 as a statistical distance, from the operator form of Lemma 15.7.** Let `C` be
a Clifford circuit with `T` locations acting on prepared qubits, `L` a level of its Steane tower,
and let the level-`L` circuit undergo isometric coherent non-Markovian noise with a shared bath,
of amplitude `q₀` per location below the threshold (`(1 + 4 q₀) ^ 810 ≤ 2`,
`q₀ ≤ 1 / 10484640`), from `|0⟩ ⊗ |0…0⟩ ⊗ h₀`, `‖h₀‖ = 1`. If the decoded good part is the ideal
output tensored with junk (`DecodesIdeal`), the outcome distribution of the simulation is within
statistical distance `ε (2 + 3 ε)` of the ideal outcome distribution of `C`,
`ε = (1 + p_L) ^ T - 1`, `p_L = p_th (q₀ / p_th) ^ (2 ^ L)`. -/
theorem statDist_tower_le_of_decodesIdeal [Fintype Out] (C : STower.Circuit Out) (L : ℕ)
    {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2)
    (hth : q₀ ≤ thresholdRate cohS 1) (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric)
    (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    (hdec : DecodesIdeal C (towerS C L) (goodOp C L N (initVec _ _ h₀))) :
    totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw
        0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1)) := by
  obtain ⟨κ, hκ⟩ := hdec
  have hev : N.evolution (initVec _ _ h₀) =
      goodOp C L N (initVec _ _ h₀) + badOp C L N (initVec _ _ h₀) := by
    rw [evolution_eq_goodOp_add_badOp]
    rfl
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [hev] at hn ⊢
  have hb := norm_badOp_initVec_le C L hq₀ hsmall hth N h₀
  rw [hn₀, mul_one] at hb
  exact statDist_outDistQ_le_of_factor _ hn hb (C.isProbDist_bornLaw 0) hκ

/-- The ideal outcome distribution of a deterministic Clifford circuit is a point distribution. -/
theorem bornLaw_eq_point [Finite Out] (C : STower.Circuit Out) {o : Out}
    (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) : C.bornLaw 0 = PauliFrame.pointDistOn o := by
  have := Fintype.ofFinite Out
  have h1 : C.bornLaw 0 o = 1 := by
    have h := (C.isProbDist_bornLaw 0).sum_eq_one
    rw [Fintype.sum_eq_add_sum_compl o, sum_eq_zero fun o' ho' => hdet o' (by simpa using ho'),
      add_zero] at h
    exact h
  funext o'
  unfold PauliFrame.pointDistOn
  split_ifs with h
  · rw [h, h1]
  · exact hdet o' h

omit [InnerProductSpace ℂ H] [Nontrivial H] in
/-- For a deterministic answer `o`, the impossible outcomes are the outcomes other than `o`. -/
theorem wrongProbQ_eq_of_det [Finite Out] (C D : STower.Circuit Out)
    (Ψ : StateSp (Cfg D.L D.Q) H) {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    wrongProbQ C D Ψ = ∑ p with readQ D p ≠ o, ‖Ψ p‖ ^ 2 := by
  unfold wrongProbQ
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_univ, true_and]
  change C.bornLaw 0 (readQ D p) = 0 ↔ readQ D p ≠ o
  rw [bornLaw_eq_point C hdet]
  unfold PauliFrame.pointDistOn
  split_ifs with h <;> simp [h]

omit [Nontrivial H] in
/-- **Lemma 15.7 in operator form for a deterministic answer**: if the ideal outcome of `C` is
deterministic, the decoded good part is the ideal output tensored with junk. -/
theorem decodesIdeal_of_det [Finite Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q : ℝ} (N : QNoise (towerS C L) H q) (h₀ : H)
    {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    DecodesIdeal C (towerS C L) (goodOp C L N (initVec _ _ h₀)) := by
  have := Fintype.ofFinite Out
  refine ⟨‖goodOp C L N (initVec _ _ h₀)‖ ^ 2, fun o' => ?_⟩
  rw [bornLaw_eq_point C hdet]
  unfold PauliFrame.pointDistOn
  have hz : ∀ o', o' ≠ o → outDistQ (readQ (towerS C L)) (goodOp C L N (initVec _ _ h₀)) o' = 0 :=
    fun o' ho' => sum_eq_zero fun p hp => by
      rw [goodOp_initVec_apply_eq_zero C hC L N h₀ p
        (by rw [(mem_filter.mp hp).2]; exact hdet o' ho'), norm_zero]
      norm_num
  split_ifs with h
  · subst h
    rw [mul_one, ← sum_outDistQ (readQ (towerS C L)), Fintype.sum_eq_add_sum_compl o',
      sum_eq_zero fun o'' ho'' => hz o'' (by simpa using ho''), add_zero]
  · rw [mul_zero]
    exact hz o' h

/-- **Theorem 15.5 as a statistical distance for a deterministic answer** (Gottesman,
Theorem 15.5, eqs. (15.97)-(15.104)): if the ideal outcome of `C` is deterministic, the outcome
distribution of the level-`L` simulation under isometric coherent noise below the threshold is
within statistical distance `((1 + p_L) ^ T - 1) ^ 2` of the ideal one. -/
theorem statDist_tower_le_det [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric) (h₀ : H) (hn₀ : ‖h₀‖ = 1) {o : Out}
    (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw
        0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) ^ 2 := by
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := wrongProbQ_tower_le C hC L hq₀ hsmall hth N h₀
  rw [hn₀, mul_one] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Theorem 15.5 as a statistical distance, the threshold, for a deterministic answer**: every
coherent amplitude `q₀ < 1 / 10484640` per location is below threshold; for every `ε > 0`, from
some level on, every simulation of `C` under isometric coherent non-Markovian noise of amplitude
`q₀` with any bath is within statistical distance `ε` of the ideal outcome distribution. -/
theorem exists_level_statDist_le_det [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640)
    {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤
        ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProbQ (H := H) C hC hq₀ hlt (Real.sqrt_pos.mpr hε)
  refine ⟨L₀, fun L hL N hN h₀ hn₀ => ?_⟩
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := hL₀ L hL N h₀
  rw [hn₀, one_pow, mul_one, Real.sq_sqrt hε.le] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Theorem 15.5 as a statistical distance with its overhead, for a deterministic answer**
(Gottesman, Theorem 15.5: "the overhead is polylogarithmic in `T / ε`"). For every coherent
amplitude `0 < q < 1 / 10484640` and every accuracy `0 < δ ≤ 1` there is a level `L` such that
every simulation of `C` at level `L` under isometric coherent noise of amplitude `q` is within
statistical distance `δ ^ 2` of the ideal outcome distribution, and the level-`L` circuit has at
most `450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c q)))`,
`c = 10484640`. -/
theorem exists_level_polylog_statDist_det [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q : ℝ} (hq : 0 < q) (hq1 : q < 1 / 10484640) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {o : Out} (hdet : ∀ o', o' ≠ o → C.bornLaw 0 o' = 0) :
    ∃ L : ℕ, (∀ (N : QNoise (towerS C L) H q), N.IsIsometric → ∀ h₀ : H, ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
            (C.bornLaw 0) ≤
          δ ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * Fintype.card C.L := by
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog (H := H) C hC hq hq1 hδ hδ1
  refine ⟨L, fun N hN h₀ hn₀ => ?_, hcard⟩
  have hn : ‖N.evolution (initVec _ _ h₀)‖ = 1 := by
    rw [N.norm_evolution_initVec hN, hn₀]
  rw [bornLaw_eq_point C hdet, statDist_outDistQ_point _ hn]
  have h := hL N h₀
  rw [hn₀, mul_one] at h
  exact le_trans (le_of_eq (wrongProbQ_eq_of_det C _ _ hdet).symm) h

/-- **Deterministic events of any Clifford circuit** (no isometry needed): for every event `S` of
outcomes that the ideal circuit `C` produces with probability `1`, the level-`L` simulation under
coherent noise below the threshold produces an outcome outside `S` with probability at most
`(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`. This covers the deterministic parts of computations whose other
outputs are random. -/
theorem prob_compl_le_of_det_event [Fintype Out] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : QNoise (towerS C L) H q₀) (h₀ : H) (S : Finset Out)
    (hS : ∑ o ∈ S, C.bornLaw 0 o = 1) :
    ∑ o ∈ Sᶜ, outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)) o ≤
      (((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  have hz : ∀ o ∈ Sᶜ, C.bornLaw 0 o = 0 := by
    have h := (C.isProbDist_bornLaw 0).sum_eq_one
    rw [← sum_add_sum_compl S, hS, add_eq_left] at h
    exact (sum_eq_zero_iff_of_nonneg fun o _ => (C.isProbDist_bornLaw 0).nonneg o).mp h
  refine le_trans ?_ (wrongProbQ_tower_le C hC L hq₀ hsmall hth N h₀)
  unfold outDistQ wrongProbQ
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
    obtain ⟨o, ho, hp⟩ := mem_biUnion.mp hp
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, ?_⟩
    change C.bornLaw 0 (readQ (towerS C L) p) = 0
    rw [hp.2]
    exact hz o ho
  · intro o _ o' _ hne
    exact disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)

end StatDist

/-! ### A concrete instance: coherent over-rotations on `S² H |0⟩` -/

section Example

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **Theorem 15.5 as a statistical distance for a concrete circuit**: `S² H |0⟩` measured in the
`X` basis (ideal outcome `1` with certainty) with every location of every level followed by the
coherent over-rotation `exp(-i θ Z)`, `|θ| < 1 / 10484640`. For every `ε > 0`, from some level
on, the outcome distribution of the simulation is within statistical distance `ε` of the ideal
one, for every normalized initial bath state. -/
theorem phaseMinus_rot_statDist {θ : ℝ} (hθ : |θ| < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (readQ (towerS phaseMinus L))
        ((rotNoise (towerS phaseMinus L) θ).evolution (initVec _ _ h₀)))
        (phaseMinus.bornLaw 0) ≤ ε := by
  have hdet : ∀ o', o' ≠ true → phaseMinus.bornLaw 0 o' = 0 := by
    intro o' ho'
    have h := congrFun phaseMinus_ideal o'
    rw [snoisy_ideal] at h
    rw [h]
    cases o' <;> simp_all
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_le_det (H := H) phaseMinus prepFirstH_phaseMinus
    (Real.sqrt_nonneg _) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ) hdet hε
  exact ⟨L₀, fun L hL h₀ hn₀ => hL₀ L hL _ (rotNoise_isIsometric _ θ) h₀ hn₀⟩

end Example

end QCoh
