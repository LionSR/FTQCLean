/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.SiteCost
import FTQCLean.FT.Memory.CheckBudget

/-!
# Exact direct interaction budgets for the 988-qubit memory

Every schedule below has one interaction per nonidentity factor,
dedicated controls for each check and no simultaneous reuse of a
wire. For a fixed list the minimum number of controls on a given
clock is known exactly. The bounds here also optimize over codes.
Preparation of controls and fault protection are outside this budget.
-/

open Finset PauliReadout IsLocalStochastic.Count

namespace Light1000

/-- Dedicated control demand for the balanced presentation. -/
def controls (d : ℕ) :=
  max 1 (648 ⌈/⌉ d) + 11 * max 1 (656 ⌈/⌉ d)

theorem controls_eq {ι : Type*} [Fintype ι] {M : Fin 12 → Pauli ι}
    (hw : ∀ j, (M j).weight = if j.val = 0 then 648 else 656) (d : ℕ) :
    demand M d = controls d := by
  rw [demand, Fin.sum_univ_succ]
  simp [wires, hw, controls]

/-- **Exact criterion for this presentation**, including all
integer rounding. -/
theorem direct :
    ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000)),
      S.IsBasis M ∧ S.numLogical = 988 ∧ S.DistGE 3 ∧
      ∑ j, (M j).weight = 7864 ∧ (∀ j, (M j).weight ≤ 656) ∧
      ∀ A d : ℕ, Fits M A d ↔ 8 ≤ d ∧ controls d ≤ A := by
  obtain ⟨S, M, hM, hk, -, hd, hw, hs, hc, -⟩ := balanced
  refine ⟨S, M, hM, hk, hd, hs, fun j => ?_, fun A d => ?_⟩
  · rw [hw]
    split <;> decide
  constructor
  · intro h
    have hl := h.work.2
    rw [Fintype.card_fin, hs] at hl
    have h₁ : 8 ≤ d := by omega
    have hh := ((fits_iff M (by omega : 0 < d)).mp h).1
    exact ⟨h₁, by rwa [controls_eq hw] at hh⟩
  rintro ⟨h₁, h₂⟩
  rw [← controls_eq hw] at h₂
  exact (fits_iff M (by omega : 0 < d)).mpr ⟨h₂, fun i => (hc i).2.trans h₁⟩

/-- Clock lengths at which the construction saturates the integral
work lower bound. This is a sufficient list. -/
def clocks : List ℕ :=
  [8, 16, 41, 47, 60, 66, 73, 82, 94, 110, 132, 164, 219, 328, 656]

theorem exact_clocks {d : ℕ} (hd : d ∈ clocks) : 8 ≤ d ∧ controls d = 7864 ⌈/⌉ d := by
  have hh : clocks.all (fun d => decide (8 ≤ d ∧ controls d = 7864 ⌈/⌉ d)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hh _ hd)

end Light1000

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
  {p ε : ℝ} {n A d : ℕ} {block : J → B}

/-- A reliable block with a direct clock of at most `d` steps using
at most `A` dedicated controls. The syndrome is read perfectly. -/
def Scheduled (n k A d : ℕ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ (m : ℕ) (S : StabCode (Fin n)) (M : Fin m → Pauli (Fin n)),
    S.IsGeneratedBy M ∧ k ≤ S.numLogical ∧ Reliable S M block p ε ∧ Fits M A d

variable [Nonempty J]

theorem Scheduled.lower (h : Scheduled n 988 A d block p ε) (hn : n ≤ 1000)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (hl : ε < Fintype.card J * p) :
    n = 1000 ∧ 12 ≤ A ∧ 8 ≤ d ∧ 7864 ≤ d * A := by
  obtain ⟨m, S, M, hM, hk, hrel, hA⟩ := h
  have hd := hrel.distance_sharp hM hp hp' he (t := 1) (by rwa [pow_one])
  have heq := Light1000.only_length hn hk hd
  subst n
  obtain ⟨hm, hw, -⟩ := Light1000.lower (Fintype.card_fin _) hk hd hM
  obtain ⟨h₁, h₂⟩ := hA.work
  rw [Fintype.card_fin] at hm h₂
  refine ⟨rfl, ?_, by omega, hw.trans h₁⟩
  obtain ⟨a, ha, hA, -⟩ := hA
  have hh := sum_le_sum (s := univ) (fun j _ => show 1 ≤ a j from ha j)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hh
  exact hm.trans (hh.trans hA)

omit [Nonempty J] in
theorem scheduled_of_controls (block : J → B) (hd : 8 ≤ d) (ha : Light1000.controls d ≤ A)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : Fintype.card J * ((1000 : ℕ).choose 2 * p ^ 2) ≤ ε) :
    Scheduled 1000 988 A d block p ε := by
  obtain ⟨S, M, hM, hk, hdist, -, -, hs⟩ := Light1000.direct
  refine ⟨12, S, M, hM.isGeneratedBy, hk.ge, ?_, (hs _ _).mpr ⟨hd, ha⟩⟩
  refine (reliable_of_distance hM.isGeneratedBy block hp hp' (t := 2) (by simp) hdist).mono ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (sharp_le_choose (by decide) hp hp')
    (Nat.cast_nonneg _)).trans hu

/-- **Optimal control budget across all codes** at every listed
clock length. The shortest clock is eight. -/
theorem schedule_988 (block : J → B) (hn : n ≤ 1000) (hd : d ∈ Light1000.clocks)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1) (hl : ε < Fintype.card J * p)
    (hu : Fintype.card J * ((1000 : ℕ).choose 2 * p ^ 2) ≤ ε) :
    Scheduled n 988 A d block p ε ↔ n = 1000 ∧ 7864 ≤ d * A := by
  constructor
  · intro h
    obtain ⟨heq, -, -, hA⟩ := h.lower hn hp hp' he hl
    exact ⟨heq, hA⟩
  rintro ⟨rfl, hA⟩
  obtain ⟨hd', h⟩ := Light1000.exact_clocks hd
  exact scheduled_of_controls block hd' (by rwa [h, ceilDiv_le_iff_le_mul (by omega : 0 < d)])
    hp hp' hu

/-- Minimum-depth endpoint, including the number of controls.
The cost of every available control slot is attained exactly. -/
theorem trillion_eight (block : J → B) (hn : n ≤ 1000) (hJ : Fintype.card J = 10 ^ 12) :
    Scheduled n 988 A 8 block (1 / 10 ^ 16) (1 / 2 ^ 40) ↔ n = 1000 ∧ 983 ≤ A := by
  rw [schedule_988 block hn (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hJ]) (by norm_num [hJ, Nat.choose_two_right])]
  omega

end StabCode.Memory
