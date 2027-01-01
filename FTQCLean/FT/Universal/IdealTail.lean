/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.MemoryModel

/-!
# Noise confined to a set of locations, and the ideal tail of a realization

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3 (eq. (14.59):
two circuits differ only when a location is faulty) and Section 13.5 (the faults that matter at
the logical level are those of the injections).

Adversarial noise is replaced, at the cost of the rates of the locations outside a set `S`, by
noise whose fault paths lie in `S`. A realization whose faults all occur before the time `t₀`
runs ideally from `t₀` on: its outcome distribution is the ideal run of the remaining locations
on its reduced state at `t₀`.

## Main statements

* `AdvNoise.exists_confined`: confinement of the fault paths to `S`.
* `HilbertStrip.CMCircuit.Realization.sum_ptr_state_tail`: the ideal tail of a realization.
* `HilbertMB.MemTower.QSpec.state_ofList_of_tail`, `HilbertMB.MemTower.QSpec.out_ofList_of_tail`:
  the same for the final state and for the outcome distribution of the circuit of a list.
-/

open Finset Matrix
open scoped Kronecker

namespace AdvNoise

universe u v w

variable {Loc : Type u} [Fintype Loc] [DecidableEq Loc] {Out : Type v} [Fintype Out]
  {N : NoisyCircuit.{u, v, w} Loc Out} {I : Type*} [Fintype I]

omit [DecidableEq Loc] in
/-- Two mixtures, with the same weights, of probability distributions that agree outside a set of
bad indices are within the total weight of the bad indices in statistical distance. -/
theorem statDist_mixture_mixture_le {α ι : Type*} [Fintype α] [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {d d' : ι → α → ℝ} (hd : ∀ i, IsProbDist (d i))
    (hd' : ∀ i, IsProbDist (d' i)) (bad : ι → Prop) [DecidablePred bad]
    (hgood : ∀ i, ¬ bad i → d i = d' i) :
    statDist (fun x => ∑ i, w i * d i x) (fun x => ∑ i, w i * d' i x) ≤
      ∑ i with bad i, w i := by
  have hdiff : ∀ x, ∑ i, w i * d i x - ∑ i, w i * d' i x =
      ∑ i with bad i, w i * (d i x - d' i x) := by
    intro x
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : bad i
    · simp [h, mul_sub]
    · simp [h, hgood i h]
  unfold statDist
  calc (1 / 2) * ∑ x, |∑ i, w i * d i x - ∑ i, w i * d' i x|
      ≤ (1 / 2) * ∑ x, ∑ i with bad i, w i * |d i x - d' i x| := by
        gcongr with x
        rw [hdiff x]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
    _ = (1 / 2) * ∑ i with bad i, w i * ∑ x, |d i x - d' i x| := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ (1 / 2) * ∑ i with bad i, w i * 2 := by
        gcongr with i
        · exact hw i
        · exact sum_abs_sub_le_two (hd i) (hd' i)
    _ = ∑ i with bad i, w i := by
        rw [← sum_mul]
        ring

/-- The probability that the fault path leaves the set `S` is at most the sum of the rates of the
locations outside `S`. -/
theorem sum_not_subset_le (ν : AdvNoise N I) (S : Finset Loc) :
    ∑ i with ¬ ν.path i ⊆ S, ν.w i ≤ ∑ L ∈ Sᶜ, ν.rate L := by
  calc ∑ i with ¬ ν.path i ⊆ S, ν.w i
      ≤ ∑ i with ¬ ν.path i ⊆ S, ∑ L ∈ Sᶜ with L ∈ ν.path i, ν.w i := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨L, hL, hLS⟩ := not_subset.mp (mem_filter.mp hi).2
        rw [sum_const, nsmul_eq_mul]
        refine le_mul_of_one_le_left (ν.w_nonneg i) ?_
        exact_mod_cast card_pos.mpr ⟨L, mem_filter.mpr ⟨mem_compl.mpr hLS, hL⟩⟩
    _ ≤ ∑ i, ∑ L ∈ Sᶜ with L ∈ ν.path i, ν.w i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
          sum_nonneg fun _ _ => ν.w_nonneg i
    _ = ∑ L ∈ Sᶜ, ∑ i with {L} ⊆ ν.path i, ν.w i := by
        simp_rw [sum_filter, singleton_subset_iff]
        exact sum_comm
    _ ≤ ∑ L ∈ Sᶜ, ν.rate L := by
        refine sum_le_sum fun L _ => ?_
        simpa using ν.sum_superset_le {L}

/-- **Confinement of the noise to a set of locations** (Gottesman, eq. (14.59)): given a
fault-free realization, adversarial noise `ν` is within `∑_{L ∉ S} rate L` in statistical distance
of noise with the same rates whose fault paths lie in `S`. -/
theorem exists_confined (ν : AdvNoise N I) (S : Finset Loc) (r₀ : N.Real ∅) :
    ∃ ν' : AdvNoise N I, (∀ i, ν'.path i ⊆ S) ∧ ν'.rate = ν.rate ∧
      statDist ν.out ν'.out ≤ ∑ L ∈ Sᶜ, ν.rate L := by
  classical
  let P : I → Σ F : Finset Loc, N.Real F := fun i =>
    if ν.path i ⊆ S then ⟨ν.path i, ν.real i⟩ else ⟨∅, r₀⟩
  have hP : ∀ i, ν.path i ⊆ S → P i = ⟨ν.path i, ν.real i⟩ := fun i h => by simp [P, h]
  have hP' : ∀ i, ¬ ν.path i ⊆ S → P i = ⟨∅, r₀⟩ := fun i h => by simp [P, h]
  have hpath : ∀ i, (P i).1 ⊆ S := by
    intro i
    by_cases h : ν.path i ⊆ S
    · rw [hP i h]; exact h
    · rw [hP' i h]; exact empty_subset _
  refine ⟨{ w := ν.w
            w_nonneg := ν.w_nonneg
            w_sum := ν.w_sum
            path := fun i => (P i).1
            real := fun i => (P i).2
            rate := ν.rate
            sum_superset_le := fun T => ?_ }, hpath, rfl, ?_⟩
  · rcases eq_or_ne T ∅ with rfl | hT
    · simp [ν.w_sum]
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
        fun i _ _ => ν.w_nonneg i) (ν.sum_superset_le T)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hTi := (mem_filter.mp hi).2
      by_cases h : ν.path i ⊆ S
      · rwa [hP i h] at hTi
      · rw [hP' i h] at hTi
        exact absurd (subset_empty.mp hTi) hT
  · refine le_trans ?_ (ν.sum_not_subset_le S)
    refine statDist_mixture_mixture_le ν.w_nonneg (fun i => N.isProbDist_out (ν.real i))
      (fun i => N.isProbDist_out (P i).2) (fun i => ¬ ν.path i ⊆ S) fun i h => ?_
    rw [not_not] at h
    rw [hP i h]

end AdvNoise

namespace HilbertStrip

namespace CMCircuit

namespace Realization

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  {C : CMCircuit n L M Out} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The ideal tail of a realization**: if every fault occurs before the time `t₀`, the reduced
states on the register evolve from `t₀` on by the ideal locations. -/
theorem sum_ptr_state_tail (r : C.Realization R F) (t₀ : ℕ) (hF : ∀ j ∈ F, (j : ℕ) < t₀)
    (s : ℕ) (m : M) :
    ∑ mr with r.proj mr = m, partialTraceRight (r.state (t₀ + s) mr) =
      (CKFam.chain C.idealN t₀ s).step
        (fun m' => ∑ mr with r.proj mr = m', partialTraceRight (r.state t₀ mr)) m := by
  induction s generalizing m with
  | zero =>
    change _ = (CKFam.one : CKFam L M).step _ m
    rw [CKFam.step_one, Nat.add_zero]
  | succ s ih =>
    have ih' := funext ih
    rw [← Nat.add_assoc, state_succ, CKFam.chain, CKFam.step_comp, ← ih']
    by_cases ht : t₀ + s < n + 2
    · have hl : r.locN (t₀ + s) = r.loc ⟨t₀ + s, ht⟩ := dite_eq_left ht
      have hg : C.idealN (t₀ + s) = C.idealLoc ⟨t₀ + s, ht⟩ := dite_eq_left ht
      have hj : (⟨t₀ + s, ht⟩ : Fin (n + 2)) ∉ F := fun hj => by
        have := hF _ hj
        simp at this
      rw [hl, hg]
      exact CKFam.sum_ptr_step _ (C.idealLoc ⟨t₀ + s, ht⟩) r.proj (r.outc ⟨t₀ + s, ht⟩)
        (r.proj_nxt ⟨t₀ + s, ht⟩) (r.loc_ideal ⟨t₀ + s, ht⟩ hj) _ m
    · have hl : r.locN (t₀ + s) = CKFam.one := dite_eq_right ht
      have hg : C.idealN (t₀ + s) = CKFam.one := dite_eq_right ht
      rw [hl, hg, CKFam.step_one, CKFam.step_one]

omit [Fintype M] [DecidableEq M] in
/-- After the last location the state of a realization no longer changes. -/
theorem state_add (r : C.Realization R F) (k : ℕ) : r.state (n + 2 + k) = r.state (n + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : r.locN (n + 2 + k) = CKFam.one := dite_eq_right (by omega)
    rw [← Nat.add_assoc, state_succ, hl, CKFam.step_one, ih]

end Realization

end CMCircuit

end HilbertStrip

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} [DecidableEq Out]

omit [DecidableEq Q] in
/-- The idle location is the identity. -/
theorem QK.ck_idle [DecidableEq Q] (q₀ : Q) : (QK.idle q₀).ck = CKFam.one := by
  have h0 : phaseM 0 = 1 := by
    ext a b
    by_cases hab : a = b <;> simp [phaseM, Matrix.one_apply, hab]
  change (⟨fun _ => ⟨Unit, fun _ => place1 q₀ (phaseM 0)⟩, fun m _ => m⟩ :
    CKFam (Q → F2) (Q → F2)) = ⟨fun _ => KFam.one, fun m _ => m⟩
  rw [h0, place1_one]
  rfl

/-- **A chain of memory-controlled instruments is the ideal run of a list** when its instrument at
the time `t₀ + i` acts as the `i`-th location of the list, idle after the end of the list, and the
chain is at least as long as the list. -/
theorem step_chain_eq_runK (q₀ : Q) (f : ℕ → CKFam (Q → F2) (Q → F2)) :
    ∀ (s t₀ : ℕ) (l : List (QK Q)) (ρ : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ),
      (∀ i, (f (t₀ + i)).step = (l.getD i (QK.idle q₀)).ck.step) → l.length ≤ s →
      (CKFam.chain f t₀ s).step ρ = runK l ρ
  | 0, t₀, l, ρ, _, hl => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
    exact CKFam.step_one ρ
  | s + 1, t₀, l, ρ, hf, hl => by
    have h1 : (CKFam.chain f t₀ 1).step ρ = (l.getD 0 (QK.idle q₀)).ck.step ρ := by
      rw [CKFam.chain, CKFam.step_comp, CKFam.chain, CKFam.step_one, ← hf 0]
    rw [Nat.add_comm s 1, CKFam.step_chain_add, h1]
    cases l with
    | nil =>
      rw [List.getD_nil, QK.ck_idle, CKFam.step_one]
      refine step_chain_eq_runK q₀ f s (t₀ + 1) [] ρ (fun i => ?_) (Nat.zero_le _)
      rw [Nat.add_assoc, Nat.add_comm 1 i, hf (i + 1)]
      simp
    | cons a l =>
      rw [runK_cons]
      refine step_chain_eq_runK q₀ f s (t₀ + 1) l _ (fun i => ?_) (by simpa using hl)
      rw [Nat.add_assoc, Nat.add_comm 1 i, hf (i + 1)]
      simp

omit [DecidableEq Out] in
/-- **The final state of a realization of the circuit of a list whose faults all occur before the
time `t₀`**: the ideal run of the locations from `t₀` on, on the reduced classical-quantum state at
`t₀`. -/
theorem QSpec.state_ofList_of_tail (q₀ : Q) (ks : List (QK Q)) (hv : ∀ a ∈ ks, a.Valid)
    (read : (Q → F2) → (Q → F2) → Out) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (ks.length + 2))}
    (r : (QSpec.ofList q₀ ks hv read).circuit.ViewRealization R F) (t₀ : ℕ)
    (hF : ∀ j ∈ F, (j : ℕ) < t₀) :
    (fun m : Q → F2 => partialTraceRight (r.toRealization.state (ks.length + 2) m)) =
      runK (ks.drop t₀) fun m => partialTraceRight (r.toRealization.state t₀ m) := by
  set T := max t₀ (ks.length + 2) with hT
  have hT0 : t₀ + (T - t₀) = T := by omega
  have hTn : r.toRealization.state T = r.toRealization.state (ks.length + 2) := by
    obtain ⟨k, hk⟩ : ∃ k, T = ks.length + 2 + k := ⟨T - (ks.length + 2), by omega⟩
    rw [hk, CMCircuit.Realization.state_add]
  rw [← hTn]
  funext m
  have h : partialTraceRight (r.toRealization.state T m) =
      (CKFam.chain (QSpec.ofList q₀ ks hv read).circuit.idealN t₀ (T - t₀)).step
        (fun m' => partialTraceRight (r.toRealization.state t₀ m')) m := by
    have h := CMCircuit.Realization.sum_ptr_state_tail r.toRealization t₀ hF (T - t₀) m
    rw [hT0] at h
    change ∑ mr ∈ univ.filter (fun mr : Q → F2 => mr = m),
        partialTraceRight (r.toRealization.state T mr) =
      (CKFam.chain (QSpec.ofList q₀ ks hv read).circuit.idealN t₀ (T - t₀)).step
        (fun m' => ∑ mr ∈ univ.filter (fun mr : Q → F2 => mr = m'),
          partialTraceRight (r.toRealization.state t₀ mr)) m at h
    simpa only [filter_eq', mem_univ, ite_true, sum_singleton] using h
  rw [h]
  refine congrFun (step_chain_eq_runK q₀ _ _ t₀ _ _ (fun i => ?_)
    (by rw [List.length_drop]; omega)) m
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  unfold CMCircuit.idealN
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega), QK.ck_idle]

/-- **The outcome distribution of a realization of the circuit of a list whose faults all occur
before the time `t₀`**: the ideal run of the locations from `t₀` on, on the reduced
classical-quantum state at `t₀`. -/
theorem QSpec.out_ofList_of_tail (q₀ : Q) (ks : List (QK Q)) (hv : ∀ a ∈ ks, a.Valid)
    (read : (Q → F2) → (Q → F2) → Out) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (ks.length + 2))}
    (r : (QSpec.ofList q₀ ks hv read).circuit.ViewRealization R F) (t₀ : ℕ)
    (hF : ∀ j ∈ F, (j : ℕ) < t₀) :
    r.out = lawK read (runK (ks.drop t₀)
      fun m => partialTraceRight (r.toRealization.state t₀ m)) := by
  rw [← QSpec.state_ofList_of_tail q₀ ks hv read r t₀ hF]
  funext o
  simp only [CMCircuit.ViewRealization.out, CMCircuit.Realization.out, lawK,
    partialTraceRight_apply, Complex.re_sum]
  rfl

end MemTower

end HilbertMB
