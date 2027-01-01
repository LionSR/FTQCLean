/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.AdaptHam
import FTQCLean.FT.Universal.Program.BornWeights

/-!
# The law of an adaptive word under Hamiltonian noise

Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2 and Section 15.8.3. The program of an
adaptive word, with its intermediate measurements and classical feed-forward, is simulated by
`L + 1` levels of a stabilizer code. At every step of the consumer the law of the outcomes decoded
from the records of the simulation is close to the law before the step times the Born weight of the
step (`StabKit.sum_abs_step_adapt`). The Born weights of the steps multiply to the weights of the
branches of the consumer (`FProg.consBorn_succ`), and the laws agree before the first step. So after
`n` steps the decoded law is within `n (8 e + 3 e ^ 2)` of the weights of the branches
(`StabKit.sum_abs_consBorn_le`), and after the last step its readout is within the same bound of
the outcome law of the word (`StabKit.sum_abs_awLaw_le`).

The causality argument is in the steps: the records of a step are written by measurements whose
later locations act on other qubits, so the record cells of the earlier steps are fixed once they
are written, and the law of the outcomes before a step is the marginal of the law after it
(`StabKit.adaptCls_eq_adaptTr`).

## Main statements

* `CRec.freshPrep_accirc`, `CRec.prep_accirc`, `CRec.sched_accirc`, `CRec.ph_accirc`: the consumer
  of an adaptive word prepares fresh qubits that are not magic, and runs in its time steps.
* `StabKit.sum_abs_consBorn_le`: **the decoded law after `n` steps**.
* `StabKit.sum_abs_awLaw_le`: **the decoded readout after the last step.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 and 15.2, Section 15.8.3, Theorem 15.5.
-/

open Finset Matrix

namespace QCoh

open CoherentTower

/-- The outcome distribution of a constant readout. -/
theorem outDistQ_const {X Out : Type} {H : Type*} [Fintype X] [NormedAddCommGroup H]
    [DecidableEq Out] (c : Out) (Ψ : StateSp X H) (o : Out) :
    outDistQ (fun _ => c) Ψ o = if c = o then ‖Ψ‖ ^ 2 else 0 := by
  unfold outDistQ
  split_ifs with h
  · rw [filter_true_of_mem fun _ _ => h, PiLp.norm_sq_eq_of_L2]
  · rw [filter_false_of_mem fun _ _ => h, sum_empty]

/-- **Summing over the fibers of a map does not increase the `ℓ¹` distance.** -/
theorem sum_abs_fiber_sub_le {Y Z : Type*} [Fintype Y] [Fintype Z] [DecidableEq Z] (f : Y → Z)
    (μ π : Y → ℝ) :
    ∑ z, |(∑ y, if f y = z then μ y else 0) - ∑ y, if f y = z then π y else 0| ≤
      ∑ y, |μ y - π y| := by
  calc ∑ z, |(∑ y, if f y = z then μ y else 0) - ∑ y, if f y = z then π y else 0|
      ≤ ∑ z, ∑ y, if f y = z then |μ y - π y| else 0 := by
        refine sum_le_sum fun z _ => ?_
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => ?_))
        split_ifs <;> simp
    _ = ∑ y, |μ y - π y| := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by simp

end QCoh

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg CSSTower MTower MInj DistillTower CDist

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **The consumer of an adaptive word prepares fresh qubits** (Definition 10.1, item 1): no
location before a preparation touches its qubit. -/
theorem freshPrep_accirc :
    (accirc g rd).C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp := by
  have h : FreshPrep (compProg (accirc g rd) (amag g rd) (Fac.depth 0)) := freshPrep_awCirc g rd 0
  have h2 := (List.pairwise_append.1 h).2.1
  rw [consBlk, List.pairwise_map] at h2
  refine h2.imp fun hxy q hq hqy => hxy (.inl q) ?_ ((mem_supp_map_iff Sum.inl_injective).2
    ⟨q, hqy, rfl⟩)
  rw [hq]
  rfl

/-- **The consumer of an adaptive word prepares no magic qubit.** -/
theorem prep_accirc :
    ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .prep q → ∀ r, (amag g rd).ι r ≠ q := by
  intro x hx q hq r
  rw [prog_accirc, aconsProg] at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    cases hq
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    obtain rfl := Op.prep.inj hq
    exact pQ_notMem (sh g) p r
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    exact absurd hq (ops_ne_prep _ _ _ _)
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    cases hq

variable {g} {σ : Fin k → ℕ}

/-- **Two locations of the consumer at steps not in the order of the list act on different
qubits.** -/
theorem sched_accirc (hσ : AWSched g σ) (B : ℕ) :
    (accirc g rd).C.prog.Pairwise fun x y =>
      consTime (sh g) σ B y.1 ≤ consTime (sh g) σ B x.1 → x.2.supp.Disjoint y.2.supp :=
  (opSched_aconsTime g rd hσ B).imp fun h hle => (h hle).1

/-- **The first location on a qubit of the consumer**: the preparation of a qubit of the word at
the step of its first gate, and the preparation or input wait of the ancilla of a gate at the step
of the gate. -/
theorem exists_start_accirc (B : ℕ) (q : ι ⊕ Fin k) :
    ∃ y ∈ (accirc g rd).C.prog, q ∈ y.2.supp ∧
      consTime (sh g) σ B y.1 =
        Sum.elim (fun j => B + 3 * wfirst (sh g) σ j) (fun i => B + 3 * σ i) q := by
  rw [prog_accirc, aconsProg]
  have hp : ∀ p : ι ⊕ CIdx (sh g), ((.inr (.inl p) : TIdx (sh g) ⊕ ((ι ⊕ CIdx (sh g)) ⊕
      (Fin k × Fin 3 ⊕ ι))), Op.prep (pQ (sh g) p)) ∈ aconsProg g := fun p =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2
      ⟨p, Finset.mem_toList.2 (mem_univ p), rfl⟩))
  rcases q with j | i
  · exact ⟨_, hp (.inl j), List.mem_singleton_self _, rfl⟩
  · by_cases hi : (sh g i).isT = true
    · refine ⟨(.inl ⟨i, hi⟩, .wait (tQ (sh g) ⟨i, hi⟩)), List.mem_append_left _ (List.mem_map.2
        ⟨⟨i, hi⟩, Finset.mem_toList.2 (mem_univ _), rfl⟩), List.mem_singleton_self _, rfl⟩
    · exact ⟨_, hp (.inr ⟨i, hi⟩), List.mem_singleton_self _, rfl⟩

/-- **Every measurement of the consumer comes after a location on its qubit.** -/
theorem used_accirc (B : ℕ) : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .meas q →
    ∃ y ∈ (accirc g rd).C.prog, consTime (sh g) σ B y.1 < consTime (sh g) σ B x.1 ∧
      q ∈ y.2.supp := by
  intro x hx q hq
  rw [prog_accirc, aconsProg] at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    cases hq
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    cases hq
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨⟨i, jj⟩, -, rfl⟩ := List.mem_map.1 hx
    have key : ∀ q' : ι ⊕ Fin k, (g i).ops i jj = .meas q' → q' ∈ ((sh g i).ops i jj).supp := by
      intro q' e
      rw [show sh g i = (g i).shape from rfl, ← supp_ops_shape, e]
      exact List.mem_singleton_self _
    rcases mem_supp_ops (sh g i) i jj (key q hq) with ⟨j, hj, rfl⟩ | rfl
    · obtain ⟨y, hy, hjy, ey⟩ := exists_start_accirc rd (σ := σ) B (.inl j)
      have ey' : consTime (sh g) σ B y.1 = B + 3 * wfirst (sh g) σ j := ey
      have := wfirst_le σ (mem_gatesOn.2 hj)
      refine ⟨y, hy, ?_, hjy⟩
      rw [ey']
      simp only [consTime]
      omega
    · obtain ⟨y, hy, hjy, ey⟩ := exists_start_accirc rd (σ := σ) B (.inr i)
      have ey' : consTime (sh g) σ B y.1 = B + 3 * σ i := ey
      refine ⟨y, hy, ?_, hjy⟩
      rw [ey']
      simp only [consTime]
      omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    obtain rfl := Op.meas.inj hq
    obtain ⟨y, hy, hjy, ey⟩ := exists_start_accirc rd (σ := σ) B (.inl j)
    have ey' : consTime (sh g) σ B y.1 = B + 3 * wfirst (sh g) σ j := ey
    have := wfirst_le_wlast (sh g) σ j
    refine ⟨y, hy, ?_, hjy⟩
    rw [ey']
    simp only [consTime]
    omega

/-- **A magic qubit used by the consumer before a step** has its factory finished before it. -/
theorem fin_accirc (r i : ℕ) (r' : TIdx (sh g))
    (h : (amag g rd).ι r' ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i)
    (l : (Fac.depth r).L) : awLabTime g rd σ r (.inl (r', l)) < i := by
  obtain ⟨x, hx, hxi, hq⟩ := mem_usedX.1 h
  have h1 := (aconsTime_tQ g rd (σ := σ) (B := 245 * r) r' hx hq).1
  have h2 := facTime_lt r l
  change consTime (sh g) σ (245 * r) x.1 < i at hxi
  change 3 * σ r'.val + facTime r l < i
  omega

/-- **The phase flag of a location of the consumer reads only records of earlier steps.** -/
theorem ph_accirc (hσ : AWSched g σ) (B i : ℕ) (κ κ' : (accirc g rd).C.L → Bool)
    (l : (accirc g rd).C.L) (hl : consTime (sh g) σ B l < i)
    (h : ∀ j, consTime (sh g) σ B j < i → κ j = κ' j) :
    (accirc g rd).ph κ l = (accirc g rd).ph κ' l := by
  refine ph_eq_of_causal (accirc g rd) fun j hj hne => ?_
  have hji : i ≤ consTime (sh g) σ B j := not_lt.1 fun hj' => hne (h j hj')
  refine (phIndep_of_rk g rd hσ B hj.le ?_ (by omega)).1
  rintro rfl
  exact lt_irrefl _ hj

end CRec

namespace HilbertMB

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw QCoh CoherentTower HamNoise

namespace StabKit

open SteaneKit

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  {g : Fin k → ALetter κ R} {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) {σ : Fin k → ℕ}

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The decoded law after `n` steps of an adaptive word under Hamiltonian noise** (Gottesman,
Theorem 15.5 with Definitions 10.1 and 15.2 and Section 15.8.3). Under the hypotheses of
`StabKit.sum_abs_step_adapt` on the simulation and the Hamiltonian model, for every step, with the
times `c i` that separate the simulation of the program before the step `i` from the rest, the law
of the outcomes of the consumer before the step `n`, decoded from the records of the simulation, is
within `n (8 e + 3 e ^ 2)` of the weights of the branches of the consumer before `n`,
`e = StabKit.adaptErr`. The hypotheses of `StabKit.sum_abs_step_adapt` on the consumer hold for
every adaptive word in time steps. -/
theorem sum_abs_consBorn_le (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hσ : AWSched g σ) (r L : ℕ) (j₀ : Lam S.numLogical L) {η : ℝ} {m : ℕ} {q ω : ℝ}
    (hq0 : 0 ≤ q) (hω0 : 0 ≤ ω)
    (hρ : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2)) →
        E), IsLocallyBounded Wt (fun _ => (m : ℝ) * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF (towK hk t True) (towInj S.numLogical True) t
          (L + 1) (adaptStretch g rd σ r L j₀) Φ = Ω, Wt Φ) fun j =>
            if towInj S.numLogical True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh j) = true
            then ω else q)
    {τ₀ : Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2) → ℕ}
    (hτ₀ : (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.prog.IsSched id τ₀)
    (c : ℕ → ℕ) (hc1 : ∀ i, 1 ≤ c i)
    (hcut : ∀ i x, x.val < cutSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
      (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) ↔ τ₀ x < c i)
    {π : Equiv.Perm (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2))}
    (hπ : Monotone (τ₀ ∘ π))
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {nH : ℕ}
    {b : ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relist π).Rec}
    {M : HamModel (kitData ((levSeq (towK hk t True) (L + 1)
      (adaptStretch g rd σ r L j₀)).circ.relist π) b) H nH}
    (hM : M.IsStepwise) (htime : ∀ j, M.time j = τ₀ (π j))
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ j, NonMarkovianModel.locCount M.cloc M.steps (some j) ≤ m)
    {h₀ : StateSp ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).B →
      TowLb S.numLogical 0) H}
    (h1 : ‖h₀‖ = 1) (n : ℕ) :
    ∑ r', |outDistQ (fun p => adaptCls g rd σ r L j₀ n
          (decRSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
            ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relistRec π
              p.1)))
          (M.evolution (blankI b H h₀)) r' -
        consBorn (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) n r'| ≤
      n * (8 * adaptErr g rd σ r L j₀ q ω + 3 * adaptErr g rd σ r L j₀ q ω ^ 2) := by
  have hfresh := freshPrep_accirc g rd
  have hprep := prep_accirc g rd
  have hP := plain_awCirc g rd r
  have hused : ∀ x ∈ (accirc g rd).C.prog, ∀ q, x.2 = .meas q →
      q ∈ usedX (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r)
        (awLabTime g rd σ r (.inr x.1)) := fun x hx q hq => by
    obtain ⟨y, hy, hlt, hqy⟩ := used_accirc rd (σ := σ) (245 * r) x hx q hq
    exact mem_usedX.2 ⟨y, hy, hlt, hqy⟩
  have key := sum_abs_chain_le (R := fun _ => (accirc g rd).C.L → Bool)
    (fun i => adaptTr g rd σ r i)
    (fun i r' => outDistQ (fun p => adaptCls g rd σ r L j₀ i
      (decRSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
        ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relistRec π p.1)))
      (M.evolution (blankI b H h₀)) r')
    (fun i => consBorn (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) i)
    (fun i r' => adaptW g rd σ r i (adaptTr g rd σ r i r') r')
    (fun i r' => adaptW_nonneg rd r i _ r') (fun i v => ?_) (fun i r' => ?_)
    (fun _ => 8 * adaptErr g rd σ r L j₀ q ω + 3 * adaptErr g rd σ r L j₀ q ω ^ 2)
    (fun i => sum_abs_step_adapt rd hk hd hσ r L j₀ i hP (fun r' h l => fin_accirc rd r i r' h l)
      hfresh hprep hused hq0 hω0 hρ hτ₀
      (hc1 i) (hcut i) hπ hM htime hη hm h1) (fun r' => ?_) n
  · rwa [sum_const, card_range, nsmul_eq_mul] at key
  · calc ∑ r' with adaptTr g rd σ r i r' = v, adaptW g rd σ r i (adaptTr g rd σ r i r') r'
        = ∑ r' with adaptTr g rd σ r i r' = v, adaptW g rd σ r i v r' :=
          sum_congr rfl fun r' hr' => by rw [(mem_filter.1 hr').2]
      _ ≤ ∑ r', adaptW g rd σ r i v r' :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r' _ _ =>
            adaptW_nonneg rd r i v r'
      _ ≤ 1 := sum_adaptW_le rd r i v
  · exact consBorn_succ (plain_accirc g rd) (sched_accirc rd hσ (245 * r))
      (ph_accirc rd hσ (245 * r) i) hfresh hprep
      (fun x hx hxi q hq => hxi ▸ hused x hx q hq) r'
  · have hc0 : ∀ o, adaptCls g rd σ r L j₀ 0 o = fun _ => false := fun o => funext fun l => by
      simp [adaptCls, consV]
    simp only [hc0, outDistQ_const, consBorn_zero]
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hM.isRegular.evolution_mem_unitary,
      LinearIsometry.norm_map, h1, one_pow]
    by_cases hr : r' = fun _ => false
    · simp [hr]
    · simp only [hr, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun e => hr e.symm

omit [Nonempty κ] in
/-- **The decoded readout of an adaptive word under Hamiltonian noise after the last step**
(Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2 and Section 15.8.3). Let the program of an
adaptive word whose measurements write different record slots, with its intermediate measurements
and classical feed-forward, be simulated by `L + 1` levels of a stabilizer code as in
`StabKit.sum_abs_consBorn_le`, and let every location of the consumer come before the step `T`.
Then the readout of the outcomes of the consumer, decoded from the records of the simulation, is
within `T (8 e + 3 e ^ 2)` of the outcome law of the word in `ℓ¹`, `e = StabKit.adaptErr`. -/
theorem sum_abs_awLaw_le (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hσ : AWSched g σ) (hg : SlotsInj g) (r L : ℕ) (j₀ : Lam S.numLogical L) {η : ℝ} {m : ℕ}
    {q ω : ℝ} (hq0 : 0 ≤ q) (hω0 : 0 ≤ ω)
    (hρ : ∀ (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2)) →
        E), IsLocallyBounded Wt (fun _ => (m : ℝ) * η) →
        IsLocallyBounded (fun Ω => ∑ Φ with badSeqF (towK hk t True) (towInj S.numLogical True) t
          (L + 1) (adaptStretch g rd σ r L j₀) Φ = Ω, Wt Φ) fun j =>
            if towInj S.numLogical True (L + 1) ((adaptStretch g rd σ r L j₀).circ.prog.sh j) = true
            then ω else q)
    {τ₀ : Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2) → ℕ}
    (hτ₀ : (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.prog.IsSched id τ₀)
    (c : ℕ → ℕ) (hc1 : ∀ i, 1 ≤ c i)
    (hcut : ∀ i x, x.val < cutSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
      (adaptCut g rd σ r L j₀ (2 * (2 * i + 2))) ↔ τ₀ x < c i)
    {π : Equiv.Perm (Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2))}
    (hπ : Monotone (τ₀ ∘ π))
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {nH : ℕ}
    {b : ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relist π).Rec}
    {M : HamModel (kitData ((levSeq (towK hk t True) (L + 1)
      (adaptStretch g rd σ r L j₀)).circ.relist π) b) H nH}
    (hM : M.IsStepwise) (htime : ∀ j, M.time j = τ₀ (π j))
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ j, NonMarkovianModel.locCount M.cloc M.steps (some j) ≤ m)
    {h₀ : StateSp ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).B →
      TowLb S.numLogical 0) H}
    (h1 : ‖h₀‖ = 1) {T : ℕ} (hT : ∀ l, awLabTime g rd σ r (.inr l) < T) :
    ∑ x, |outDistQ (fun p => (accirc g rd).C.readout (adaptCls g rd σ r L j₀ T
          (decRSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)
            ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.relistRec π
              p.1))))
          (M.evolution (blankI b H h₀)) x - awLaw g rd x| ≤
      T * (8 * adaptErr g rd σ r L j₀ q ω + 3 * adaptErr g rd σ r L j₀ q ω ^ 2) := by
  have hlaw : ∀ x, awLaw g rd x = ∑ r', if (accirc g rd).C.readout r' = x then
      consBorn (accirc g rd) (amag g rd) (Fac.depth r) (awLabTime g rd σ r) T r' else 0 := by
    intro x
    have e : (accirc g rd).adaptLaw (embed (CDist.tQ (sh g)) sigmaT) =
        (accirc g rd).adaptLaw (vecMulVec (phiT (amag g rd).ι) (star (phiT (amag g rd).ι))) :=
      congrArg _ (embed_sigmaT (amag g rd).inj)
    rw [← adaptLaw_accirc g hg rd, e]
    exact (sum_readout_consBorn (plain_accirc g rd) hT (freshPrep_accirc g rd) (prep_accirc g rd)
      x).symm
  simp only [QFF.outDistQ_comp _ (accirc g rd).C.readout, hlaw]
  exact (sum_abs_fiber_sub_le _ _ _).trans (sum_abs_consBorn_le rd hk hd hσ r L j₀ hq0 hω0 hρ hτ₀
    c hc1 hcut hπ hM htime hη hm h1 T)

end Programs

end StabKit

end HilbertMB
