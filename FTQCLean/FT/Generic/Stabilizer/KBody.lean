/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.KBodyContinuumLimit
import FTQCLean.FT.Generic.Stabilizer.Collective

/-!
# End-to-end continuous-time `k`-body Hamiltonian fault-tolerant threshold theorems

This file connects the continuous-time `k`-body continuum limit and qubit-level eq. (4)
combinatorics of `FTQCLean/FT/Hamiltonian/NonMarkovian/KBodyContinuumLimit.lean` to the full
Hamiltonian fault-tolerance framework (`HamNoise.HamModel`, `HilbertMB.Kit`, `HilbertMB.StabKit`).

For every stabilizer code `S` with at least one logical qubit (`0 < S.numLogical`) and distance
`d ≥ 2 t + 1` (`t ≥ 1`), every finite universal gate set, every circuit, every target accuracy
`ε > 0`, every infinite-dimensional bath Hilbert space `H`, every time-integrable `k`-body
system–bath Hamiltonian, and every mixed initial state of system and bath, we prove:

* `HamNoise.HamModel.sum_locsAt_card_le`: per-size derivation of the per-location strength bound
  `≤ N * Λ i` from the per-qubit strength bound `≤ Λ i` (`#(I.supp l) ≤ N`).
* `HamNoise.HamModel.IsStepwise.isLocallyBounded_kbody_collectiveW` and
  `HamNoise.HamModel.IsStepwise.isCutFamily_kbody_collectiveW`: the continuous-time `k`-body
  fault-path operators form a coherent family with rate `q`.
* `HilbertMB.Kit.KSpec.KBodyClose` and `HilbertMB.Kit.KSpec.KBodyOrderedClose`: closeness of the
  circuit outcome distribution for arbitrary time-integrable `k`-body couplings (both in unordered
  subset form and directly in Preskill's ordered-tuple Hamiltonian form
  `H_SB = ∑_{k=1}^{Kmax} (1 / k!) ∑_{i₁…i_k} H^{(k)}_{i₁…i_k}` with Preskill's literal eq. (4)),
  plus arbitrary unbounded bath dynamics (`KBodyClose.statDist_bathEvolutionWith_le`).
* `HilbertMB.StabKit.threshold_preskill_prep_gateSet`: **Preskill's Theorem 1**
  (`preskillEps 2 α f Kmax ≤ towThreshold S t`) end-to-end in continuous time.
* `HilbertMB.StabKit.threshold_kbody_prep_gateSet`: **Strengthening (a)** (`η̃^{(k)}₁ ≤ α^k`,
  `4 α ≤ towThreshold S t`, uniformly in `Kmax`) end-to-end in continuous time.
* `HilbertMB.StabKit.threshold_kbody_factorial_prep_gateSet`: **Strengthening (b)**
  (`η̃^{(k)}₁ ≤ k! α^k`, `8 α ≤ towThreshold S t`, uniformly in `Kmax`, Preskill Corollary 2 at
  `p = 0`) end-to-end in continuous time.

Sources:
* J. Preskill, *Sufficient condition on noise correlations for scalable quantum computing*,
  Quantum Inf. Comput. 13, 181–194 (2013), `arXiv:1207.6131`, Theorem 1, Corollaries 1–2,
  eqs. (4)–(7), (18)–(21);
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
  Definition 15.2, Theorem 15.5, Sections 13.3–13.5, 15.1.1, 15.8.3, and 15.8.5.
-/

open Finset Matrix Kronecker MeasureTheory

/-! ### Part 1: Per-size `HamModel` bounds and coherent families -/

namespace HamNoise.HamModel

open HilbertMB HilbertMB.Kit QHam QCoh CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion KBodyThreshold

section HamModelKBody

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r r' : ℕ} {M : HamModel I H r}
  {V : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H} {S : ℕ → Fin (r' + 1) → Finset I.Sys}
  {η : ℕ → Fin (r' + 1) → ℝ} {c : ℕ}

/-- **Per-size strength at a location**: if every location acts on at most `N` systems and the
`k`-system terms acting on any single system in one time step have total strength at most `Λ`, then
the `k`-system terms acting at any single location have total strength at most `N * Λ`. -/
theorem sum_locsAt_card_le [DecidableEq I.Sys] (hη : ∀ j < M.steps, ∀ a, 0 ≤ η j a) {N : ℕ}
    (hN : ∀ l, #(I.supp l) ≤ N) {k : ℕ} {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j < M.steps, ∀ x, ∑ a with x ∈ S j a ∧ #(S j a) = k, η j a ≤ Λ) (l : I.Loc) :
    ∑ p ∈ range M.steps ×ˢ univ with l ∈ M.locsAt p.1 (S p.1 p.2) ∧ #(S p.1 p.2) = k,
      η p.1 p.2 ≤ N * Λ := by
  have hl := M.time_lt l
  calc ∑ p ∈ range M.steps ×ˢ univ with l ∈ M.locsAt p.1 (S p.1 p.2) ∧ #(S p.1 p.2) = k,
        η p.1 p.2
      = ∑ j ∈ range M.steps,
          ∑ a, if l ∈ M.locsAt j (S j a) ∧ #(S j a) = k then η j a else 0 := by
        rw [sum_filter, sum_product]
    _ = ∑ a, if l ∈ M.locsAt (M.time l) (S (M.time l) a) ∧ #(S (M.time l) a) = k then
          η (M.time l) a else 0 := by
        refine sum_eq_single _ (fun j _ hj => sum_eq_zero fun a _ => ?_) fun h =>
          absurd (mem_range.2 hl) h
        exact ite_eq_right fun h => absurd (mem_locsAt.1 h.1).1.symm hj
    _ ≤ ∑ a, ∑ x ∈ I.supp l,
          if x ∈ S (M.time l) a ∧ #(S (M.time l) a) = k then η (M.time l) a else 0 := by
        refine sum_le_sum fun a _ => ?_
        have h0 : ∀ x ∈ I.supp l,
            0 ≤ if x ∈ S (M.time l) a ∧ #(S (M.time l) a) = k then η (M.time l) a else 0 :=
          fun x _ => by split_ifs <;> [exact hη _ hl a; exact le_rfl]
        split_ifs with h
        · obtain ⟨x, hx, hx'⟩ := (mem_locsAt.1 h.1).2
          have h1 := single_le_sum h0 hx'
          rwa [ite_eq_left ⟨hx, h.2⟩] at h1
        · exact sum_nonneg h0
    _ = ∑ x ∈ I.supp l, ∑ a with x ∈ S (M.time l) a ∧ #(S (M.time l) a) = k, η (M.time l) a := by
        rw [sum_comm]
        simp only [sum_filter]
    _ ≤ ∑ _x ∈ I.supp l, Λ := sum_le_sum fun x _ => hΛ _ hl x
    _ ≤ N * Λ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN l)) hΛ0

/-- **Preskill's literal ordered `k`-body Hamiltonian**
`H_SB(s) = ∑_{k=1}^{Kmax} (1 / k!) ∑_{i₁…i_k} H^{(k)}_{i₁…i_k}(s)` (arXiv:1207.6131, §2). -/
noncomputable def kbodyOrderedHam [Fintype I.Sys] [DecidableEq I.Sys] (Kmax : ℕ)
    (Hsub : Finset I.Sys → ℝ → CoherentTower.Op I.X H) (s : ℝ) : CoherentTower.Op I.X H :=
  ∑ i ∈ range Kmax, ((i + 1).factorial : ℂ)⁻¹ •
    ∑ t : Fin (i + 1) ↪ I.Sys, Hsub (univ.image ⇑t) s

omit [CompleteSpace H] in
/-- Preskill's ordered Hamiltonian equals the sum over unordered nonempty subsets of size at most
`Kmax`. -/
theorem kbodyOrderedHam_eq_sum_subsets [Fintype I.Sys] [DecidableEq I.Sys] (Kmax : ℕ)
    (Hsub : Finset I.Sys → ℝ → CoherentTower.Op I.X H) (s : ℝ) :
    kbodyOrderedHam Kmax Hsub s =
      ∑ S : Finset I.Sys with 1 ≤ #S ∧ #S ≤ Kmax, Hsub S s := by
  classical
  unfold kbodyOrderedHam
  have hterm : ∀ i ∈ range Kmax,
      ((i + 1).factorial : ℂ)⁻¹ • ∑ t : Fin (i + 1) ↪ I.Sys, Hsub (univ.image ⇑t) s =
        ∑ S : Finset I.Sys with #S = i + 1, Hsub S s := fun i _ =>
    KBodyThreshold.sum_ordered_eq_sum_subsets (i + 1) (fun S => Hsub S s)
  rw [sum_congr rfl hterm]
  have hmaps : ∀ S ∈ univ.filter (fun S : Finset I.Sys => 1 ≤ #S ∧ #S ≤ Kmax),
      #S - 1 ∈ range Kmax := fun S hS => by
    have := (mem_filter.1 hS).2
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i hi => sum_congr ?_ fun _ _ => rfl
  ext S
  have hi' := mem_range.1 hi
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- Evolution under Preskill's ordered `k`-body Hamiltonian. -/
noncomputable def evolutionKBodyOrdered [Fintype I.Sys] [DecidableEq I.Sys] (M : HamModel I H r)
    (Kmax : ℕ) (Hsub : Finset I.Sys → ℝ → CoherentTower.Op I.X H) : CoherentTower.Op I.X H :=
  dysonExp (fun s => M.HS s + matB 1 (M.HB s) + kbodyOrderedHam Kmax Hsub s) M.steps

namespace IsStepwise

/-- **Continuous-time `k`-body local boundedness for `HamModel.collectiveW`**: if every term acts
on at most `Kmax` systems, every location acts on at most `N` systems, per-qubit per-size sums obey
`≤ η_k i / i!`, and `∑_{i < Kmax} (N * η_k i / i!) * q⁻¹ ^ (i + 1) ≤ 1` (`0 < q ≤ 1`), then the
fault-path operators with a unitary insertion `U` are locally bounded with rate `q`. -/
theorem isLocallyBounded_kbody_collectiveW [DecidableEq I.Sys] (hM : M.IsStepwise) (hI : I.IsLocal)
    (hV : M.IsCollective V S η) (hVc : ∀ a, IsStepwiseContinuous (V a) M.steps)
    (hc : c ≤ M.steps) {Kmax : ℕ} (hK : ∀ j < M.steps, ∀ a, #(S j a) ≤ Kmax)
    {N : ℕ} (hN : ∀ l, #(I.supp l) ≤ N) {η_k : ℕ → ℝ} (hη0 : ∀ i < Kmax, 0 ≤ η_k i)
    (hη_k : ∀ j < M.steps, ∀ i < Kmax, ∀ x,
      ∑ a with x ∈ S j a ∧ #(S j a) = i + 1, η j a ≤ η_k i / i.factorial)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hsum : ∑ i ∈ range Kmax, (N : ℝ) * η_k i / i.factorial * q⁻¹ ^ (i + 1) ≤ 1)
    {U : CoherentTower.Op I.X H} (hU : U ∈ unitary (CoherentTower.Op I.X H)) :
    IsLocallyBounded (fun Φ => M.collectiveW V S c Φ U) fun _ => q := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · intro T
    rw [Subsingleton.elim (∑ Φ with T ⊆ Φ, M.collectiveW V S c Φ U) 0, norm_zero]
    exact prod_nonneg fun _ _ => hq0.le
  rcases Nat.eq_zero_or_pos Kmax with rfl | hKpos
  · -- When `Kmax = 0`, every `S j a = ∅`, so `M.locsAt j (S j a) = ∅`.
    have hempty : ∀ j < M.steps, ∀ a, M.locsAt j (S j a) = ∅ := fun j hj a => by
      have h0 : S j a = ∅ := card_eq_zero.1 (Nat.eq_zero_of_le_zero (hK j hj a))
      ext l; simp [mem_locsAt, h0]
    refine NonMarkovianLimit.isLocallyBounded_kbody_collectiveW_of_le_one (Kmax := 1)
      (κ := fun _ _ => 1) (m := (N : ℝ)) (η := fun _ => 0) M.one_le_steps hc M.HS_isSelfAdjoint
      (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) hV.isSelfAdjoint
      hM.HS_stepwise hM.matB_HB_stepwise hVc hV.norm_le
      (fun _ _ _ => ⟨le_rfl, le_rfl⟩)
      (fun j hj a => by rw [hempty j hj a]; simp)
      (fun l i _ => ?_) hq0 hq1 (by simp) hU
    have hz : ∑ p ∈ range M.steps ×ˢ univ with l ∈ M.locsAt p.1 (S p.1 p.2) ∧ (1 : ℕ) = i + 1,
        η p.1 p.2 = 0 := sum_eq_zero fun p hp => by
      have h1 := mem_filter.1 hp
      have hp1 : p.1 < M.steps := mem_range.1 (mem_product.1 h1.1).1
      rw [hempty p.1 hp1 p.2] at h1
      exact absurd h1.2.1 (notMem_empty l)
    rw [hz]; simp
  · -- General case `Kmax ≥ 1`: assign `κ j a = max 1 #(S j a)`.
    let κ : ℕ → Fin (r' + 1) → ℕ := fun j a => max 1 #(S j a)
    refine NonMarkovianLimit.isLocallyBounded_kbody_collectiveW_of_le_one (Kmax := Kmax)
      (κ := κ) (m := (N : ℝ)) (η := η_k) M.one_le_steps hc M.HS_isSelfAdjoint
      (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) hV.isSelfAdjoint
      hM.HS_stepwise hM.matB_HB_stepwise hVc hV.norm_le
      (fun j hj a => ⟨le_max_left _ _, max_le hKpos (hK j hj a)⟩)
      (fun j hj a => (card_locsAt_le hI j _).trans (le_max_right _ _))
      (fun l i hi => ?_) hq0 hq1 hsum hU
    have heq : (range M.steps ×ˢ univ).filter
        (fun p : ℕ × Fin (r' + 1) => l ∈ M.locsAt p.1 (S p.1 p.2) ∧ κ p.1 p.2 = i + 1) =
        (range M.steps ×ˢ univ).filter
          (fun p : ℕ × Fin (r' + 1) => l ∈ M.locsAt p.1 (S p.1 p.2) ∧ #(S p.1 p.2) = i + 1) := by
      ext p
      simp only [mem_filter, and_congr_right_iff, κ]
      intro _ hl
      obtain ⟨x, hx, _⟩ := (mem_locsAt.1 hl).2
      have hpos : 1 ≤ #(S p.1 p.2) := card_pos.2 ⟨x, hx⟩
      rw [max_eq_right hpos]
    rw [heq]
    have hΛ0 : 0 ≤ η_k i / i.factorial := div_nonneg (hη0 i hi) (by positivity)
    calc ∑ p ∈ range M.steps ×ˢ univ with
            l ∈ M.locsAt p.1 (S p.1 p.2) ∧ #(S p.1 p.2) = i + 1, η p.1 p.2
        ≤ (N : ℝ) * (η_k i / i.factorial) :=
          sum_locsAt_card_le (fun j hj a => hV.nonneg hj a) hN hΛ0
            (fun j hj x => hη_k j hj i hi x) l
      _ = (N : ℝ) * η_k i / i.factorial := by ring

end IsStepwise

end HamModelKBody

section CutFamily

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B Mm Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r r' : ℕ} {b : C.Rec}
  {M : HamModel (kitData C b) H r}
  {V : Fin (r' + 1) → ℝ → CoherentTower.Op (kitData C b).X H} {S : ℕ → Fin (r' + 1) → Finset B}
  {η : ℕ → Fin (r' + 1) → ℝ} {c k : ℕ}

/-- **The `k`-body fault-path operators form a coherent family with rate `q`** for any circuit `C`.
-/
theorem IsStepwise.isCutFamily_kbody_collectiveW (hM : M.IsStepwise) (hV : M.IsCollective V S η)
    (hVc : ∀ a, IsStepwiseContinuous (V a) M.steps)
    (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) (hcs : c ≤ M.steps) (hk : k ≤ n + 2)
    {Kmax : ℕ} (hK : ∀ j < M.steps, ∀ a, #(S j a) ≤ Kmax)
    {N : ℕ} (hN : ∀ i, #(C.blk i) ≤ N) {η_k : ℕ → ℝ} (hη0 : ∀ i < Kmax, 0 ≤ η_k i)
    (hη_k : ∀ j < M.steps, ∀ i < Kmax, ∀ x,
      ∑ a with x ∈ S j a ∧ #(S j a) = i + 1, η j a ≤ η_k i / i.factorial)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hsum : ∑ i ∈ range Kmax, (N : ℝ) * η_k i / i.factorial * q⁻¹ ^ (i + 1) ≤ 1) :
    C.IsCutFamily k (fun Φ => onSystems b (M.collectiveW V S c Φ)) q := by
  refine isCutFamily_onSystems (fun U Φ Ψ => ?_)
    (fun U hU => hM.isLocallyBounded_kbody_collectiveW (isLocal_kitData C b) hV hVc hcs hK hN hη0
      hη_k hq0 hq1 hsum hU) fun U hU => hM.sum_collectiveW_mem_unitary hV hVc hcs hU
  unfold collectiveW NonMarkovianLimit.collectiveW
  rw [LinearMap.sum_apply, _root_.sum_apply]
  refine Submodule.sum_mem _ fun F hF => hM.cutW_mem_tensSp_cutSpan_of_mem hc hcs hk hVc
    (fun j hj a ha s hs => ?_) U Ψ
  refine tensAlg_mono (M.badAlg_mono ?_ _) (hV.mem j hj a s hs)
  rw [← (mem_filter.1 hF).2]
  exact subset_biUnion_of_mem id ha

end CutFamily

end HamNoise.HamModel

/-! ### Part 2: `KBodyClose`, `KBodyOrderedClose`, and `CutClose.kbodyClose` -/

namespace HilbertMB.Kit

open HilbertStrip QHam QCoh CoherentTower NonMarkovianModel NonMarkovianLimit Compile HamNoise

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **Outcome closeness under arbitrary time-integrable `k`-body Hamiltonian noise**
(Preskill, arXiv:1207.6131, Theorem 1, eqs. (4)–(7), (18)–(21)): for every bath Hilbert space `H`,
every regular `HamModel`, every finite family of `k`-body coupling terms `V a` on `S j a`
(`#(S j a) ≤ Kmax`) whose per-qubit per-size strength sums obey `≤ η_k i / i!`, every time cut
separating the first `k` preparation locations, and every mixed initial state `ρ`, the outcome
distribution of the continuous-time evolution is within `ε` of `τ`. -/
def KSpec.KBodyClose (s : KSpec A Out) (k Kmax : ℕ) (η_k : ℕ → ℝ) (τ : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n n' : ℕ}
    (b : s.circ.Rec) (M : HamModel (kitData s.circ b) H n)
    (V : Fin (n' + 1) → ℝ → CoherentTower.Op (kitData s.circ b).X H)
    (S : ℕ → Fin (n' + 1) → Finset s.B) (η : ℕ → Fin (n' + 1) → ℝ),
    M.IsRegular → M.IsCollective V S η → (∀ j < M.steps, ∀ a, #(S j a) ≤ Kmax) →
    (∀ j < M.steps, ∀ i < Kmax, ∀ x,
      ∑ a with x ∈ S j a ∧ #(S j a) = i + 1, η j a ≤ η_k i / i.factorial) →
    (∀ i j, i.val < k → k ≤ j.val → M.time i < M.time j) →
    ∀ {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β),
      statDist (ρ.law fun h => outDistQ s.circ.readR (M.evolutionWith V (blankI b H h))) τ ≤ ε

/-- **Outcome closeness directly under Preskill's literal ordered `k`-body Hamiltonian**
`H_SB(s) = ∑_{k=1}^{Kmax} (1 / k!) ∑_{i₁…i_k} H^{(k)}_{i₁…i_k}(s)` with Preskill's literal
eq. (4) `∑_{t : Fin (i+1) ↪ s.B, t 0 = x} str j (univ.image t) ≤ η_k i`. -/
def KSpec.KBodyOrderedClose (s : KSpec A Out) (k Kmax : ℕ) (η_k : ℕ → ℝ) (τ : Out → ℝ)
    (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (b : s.circ.Rec) (M : HamModel (kitData s.circ b) H n)
    (Hsub : Finset s.B → ℝ → CoherentTower.Op (kitData s.circ b).X H)
    (str : ℕ → Finset s.B → ℝ),
    M.IsRegular →
    (∀ S, 1 ≤ #S → #S ≤ Kmax → ∀ s, IsSelfAdjoint (Hsub S s)) →
    (∀ S, 1 ≤ #S → #S ≤ Kmax → IntegrableOn (Hsub S) (Set.Icc 0 (M.steps : ℝ))) →
    (∀ j < M.steps, ∀ S, 1 ≤ #S → #S ≤ Kmax → ∀ x ∈ Set.Ico (0 : ℝ) 1,
      Hsub S (j + x) ∈ tensAlg H (M.badAlg (M.locsAt j S) (M.layer j))) →
    (∀ j < M.steps, ∀ S, 1 ≤ #S → #S ≤ Kmax → ∀ x ∈ Set.Ico (0 : ℝ) 1,
      ‖Hsub S (j + x)‖ ≤ str j S) →
    (∀ j < M.steps, ∀ i < Kmax, ∀ q₀ : s.B,
      ∑ t : Fin (i + 1) ↪ s.B with t 0 = q₀, str j (univ.image ⇑t) ≤ η_k i) →
    (∀ i j, i.val < k → k ≤ j.val → M.time i < M.time j) →
    ∀ {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β),
      statDist (ρ.law fun h =>
        outDistQ s.circ.readR (M.evolutionKBodyOrdered Kmax Hsub (blankI b H h))) τ ≤ ε

variable {s : KSpec A Out} {k Kmax : ℕ} {η_k : ℕ → ℝ} {ε : ℝ} {τ : Out → ℝ}

/-- **From coherent families (`CutClose`) to arbitrary time-integrable `k`-body Hamiltonians**:
whenever `∑_{i < Kmax} (N * η_k i / i!) * q⁻¹ ^ (i + 1) ≤ 1` (`0 < q ≤ 1`) and every circuit
location acts on at most `N` qubits, `CutClose k q τ ε` implies `KBodyClose k Kmax η_k τ ε`. -/
theorem ACircuit.CutClose.kbodyClose {q : ℝ} (h : s.circ.CutClose.{w} k q τ ε)
    (hk : k ≤ s.n + 2) {N : ℕ} (hN : ∀ i, #(s.circ.blk i) ≤ N)
    (hη0 : ∀ i < Kmax, 0 ≤ η_k i) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hsum : ∑ i ∈ range Kmax, (N : ℝ) * η_k i / i.factorial * q⁻¹ ^ (i + 1) ≤ 1) :
    s.KBodyClose.{w} k Kmax η_k τ ε := by
  intro H _ _ _ n n' b M V S η hM hV hK hη_k hT β ρ
  have hI : ∀ i, ∃ S : StarSubalgebra ℂ (Matrix ((kitData s.circ b).O i × (kitData s.circ b).Y i)
      ((kitData s.circ b).O i × (kitData s.circ b).Y i) ℂ),
      ∀ N, (kitData s.circ b).IsTerm i N ↔ N ∈ S :=
    fun i => ⟨⊤, fun N => iff_of_true trivial trivial⟩
  obtain ⟨M', hM', hlim⟩ := hM.exists_tendsto_dysonExp_of_isTerm hI
  have hcont : Continuous fun U : CoherentTower.Op (s.circ.Rec × (s.B → Lb)) H =>
      statDist (ρ.law fun h => outDistQ s.circ.readR
        ((U ∘L (blankI b H).toContinuousLinearMap) h)) τ :=
    (ρ.continuous_statDist_law s.circ.readR τ).comp (continuous_id.clm_comp continuous_const)
  refine le_of_tendsto' ((hcont.tendsto _).comp (hlim hV.integrable)) fun n₀ => ?_
  obtain ⟨hs, hst, ht, -, -⟩ := hM' n₀
  have hV' := hV.stepAverage hst ht n₀
  have hVc : ∀ a, IsStepwiseContinuous (stepAverage (V a) M.steps n₀) (M' n₀).steps := fun a => by
    rw [hst]
    exact isStepwiseContinuous_stepAverage (hV.integrable a) n₀
  obtain ⟨c, hc, hcT⟩ := exists_time_cut (time := (M' n₀).time) (k := k) (T := (M' n₀).steps)
    (fun i j hi hj => by
      rw [ht]
      exact hT i j hi hj) (M' n₀).time_lt
  refine ρ.statDist_law_le fun h₀ h2 => ?_
  have h3 := h _ _ _ (hs.isCutFamily_kbody_collectiveW hV' hVc hcT hc hk (by rwa [hst]) hN hη0
    (by rwa [hst]) hq0 hq1 hsum) h₀ h2
  rw [HamNoise.HamModel.sum_onSystems, one_kronecker_one, matB_one,
    hs.sum_collectiveW_one hVc hc, HamNoise.HamModel.evolutionWith, hst] at h3
  exact h3

/-- **`KBodyClose` directly implies `KBodyOrderedClose`** (discharging Preskill's ordered-to-
unordered reduction and literal eq. (4) with zero extra hypotheses). -/
theorem KSpec.KBodyClose.kbodyOrderedClose (h : s.KBodyClose.{w} k Kmax η_k τ ε)
    (hη0 : ∀ i < Kmax, 0 ≤ η_k i) : s.KBodyOrderedClose.{w} k Kmax η_k τ ε := by
  classical
  intro H _ _ _ n b M Hsub str hM hSA hInt hMem hNorm heq4 hT β ρ
  let Subsets : Finset (Finset s.B) := univ.filter fun S => 1 ≤ #S ∧ #S ≤ Kmax
  by_cases hne : Subsets.Nonempty
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hne).ne'
    let e : Fin (m + 1) ≃ Subsets := (Fintype.equivFinOfCardEq (by simp [hm])).symm
    let V : Fin (m + 1) → ℝ → CoherentTower.Op (kitData s.circ b).X H := fun a => Hsub (e a).val
    let S : ℕ → Fin (m + 1) → Finset s.B := fun _ a => (e a).val
    let η : ℕ → Fin (m + 1) → ℝ := fun j a => str j (e a).val
    have hSubProp : ∀ a : Fin (m + 1), 1 ≤ #(e a).val ∧ #(e a).val ≤ Kmax := fun a =>
      (mem_filter.1 (e a).property).2
    have hV : M.IsCollective V S η :=
      { isSelfAdjoint := fun a => hSA _ (hSubProp a).1 (hSubProp a).2
        integrable := fun a => hInt _ (hSubProp a).1 (hSubProp a).2
        mem := fun j hj a => hMem j hj _ (hSubProp a).1 (hSubProp a).2
        norm_le := fun j hj a => hNorm j hj _ (hSubProp a).1 (hSubProp a).2 }
    have hEqEvol : M.evolutionKBodyOrdered Kmax Hsub = M.evolutionWith V := by
      unfold HamModel.evolutionKBodyOrdered HamModel.evolutionWith
      congr 1
      funext s'
      congr 1
      rw [HamModel.kbodyOrderedHam_eq_sum_subsets]
      change ∑ T ∈ Subsets, Hsub T s' = ∑ a : Fin (m + 1), Hsub (e a).val s'
      rw [← sum_coe_sort Subsets (fun T => Hsub T s')]
      exact (Fintype.sum_equiv e (fun a => Hsub (e a).val s') (fun T => Hsub T.val s')
        (fun _ => rfl)).symm
    rw [hEqEvol]
    refine h H b M V S η hM hV (fun _ _ a => (hSubProp a).2) (fun j hj i hi q₀ => ?_) hT ρ
    have hsum_eq : ∑ a : Fin (m + 1) with q₀ ∈ (e a).val ∧ #(e a).val = i + 1, str j (e a).val =
        ∑ T : Finset s.B with q₀ ∈ T ∧ #T = i + 1, str j T := by
      have h1 : ∑ a : Fin (m + 1) with q₀ ∈ (e a).val ∧ #(e a).val = i + 1, str j (e a).val =
          ∑ T : Subsets with q₀ ∈ T.val ∧ #T.val = i + 1, str j T.val := by
        simp only [sum_filter]
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      rw [h1]
      have h2 : ∑ T : Subsets with q₀ ∈ T.val ∧ #T.val = i + 1, str j T.val =
          ∑ T ∈ Subsets with q₀ ∈ T ∧ #T = i + 1, str j T := by
        simp only [sum_filter]
        exact sum_coe_sort Subsets (fun T => if q₀ ∈ T ∧ #T = i + 1 then str j T else 0)
      rw [h2]
      refine sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [mem_filter, mem_univ, true_and, Subsets]
      constructor
      · rintro ⟨_, hq, hc⟩; exact ⟨hq, hc⟩
      · rintro ⟨hq, hc⟩; exact ⟨⟨by omega, by omega⟩, hq, hc⟩
    exact hsum_eq.le.trans (KBodyThreshold.sum_subset_norm_le_of_eq4 (heq4 j hj i hi q₀))
  · -- Empty `Subsets`: `kbodyOrderedHam = 0`.
    have hSubEmpty : Subsets = ∅ := not_nonempty_iff_eq_empty.1 hne
    let V : Fin 1 → ℝ → CoherentTower.Op (kitData s.circ b).X H := fun _ _ => 0
    let S : ℕ → Fin 1 → Finset s.B := fun _ _ => ∅
    let η : ℕ → Fin 1 → ℝ := fun _ _ => 0
    have hV : M.IsCollective V S η :=
      { isSelfAdjoint := fun _ _ => IsSelfAdjoint.zero _
        integrable := fun _ => integrableOn_zero
        mem := fun _ _ _ _ _ => zero_mem _
        norm_le := fun _ _ _ _ _ => by simp [V, η] }
    have hEqEvol : M.evolutionKBodyOrdered Kmax Hsub = M.evolutionWith V := by
      unfold HamModel.evolutionKBodyOrdered HamModel.evolutionWith
      congr 1; funext s'; congr 1
      rw [HamModel.kbodyOrderedHam_eq_sum_subsets]
      change ∑ T ∈ Subsets, Hsub T s' = ∑ a : Fin 1, V a s'
      rw [hSubEmpty]; simp [V]
    rw [hEqEvol]
    refine h H b M V S η hM hV (fun _ _ _ => by simp [S]) (fun _ _ i hi _ => ?_) hT ρ
    simp only [S, notMem_empty, false_and, filter_false, sum_empty]
    exact div_nonneg (hη0 i hi) (by positivity)

/-- **Arbitrary unbounded bath dynamics** for `k`-body noise: `KBodyClose` holds for any unitary
bath evolution `U s` when the coupling terms obey the `k`-body condition in the bath interaction
picture. -/
theorem KSpec.KBodyClose.statDist_bathEvolutionWith_le
    (h : s.KBodyClose.{w} k Kmax η_k τ ε) (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n n' : ℕ} (b : s.circ.Rec)
    (M : HamModel (kitData s.circ b) H n) {U : ℝ → H →L[ℂ] H}
    (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H)) (hM : (M.interactionPicture U).IsRegular)
    {V : Fin (n' + 1) → ℝ → CoherentTower.Op (kitData s.circ b).X H}
    {S : ℕ → Fin (n' + 1) → Finset s.B} {η : ℕ → Fin (n' + 1) → ℝ}
    (hV : (M.interactionPicture U).IsCollective
      (fun a s => matB 1 (star (U s)) * V a s * matB 1 (U s)) S η)
    (hK : ∀ j < M.steps, ∀ a, #(S j a) ≤ Kmax)
    (hη_k : ∀ j < M.steps, ∀ i < Kmax, ∀ x,
      ∑ a with x ∈ S j a ∧ #(S j a) = i + 1, η j a ≤ η_k i / i.factorial)
    (hT : ∀ i j, i.val < k → k ≤ j.val → M.time i < M.time j)
    {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β) :
    statDist (ρ.law fun h₀ => outDistQ s.circ.readR (M.bathEvolutionWith U V (blankI b H h₀))) τ ≤
      ε := by
  refine le_of_eq_of_le (congrArg (statDist · τ) (congrArg ρ.law (funext fun h₀ => ?_)))
    (h H b (M.interactionPicture U) _ S η hM hV hK hη_k hT ρ)
  rw [HamNoise.HamModel.bathEvolutionWith, mul_apply_eq_comp]
  exact outDistQ_matB_one _ (ContinuousLinearMap.norm_map_of_mem_unitary (hU _)) _

end HilbertMB.Kit

/-! ### Part 3: End-to-end stabilizer-code `k`-body threshold theorems -/

namespace HilbertMB.StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
  CoherentTower NonMarkovianModel Compile DistillTower CDist HamNoise KBodyThreshold

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- **General `k`-body continuous-time threshold theorem** for every stabilizer code `S` with
`0 < S.numLogical` and `S.DistGE (2 * t + 1)` (`t ≥ 1`): whenever
`∑_{i < Kmax} (2 * η_k i / i!) * (towThreshold S t)⁻¹ ^ (i + 1) ≤ 1`, every circuit over any finite
gate set can be simulated within `ε` under all time-integrable `k`-body system–bath Hamiltonians
with an arbitrary infinite-dimensional bath (both `KBodyClose` and `KBodyOrderedClose`). -/
theorem threshold_kbody_gen_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {Kmax : ℕ} {η_k : ℕ → ℝ} (hη0 : ∀ i < Kmax, 0 ≤ η_k i)
    (hsum : ∑ i ∈ range Kmax, 2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1) ≤ 1)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε ∧
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyOrderedClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε := by
  have hpos := towThreshold_pos hk t
  obtain ⟨gl, r, L₀, h⟩ := threshold_prep_gateSet.{w} hk hd ht hpos.le le_rfl U c hε
  refine ⟨gl, r, L₀, fun L hL V _ _ e he => ?_⟩
  have hkb := (h L hL V e he).kbodyClose (prepCut_le hk t gl r L e) (N := 2)
    (fun i => ((card_map _).trans (card_fin _)).trans_le (ar_le_two _))
    hη0 hpos (towThreshold_le_one hk t) (by exact_mod_cast hsum)
  exact ⟨hkb, hkb.kbodyOrderedClose hη0⟩

/-- **Preskill's Theorem 1 (arXiv:1207.6131) end-to-end in continuous time**: for any stabilizer
code `S` (`k ≥ 1`, `d ≥ 2 t + 1`, `t ≥ 1`), any `f_i ≥ 0`, `α > 0`, and `η_k i ≤ f_i α^{i+1}`,
if Preskill's bound satisfies `preskillEps 2 α f Kmax ≤ towThreshold S t`, then every circuit is
fault-tolerantly simulated within `ε` under all time-integrable `k`-body Hamiltonians (both
`KBodyClose` and `KBodyOrderedClose`). -/
theorem threshold_preskill_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {Kmax : ℕ} {α : ℝ} (hα : 0 < α) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    {η_k : ℕ → ℝ} (hη0 : ∀ i < Kmax, 0 ≤ η_k i) (hηf : ∀ i < Kmax, η_k i ≤ f i * α ^ (i + 1))
    (hle : preskillEps 2 α f Kmax ≤ towThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε ∧
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyOrderedClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε := by
  have hεp : 0 < preskillEps 2 α f Kmax := by
    unfold preskillEps
    have := Real.exp_pos (∑ i ∈ range Kmax, preskillG α f Kmax i / (2 * (i + 1).factorial))
    positivity
  have hinv : (towThreshold S t)⁻¹ ≤ (preskillEps 2 α f Kmax)⁻¹ :=
    inv_anti₀ hεp hle
  have hsum : ∑ i ∈ range Kmax, 2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1) ≤ 1 := by
    refine le_trans (sum_le_sum fun i hi => ?_)
      (preskill_sum_le (m := 2) (by norm_num) hα hf Kmax)
    have hi' := mem_range.1 hi
    have hpow : (towThreshold S t)⁻¹ ^ (i + 1) ≤
        (preskillEps 2 α f Kmax)⁻¹ + (preskillEps 2 α f Kmax)⁻¹ ^ (i + 1) :=
      (pow_le_pow_left₀ (inv_nonneg.2 (towThreshold_pos hk t).le) hinv _).trans
        (le_add_of_nonneg_left (inv_nonneg.2 hεp.le))
    have hcoef : 2 * η_k i / i.factorial ≤ 2 * (f i * α ^ (i + 1)) / i.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hηf i hi') (by norm_num))
        (by positivity)
    exact mul_le_mul hcoef hpow (pow_nonneg (inv_nonneg.2 (towThreshold_pos hk t).le) _)
      (by have := hf i; positivity)
  exact threshold_kbody_gen_prep_gateSet.{w} hk hd ht hη0 hsum U c hε

/-- **Strengthening (a) of Preskill's Corollary 1 end-to-end in continuous time**: for `f_k = 1`
(`η̃^{(k)}₁ ≤ α^k`) and `4 * α ≤ towThreshold S t`, uniformly in the maximal term size `Kmax`,
every circuit is fault-tolerantly simulated within `ε` under all time-integrable `k`-body
Hamiltonians (`KBodyClose` and `KBodyOrderedClose`). -/
theorem threshold_kbody_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {Kmax : ℕ} {α : ℝ} (hα : 0 < α) {η_k : ℕ → ℝ} (hη0 : ∀ i < Kmax, 0 ≤ η_k i)
    (hηα : ∀ i < Kmax, η_k i ≤ α ^ (i + 1)) (hle : 4 * α ≤ towThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε ∧
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyOrderedClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε := by
  have hinv : (towThreshold S t)⁻¹ ≤ (4 * α)⁻¹ := inv_anti₀ (by positivity) hle
  have hsum : ∑ i ∈ range Kmax, 2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1) ≤ 1 := by
    have hterm : ∀ i ∈ range Kmax,
        2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1) ≤ 2 * (1 / 4 : ℝ) ^ (i + 1) := by
      intro i hi
      have hi' := mem_range.1 hi
      have hfac : (1 : ℝ) ≤ i.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos i)
      have hx : (4 * α)⁻¹ ^ (i + 1) * α ^ (i + 1) = (1 / 4 : ℝ) ^ (i + 1) := by
        rw [← mul_pow]; congr 1; field_simp
      calc 2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1)
          ≤ 2 * η_k i * (4 * α)⁻¹ ^ (i + 1) :=
            mul_le_mul (div_le_self (mul_nonneg (by norm_num) (hη0 i hi')) hfac)
              (pow_le_pow_left₀ (inv_nonneg.2 (towThreshold_pos hk t).le) hinv _)
              (pow_nonneg (inv_nonneg.2 (towThreshold_pos hk t).le) _)
              (mul_nonneg (by norm_num) (hη0 i hi'))
        _ ≤ 2 * α ^ (i + 1) * (4 * α)⁻¹ ^ (i + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hηα i hi') (by norm_num))
              (pow_nonneg (by positivity) _)
        _ = 2 * (1 / 4 : ℝ) ^ (i + 1) := by rw [← hx]; ring
    calc _ ≤ ∑ i ∈ range Kmax, 2 * (1 / 4 : ℝ) ^ (i + 1) := sum_le_sum hterm
      _ = 2 * ∑ i ∈ range Kmax, (1 / 4 : ℝ) ^ (i + 1) := by rw [mul_sum]
      _ ≤ 2 * (2 * (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_pow_succ_le (by norm_num) (by norm_num) Kmax)
            (by norm_num)
      _ = 1 := by norm_num
  exact threshold_kbody_gen_prep_gateSet.{w} hk hd ht hη0 hsum U c hε

/-- **Strengthening (b) of Preskill's Corollary 2 (`p = 0`) end-to-end in continuous time**: for
`η̃^{(k)}₁ ≤ k! α^k` and `8 * α ≤ towThreshold S t`, uniformly in the maximal term size `Kmax`,
every circuit is fault-tolerantly simulated within `ε` under all time-integrable `k`-body
Hamiltonians (`KBodyClose` and `KBodyOrderedClose`). -/
theorem threshold_kbody_factorial_prep_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {Kmax : ℕ} {α : ℝ} (hα : 0 < α) {η_k : ℕ → ℝ} (hη0 : ∀ i < Kmax, 0 ≤ η_k i)
    (hηα : ∀ i < Kmax, η_k i ≤ (i + 1).factorial * α ^ (i + 1)) (hle : 8 * α ≤ towThreshold S t)
    {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)] [∀ g, DecidableEq (θ g)]
    [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ)
    (c : List (Σ g, θ g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (e : (magicSpec gl r).B ↪ V × Lam S.numLogical L), (magicSpec gl r).Alone e isInj →
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε ∧
        (levSeq (towK hk t True) (L + 1) (waitPlace (prepSpec gl r) e)).KBodyOrderedClose.{w}
          (prepCut hk t gl r L e) Kmax η_k (gateSetLaw U c) ε := by
  have hinv : (towThreshold S t)⁻¹ ≤ (8 * α)⁻¹ := inv_anti₀ (by positivity) hle
  have hsum : ∑ i ∈ range Kmax, 2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1) ≤ 1 := by
    have hterm : ∀ i ∈ range Kmax,
        2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1) ≤ 2 * (1 / 4 : ℝ) ^ (i + 1) := by
      intro i hi
      have hi' := mem_range.1 hi
      have hfac : (0 : ℝ) < i.factorial := by positivity
      have h2 : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := i + 1)).le
      have hx : (8 * α)⁻¹ ^ (i + 1) * α ^ (i + 1) =
          (1 / 4 : ℝ) ^ (i + 1) / 2 ^ (i + 1) := by
        rw [← mul_pow, ← div_pow]; congr 1; field_simp; ring
      calc 2 * η_k i / i.factorial * (towThreshold S t)⁻¹ ^ (i + 1)
          ≤ 2 * ((i + 1).factorial * α ^ (i + 1)) / i.factorial * (8 * α)⁻¹ ^ (i + 1) :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hηα i hi') (by norm_num)) hfac.le)
              (pow_le_pow_left₀ (inv_nonneg.2 (towThreshold_pos hk t).le) hinv _)
              (pow_nonneg (inv_nonneg.2 (towThreshold_pos hk t).le) _) (by positivity)
        _ = 2 * ((i : ℝ) + 1) * ((8 * α)⁻¹ ^ (i + 1) * α ^ (i + 1)) := by
            rw [Nat.factorial_succ]; push_cast; field_simp
        _ = 2 * (((i : ℝ) + 1) / 2 ^ (i + 1)) * (1 / 4 : ℝ) ^ (i + 1) := by rw [hx]; ring
        _ ≤ 2 * 1 * (1 / 4 : ℝ) ^ (i + 1) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
              (by positivity)
            rw [div_le_one (by positivity)]; exact h2
        _ = 2 * (1 / 4 : ℝ) ^ (i + 1) := by ring
    calc _ ≤ ∑ i ∈ range Kmax, 2 * (1 / 4 : ℝ) ^ (i + 1) := sum_le_sum hterm
      _ = 2 * ∑ i ∈ range Kmax, (1 / 4 : ℝ) ^ (i + 1) := by rw [mul_sum]
      _ ≤ 2 * (2 * (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_pow_succ_le (by norm_num) (by norm_num) Kmax)
            (by norm_num)
      _ = 1 := by norm_num
  exact threshold_kbody_gen_prep_gateSet.{w} hk hd ht hη0 hsum U c hε

end HilbertMB.StabKit
