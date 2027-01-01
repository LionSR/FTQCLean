/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamClose
import FTQCLean.FT.Hamiltonian.Model.Collective

/-!
# Environments that couple to several qubits at once, for circuits over any alphabet

Gottesman, Section 15.8.5. The fault-path operators of a coupling of several systems at once
(`HamNoise.HamModel.IsCollective`) are a coherent family of the circuit
(`Kit.ACircuit.IsCutFamily`). So a bound for all coherent families of the rate `q` holds for every
environment whose coupling terms act on at most `m` qubits, if the terms that act on one qubit in
one time step have a total strength at most `Λ`, where `N Λ ≤ q ^ m` and every location acts on at
most `N` qubits.

A case is an environment that couples pairs of qubits at any distance, with a strength that falls
off as the power `-α` of the distance, in an arrangement of the qubits in `D < α` dimensions
(Section 15.8.1). The total strength at a qubit does not depend on the number of qubits.

## Main definitions

* `Kit.KSpec.CollectiveClose`: the outcome distributions for all couplings of at most `m` qubits at
  once, from all initial states, are close to a distribution.
* `Kit.KSpec.PowerLawClose`: the same for couplings of pairs of qubits that decay with a power of
  the distance.
* `HamNoise.HamModel.bathEvolutionWith`: the evolution for any dynamics of the bath.

## Main statements

* `HamNoise.HamModel.IsStepwise.isCutFamily_collectiveW`: the fault-path operators are a coherent
  family.
* `Kit.ACircuit.CutClose.collectiveClose`: **from the coherent families to couplings of several
  qubits.**
* `Kit.KSpec.CollectiveClose.powerLawClose`: **to couplings that decay with the distance.**
* `Kit.KSpec.CollectiveClose.statDist_bathEvolutionWith_le`: the bound for any dynamics of the bath,
  whose Hamiltonian may be unbounded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2, Theorem 15.5, Sections 15.8.1, 15.8.3 and 15.8.5. The condition on the exponent is
that of D. Aharonov, A. Kitaev and J. Preskill, quant-ph/0510231.
-/

open Finset Matrix Kronecker

/-! ### The strength of couplings that decay with the distance -/

namespace PowerLawThreshold

variable {Q : Type*} [DecidableEq Q]

/-- **The strength of the coupling of two qubits by a power law**: `λ₀ d ^ (-α)` at the distance
`d`, and `λ₀` for the coupling of one qubit. -/
noncomputable def pairStr (lam₀ α : ℝ) (d : Q → Q → ℕ) (x y : Q) : ℝ :=
  if x = y then lam₀ else lam₀ * (d x y : ℝ) ^ (-α)

theorem pairStr_nonneg {lam₀ α : ℝ} (hlam₀ : 0 ≤ lam₀) (d : Q → Q → ℕ) (x y : Q) :
    0 ≤ pairStr lam₀ α d x y := by
  unfold pairStr
  split_ifs
  · exact hlam₀
  · positivity

/-- **The total strength of the couplings of one qubit** (Section 15.8.1): if at most `c r ^ (D -
1)` qubits lie at the distance `r` from any qubit, `D < α`, and every ordered pair of qubits has at
most one term, the terms that act on one qubit have the total strength at most `2 λ₀ (1 + c ∑ r ^ (D
- 1 - α))`. -/
theorem sum_pairStr_le [Fintype Q] {d : Q → Q → ℕ} (hd : ∀ x y, x ≠ y → 1 ≤ d x y)
    (hds : ∀ x y, d x y = d y x) {c lam₀ α D : ℝ} (hD : D < α) (hc : 0 ≤ c) (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ x (r : ℕ), 1 ≤ r → (#(univ.filter fun y => d x y = r) : ℝ) ≤ c * (r : ℝ) ^ (D - 1))
    {R : Type*} [Fintype R] {x y : R → Q} (hinj : Function.Injective fun a => (x a, y a)) (u : Q) :
    ∑ a with u ∈ ({x a, y a} : Finset Q), pairStr lam₀ α d (x a) (y a) ≤
      2 * powerLawSum lam₀ c α D := by
  classical
  have hs : ∀ u v, pairStr lam₀ α d u v = pairStr lam₀ α d v u := fun u v => by
    simp only [pairStr, hds u v, eq_comm]
  have hsum : ∀ u, ∑ v, pairStr lam₀ α d u v ≤ powerLawSum lam₀ c α D := fun u =>
    sum_str_le d hd hD hc hlam₀ hcount _ (fun u v h => (ite_eq_right h).le)
      (fun u => (ite_eq_left rfl).le) u
  have key : ∀ (p : R → Q × Q), Function.Injective p →
      ∑ a with (p a).1 = u, pairStr lam₀ α d (p a).1 (p a).2 ≤ powerLawSum lam₀ c α D := by
    intro p hp
    have hi : Set.InjOn (fun a => (p a).2) (univ.filter fun a => (p a).1 = u : Finset R) :=
      fun a ha b hb h => hp (Prod.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) h)
    calc ∑ a with (p a).1 = u, pairStr lam₀ α d (p a).1 (p a).2
        = ∑ a with (p a).1 = u, pairStr lam₀ α d u (p a).2 :=
          sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
      _ = ∑ v ∈ (univ.filter fun a => (p a).1 = u).image fun a => (p a).2,
            pairStr lam₀ α d u v := (sum_image hi).symm
      _ ≤ ∑ v, pairStr lam₀ α d u v :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => pairStr_nonneg hlam₀ d u v
      _ ≤ _ := hsum u
  have h1 := key (fun a => (x a, y a)) hinj
  have h2 := key (fun a => (y a, x a)) fun a b h => hinj (Prod.swap_injective h)
  simp only [hs (y _) (x _)] at h2
  have h0 : ∀ a, 0 ≤ pairStr lam₀ α d (x a) (y a) := fun a => pairStr_nonneg hlam₀ d _ _
  calc ∑ a with u ∈ ({x a, y a} : Finset Q), pairStr lam₀ α d (x a) (y a)
      ≤ ∑ a ∈ (univ.filter fun a => x a = u) ∪ univ.filter fun a => y a = u,
          pairStr lam₀ α d (x a) (y a) :=
        sum_le_sum_of_subset_of_nonneg (fun a ha => by
          have h := (mem_filter.1 ha).2
          rw [mem_insert, mem_singleton] at h
          simpa [eq_comm] using h) fun a _ _ => h0 a
    _ ≤ ∑ a with x a = u, pairStr lam₀ α d (x a) (y a) +
          ∑ a with y a = u, pairStr lam₀ α d (x a) (y a) := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun a _ => h0 a)
    _ ≤ 2 * powerLawSum lam₀ c α D := by linarith

end PowerLawThreshold

/-! ### The coherent family of a coupling of several systems -/

namespace HamNoise.HamModel

open HilbertMB HilbertMB.Kit QHam QCoh CoherentTower NonMarkovianModel NonMarkovianLimit

section Bath

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r r' : ℕ}

/-- **The evolution of computer and bath with the coupling terms `V`** when the bath evolves by
itself by the operators `U s`: the evolution in the interaction picture of the bath, followed by the
evolution of the bath. -/
noncomputable def bathEvolutionWith (M : HamModel I H r) (U : ℝ → H →L[ℂ] H)
    (V : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H) : CoherentTower.Op I.X H :=
  matB 1 (U M.steps) * (M.interactionPicture U).evolutionWith
    fun a s => matB 1 (star (U s)) * V a s * matB 1 (U s)

theorem bathEvolutionWith_hSB (M : HamModel I H r) (U : ℝ → H →L[ℂ] H) :
    M.bathEvolutionWith U M.hSB = M.bathEvolution U := rfl

end Bath

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B Mm Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r r' : ℕ} {b : C.Rec}
  {M : HamModel (kitData C b) H r}
  {V : Fin (r' + 1) → ℝ → CoherentTower.Op (kitData C b).X H} {S : ℕ → Fin (r' + 1) → Finset B}
  {η : ℕ → Fin (r' + 1) → ℝ} {c k : ℕ}

/-- **The fault paths of a coupling of several systems at once** (Section 15.8.5): with a time step
`c` that separates the first `k` locations from the others, the fault-path operators with an
operator before the location `k` are a coherent family with the rate `q`, if every term acts on at
most `m` systems, every location on at most `N`, and the terms that act on one system in one time
step have the total strength at most `Λ`, where `N Λ ≤ q ^ m`. -/
theorem IsStepwise.isCutFamily_collectiveW (hM : M.IsStepwise) (hV : M.IsCollective V S η)
    (hVc : ∀ a, IsStepwiseContinuous (V a) M.steps)
    (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) (hcs : c ≤ M.steps) (hk : k ≤ n + 2)
    {m : ℕ} (hm0 : 0 < m) (hm : ∀ j < M.steps, ∀ a, #(S j a) ≤ m) {N : ℕ}
    (hN : ∀ i, #(C.blk i) ≤ N) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ j < M.steps, ∀ x, ∑ a with x ∈ S j a, η j a ≤ Λ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : N * Λ ≤ q ^ m) :
    C.IsCutFamily k (fun Φ => onSystems b (M.collectiveW V S c Φ)) q := by
  refine isCutFamily_onSystems (fun U Φ Ψ => ?_)
    (fun U hU => hM.isLocallyBounded_collectiveW (isLocal_kitData C b) hV hVc hcs hm0 hm hN hΛ0 hΛ
      hq0 hq1 hq hU) fun U hU => hM.sum_collectiveW_mem_unitary hV hVc hcs hU
  unfold collectiveW NonMarkovianLimit.collectiveW
  rw [LinearMap.sum_apply, _root_.sum_apply]
  refine Submodule.sum_mem _ fun F hF => hM.cutW_mem_tensSp_cutSpan_of_mem hc hcs hk hVc
    (fun j hj a ha s hs => ?_) U Ψ
  refine tensAlg_mono (M.badAlg_mono ?_ _) (hV.mem j hj a s hs)
  rw [← (mem_filter.1 hF).2]
  exact subset_biUnion_of_mem id ha

end HamNoise.HamModel

/-! ### The outcome distributions -/

namespace HilbertMB.Kit

open HilbertStrip QHam QCoh CoherentTower NonMarkovianModel NonMarkovianLimit Compile HamNoise

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The outcome distributions of a circuit for environments that couple to at most `m` qubits at
once are within `ε` of `τ`** (Section 15.8.5): for every Hamiltonian model on the data of the
circuit with terms integrable in time and a bath on any Hilbert space, for every finite family of
coupling terms `V a`, integrable in time, that act during the time step `j` on a set `S j a` of at
most `m` physical qubits and the bath, such that the strengths of the terms that act on one qubit in
one time step sum to at most `Λ`, and for every mixed state of the physical qubits and the bath. The
first `k` locations, those of the preparation, come at earlier time steps than the others (Section
15.5.2). The coupling terms of the model itself are not used. -/
def KSpec.CollectiveClose (s : KSpec A Out) (k m : ℕ) (Λ : ℝ) (τ : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n n' : ℕ}
    (b : s.circ.Rec) (M : HamModel (kitData s.circ b) H n)
    (V : Fin (n' + 1) → ℝ → CoherentTower.Op (kitData s.circ b).X H)
    (S : ℕ → Fin (n' + 1) → Finset s.B) (η : ℕ → Fin (n' + 1) → ℝ),
    M.IsRegular → M.IsCollective V S η → (∀ j < M.steps, ∀ a, #(S j a) ≤ m) →
    (∀ j < M.steps, ∀ x, ∑ a with x ∈ S j a, η j a ≤ Λ) →
    (∀ i j, i.val < k → k ≤ j.val → M.time i < M.time j) →
    ∀ {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β),
      statDist (ρ.law fun h => outDistQ s.circ.readR (M.evolutionWith V (blankI b H h))) τ ≤ ε

/-- **The outcome distributions of a circuit for environments that couple pairs of qubits at any
distance are within `ε` of `τ`** (Sections 15.8.1 and 15.8.5): the physical qubits have a distance
`d`, with at most `c r ^ (D - 1)` qubits at the distance `r` from any qubit. During the time step
`j` the coupling term `V a` acts on the qubits `x j a` and `y j a` and the bath, with a strength at
most `λ₀ d ^ (-α)`, or `λ₀` if it acts on one qubit; every ordered pair of qubits has at most one
term. The other data are those of `Kit.KSpec.CollectiveClose`. -/
def KSpec.PowerLawClose (s : KSpec A Out) (k : ℕ) (lam₀ c α D : ℝ) (τ : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ d : s.B → s.B → ℕ, (∀ x y, x ≠ y → 1 ≤ d x y) → (∀ x y, d x y = d y x) →
    (∀ x (r : ℕ), 1 ≤ r → (#(univ.filter fun y => d x y = r) : ℝ) ≤ c * (r : ℝ) ^ (D - 1)) →
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n n' : ℕ}
    (b : s.circ.Rec) (M : HamModel (kitData s.circ b) H n)
    (V : Fin (n' + 1) → ℝ → CoherentTower.Op (kitData s.circ b).X H)
    (x y : ℕ → Fin (n' + 1) → s.B), (∀ j, Function.Injective fun a => (x j a, y j a)) →
    M.IsRegular → M.IsCollective V (fun j a => {x j a, y j a})
      (fun j a => PowerLawThreshold.pairStr lam₀ α d (x j a) (y j a)) →
    (∀ i j, i.val < k → k ≤ j.val → M.time i < M.time j) →
    ∀ {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β),
      statDist (ρ.law fun h => outDistQ s.circ.readR (M.evolutionWith V (blankI b H h))) τ ≤ ε

variable {s : KSpec A Out} {k m : ℕ} {ε : ℝ} {τ : Out → ℝ}

/-- **From the coherent families to environments that couple to several qubits at once** (Section
15.8.5): if every coherent family of the rate `q ≤ 1` that allows an operator before the location
`k` is within `ε` of `τ` and every location acts on at most `N` qubits, the couplings of at most `m`
qubits with the total strength `Λ` at every qubit are within `ε` of `τ` when `N Λ ≤ q ^ m`. -/
theorem ACircuit.CutClose.collectiveClose {q : ℝ} (h : s.circ.CutClose.{w} k q τ ε)
    (hk : k ≤ s.n + 2) (hm0 : 0 < m) {N : ℕ} (hN : ∀ i, #(s.circ.blk i) ≤ N) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : N * Λ ≤ q ^ m) :
    s.CollectiveClose.{w} k m Λ τ ε := by
  intro H _ _ _ n n' b M V S η hM hV hm hΛ hT β ρ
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
  have h3 := h _ _ _ (hs.isCutFamily_collectiveW hV' hVc hcT hc hk hm0 (by rwa [hst]) hN hΛ0
    (by rwa [hst]) hq0 hq1 hq) h₀ h2
  rw [HamNoise.HamModel.sum_onSystems, one_kronecker_one, matB_one,
    hs.sum_collectiveW_one hVc hc, HamNoise.HamModel.evolutionWith, hst] at h3
  exact h3

/-- **From couplings of several qubits to couplings of pairs that decay with the distance**
(Section 15.8.1): in `D < α` dimensions the total strength at a qubit is at most
`2 λ₀ (1 + c ∑ r ^ (D - 1 - α))`, whatever the number of qubits. -/
theorem KSpec.CollectiveClose.powerLawClose {lam₀ c α D : ℝ}
    (h : s.CollectiveClose.{w} k 2 (2 * PowerLawThreshold.powerLawSum lam₀ c α D) τ ε)
    (hD : D < α) (hc : 0 ≤ c) (hlam₀ : 0 ≤ lam₀) : s.PowerLawClose.{w} k lam₀ c α D τ ε :=
  fun _ hd hds hcount H _ _ _ _ _ b M V _ _ hinj hM hV hT _ ρ =>
    h H b M V _ _ hM hV (fun _ _ _ => card_le_two) (fun j _ u =>
      PowerLawThreshold.sum_pairStr_le hd hds hD hc hlam₀ hcount (hinj j) u) hT ρ

/-- **Any dynamics of the bath** (Definition 15.2): the bound of `Kit.KSpec.CollectiveClose` holds
for every bath whose own evolution is given by unitary operators `U s`, whatever its Hamiltonian,
when the coupling terms satisfy the conditions in the interaction picture of the bath. -/
theorem KSpec.CollectiveClose.statDist_bathEvolutionWith_le {Λ : ℝ}
    (h : s.CollectiveClose.{w} k m Λ τ ε) (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n n' : ℕ} (b : s.circ.Rec)
    (M : HamModel (kitData s.circ b) H n) {U : ℝ → H →L[ℂ] H}
    (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H)) (hM : (M.interactionPicture U).IsRegular)
    {V : Fin (n' + 1) → ℝ → CoherentTower.Op (kitData s.circ b).X H}
    {S : ℕ → Fin (n' + 1) → Finset s.B} {η : ℕ → Fin (n' + 1) → ℝ}
    (hV : (M.interactionPicture U).IsCollective
      (fun a s => matB 1 (star (U s)) * V a s * matB 1 (U s)) S η)
    (hm : ∀ j < M.steps, ∀ a, #(S j a) ≤ m)
    (hΛ : ∀ j < M.steps, ∀ x, ∑ a with x ∈ S j a, η j a ≤ Λ)
    (hT : ∀ i j, i.val < k → k ≤ j.val → M.time i < M.time j)
    {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β) :
    statDist (ρ.law fun h₀ => outDistQ s.circ.readR (M.bathEvolutionWith U V (blankI b H h₀))) τ ≤
      ε := by
  refine le_of_eq_of_le (congrArg (statDist · τ) (congrArg ρ.law (funext fun h₀ => ?_)))
    (h H b (M.interactionPicture U) _ S η hM hV hm hΛ hT ρ)
  rw [HamNoise.HamModel.bathEvolutionWith, mul_apply_eq_comp]
  exact outDistQ_matB_one _ (ContinuousLinearMap.norm_map_of_mem_unitary (hU _)) _

end HilbertMB.Kit
