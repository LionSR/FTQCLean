/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SimLevelFragile
import FTQCLean.FT.Tower.Coherent.TruncatedFrag

/-!
# Level reductions for noise that is not a mixture of fault paths

Gottesman, Section 15.8.3. A noise that is only close to the ideal circuit in norm is a sum over the
fault paths with coefficients that are not probabilities; what is bounded by a product of rates is
the norm of the sum over all fault paths that contain a given set (`IsLocallyBounded`). For such a
noise the bound of the probability that the locations of a set are bad (Theorem 14.6) is replaced by
a representation of the indicator of this event in the indicators of the events that the locations
of a set are faulty (`AmplitudeRep.HasRepW`), whose cost takes the place of the probability.

This file states this for a reduction between two noisy circuits (`CohReduces`): the fault paths
`Φ` of the first are simulated by the fault paths `β Φ` of the second, and "all locations of `T`
are in `β Φ`" has a representation whose cost is the product of the rates of `T`. Such reductions
compose. The end of a chain of reductions is a bound of the cost of the fault paths that change the
outcome distribution (`CohClose`).

Some locations may be free: any fault is allowed there, at no cost. A circuit whose initial state
is arbitrary is a circuit with free locations at the beginning. A reduction maps the free locations
`I₁` of the first circuit to free locations `I₀` of the second, if the faults of `β Φ` outside `I₀`
depend only on the faults of `Φ` outside `I₁`. For one level of concatenation this is so if the
locations of `I₁` are in no extended rectangle of a location outside `I₀`.

## Main definitions

* `CohReduces N₁ N₀ I₁ I₀ ρ₁ ρ₀`: the noise of rates `ρ₁` on `N₁` with the free locations `I₁` is
  simulated by one of rates `ρ₀` on `N₀` with the free locations `I₀`.
* `CohClose N I τ ρ κ`: at the rates `ρ` the fault paths of `N` that change the outcome distribution
  `τ`, with any faults at the free locations `I`, have the cost `κ`.
* `HilbertMB.FragLevel.freePre I`: the locations that are only in extended rectangles of `I`.

## Main statements

* `CohReduces.trans`, `CohReduces.cohClose`, `cohClose_ideal`.
* `CohClose.of_embedding`: a circuit with additional locations.
* `cohReduces_of_disjoint`: a reduction in which the failure of a location depends on its own set of
  locations.
* `DagExRec.Wiring.flagBy_congr`: whether a location is bad does not depend on the faults outside
  the extended rectangles of the locations after it.
* `DagExRec.Wiring.badBy_fragCount_eq`: Procedure 14.1 with fragile locations is Procedure 14.1 for
  the faults with the fragile locations filled in.
* `HilbertMB.FragLevel.cohReduces`: **one level of a tower with fragile locations**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.8.3 (Lemma 15.7, eqs. (15.59)–(15.96)), Sections 13.5, 14.3, Theorem
14.6.
-/

open Finset

/-! ### Representations and maps of fault paths -/

namespace AmplitudeRep

variable {Loc Loc₀ : Type*} [Fintype Loc] [Fintype Loc₀]

/-- **Representations compose with a map of fault paths**: if "all of `T` is in `β Φ`" has the cost
`∏_T ρ₀` for every `T`, a function of the fault paths of the second circuit with a representation at
the rates `ρ₀` gives one of the fault paths of the first with the same cost. -/
theorem HasRepW.comp {ρ : Loc → ℝ} {ρ₀ : Loc₀ → ℝ} [DecidableEq Loc₀]
    {β : Finset Loc → Finset Loc₀}
    (hβ : ∀ T, HasRepW ρ univ (fun Φ => if T ⊆ β Φ then 1 else 0) (∏ l ∈ T, ρ₀ l))
    (hρ : ∀ l, 0 ≤ ρ l) {G : Finset Loc₀ → ℝ} {κ : ℝ} (h : HasRepW ρ₀ univ G κ) :
    HasRepW ρ univ (fun Φ => G (β Φ)) κ := by
  classical
  obtain ⟨a, -, hG, hc⟩ := h
  choose b _ hb hcb using hβ
  refine ⟨fun Υ => ∑ T, a T * b T Υ, fun _ _ => subset_univ _, fun Φ => ?_, ?_⟩
  · simp only [hG]
    rw [sum_comm]
    simp only [← mul_sum, ← hb]
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    exact sum_congr (Finset.ext fun T => by simp) fun _ _ => rfl
  · calc ∑ Υ, |∑ T, a T * b T Υ| * ∏ l ∈ Υ, ρ l
        ≤ ∑ Υ, ∑ T, |a T| * (|b T Υ| * ∏ l ∈ Υ, ρ l) := by
          refine sum_le_sum fun Υ _ => ?_
          simp only [← mul_assoc, ← sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun l _ => hρ l)
          exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun T _ => abs_mul _ _)
      _ = ∑ T, |a T| * ∑ Υ, |b T Υ| * ∏ l ∈ Υ, ρ l := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ T, |a T| * ∏ l ∈ T, ρ₀ l :=
          sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hcb T) (abs_nonneg _)
      _ ≤ κ := hc

/-- A function with a representation supported in `C` depends only on the faults in `C`. -/
theorem HasRepW.congr_of_inter_eq [DecidableEq Loc] {ρ : Loc → ℝ} {C : Finset Loc}
    {G : Finset Loc → ℝ} {κ : ℝ} (h : HasRepW ρ C G κ) {Φ Φ' : Finset Loc}
    (hΦ : Φ ∩ C = Φ' ∩ C) : G Φ = G Φ' := by
  obtain ⟨a, ha, hG, -⟩ := h
  have key : ∀ Ψ : Finset Loc, G Ψ = ∑ Υ ∈ (Ψ ∩ C).powerset, a Υ := fun Ψ => by
    rw [hG]
    refine (sum_subset (powerset_mono.2 inter_subset_left) fun Υ hΥ hΥ' => ?_).symm
    by_contra h0
    exact hΥ' (mem_powerset.2 (subset_inter (mem_powerset.1 hΥ) (ha Υ h0)))
  rw [key, key, hΦ]

/-- **The event that all locations of `T` are faulty** has the cost `∏_T ρ`. -/
theorem hasRepW_subset [DecidableEq Loc] (ρ : Loc → ℝ) (T : Finset Loc) :
    HasRepW ρ T (fun Φ => if T ⊆ Φ then 1 else 0) (∏ l ∈ T, ρ l) := by
  refine ⟨fun Υ => if Υ = T then 1 else 0, fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · by_contra h'
    exact h (ite_eq_right fun e => h' e.subset)
  · rw [sum_ite_eq']
    exact if_congr mem_powerset.symm rfl rfl
  · refine (sum_eq_single T (fun Υ _ h => ?_) fun h => absurd (mem_univ T) h).trans_le ?_
    · simp only [ite_eq_right h, abs_zero, zero_mul]
    · simp

/-- **The event that some location of `S` is faulty** has the cost `∏_S (1 + ρ) - 1`. -/
theorem hasRepW_exists [DecidableEq Loc] {ρ : Loc → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (S : Finset Loc) :
    HasRepW ρ S (fun Φ => if ∃ l ∈ S, l ∈ Φ then 1 else 0) (∏ l ∈ S, (1 + ρ l) - 1) := by
  classical
  refine ((hasRepW_one_sub_prod (ρ := ρ) S (Cs := fun l => {l})
    (Gs := fun l Φ => if l ∈ Φ then 1 else 0) (κs := ρ) (fun l _ => hasRepW_mem ρ l)
    (fun l _ l' _ h => disjoint_singleton.2 h) hρ).mono (by simp) le_rfl).congr fun Φ => ?_
  split_ifs with h
  · obtain ⟨l, hl, hl'⟩ := h
    rw [prod_eq_zero hl (by rw [ite_eq_left hl', sub_self]), sub_zero]
  · push Not at h
    rw [prod_congr rfl fun l hl => by rw [ite_eq_right (h l hl), sub_zero], prod_const_one,
      sub_self]

end AmplitudeRep

/-! ### Reductions between noisy circuits -/

section Reduction

open AmplitudeRep

universe u v w

variable {Loc₂ Loc₁ Loc₀ : Type u} {Out : Type v} [Fintype Out] [Fintype Loc₂] [Fintype Loc₁]

/-- **A reduction for noise that is not a mixture of fault paths** (Gottesman, Section 15.8.3): the
fault paths `Φ` of `N₁` are simulated by the fault paths `β Φ` of `N₀`, the faults of `β Φ` outside
the free locations `I₀` depend only on the faults of `Φ` outside the free locations `I₁`, and the
event that all locations of `T` are in `β Φ` has a representation at the rates `ρ₁` with the cost
`∏_T ρ₀`. -/
def CohReduces [DecidableEq Loc₁] [DecidableEq Loc₀] (N₁ : NoisyCircuit.{u, v, w} Loc₁ Out)
    (N₀ : NoisyCircuit.{u, v, w} Loc₀ Out) (I₁ : Finset Loc₁) (I₀ : Finset Loc₀) (ρ₁ : Loc₁ → ℝ)
    (ρ₀ : Loc₀ → ℝ) : Prop :=
  ∃ β : Finset Loc₁ → Finset Loc₀,
    (∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r₀ : N₀.Real (β Φ), N₀.out r₀ = N₁.out r) ∧
      (∀ Φ Φ', Φ \ I₁ = Φ' \ I₁ → β Φ \ I₀ = β Φ' \ I₀) ∧
        ∀ T, HasRepW ρ₁ univ (fun Φ => if T ⊆ β Φ then 1 else 0) (∏ l ∈ T, ρ₀ l)

/-- **The fault paths that change the outcome distribution `τ` have the cost `κ`** at the rates `ρ`,
with any faults at the free locations `I`: the indicator `G` of a predicate of fault paths has a
representation of cost `κ`, and every realization with a fault path that agrees outside `I` with one
that does not satisfy the predicate has the outcome distribution `τ`. -/
def CohClose [DecidableEq Loc₁] (N : NoisyCircuit.{u, v, w} Loc₁ Out) (I : Finset Loc₁)
    (τ : Out → ℝ) (ρ : Loc₁ → ℝ) (κ : ℝ) : Prop :=
  ∃ G : Finset Loc₁ → ℝ, (∀ Φ, G Φ = 0 ∨ G Φ = 1) ∧
    (∀ {Φ Φ' : Finset Loc₁} (r : N.Real Φ), Φ \ I = Φ' \ I → G Φ' = 0 → N.out r = τ) ∧
      HasRepW ρ univ G κ

variable {N₂ : NoisyCircuit.{u, v, w} Loc₂ Out} {N₁ : NoisyCircuit.{u, v, w} Loc₁ Out}
  {N₀ : NoisyCircuit.{u, v, w} Loc₀ Out} {ρ₂ : Loc₂ → ℝ} {ρ₁ : Loc₁ → ℝ} {ρ₀ : Loc₀ → ℝ}
  [DecidableEq Loc₂] [DecidableEq Loc₁] [DecidableEq Loc₀] {I₂ : Finset Loc₂} {I₁ : Finset Loc₁}
  {I₀ : Finset Loc₀}

/-- **A reduction in which the failure of a location depends only on its own locations**: if the
sets `C j` are pairwise disjoint and the failure of `j` has a representation on `C j` of cost `ρ₀
j`, the noise at the rates `ρ₁` is simulated by noise at the rates `ρ₀`. A location with a free
location in `C j` has to be free. -/
theorem cohReduces_of_disjoint (β : Finset Loc₁ → Finset Loc₀)
    (hβ : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), ∃ r₀ : N₀.Real (β Φ), N₀.out r₀ = N₁.out r)
    (hρ : ∀ l, 0 ≤ ρ₁ l) (C : Loc₀ → Finset Loc₁) (hC : ∀ j j', j ≠ j' → Disjoint (C j) (C j'))
    (h : ∀ j, HasRepW ρ₁ (C j) (fun Φ => if j ∈ β Φ then 1 else 0) (ρ₀ j))
    (hI : ∀ j ∉ I₀, Disjoint (C j) I₁) : CohReduces N₁ N₀ I₁ I₀ ρ₁ ρ₀ := by
  classical
  refine ⟨β, hβ, fun Φ Φ' hΦ => ?_, fun T => ((HasRepW.prod T (fun j _ => h j)
    (fun j _ j' _ hne => hC j j' hne) hρ).mono (subset_univ _) le_rfl).congr fun Φ => ?_⟩
  · ext j
    rw [mem_sdiff, mem_sdiff]
    refine and_congr_left fun hj => ?_
    have h1 := (h j).congr_of_inter_eq (Φ := Φ) (Φ' := Φ') (by
      ext x
      rw [mem_inter, mem_inter]
      refine and_congr_left fun hx => ?_
      have hx' := disjoint_left.1 (hI j hj) hx
      simpa [hx'] using Finset.ext_iff.1 hΦ x)
    by_cases h2 : j ∈ β Φ <;> by_cases h3 : j ∈ β Φ' <;> simp [h2, h3] at h1 ⊢
  · rw [prod_boole]
    by_cases h' : T ⊆ β Φ
    · rw [ite_eq_left h', ite_eq_left (show ∀ j ∈ T, j ∈ β Φ from fun j hj => h' hj)]
    · rw [ite_eq_right h', ite_eq_right (show ¬∀ j ∈ T, j ∈ β Φ from h')]

/-- **Reductions compose.** -/
theorem CohReduces.trans (h : CohReduces N₂ N₁ I₂ I₁ ρ₂ ρ₁) (h' : CohReduces N₁ N₀ I₁ I₀ ρ₁ ρ₀)
    (hρ : ∀ l, 0 ≤ ρ₂ l) : CohReduces N₂ N₀ I₂ I₀ ρ₂ ρ₀ := by
  obtain ⟨β, hβ, hI, hr⟩ := h
  obtain ⟨β', hβ', hI', hr'⟩ := h'
  refine ⟨fun Φ => β' (β Φ), fun r => ?_, fun Φ Φ' hΦ => hI' _ _ (hI _ _ hΦ), fun T =>
    (hr' T).comp hr hρ⟩
  obtain ⟨r₁, h₁⟩ := hβ r
  obtain ⟨r₀, h₀⟩ := hβ' r₁
  exact ⟨r₀, h₀.trans h₁⟩

/-- The rates of the simulated locations may be enlarged. -/
theorem CohReduces.mono_right (h : CohReduces N₁ N₀ I₁ I₀ ρ₁ ρ₀) {ρ' : Loc₀ → ℝ}
    (h0 : ∀ l, 0 ≤ ρ₀ l) (hρ : ∀ l, ρ₀ l ≤ ρ' l) : CohReduces N₁ N₀ I₁ I₀ ρ₁ ρ' := by
  obtain ⟨β, hβ, hI, hr⟩ := h
  exact ⟨β, hβ, hI, fun T => (hr T).mono subset_rfl
    (prod_le_prod₀ (fun l _ => h0 l) fun l _ => hρ l)⟩

/-- **The end of a chain of reductions**: the cost of the fault paths that change the outcome
distribution is that of the last circuit. -/
theorem CohReduces.cohClose [Fintype Loc₀] (h : CohReduces N₁ N₀ I₁ I₀ ρ₁ ρ₀)
    (hρ : ∀ l, 0 ≤ ρ₁ l) {τ : Out → ℝ} {κ : ℝ} (h₀ : CohClose N₀ I₀ τ ρ₀ κ) :
    CohClose N₁ I₁ τ ρ₁ κ := by
  obtain ⟨β, hβ, hI, hr⟩ := h
  obtain ⟨G, hG, hτ, hc⟩ := h₀
  refine ⟨fun Φ => G (β Φ), fun Φ => hG _, fun r hΦ hG' => ?_, hc.comp hr hρ⟩
  obtain ⟨r₀, h₀⟩ := hβ r
  exact h₀.symm.trans (hτ r₀ (hI _ _ hΦ) hG')

/-- The cost may be enlarged. -/
theorem CohClose.mono {τ : Out → ℝ} {κ κ' : ℝ} (h : CohClose N₁ I₁ τ ρ₁ κ) (hκ : κ ≤ κ') :
    CohClose N₁ I₁ τ ρ₁ κ' := by
  obtain ⟨G, hG, hτ, hc⟩ := h
  exact ⟨G, hG, hτ, hc.mono subset_rfl hκ⟩

/-- Every fault path with a fault may change the outcome distribution. -/
theorem cohClose_ideal (N : NoisyCircuit.{u, v, w} Loc₁ Out) (hρ : ∀ l, 0 ≤ ρ₁ l) :
    CohClose N ∅ N.ideal ρ₁ (∏ l, (1 + ρ₁ l) - 1) := by
  refine ⟨_, fun Φ => ?_, fun {Φ Φ'} r hΦ h => ?_, hasRepW_exists hρ univ⟩
  · by_cases h : ∃ l ∈ univ, l ∈ Φ
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  · rw [sdiff_empty, sdiff_empty] at hΦ
    subst hΦ
    refine N.out_eq_ideal r (eq_empty_of_forall_notMem fun l hl => one_ne_zero (α := ℝ) ?_)
    exact (ite_eq_left ⟨l, mem_univ l, hl⟩).symm.trans h

/-- **A circuit with additional locations**: let `N₀` be the part of `N₁` with the locations `f j`,
and let a realization of `N₁` without faults at the locations of `E` have the outcome distribution
of a realization of `N₀` with the same faults. Then the additional locations `E` add the cost of a
fault at one of them; the locations that are neither in `E` nor in `N₀` are free. -/
theorem CohClose.of_embedding (f : Loc₀ ↪ Loc₁) {E : Finset Loc₁} (hE : ∀ j, f j ∉ E)
    (hf : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ), (∀ l ∈ E, l ∉ Φ) →
      ∃ r₀ : N₀.Real (Φ.preimage f f.injective.injOn), N₀.out r₀ = N₁.out r)
    (hI : ∀ l ∈ I₁, l ∉ E) (hI' : ∀ j, f j ∈ I₁ → j ∈ I₀) [Fintype Loc₀] (hρ : ∀ l, 0 ≤ ρ₁ l)
    {τ : Out → ℝ} {κ : ℝ} (h : CohClose N₀ I₀ τ (fun j => ρ₁ (f j)) κ) :
    CohClose N₁ I₁ τ ρ₁ ((∏ l ∈ E, (1 + ρ₁ l)) * (1 + κ) - 1) := by
  classical
  obtain ⟨G, hG, hτ, hc⟩ := h
  have hG1 := hc.comap f
  have hdis : ((univ : Finset Bool) : Set Bool).PairwiseDisjoint
      fun b => if b then E else univ.map f := by
    have h0 : Disjoint E (univ.map f) := by
      refine disjoint_left.2 fun l hl hl' => ?_
      obtain ⟨j, -, rfl⟩ := mem_map.1 hl'
      exact hE j hl
    intro b _ b' _ hb
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact h0.symm
    · exact h0
    · exact absurd rfl hb
  have h1 := hasRepW_one_sub_prod (ρ := ρ₁) (univ : Finset Bool)
    (Cs := fun b => if b then E else univ.map f)
    (Gs := fun b Φ => if b then (if ∃ l ∈ E, l ∈ Φ then 1 else 0)
      else G (Φ.preimage f f.injective.injOn))
    (κs := fun b => if b then ∏ l ∈ E, (1 + ρ₁ l) - 1 else κ)
    (fun b _ => by
      cases b
      · exact hG1
      · simp only [↓reduceIte]
        convert hasRepW_exists hρ E) hdis hρ
  refine ⟨_, fun Φ => ?_, fun {Φ Φ'} r hΦ h0 => ?_, h1.mono (subset_univ _) (le_of_eq ?_)⟩
  · rw [Fintype.prod_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rcases hG (Φ.preimage f f.injective.injOn) with h2 | h2 <;> rw [h2] <;> split_ifs <;> simp
  · rw [Fintype.prod_bool] at h0
    simp only [ite_true, Bool.false_eq_true, ite_false] at h0
    split_ifs at h0 with h2
    · simp at h0
    · have h3 : ∀ l ∉ I₁, l ∈ Φ ↔ l ∈ Φ' := fun l hl => by simpa [hl] using Finset.ext_iff.1 hΦ l
      obtain ⟨r₀, h4⟩ := hf r fun l hl hl' => h2 ⟨l, hl, (h3 l fun hm => hI l hm hl).1 hl'⟩
      rw [← h4]
      refine hτ r₀ (Φ' := Φ'.preimage f f.injective.injOn) ?_ (by linarith)
      ext j
      rw [mem_sdiff, mem_sdiff, mem_preimage, mem_preimage]
      exact and_congr_left fun hj => h3 _ (mt (hI' j) hj)
  · rw [Fintype.prod_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

end Reduction

/-! ### Procedure 14.1 with fragile locations -/

namespace DagExRec.Wiring

open HilbertMB

variable {n : ℕ} {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] (W : Wiring (Fin (n + 2)) Lk)

omit [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] in
/-- **Whether a location is bad depends only on the faults in the extended rectangles of the
location and of the locations after it**: if every location before a location of `I` on a common
block is in `I`, two fault paths that agree on the extended rectangles of the locations outside `I`
have the same bad locations outside `I`. -/
theorem flagBy_congr {Bad : Fin (n + 2) → (Lk → Bool) → Finset (HilbertMB.Site n Lk Le Lg) → Prop}
    [∀ j cut S, Decidable (Bad j cut S)] {I : Finset (Fin (n + 2))}
    (hI : ∀ k, W.cons k ∈ I → W.prod k ∈ I) {Φ Φ' : Finset (HilbertMB.Site n Lk Le Lg)}
    (h : ∀ j ∉ I, ∀ x, W.inExRec (Lg := fun _ => Lg) j (fun _ => false) x = true →
      (x ∈ Φ ↔ x ∈ Φ')) :
    ∀ j ∉ I, W.flagBy Bad Φ j = W.flagBy Bad Φ' j := by
  have key : ∀ d j, W.depth - W.rk j = d → j ∉ I → W.flagBy Bad Φ j = W.flagBy Bad Φ' j := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj hjI
      have hcut : W.cutBy Bad Φ j = W.cutBy Bad Φ' j := by
        funext k
        rw [cutBy, cutBy]
        split_ifs with hk
        · have h1 := W.rk_lt k
          have h2 := W.rk_lt_depth (W.cons k)
          exact ih _ (by rw [hk] at h1; omega) _ rfl fun hc => hjI (hk ▸ hI k hc)
        · rfl
      have hf : W.faultsIn Φ j (W.cutBy Bad Φ' j) = W.faultsIn Φ' j (W.cutBy Bad Φ' j) := by
        ext x
        rw [faultsIn, faultsIn, mem_filter, mem_filter]
        exact and_congr_left fun hx => h j hjI x (W.inExRec_mono hx)
      rw [flagBy_eq, flagBy_eq, hcut, hf]
  exact fun j hj => key _ j rfl hj

/-- **Procedure 14.1 with fragile locations** is Procedure 14.1 for the faults with the fragile
locations filled in, if a location with fragile gadget locations has at least `t + 1` of them. -/
theorem badBy_fragCount_eq {t : ℕ} {frag : Fin (n + 2) → Finset Lg}
    (hf : ∀ j, (frag j).Nonempty → t + 1 ≤ #(frag j)) (Φ : Finset (HilbertMB.Site n Lk Le Lg)) :
    W.badBy (fragCount frag t) Φ = W.bad t (fillFrag frag Φ) := by
  have key : ∀ d j, W.depth - W.rk j = d →
      W.flagBy (fragCount frag t) Φ j = W.flagBy (countBad t) (fillFrag frag Φ) j := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj
      have hcut : W.cutBy (fragCount frag t) Φ j = W.cutBy (countBad t) (fillFrag frag Φ) j := by
        funext k
        rw [cutBy, cutBy]
        split_ifs with hk
        · have h1 := W.rk_lt k
          have h2 := W.rk_lt_depth (W.cons k)
          exact ih _ (by rw [hk] at h1; omega) _ rfl
        · rfl
      rw [flagBy_eq, flagBy_eq, hcut]
      refine decide_eq_decide.2 ?_
      set cut := W.cutBy (countBad t) (fillFrag frag Φ) j
      by_cases h : ∃ b ∈ frag j, (DagExRec.Site.gad (Lg := fun _ => Lg) j b : Site Lk Le _) ∈ Φ
      · refine iff_of_true (Or.inr ?_) ?_
        · obtain ⟨b, hb, hbΦ⟩ := h
          exact ⟨b, hb, mem_filter.2 ⟨hbΦ, (W.inExRec_gad (Lg := fun _ => Lg) j cut j b).2 rfl⟩⟩
        · refine (hf j (h.imp fun _ h => h.1)).trans ?_
          rw [← card_image_of_injective (frag j) (Site.gad_injective (Lk := Lk) (Le := Le)
            (Lg := fun _ => Lg) j)]
          refine card_le_card fun x hx => ?_
          obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
          exact mem_filter.2 ⟨gad_mem_fillFrag.2 (Or.inr ⟨ha, h⟩),
            (W.inExRec_gad (Lg := fun _ => Lg) j cut j a).2 rfl⟩
      · have he : W.faultsIn (fillFrag frag Φ) j cut = W.faultsIn Φ j cut := by
          ext x
          rw [faultsIn, faultsIn, mem_filter, mem_filter]
          refine and_congr_left fun hx => ?_
          rcases x with ⟨k, a⟩ | ⟨j', a⟩
          · exact ec_mem_fillFrag
          · obtain rfl : j' = j := (W.inExRec_gad (Lg := fun _ => Lg) j cut j' a).1 hx
            exact gad_mem_fillFrag.trans (or_iff_left fun h' => h h'.2)
        rw [he]
        refine or_iff_left fun ⟨b, hb, hbΦ⟩ => h ⟨b, hb, (mem_filter.1 hbΦ).1⟩
  ext j
  rw [mem_badBy_iff_flagBy, mem_badBy_iff_flagBy, key _ j rfl]

end DagExRec.Wiring

/-! ### One level of a tower -/

namespace HilbertMB

open AmplitudeRep DagExRec

/-- The sum of the products over the subsets with at least two elements. -/
theorem sum_powerset_two_le {α : Type*} (S : Finset α) (w : α → ℝ) :
    ∑ Y ∈ S.powerset with 2 ≤ #Y, ∏ x ∈ Y, w x = ∏ x ∈ S, (1 + w x) - 1 - ∑ x ∈ S, w x := by
  classical
  have h : ∑ Y ∈ S.powerset with ¬2 ≤ #Y, ∏ x ∈ Y, w x = 1 + ∑ x ∈ S, w x := by
    have he : (S.powerset.filter fun Y => ¬2 ≤ #Y) =
        insert ∅ (S.map ⟨singleton, singleton_injective⟩) := by
      ext Y
      simp only [mem_filter, mem_powerset, mem_insert, mem_map, Function.Embedding.coeFn_mk,
        not_le]
      constructor
      · rintro ⟨hY, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h0 | h1
        · exact Or.inl (card_eq_zero.1 (Nat.lt_one_iff.1 h0))
        · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
          exact Or.inr ⟨x, singleton_subset_iff.1 hY, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · simp
        · simp [hx]
    rw [he, sum_insert (by simp), prod_empty, sum_map]
    exact congrArg _ (sum_congr rfl fun x _ => prod_singleton _ _)
  rw [prod_one_add, ← sum_filter_add_sum_filter_not S.powerset (fun Y => 2 ≤ #Y), h]
  ring

namespace FragLevel

universe v w

variable {Loc₁ : Type} {Out : Type v} [Fintype Out] [Fintype Loc₁] {n : ℕ}
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] {W : Wiring (Fin (n + 2)) Lk} {t : ℕ} {N₁ : NoisyCircuit.{0, v, w} Loc₁ Out}
  {N₀ : NoisyCircuit.{0, v, w} (Fin (n + 2)) Out}
  (H : FragLevel N₁ N₀ (FragRule.criterion W t Le Lg))

open Classical in
/-- **The locations that are only in extended rectangles of locations of `I`.** -/
noncomputable def freePre (I : Finset (Fin (n + 2))) : Finset Loc₁ :=
  univ.filter fun x => ∀ j, x ∈ H.exRecPre j → j ∈ I

theorem mem_freePre {I : Finset (Fin (n + 2))} {x : Loc₁} :
    x ∈ H.freePre I ↔ ∀ j, x ∈ H.exRecPre j → j ∈ I := by
  simp [freePre]

variable [DecidableEq Loc₁]

/-- **One level of a tower with fragile locations** (Gottesman, Lemma 15.7 with Section 13.5): a
location of `C` has the rates of its fragile locations and those of the sets of at least two faults
of its extended rectangle, at four times their rates. The free locations `I` contain the locations
before them on the same blocks. -/
theorem cohReduces_exRec {I : Finset (Fin (n + 2))} (hI : ∀ k, W.cons k ∈ I → W.prod k ∈ I)
    (ht : 1 ≤ t) (hf : ∀ j, (H.frag j).Nonempty → t + 1 ≤ #(H.frag j))
    {ρ : Loc₁ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hs : ∀ j, ∏ x ∈ H.exRecPre j, (1 + 4 * ρ x) ≤ 2) :
    CohReduces N₁ N₀ (H.freePre I) I ρ fun j => ∑ x ∈ H.fragPre j, ρ x +
      (∏ x ∈ H.exRecPre j, (1 + 4 * ρ x) - 1 - ∑ x ∈ H.exRecPre j, 4 * ρ x) := by
  set ρ' : Site n Lk Le Lg → ℝ := Function.extend H.e ρ 0 with hρ'
  have he : ∀ x, ρ' (H.e x) = ρ x := fun x => H.e.injective.extend_apply _ _ _
  have h0 : ∀ s, (∀ x, H.e x ≠ s) → ρ' s = 0 := fun s h =>
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => h x hx
  have hnn : ∀ s, 0 ≤ ρ' s := by
    intro s
    by_cases h : ∃ x, H.e x = s
    · obtain ⟨x, rfl⟩ := h
      exact (hρ x).trans_eq (he x).symm
    · rw [h0 s fun x hx => h ⟨x, hx⟩]
  -- sums and products over the locations of `FT(C)`
  have hex : ∀ j, (H.exRecPre j).map H.e ⊆
      W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false := fun j s hs => by
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hs
    exact mem_exRecPre_iff.1 hx
  have hout : ∀ j, ∀ s ∈ W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false,
      s ∉ (H.exRecPre j).map H.e → ρ' s = 0 := fun j s hs hs' => h0 s fun x hx =>
    hs' (mem_map.2 ⟨x, mem_exRecPre_iff.2 (hx ▸ hs), hx⟩)
  have hprod : ∀ j, ∏ s ∈ W.exRec (Le := Le) (Lg := fun _ => Lg) j (fun _ => false),
      (1 + 4 * ρ' s) = ∏ x ∈ H.exRecPre j, (1 + 4 * ρ x) := by
    intro j
    rw [← prod_subset (hex j) fun s hs hs' => by rw [hout j s hs hs', mul_zero, add_zero],
      prod_map]
    exact prod_congr rfl fun x _ => by rw [he]
  have hsum : ∀ j, ∑ s ∈ W.exRec (Le := Le) (Lg := fun _ => Lg) j (fun _ => false), 4 * ρ' s =
      ∑ x ∈ H.exRecPre j, 4 * ρ x := by
    intro j
    rw [← sum_subset (hex j) fun s hs hs' => by rw [hout j s hs hs', mul_zero], sum_map]
    exact sum_congr rfl fun x _ => by rw [he]
  have hfr : ∀ j, ∑ b ∈ H.frag j, ρ' (Site.gad (Lg := fun _ => Lg) j b) =
      ∑ x ∈ H.fragPre j, ρ x := by
    intro j
    have h1 : ∑ b ∈ H.frag j, ρ' (Site.gad (Lg := fun _ => Lg) j b) =
        ∑ s ∈ fragSites H.frag j, ρ' s :=
      (sum_image fun _ _ _ _ h => Site.gad_injective (Lg := fun _ => Lg) j h).symm
    have h2 : (H.fragPre j).map H.e ⊆ fragSites H.frag j := fun s hs => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hs
      exact mem_fragPre_iff_mem_fragSites.1 hx
    rw [h1, ← sum_subset h2 fun s hs hs' => h0 s fun x hx =>
      hs' (mem_map.2 ⟨x, mem_fragPre_iff_mem_fragSites.2 (hx ▸ hs), hx⟩), sum_map]
    exact sum_congr rfl fun x _ => by rw [he]
  refine ⟨fun Φ => (FragRule.criterion W t Le Lg).bad H.frag (Φ.map H.e), fun r => H.sim r,
    fun Φ Φ' hΦ => ?_, fun T => ?_⟩
  · ext j
    rw [mem_sdiff, mem_sdiff]
    refine and_congr_left fun hj => ?_
    have h1 := W.flagBy_congr (Bad := fragCount H.frag t) hI (Φ := Φ.map H.e) (Φ' := Φ'.map H.e)
      (fun j hj s hs => ?_) j hj
    · refine (W.mem_badBy_iff_flagBy).trans ((iff_of_eq ?_).trans W.mem_badBy_iff_flagBy.symm)
      exact congrArg (· = true) h1
    · rw [mem_map, mem_map]
      refine exists_congr fun x => and_congr_left fun hx => ?_
      subst hx
      have hx : x ∉ H.freePre I := fun h => hj (H.mem_freePre.1 h j (mem_exRecPre_iff.2
        (W.mem_exRec.2 hs)))
      simpa [hx] using Finset.ext_iff.1 hΦ x
  have h := (W.hasRepW_subset_badFragC (frag := H.frag) (ρ := ρ') (κ := fun _ => 2) (t := t)
    (fun _ => by omega) (fun _ _ => le_rfl) hnn (fun j => (hprod j).trans_le (hs j)) T).map H.e hnn
  simp only [he] at h
  refine (h.congr fun Φ => ?_).mono subset_rfl (prod_congr rfl fun j _ => ?_).le
  · rw [← W.badBy_fragCount_eq hf]
    rfl
  · rw [Wiring.fragRateC, hfr, sum_powerset_two_le, hprod, hsum]

/-- **One level maps the two rates** (Gottesman, Lemma 15.7 with Section 13.5): when the locations
without fragile part are the ordinary ones, the non-fragile locations of every extended rectangle
are ordinary, and the fragile locations of a location are at most one injection and `N` ordinary
locations, the rate `e` of the ordinary locations is multiplied by `η`, and the rate `q` of the
injections grows by `(N + 2 A + 1) e`, for extended rectangles of at most `A` locations with
`16 A ^ 2 e ≤ η`, `η ≤ 1 / 2`. -/
theorem cohReduces {I : Finset (Fin (n + 2))} (hI : ∀ k, W.cons k ∈ I → W.prod k ∈ I)
    (ht : 1 ≤ t) (hf : ∀ j, (H.frag j).Nonempty → t + 1 ≤ #(H.frag j))
    {A N : ℕ} (hA1 : 1 ≤ A) (hA : ∀ j, #(H.exRecPre j) ≤ A) (kind' : Loc₁ → Bool)
    (kind : Fin (n + 2) → Bool) (hfrag : ∀ j, kind j = false → H.frag j = ∅)
    (hord : ∀ j, ∀ x ∈ H.exRecPre j, x ∉ H.fragPre j → kind' x = false)
    (hone : ∀ j, #((H.fragPre j).filter fun x => kind' x = true) ≤ 1)
    (hN : ∀ j, #((H.fragPre j).filter fun x => kind' x = false) ≤ N)
    {e q η : ℝ} (he0 : 0 ≤ e) (hq0 : 0 ≤ q) (he : 16 * (A : ℝ) ^ 2 * e ≤ η) (hη : η ≤ 1 / 2)
    (hq : 16 * q ≤ 1) :
    CohReduces N₁ N₀ (H.freePre I) I (fun x => if kind' x = true then q else e)
      fun j => if kind j = true then q + (N + 2 * A + 1) * e else η * e := by
  classical
  have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hρ : ∀ x, 0 ≤ if kind' x = true then q else e := fun x => by split_ifs <;> assumption
  -- the numbers of injections and of ordinary locations
  have hsplit : ∀ (f : ℝ → ℝ) (S : Finset Loc₁), (∑ x ∈ S, f (if kind' x = true then q else e)) =
      #(S.filter fun x => kind' x = true) * f q + #(S.filter fun x => kind' x = false) * f e := by
    intro f S
    rw [← sum_filter_add_sum_filter_not S fun x => kind' x = true]
    refine congrArg₂ _ ?_ ?_
    · rw [sum_congr rfl fun x hx => by rw [ite_eq_left (mem_filter.1 hx).2], sum_const,
        nsmul_eq_mul]
    · simp only [Bool.not_eq_true]
      rw [sum_congr rfl fun x hx => by
        rw [ite_eq_right (Bool.eq_false_iff.1 (mem_filter.1 hx).2)], sum_const, nsmul_eq_mul]
  have hP : ∀ j, ∏ x ∈ H.exRecPre j, (1 + 4 * if kind' x = true then q else e) =
      (1 + 4 * q) ^ #((H.exRecPre j).filter fun x => kind' x = true) *
        (1 + 4 * e) ^ #((H.exRecPre j).filter fun x => kind' x = false) := by
    intro j
    rw [← prod_filter_mul_prod_filter_not (H.exRecPre j) fun x => kind' x = true]
    refine congrArg₂ _ ?_ ?_
    · rw [prod_congr rfl fun x hx => by rw [ite_eq_left (mem_filter.1 hx).2], prod_const]
    · simp only [Bool.not_eq_true]
      rw [prod_congr rfl fun x hx => by
        rw [ite_eq_right (Bool.eq_false_iff.1 (mem_filter.1 hx).2)], prod_const]
  have hT : ∀ j, (H.exRecPre j).filter (fun x => kind' x = true) =
      (H.fragPre j).filter fun x => kind' x = true := by
    intro j
    ext x
    rw [mem_filter, mem_filter]
    refine and_congr_left fun hx => ⟨fun h => ?_, fun h =>
      H.mem_exRecPre_iff.2 (fragSites_subset_exRec _ _ (H.mem_fragPre_iff_mem_fragSites.1 h))⟩
    by_contra h'
    rw [hord j x h h'] at hx
    exact Bool.noConfusion hx
  -- the ordinary locations of an extended rectangle
  have hb : ∀ j, ∃ a : ℝ, a = 4 * e * #((H.exRecPre j).filter fun x => kind' x = false) ∧
      0 ≤ a ∧ a ≤ 4 * A * e ∧ a ≤ 1 / 8 ∧
      (1 + 4 * e) ^ #((H.exRecPre j).filter fun x => kind' x = false) ≤ 1 + a + a ^ 2 := by
    intro j
    set m := #((H.exRecPre j).filter fun x => kind' x = false)
    have hm : (m : ℝ) ≤ A := by exact_mod_cast (card_filter_le _ _).trans (hA j)
    have ha1 : 4 * e * m ≤ 4 * A * e := by nlinarith
    have ha0 : 0 ≤ 4 * e * m := by positivity
    have ha2 : 4 * e * m ≤ 1 / 8 := by
      have h1 : 16 * (A : ℝ) * e ≤ 1 / 2 := by nlinarith
      linarith
    refine ⟨_, rfl, ha0, ha1, ha2, ?_⟩
    have h1 : (1 + 4 * e) ^ m ≤ Real.exp (4 * e * m) := by
      rw [mul_comm (4 * e), Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * e)]) m
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 4 * e * m)
      (by rw [abs_of_nonneg ha0]; linarith))).2
    linarith
  have hred := H.cohReduces_exRec hI ht hf hρ fun j => ?_
  · refine hred.mono_right (fun j => ?_) fun j => ?_
    · exact add_nonneg (sum_nonneg fun x _ => hρ x) (by
        rw [← sum_powerset_two_le]
        exact sum_nonneg fun Y _ => prod_nonneg fun x _ => mul_nonneg (by norm_num) (hρ x))
    obtain ⟨a, ha, ha0, ha1, ha2, hpow⟩ := hb j
    have h16 : a ^ 2 ≤ η * e := by
      have h1 : a ^ 2 ≤ (4 * A * e) ^ 2 := pow_le_pow_left₀ ha0 ha1 2
      nlinarith [mul_le_mul_of_nonneg_right he he0]
    have h17 : η * e ≤ e := by nlinarith
    have hS := hsplit (fun x => 4 * x) (H.exRecPre j)
    have hF := hsplit id (H.fragPre j)
    simp only [id] at hF
    rw [hP, hS, hF, hT]
    have hcN : (#((H.fragPre j).filter fun x => kind' x = false) : ℝ) ≤ N := by
      exact_mod_cast hN j
    have hNe := mul_le_mul_of_nonneg_right hcN he0
    cases hk : kind j with
    | false =>
      have hf0 : H.fragPre j = ∅ := by simp [fragPre, hfrag j hk]
      simp only [hf0, filter_empty, card_empty, Nat.cast_zero, zero_mul, pow_zero, one_mul,
        zero_add, Bool.false_eq_true, ite_false]
      linarith
    | true =>
      simp only [ite_true]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hone j) with h0 | h1
      · simp only [h0, Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
        nlinarith
      · simp only [h1, Nat.cast_one, one_mul, pow_one]
        have h3 : (1 + 4 * q) * (1 + 4 * e) ^
            #((H.exRecPre j).filter fun x => kind' x = false) ≤ (1 + 4 * q) * (1 + a + a ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
        have h4 : 4 * q * (a + a ^ 2) ≤ 2 * A * e := by nlinarith
        nlinarith
  · obtain ⟨a, ha, ha0, ha1, ha2, hpow⟩ := hb j
    rw [hP, hT]
    have h1 : (1 + 4 * q) ^ #((H.fragPre j).filter fun x => kind' x = true) ≤ 1 + 4 * q :=
      (pow_le_pow_right₀ (by linarith) (hone j)).trans_eq (pow_one _)
    calc _ ≤ (1 + 4 * q) * (1 + a + a ^ 2) :=
          mul_le_mul h1 hpow (by positivity) (by linarith)
      _ ≤ 2 := by nlinarith

end FragLevel

end HilbertMB
