/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianModel
import Mathlib.Algebra.Order.Floor.Semifield
import FTQCLean.FT.CompilingBudget

/-!
# Lemma 15.6 for the limit operators, and the compiling budget with the concatenation overhead

`FTQCLean.FT.Assumptions.NonMarkovianModel` obtains the fault-path operators `W_Ω` of Lemma 15.6
as limits of the fine-step operators `W_{Ω,Δ}` along a subsequence (by compactness), proves
eqs. (15.39) and (15.42) for them, and leaves out the individual bound (15.40) and the statement
that `W_Ω` performs the ideal operation outside `Ω`. This file proves both, and that the limit
exists along the full sequence, through an exact inclusion-exclusion formula.

## Lemma 15.6 in the limit

* **Switching the interaction off.** At every fine step, the fault-path operators of the fault
  paths inside `Ω` sum to the evolution of the model whose interaction is switched off outside
  `Ω` (`sum_subset_fineWeight`, `sum_subset_fineW`), and by Möbius inversion
  (`sum_powerset_neg_one_pow_smul_sum`)
  `W_{Ω,Δ} = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ_Δ` (`fineWeight_eq_sum_switchOff`).
* **The limit.** The switched-off model is discontinuous in time (the set of active terms changes
  at the time steps), so its split Riemann products are cut into the `D` time steps
  (`splitRiemann_mul_eq_tprod`), in each of which it is continuous (`blockTerms`,
  `splitRiemann_switchOff_block`); the Lie-Trotter formula on each step gives
  `U^Ξ_Δ → U^Ξ` (`switchedEvolution`), so `W_{Ω,Δ} → W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ`
  along the full sequence `Δ = 1 / K → 0` (`tendsto_fineW`, `limitW`).
* **Lemma 15.6 for the limit operators**: `∑_Ω W_Ω = 𝒯 exp (-i ∫ H)` (`sum_limitW`, eq. (15.39));
  `∑_{Ξ ⊆ Ω} W_Ξ = U^Ω`, the evolution with ideal locations outside `Ω`, and `W_Ω` depends only on
  the interaction terms of the locations of `Ω` (`sum_subset_limitW`, `limitW_congr`: "`W_Ω`
  performs the correct ideal operation at locations `L ∉ Ω`"); `‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η`
  (`norm_limitW_le`, eq. (15.40)); the `W_Ω` are locally bounded with the rates `m_L η`
  (`isLocallyBounded_limitW`, eq. (15.42)); for the models of Definition 15.2,
  `Model.tendsto_faultPathExpansion`.

## The compiling budget with the overhead of Theorem 10.4 (Sections 15.1.1-15.1.2)

`exists_level_rate_mul_le` chooses the level of a tower with level rates `(c p) ^ (2 ^ l) / c`
and size factor `B` per level so that `p_l M ≤ ε` with `B ^ l ≤ B x ^ (log₂ B)`,
`x = max 1 (log (M / (c ε)) / log (1 / (c p)))`; `cliffordT_compiled_overhead` composes it with
the Solovay-Kitaev compiling budget of `FTQCLean.FT.CompilingBudget`: a circuit of `T`
single-qubit gates is simulated within `ε` with `m_δ = K log^κ (2T/ε)` logical gates per gate and
a size factor `B ^ l` polylogarithmic in `T / ε`, provided the level-`l` simulation of the
logical gates fails with probability at most `p_l` per logical gate (the guarantee of Theorem 10.4
for the tower, a hypothesis here: the library has no concatenated Clifford + `T` tower).

## Remarks on the book

* The book writes `W_Ω = lim_{Δ → 0} W_{Ω,Δ}` without showing that the limit exists. It does,
  for continuous Hamiltonians, along the full sequence, with the explicit value
  `∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ`; the switched-off evolutions `U^Ξ` are time-ordered
  exponentials step by step, since switching terms on and off at the time steps makes the
  Hamiltonian discontinuous (the book's parenthetical remark after eq. (15.43)).

Not formalized: Theorem 15.2 for multi-qubit gates (the compiling overhead is for single-qubit
circuits, as in `FTQCLean.FT.CompilingBudget`), infinite-dimensional baths.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.1.1 (approximate gates and the bound `p_l m_δ T + δ T`), Section 15.1.2, Section
15.8.3 (Definition 15.2, Lemma 15.6, eqs. (15.39)-(15.58)), Theorem 10.4 and eq. (14.58).

## Main definitions

* `NonMarkovianLimit.switchOff`, `NonMarkovianLimit.blockTerms`: the interaction switched off
  outside a set of locations.
* `NonMarkovianLimit.switchedEvolution`: the evolution `U^Ξ` with ideal locations outside `Ξ`.
* `NonMarkovianLimit.limitW`: the limit fault-path operators `W_Ω`.

## Main statements

* `NonMarkovianLimit.fineWeight_eq_sum_switchOff`, `NonMarkovianLimit.sum_subset_fineW`.
* `NonMarkovianLimit.tendsto_fineW`, `NonMarkovianLimit.sum_limitW`,
  `NonMarkovianLimit.sum_subset_limitW`, `NonMarkovianLimit.limitW_congr`,
  `NonMarkovianLimit.norm_limitW_le`, `NonMarkovianLimit.isLocallyBounded_limitW`,
  `NonMarkovianLimit.Model.tendsto_faultPathExpansion`: Lemma 15.6 in the limit.
* `NonMarkovianLimit.exists_level_rate_mul_le`, `NonMarkovianLimit.cliffordT_compiled_overhead`:
  the compiling budget with the concatenation overhead.
-/

open Finset

namespace NonMarkovianLimit

open NonMarkovianModel FaultPathExpansion

/-! ## Part 1: inclusion-exclusion over the subsets of a fault path -/

section Moebius

variable {α : Type*} {G : Type*} [AddCommGroup G]

/-- **Möbius inversion on the subsets of a set**: if `f Ω = ∑_{Ξ ⊆ Ω} g Ξ` then
`g Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) f Ξ`. -/
theorem sum_powerset_neg_one_pow_smul_sum (g : Finset α → G) (Ω : Finset α) :
    ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • ∑ Υ ∈ Ξ.powerset, g Υ = g Ω := by
  classical
  simp_rw [smul_sum]
  rw [sum_comm' (t' := Ω.powerset) (s' := fun Υ => Icc Υ Ω) fun Ξ Υ => by
    simp only [mem_powerset, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h2, h1⟩]
  simp_rw [← sum_smul]
  rw [sum_eq_single Ω]
  · simp
  · intro Υ hΥ hne
    have hsub := mem_powerset.mp hΥ
    have hd : ∀ V ∈ (Ω \ Υ).powerset, Disjoint Υ V := fun V hV =>
      disjoint_left.mpr fun x hx hxV => (mem_sdiff.mp (mem_powerset.mp hV hxV)).2 hx
    rw [Icc_eq_image_powerset hsub, sum_image]
    · have hpow : ∀ V ∈ (Ω \ Υ).powerset,
          (-1 : ℤ) ^ (#Ω - #(Υ ∪ V)) = (-1) ^ #((Ω \ Υ) \ V) := by
        intro V hV
        congr 1
        have hVs := mem_powerset.mp hV
        rw [card_union_of_disjoint (hd V hV), card_sdiff_of_subset hVs,
          card_sdiff_of_subset hsub]
        have := card_le_card hVs
        rw [card_sdiff_of_subset hsub] at this
        omega
      rw [sum_congr rfl hpow]
      have hz : ∑ V ∈ (Ω \ Υ).powerset, (-1 : ℤ) ^ #((Ω \ Υ) \ V) = 0 := by
        rw [← sum_powerset_neg_one_pow_card_of_nonempty (x := Ω \ Υ)]
        · refine sum_nbij' (fun V => (Ω \ Υ) \ V) (fun V => (Ω \ Υ) \ V) ?_ ?_ ?_ ?_ ?_
          · intro V _; simp
          · intro V _; simp
          · intro V hV; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hV)
          · intro V hV; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hV)
          · intro V _; rfl
        · refine ne_empty_iff_nonempty.mp fun h => hne ?_
          exact Subset.antisymm hsub (sdiff_eq_empty_iff_subset.mp h)
      rw [hz, zero_smul]
    · intro V hV V' hV' h
      have h' := congrArg (· \ Υ) h
      simpa [union_sdiff_cancel_left (hd V (mem_coe.mp hV)),
        union_sdiff_cancel_left (hd V' (mem_coe.mp hV'))] using h'
  · intro h
    exact absurd (mem_powerset_self Ω) h

end Moebius

/-! ## Part 2: switching off the interaction outside a set of locations -/

section SwitchOff

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {J Loc : Type*} [Fintype J]
  [LinearOrder J] [DecidableEq Loc]

/-- The fault-path operators of the model whose interaction is switched off outside `Ω` (its
interaction factors are `1` at the fine-grained locations outside `Ω`) are those of the model
for the fault paths inside `Ω`, and `0` for the others. -/
theorem fineWeight_switchOff (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (loc : J → Loc)
    (X : J → A) (Ω Ξ : Finset Loc) :
    fineWeight M loc (fun j => if loc j ∈ Ω then X j else 1) Ξ =
      if Ξ ⊆ Ω then fineWeight M loc X Ξ else 0 := by
  unfold fineWeight
  split_ifs with h
  · refine sum_congr rfl fun F hF => ?_
    congr 1
    funext j
    by_cases hj : j ∈ F
    · have : loc j ∈ Ω := h ((mem_filter.mp hF).2 ▸ mem_image_of_mem loc hj)
      simp [Finset.piecewise, hj, this]
    · simp [Finset.piecewise, hj]
  · refine sum_eq_zero fun F hF => ?_
    obtain ⟨l, hlΞ, hlΩ⟩ := not_subset.mp h
    rw [← (mem_filter.mp hF).2] at hlΞ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hlΞ
    exact M.map_coord_zero j (by simp [Finset.piecewise, hj, hlΩ])

/-- **The operators of the fault paths inside `Ω` sum to the evolution with the interaction
switched off outside `Ω`** (Lemma 15.6: `W_Ω` "performs the correct ideal operation at locations
`L ∉ Ω`"): `∑_{Ξ ⊆ Ω} W_Ξ = M (X^Ω)`, `X^Ω` the interaction factors at the fine-grained locations
of `Ω` and `1` elsewhere. -/
theorem sum_subset_fineWeight [Finite Loc] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (loc : J → Loc) (X : J → A) (Ω : Finset Loc) :
    ∑ Ξ ∈ Ω.powerset, fineWeight M loc X Ξ = M fun j => if loc j ∈ Ω then X j else 1 := by
  have := Fintype.ofFinite Loc
  rw [← sum_fineWeight M loc]
  simp_rw [fineWeight_switchOff]
  rw [← sum_filter]
  exact sum_congr (by ext Ξ; simp) fun _ _ => rfl

/-- **The inclusion-exclusion formula for the fault-path operators**:
`W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) M (X^Ξ)`. In particular `W_Ω` only depends on the interaction
factors of the fine-grained locations of `Ω`. -/
theorem fineWeight_eq_sum_switchOff [Finite Loc]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (loc : J → Loc) (X : J → A) (Ω : Finset Loc) :
    fineWeight M loc X Ω =
      ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • M fun j => if loc j ∈ Ξ then X j else 1 := by
  rw [← sum_powerset_neg_one_pow_smul_sum (fineWeight M loc X) Ω]
  refine sum_congr rfl fun Ξ _ => ?_
  rw [sum_subset_fineWeight]

end SwitchOff

/-! ## Part 3: the Hamiltonian model with the interaction switched off -/

section Hamiltonian

variable {A : Type*} [CStarAlgebra A] {r : ℕ} (HS HB : ℝ → A) (h : Fin (r + 1) → ℝ → A)
  {Loc : Type*} [DecidableEq Loc] (cloc : ℕ → Fin (r + 1) → Loc)

/-- **The interaction switched off outside `Ξ`**: the term `a` of `H_SB` is kept at the time `s`
when the location `cloc ⌊s⌋ a` to which it belongs during the time step `⌊s⌋` lies in `Ξ`, and
removed otherwise. -/
noncomputable def switchOff (Ξ : Finset Loc) : Fin (r + 1) → ℝ → A :=
  fun a s => if cloc ⌊s⌋₊ a ∈ Ξ then h a s else 0

/-- The terms of the Hamiltonian during the time step `j`, as functions of the time `s ∈ [0, 1]`
elapsed in the step, with the interaction switched off outside `Ξ`. Unlike `switchOff`, they are
continuous when the terms of the Hamiltonian are. -/
noncomputable def blockTerms (Ξ : Finset Loc) (j : ℕ) : Fin (r + 3) → ℝ → A :=
  fun i s => fullTerms HS HB (fun a s => if cloc j a ∈ Ξ then h a s else 0) i (j + s)

/-- **The evolution with the interaction switched off outside `Ξ`**: the time-ordered product
over the `D` time steps of `𝒯 exp (-i ∫ (H_S + H_B + ∑_{a, cloc j a ∈ Ξ} H_a))` over the step
`j`. The locations outside `Ξ` evolve ideally. -/
noncomputable def switchedEvolution (D : ℕ) (Ξ : Finset Loc) : A :=
  tprod (fun j => timeOrderedExp (fun s => ∑ i, blockTerms HS HB h cloc Ξ j i s) 1) D

/-- **The limit fault-path operators** `W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ`, `U^Ξ` the
evolution with the interaction switched off outside `Ξ`. -/
noncomputable def limitW (D : ℕ) (Ω : Finset Loc) : A :=
  ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • switchedEvolution HS HB h cloc D Ξ

theorem stepExp_zero (Δ : ℝ) : stepExp (0 : A) Δ = 1 := by
  simp [stepExp]

/-- At the fine step `1 / K`, the interaction factors of the switched-off model are those of the
model at the fine-grained locations of `Ξ`, and `1` elsewhere. -/
theorem fineX_switchOff {D K : ℕ} (hD : 1 ≤ D) (Ξ : Finset Loc) (k : Fin (D * K * (r + 1))) :
    fineX (switchOff h cloc Ξ) D K k = if fineLoc cloc D K k ∈ Ξ then fineX h D K k else 1 := by
  have hfl : ⌊ftime r D K k⌋₊ = fstep r (D * K) k / K := by
    rw [ftime, fineΔ_eq hD, ← div_eq_mul_one_div, Nat.floor_div_eq_div]
  unfold fineX switchOff fineLoc
  rw [hfl]
  split_ifs
  · rfl
  · exact stepExp_zero _

/-- At every fine step, the fault-path operators of the fault paths inside `Ω` sum to the split
Riemann product of the model with the interaction switched off outside `Ω`. -/
theorem sum_subset_fineW [Finite Loc] {D : ℕ} (hD : 1 ≤ D) (K : ℕ) (Ω : Finset Loc) :
    ∑ Ξ ∈ Ω.powerset, fineW HS HB h cloc D K Ξ =
      splitRiemann (fullTerms HS HB (switchOff h cloc Ω)) D (D * K) := by
  unfold fineW
  rw [sum_subset_fineWeight, ← fineEvolution_apply HS HB (switchOff h cloc Ω) D K]
  congr 1
  funext k
  rw [fineX_switchOff h cloc hD]

omit [CStarAlgebra A] [DecidableEq Loc] in
theorem fullTerms_congr {h₁ h₂ : Fin (r + 1) → ℝ → A} {s : ℝ} (hh : ∀ a, h₁ a s = h₂ a s)
    (i : Fin (r + 3)) : fullTerms HS HB h₁ i s = fullTerms HS HB h₂ i s := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun a => ?_) i) i
  · rfl
  · rfl
  · simp [fullTerms, hh]

omit [DecidableEq Loc] in
/-- **A split Riemann product over `D` time steps is the product of `D` blocks of one time
step**, each with `K` fine steps. -/
theorem splitRiemann_mul_eq_tprod {n : ℕ} (F : Fin n → ℝ → A) {D : ℕ} (hD : 1 ≤ D) (K : ℕ) :
    splitRiemann F D (D * K) =
      tprod (fun j => splitRiemann (fun i s => F i (j + s)) 1 K) D := by
  unfold splitRiemann
  rw [tprod_mul]
  refine tprod_congr fun j _ => tprod_congr fun k hk => ?_
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hΔ : (D : ℝ) / ((D * K : ℕ) : ℝ) = 1 / K := by
    push_cast
    field_simp
  rw [hΔ]
  unfold splitStep
  congr 1
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  congr 2
  push_cast
  field_simp

/-- In the time step `j`, the switched-off model is the continuous block model. -/
theorem splitRiemann_switchOff_block (Ξ : Finset Loc) (j K : ℕ) :
    splitRiemann (fun i s => fullTerms HS HB (switchOff h cloc Ξ) i (j + s)) 1 K =
      splitRiemann (blockTerms HS HB h cloc Ξ j) 1 K := by
  unfold splitRiemann
  refine tprod_congr fun k hk => ?_
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  unfold splitStep
  congr 1
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  congr 1
  unfold blockTerms
  refine fullTerms_congr HS HB (fun a => ?_) i
  have hs0 : (0 : ℝ) ≤ k * (1 / K) := by positivity
  have hs1 : (k : ℝ) * (1 / K) < 1 := by
    rw [mul_one_div, div_lt_one hK]
    exact_mod_cast hk
  have hfl : ⌊(j : ℝ) + k * (1 / K)⌋₊ = j := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  simp only [switchOff, one_div] at hfl ⊢
  rw [hfl]

omit [DecidableEq Loc] in
theorem continuousOn_blockTerms [DecidableEq Loc] {D : ℕ}
    (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ))) (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ)))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ))) (Ξ : Finset Loc) {j : ℕ} (hj : j < D)
    (i : Fin (r + 3)) : ContinuousOn (blockTerms HS HB h cloc Ξ j i) (Set.Icc 0 1) := by
  have hch' : ∀ a, ContinuousOn (fun s => if cloc j a ∈ Ξ then h a s else 0)
      (Set.Icc 0 (D : ℝ)) := by
    intro a
    split_ifs
    · exact hch a
    · exact continuousOn_const
  have hjD : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact (continuousOn_fullTerms HS HB _ hcS hcB hch' i).comp
    (continuous_const.add continuous_id : Continuous fun s : ℝ => (j : ℝ) + s).continuousOn
      fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩

omit [DecidableEq Loc] in
theorem tendsto_tprod {ι : Type*} {l : Filter ι} {f : ι → ℕ → A} {g : ℕ → A} :
    ∀ D : ℕ, (∀ j < D, Filter.Tendsto (fun x => f x j) l (nhds (g j))) →
      Filter.Tendsto (fun x => tprod (f x) D) l (nhds (tprod g D))
  | 0, _ => tendsto_const_nhds
  | D + 1, hf => by
    simp only [tprod_succ]
    exact (hf D (by omega)).mul (tendsto_tprod D fun j hj => hf j (by omega))

variable {HS HB h cloc} [Nontrivial A]

/-- **The operators of the fault paths inside `Ω` converge to the evolution with the interaction
switched off outside `Ω`**, along the full sequence of fine steps `1 / K`. -/
theorem tendsto_sum_subset_fineW [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ))) (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ)))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ))) (Ω : Finset Loc) :
    Filter.Tendsto (fun K => ∑ Ξ ∈ Ω.powerset, fineW HS HB h cloc D K Ξ) Filter.atTop
      (nhds (switchedEvolution HS HB h cloc D Ω)) := by
  have heq : (fun K => ∑ Ξ ∈ Ω.powerset, fineW HS HB h cloc D K Ξ) = fun K =>
      tprod (fun j => splitRiemann (blockTerms HS HB h cloc Ω j) 1 K) D := by
    funext K
    rw [sum_subset_fineW HS HB h cloc hD, splitRiemann_mul_eq_tprod _ hD]
    exact tprod_congr fun j _ => splitRiemann_switchOff_block HS HB h cloc Ω j K
  rw [heq]
  refine tendsto_tprod D fun j hj => ?_
  exact tendsto_splitRiemann zero_le_one (continuousOn_blockTerms HS HB h cloc hcS hcB hch Ω hj)

/-- **Lemma 15.6: the limit `Δ → 0` of the fault-path operators exists** (eqs. (15.39),
(15.49)): along the full sequence of fine steps `1 / K`, `W_{Ω,1/K} → W_Ω = limitW`, with
`W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ`. -/
theorem tendsto_fineW [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ))) (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ)))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ))) (Ω : Finset Loc) :
    Filter.Tendsto (fun K => fineW HS HB h cloc D K Ω) Filter.atTop
      (nhds (limitW HS HB h cloc D Ω)) := by
  have heq : (fun K => fineW HS HB h cloc D K Ω) = fun K => ∑ Ξ ∈ Ω.powerset,
      (-1 : ℤ) ^ (#Ω - #Ξ) • ∑ Ξ' ∈ Ξ.powerset, fineW HS HB h cloc D K Ξ' := by
    funext K
    exact (sum_powerset_neg_one_pow_smul_sum _ Ω).symm
  rw [heq]
  exact tendsto_finsetSum _ fun Ξ _ =>
    (tendsto_sum_subset_fineW hD hcS hcB hch Ξ).const_smul _

/-- **`W_Ω` performs the ideal operation outside `Ω`** (Lemma 15.6): the limit operators of the
fault paths inside `Ω` sum to the evolution in which the interaction is switched off outside `Ω`,
`∑_{Ξ ⊆ Ω} W_Ξ = U^Ω`. -/
theorem sum_subset_limitW [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ))) (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ)))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ))) (Ω : Finset Loc) :
    ∑ Ξ ∈ Ω.powerset, limitW HS HB h cloc D Ξ = switchedEvolution HS HB h cloc D Ω :=
  tendsto_nhds_unique (tendsto_finsetSum _ fun Ξ _ => tendsto_fineW hD hcS hcB hch Ξ)
    (tendsto_sum_subset_fineW hD hcS hcB hch Ω)

/-- **Eq. (15.39) in the limit**: `U = ∑_Ω W_Ω`, `U = 𝒯 exp (-i ∫₀ᴰ H)`. -/
theorem sum_limitW [Fintype Loc] {D : ℕ} (hD : 1 ≤ D)
    (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ))) (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ)))
    (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ))) :
    ∑ Ω, limitW HS HB h cloc D Ω = timeOrderedExp (fun s => HS s + HB s + ∑ a, h a s) D := by
  have h1 : Filter.Tendsto (fun K => ∑ Ω, fineW HS HB h cloc D K Ω) Filter.atTop
      (nhds (∑ Ω, limitW HS HB h cloc D Ω)) :=
    tendsto_finsetSum _ fun Ω _ => tendsto_fineW hD hcS hcB hch Ω
  have h2 : (fun K => ∑ Ω, fineW HS HB h cloc D K Ω) =
      fun K => splitRiemann (fullTerms HS HB h) D (D * K) := by
    funext K
    unfold fineW
    rw [sum_fineWeight]
    exact fineEvolution_apply HS HB h D K
  have hDK : Filter.Tendsto (fun K : ℕ => D * K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun K => Nat.le_mul_of_pos_left K hD) Filter.tendsto_id
  have h3 := (tendsto_splitRiemann (Nat.cast_nonneg D)
    (continuousOn_fullTerms HS HB h hcS hcB hch)).comp hDK
  rw [h2] at h1
  rw [tendsto_nhds_unique h1 h3]
  congr 1
  funext s
  exact sum_fullTerms HS HB h s

omit [Nontrivial A] in
/-- **`W_Ω` depends only on the interaction at the locations of `Ω`** (Lemma 15.6, "performs the
correct ideal operation at locations `L ∉ Ω`"): two models whose interaction terms agree at all
the (time step, term) pairs belonging to locations of `Ω` have the same limit operator `W_Ω`;
the interaction elsewhere (in particular, switching it off) does not matter. -/
theorem limitW_congr {h' : Fin (r + 1) → ℝ → A} {D : ℕ} {Ω : Finset Loc}
    (hh : ∀ j < D, ∀ a, cloc j a ∈ Ω → ∀ s ∈ Set.Icc (0 : ℝ) 1, h a (j + s) = h' a (j + s)) :
    limitW HS HB h cloc D Ω = limitW HS HB h' cloc D Ω := by
  unfold limitW switchedEvolution
  refine sum_congr rfl fun Ξ hΞ => ?_
  congr 1
  refine tprod_congr fun j hj => ?_
  unfold timeOrderedExp
  congr 1
  funext N
  unfold riemann
  refine tprod_congr fun k hk => ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : (k : ℝ) * (1 / N) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_one hN]
    exact_mod_cast hk.le
  congr 2
  refine sum_congr rfl fun i _ => ?_
  unfold blockTerms
  refine fullTerms_congr HS HB (fun a => ?_) i
  split_ifs with ha
  · exact hh j hj a (mem_powerset.mp hΞ ha) _ hs
  · rfl

omit [CStarAlgebra A] [DecidableEq Loc] [Nontrivial A] in
/-- The fine-step rates `m_L η e^{η / K}` tend to the rates `m_L η` of Lemma 15.6. -/
theorem tendsto_prod_rate (S : Finset Loc) (m : Loc → ℝ) (η : ℝ) :
    Filter.Tendsto (fun K : ℕ => ∏ L ∈ S, m L * η * Real.exp (η / ((K + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (∏ L ∈ S, m L * η)) := by
  refine tendsto_finsetProd S fun L _ => ?_
  have hinv : Filter.Tendsto (fun K : ℕ => η / ((K + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul η
    rw [mul_zero] at h1
    refine h1.congr fun K => ?_
    push_cast
    ring
  have h2 := ((Real.continuous_exp.tendsto 0).comp hinv).const_mul (m L * η)
  rw [Real.exp_zero, mul_one] at h2
  exact h2

/-- **Eq. (15.42) for the limit operators**: the `W_Ω` are locally bounded with the rate `m_L η`
at the location `L`, `m_L` its number of (time step, term) pairs. -/
theorem isLocallyBounded_limitW [Fintype Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ)))
    (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ))) (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ)))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    IsLocallyBounded (limitW HS HB h cloc D) fun L => locCount cloc D L * η := by
  intro S
  have hf : Filter.Tendsto (fun K : ℕ => ‖∑ Ω with S ⊆ Ω, fineW HS HB h cloc D (K + 1) Ω‖)
      Filter.atTop (nhds ‖∑ Ω with S ⊆ Ω, limitW HS HB h cloc D Ω‖) :=
    ((tendsto_finsetSum _ fun Ω _ => tendsto_fineW hD hcS hcB hch Ω).comp
      (Filter.tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto_of_tendsto' hf (tendsto_prod_rate S _ η) fun K => ?_
  exact (isLocallyBounded_fineW HS HB h cloc hD (Nat.succ_pos K) hHS hHB hh hη).2 S

/-- **Eq. (15.40) for the limit operators**: `‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η`, which is `(m p) ^ |Ω|`
for locations of at most `m` (time step, qubit) pairs and noise strength `p`. -/
theorem norm_limitW_le [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ)))
    (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ))) (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ)))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) (Ω : Finset Loc) :
    ‖limitW HS HB h cloc D Ω‖ ≤ ∏ L ∈ Ω, locCount cloc D L * η := by
  have hf : Filter.Tendsto (fun K : ℕ => ‖fineW HS HB h cloc D (K + 1) Ω‖) Filter.atTop
      (nhds ‖limitW HS HB h cloc D Ω‖) :=
    ((tendsto_fineW hD hcS hcB hch Ω).comp (Filter.tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto_of_tendsto' hf (tendsto_prod_rate Ω _ η) fun K => ?_
  have hM : ∀ y, ‖fineEvolution (r := r) HS HB D (K + 1) y‖ ≤ ∏ k, ‖y k‖ :=
    norm_interleavedProduct_le fun k => norm_fineG_le HS HB hHS hHB k
  refine (norm_fineWeight_le _ hM _ _ (fun k => norm_stepExp_le_one (hh _ _) _) Ω).trans
    (prod_le_prod₀ (fun L _ => sum_nonneg fun _ _ => norm_nonneg _) fun L _ => ?_)
  exact sum_fineX_sub_one_le h cloc hD (Nat.succ_pos K) hη L

end Hamiltonian

/-! ### Lemma 15.6 in the limit for the error models of Definition 15.2 -/

section ModelLimit

open scoped Matrix.Norms.L2Operator

variable {Q B : Type*} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Lemma 15.6 for a `1`-local non-Markovian error model, in the limit** (Definition 15.2,
eqs. (15.39)-(15.42)). Let the Hamiltonian terms be continuous, the noise strength at most `η`
during the `D ≥ 1` time steps, and `cloc τ q` the location containing the qubit `q` at the time
step `τ`; let `e` enumerate the qubits. Then the fault-path operators `W_{Ω,1/K}` converge, along
the full sequence `K → ∞`, to operators `W_Ω` such that
* `∑_Ω W_Ω = 𝒯 exp (-i ∫₀ᴰ H)` (eq. (15.39));
* for every `Ω`, `∑_{Ξ ⊆ Ω} W_Ξ` is the evolution with the system-bath interaction switched off
  at the locations outside `Ω`: `W_Ω` performs the ideal operation outside `Ω`;
* `‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η` (eq. (15.40)) and `‖∑_{Ξ ⊇ S} W_Ξ‖ ≤ ∏_{L ∈ S} m_L η`
  (eq. (15.42)), `m_L` the number of (time step, qubit) pairs of `L`. -/
theorem Model.tendsto_faultPathExpansion (M : Model Q B) (hM : M.IsLocal 1) {D : ℕ} (hD : 1 ≤ D)
    (hcS : ContinuousOn M.HS (Set.Icc 0 (D : ℝ))) (hcB : ContinuousOn M.HB (Set.Icc 0 (D : ℝ)))
    (hcT : ∀ T, ContinuousOn (M.HT T) (Set.Icc 0 (D : ℝ))) {η : ℝ}
    (hη : ∀ s ∈ Set.Icc (0 : ℝ) D, M.strengthAt s ≤ η) {Loc : Type*} [Fintype Loc]
    [DecidableEq Loc] (cloc : ℕ → Q → Loc) {r : ℕ} (e : Q ≃ Fin (r + 1)) :
    let h : Fin (r + 1) → ℝ → Matrix (Idx Q B) (Idx Q B) ℂ := fun a => M.HT {e.symm a}
    let cl : ℕ → Fin (r + 1) → Loc := fun τ a => cloc τ (e.symm a)
    (∀ Ω, Filter.Tendsto (fun K => fineW M.HS M.HB h cl D K Ω) Filter.atTop
        (nhds (limitW M.HS M.HB h cl D Ω))) ∧
      ∑ Ω, limitW M.HS M.HB h cl D Ω = timeOrderedExp M.H D ∧
      (∀ Ω, ∑ Ξ ∈ Ω.powerset, limitW M.HS M.HB h cl D Ξ = switchedEvolution M.HS M.HB h cl D Ω) ∧
      (∀ Ω, ‖limitW M.HS M.HB h cl D Ω‖ ≤
        ∏ L ∈ Ω, #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) * η) ∧
      IsLocallyBounded (limitW M.HS M.HB h cl D) fun L =>
        #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) * η := by
  intro h cl
  have hsa : ∀ (X : ℝ → Matrix (Idx Q B) (Idx Q B) ℂ), (∀ s, (X s).IsHermitian) →
      ∀ s, IsSelfAdjoint (X s) := fun X hX s => hX s
  have hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ)) := fun a => hcT _
  have hηa : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η :=
    fun a s hs => (M.norm_HT_le_strengthAt _ s).trans (hη s hs)
  have hcount : ∀ L, (locCount cl D L : ℝ) =
      #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) := by
    intro L
    unfold locCount
    congr 1
    refine card_nbij' (fun p => (p.1, e.symm p.2)) (fun p => (p.1, e p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
      exact hp
    · intro p hp
      simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
      simpa [cl] using hp
    · intro p _
      simp
    · intro p _
      simp
  refine ⟨tendsto_fineW hD hcS hcB hch, ?_, sum_subset_limitW hD hcS hcB hch, fun Ω => ?_,
    fun S => ?_⟩
  · rw [sum_limitW hD hcS hcB hch]
    congr 1
    funext s
    rw [Model.H, Model.HSB_eq_sum_singleton hM s]
    congr 1
    exact Equiv.sum_comp e.symm fun q => M.HT {q} s
  · refine (norm_limitW_le hD (hsa _ M.isHermitian_HS) (hsa _ M.isHermitian_HB)
      (fun a s => M.isHermitian_HT _ s) hcS hcB hch hηa Ω).trans (le_of_eq ?_)
    exact prod_congr rfl fun L _ => by rw [hcount L]
  · refine (isLocallyBounded_limitW hD (hsa _ M.isHermitian_HS) (hsa _ M.isHermitian_HB)
      (fun a s => M.isHermitian_HT _ s) hcS hcB hch hηa S).trans (le_of_eq ?_)
    exact prod_congr rfl fun L _ => by simp only [hcount L]

end ModelLimit

/-! ## Part 4: the compiling budget with the overhead of concatenation -/

section Compiling

open CompilingBudget SolovayKitaev

/-- **Choosing the level of concatenation** (Theorem 10.4, eqs. (14.57)-(14.58)): with the level
rates `p_l = (c p) ^ (2 ^ l) / c` of a tower with level map `q ↦ c q ^ 2` below threshold, the
level `l = ⌈log₂ x⌉`, `x = max 1 (log (M / (c ε)) / log (1 / (c p)))`, makes `p_l M ≤ ε`, and
its size factor `B ^ l` is at most `B x ^ (log₂ B)`. -/
theorem exists_level_rate_mul_le {c p : ℝ} (hc : 0 < c) (hp : 0 < p) (hcp : c * p < 1) {B : ℝ}
    (hB : 1 ≤ B) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ l : ℕ, (c * p) ^ (2 ^ l) / c * M ≤ ε ∧
      B ^ l ≤ B * max 1 (Real.log (M / (c * ε)) / Real.log (1 / (c * p))) ^ Real.logb 2 B := by
  set x := max 1 (Real.log (M / (c * ε)) / Real.log (1 / (c * p))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set l := ⌈Real.logb 2 x⌉₊ with hl
  have h2l : x ≤ ((2 ^ l : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((l : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = ((2 ^ l : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  have hcp0 : 0 < c * p := mul_pos hc hp
  have hδ : 0 < c * ε / M := by positivity
  have hlog : Real.log (c * ε / M) / Real.log (c * p) ≤ ((2 ^ l : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans h2l)
    have h1 : Real.log (c * ε / M) = -Real.log (M / (c * ε)) := by
      rw [← Real.log_inv, inv_div]
    have h2 : Real.log (c * p) = -Real.log (1 / (c * p)) := by
      rw [← Real.log_inv, one_div, inv_inv]
    rw [h1, h2, neg_div_neg_eq]
  have hpow := pow_le_of_log_div_log_le hcp0 hcp hδ hlog
  refine ⟨l, ?_, pow_natCeil_logb_le one_lt_two hB hx1⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  calc (c * p) ^ 2 ^ l * M ≤ c * ε / M * M := mul_le_mul_of_nonneg_right hpow hM.le
    _ = ε * c := by field_simp

/-- **The compiling budget composed with the concatenation overhead** (Gottesman, Sections
15.1.1-15.1.2 with Theorem 10.4). There is a constant `K` such that for every circuit of `T`
single-qubit gates and every accuracy `0 < ε ≤ 1`, and every concatenated tower with level rates
`p_l = (c p) ^ (2 ^ l) / c` below threshold (`c p < 1`) and size factor `B ≥ 1` per level:
* the gates are compiled into Clifford + `T` words of length at most `m_δ = K log^κ (2T/ε)`;
* a level `l` is chosen with size factor `B ^ l ≤ B x ^ (log₂ B)`,
  `x = max 1 (log (4 T m_δ / (c ε)) / log (1 / (c p)))`, polylogarithmic in `T / ε`;
* if the level-`l` simulation of the `∑ |w_i| ≤ T m_δ` logical gates fails with probability
  `q ≤ p_l ∑ |w_i|` (the guarantee of Theorem 10.4 for the tower), its output distribution is
  within `ε` of the ideal one.
The total overhead per gate is `m_δ B ^ l = polylog (T / ε)`. -/
theorem cliffordT_compiled_overhead :
    ∃ K : ℝ, ∀ (T : ℕ) (U : Fin T → Matrix.specialUnitaryGroup F2 ℂ) (ε : ℝ), 0 < T → 0 < ε →
      ε ≤ 1 → ∀ {c p B : ℝ}, 0 < c → 0 < p → c * p < 1 → 1 ≤ B →
      ∃ (w : Fin T → List (Matrix.specialUnitaryGroup F2 ℂ)) (l : ℕ),
        (∀ i, IsWord cliffordTGateSet (w i)) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        B ^ l ≤ B * max 1 (Real.log (4 * (T * (K * Real.log (2 * T / ε) ^ skExponent)) /
          (c * ε)) / Real.log (1 / (c * p))) ^ Real.logb 2 B ∧
        ∀ (ψ : EuclideanSpace ℂ F2), ‖ψ‖ = 1 →
          ∀ (D' D'' : F2 → ℝ) (q : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
            q ≤ (c * p) ^ (2 ^ l) / c * ∑ i, ((w i).length : ℝ) →
            D'' = born (circuitOut (List.ofFn fun i =>
              (((w i).prod : Matrix.specialUnitaryGroup F2 ℂ) : Matrix F2 F2 ℂ)).prod ψ) →
            totalVariationDistance (fun x => q * D' x + (1 - q) * D'' x)
              (born (circuitOut (List.ofFn fun i =>
                (U i : Matrix F2 F2 ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := cliffordT_compiled_statDist_lt
  refine ⟨K, fun T U ε hT hε hε1 c p B hc hp hcp hB => ?_⟩
  obtain ⟨w, hw, hlen, hprop⟩ := hK T U ε hT hε hε1
  set M := (T : ℝ) * (K * Real.log (2 * T / ε) ^ skExponent) with hMdef
  have hpl : ∃ l : ℕ, (c * p) ^ (2 ^ l) / c * M < ε / 2 ∧
      B ^ l ≤ B * max 1 (Real.log (4 * M / (c * ε)) / Real.log (1 / (c * p))) ^
        Real.logb 2 B := by
    rcases le_or_gt M 0 with hM | hM
    · refine ⟨0, ?_, ?_⟩
      · have : (c * p) ^ (2 ^ 0) / c * M ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hM
        linarith
      · have h1 : (1 : ℝ) ≤ max 1 (Real.log (4 * M / (c * ε)) / Real.log (1 / (c * p))) ^
            Real.logb 2 B :=
          Real.one_le_rpow (le_max_left _ _) (Real.logb_nonneg one_lt_two hB)
        rw [pow_zero]
        nlinarith
    · obtain ⟨l, h1, h2⟩ := exists_level_rate_mul_le hc hp hcp hB hM (by positivity : 0 < ε / 4)
      refine ⟨l, by linarith, h2.trans (le_of_eq ?_)⟩
      congr 4
      field_simp
  obtain ⟨l, hl1, hl2⟩ := hpl
  refine ⟨w, l, hw, hlen, hl2, fun ψ hψ D' D'' q hD' hq0 hq1 hq hD'' => ?_⟩
  refine (hprop ψ hψ).2 D' D'' q ((c * p) ^ (2 ^ l) / c) hD' hq0 hq1 hq hD'' ?_
  calc (c * p) ^ (2 ^ l) / c * (T * (K * Real.log (2 * T / ε) ^ skExponent))
      = (c * p) ^ (2 ^ l) / c * M := rfl
    _ < ε / 2 := hl1

end Compiling

end NonMarkovianLimit
