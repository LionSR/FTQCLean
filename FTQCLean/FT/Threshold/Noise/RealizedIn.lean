/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AccuracyTheorem

/-!
# One noise class inside another

A `NoisyCircuit` sees a circuit through its realizations. Two descriptions of the same circuit,
or of a circuit and a larger one that contains it, are compared here by their realizations:
the statements about noise on the second description then hold for the first.

* `N.RealizedIn N'`: every realization of `N` has the outcome distribution of a realization of
  `N'` with the same fault path.
* `N.RealizedAlong N' e S₀`: the location `l` of `N` is the location `e l` of `N'`, and the
  realizations of `N` are realizations of `N'` in which, besides the images of the faults, the
  locations of `S₀` may be faulty. The locations of `S₀` are those `N'` adds to carry what is
  not a fault of `N`, for instance the preparation of an arbitrary initial state.

## Main statements

* `AdvNoise.exists_out_eq_law`, `AdvNoise.statDist_law_le`: the same for any distribution attached
  to the realizations of a noisy circuit, such as the physical outcome distribution of a fault
  pattern, that another circuit realizes.
* `NoisyCircuit.RealizedAlong.exists_advNoise`, `NoisyCircuit.RealizedIn.exists_advNoise`:
  adversarial noise on `N` has the outcome distribution of adversarial noise on `N'` with the
  same rates (and rate one on `S₀`).
* `NoisyCircuit.RealizedAlong.statDist_le`, `NoisyCircuit.RealizedIn.statDist_le`: an accuracy
  bound for `N'` is one for `N`.
* `NoisyCircuit.RealizedIn.levelReduces`, `NoisyCircuit.RealizedIn.toleratesRate`,
  `LevelReduction.transport`: level reductions and tolerated rates of `N'` are those of `N`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 14.1, Section 14.3.
-/

open Finset

universe u u' v v' w w' w''

namespace AdvNoise

variable {Loc : Type u} [DecidableEq Loc] {Out : Type v} [Fintype Out] {Out₁ : Type v'}
  [Fintype Out₁] {N₁ : NoisyCircuit.{u, v', w} Loc Out₁} {N : NoisyCircuit.{u, v, w'} Loc Out}
  {I : Type*} [Fintype I]

/-- **Noise read out by a law is noise on a circuit that realizes the law**: if the distribution
`law r` attached to every realization `r` of `N₁` is the outcome distribution of a realization of
`N` with the same fault path, then the mixture of the laws of the realizations of an adversarial
noise on `N₁` is the outcome distribution of adversarial noise on `N` with the same rates. -/
theorem exists_out_eq_law (ν : AdvNoise N₁ I)
    (law : ∀ ⦃Φ : Finset Loc⦄, N₁.Real Φ → Out → ℝ)
    (h : ∀ ⦃Φ : Finset Loc⦄ (r : N₁.Real Φ), ∃ r' : N.Real Φ, N.out r' = law r) :
    ∃ ν' : AdvNoise N I,
      (ν'.out = fun x => ∑ i, ν.w i * law (ν.real i) x) ∧ ν'.rate = ν.rate := by
  choose rs hrs using fun i => h (ν.real i)
  refine ⟨⟨ν.w, ν.w_nonneg, ν.w_sum, ν.path, rs, ν.rate, ν.sum_superset_le⟩,
    funext fun o => ?_, rfl⟩
  exact Finset.sum_congr rfl fun i _ => congrArg (ν.w i * ·) (congrFun (hrs i) o)

/-- **An accuracy bound for the circuit `N` is one for a law it realizes**: if all noise on `N`
with the rates `p` has an outcome distribution within `ε` of `D`, so has the mixture of the laws
of the realizations of every noise on `N₁` with these rates. For instance `N₁` has fault patterns
fixed in advance, `law` is the physical outcome distribution, and the faults of `N` may depend on
the record of the computation. -/
theorem statDist_law_le (ν : AdvNoise N₁ I)
    (law : ∀ ⦃Φ : Finset Loc⦄, N₁.Real Φ → Out → ℝ)
    (h : ∀ ⦃Φ : Finset Loc⦄ (r : N₁.Real Φ), ∃ r' : N.Real Φ, N.out r' = law r)
    {D : Out → ℝ} {p : Loc → ℝ} {ε : ℝ}
    (h' : ∀ ν' : AdvNoise N I, (∀ L, ν'.rate L ≤ p L) → statDist ν'.out D ≤ ε)
    (hν : ∀ L, ν.rate L ≤ p L) :
    statDist (fun x => ∑ i, ν.w i * law (ν.real i) x) D ≤ ε := by
  obtain ⟨ν', ho, hr⟩ := ν.exists_out_eq_law law h
  rw [← ho]
  exact h' ν' fun L => by rw [hr]; exact hν L

end AdvNoise

namespace NoisyCircuit

variable {Loc : Type u} {Loc' : Type u'} {Out : Type v} [Fintype Out]

/-- **Every realization of `N` has the outcome distribution of a realization of `N'`** with the
same fault path. -/
def RealizedIn (N : NoisyCircuit.{u, v, w} Loc Out) (N' : NoisyCircuit.{u, v, w'} Loc Out) :
    Prop :=
  ∀ ⦃Φ : Finset Loc⦄ (r : N.Real Φ), ∃ r' : N'.Real Φ, N'.out r' = N.out r

/-- **Every realization of `N` has the outcome distribution of a realization of `N'`** whose
faults are confined to the images of the faults along `e : Loc ↪ Loc'` and to the locations of
`S₀`. -/
def RealizedAlong [DecidableEq Loc'] (N : NoisyCircuit.{u, v, w} Loc Out)
    (N' : NoisyCircuit.{u', v, w'} Loc' Out) (e : Loc ↪ Loc') (S₀ : Finset Loc') : Prop :=
  ∀ ⦃Φ : Finset Loc⦄ (r : N.Real Φ), ∃ (Φ' : Finset Loc') (r' : N'.Real Φ'),
    Φ' ⊆ S₀ ∪ Φ.map e ∧ N'.out r' = N.out r

namespace RealizedIn

variable {N : NoisyCircuit.{u, v, w} Loc Out} {N' : NoisyCircuit.{u, v, w'} Loc Out}

theorem refl (N : NoisyCircuit.{u, v, w} Loc Out) : N.RealizedIn N :=
  fun _ r => ⟨r, rfl⟩

theorem trans {N'' : NoisyCircuit.{u, v, w''} Loc Out} (h : N.RealizedIn N')
    (h' : N'.RealizedIn N'') : N.RealizedIn N'' := fun _ r => by
  obtain ⟨r', hr'⟩ := h r
  obtain ⟨r'', hr''⟩ := h' r'
  exact ⟨r'', hr''.trans hr'⟩

/-- Along the identity, with no additional fault. -/
theorem realizedAlong [DecidableEq Loc] (h : N.RealizedIn N') :
    N.RealizedAlong N' (Function.Embedding.refl Loc) ∅ := fun Φ r => by
  obtain ⟨r', hr'⟩ := h r
  exact ⟨Φ, r', by rw [map_refl, empty_union], hr'⟩

/-- A realization inside one that is contained in a larger circuit. -/
theorem trans_realizedAlong {Loc' : Type u'} [DecidableEq Loc']
    {N'' : NoisyCircuit.{u', v, w''} Loc' Out} {e : Loc ↪ Loc'} {S₀ : Finset Loc'}
    (h : N.RealizedIn N') (h' : N'.RealizedAlong N'' e S₀) : N.RealizedAlong N'' e S₀ :=
  fun _ r => by
    obtain ⟨r', hr'⟩ := h r
    obtain ⟨Φ', r'', hΦ, hr''⟩ := h' r'
    exact ⟨Φ', r'', hΦ, hr''.trans hr'⟩

variable [DecidableEq Loc] {I : Type*} [Fintype I]

/-- **Adversarial noise on `N` is adversarial noise on `N'`**, with the same outcome
distribution and the same rates. -/
theorem exists_advNoise (h : N.RealizedIn N') (ν : AdvNoise N I) :
    ∃ ν' : AdvNoise N' I, ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  ν.exists_out_eq_law (fun _ r => N.out r) h

/-- Noise of rate `q` on `N` is noise of rate `q` on `N'`. -/
theorem levelReduces (h : N.RealizedIn N') (q : ℝ) : LevelReduces I N N' q q := fun ν hν => by
  obtain ⟨ν', ho, hr⟩ := h.exists_advNoise ν
  exact ⟨ν', ho, fun L => by rw [hr]; exact hν L⟩

/-- **An accuracy bound for `N'` is one for `N`**: if all noise with the rates `p` on `N'` has an
outcome distribution within `ε` of `D`, so has all noise with the rates `p` on `N`. -/
theorem statDist_le (h : N.RealizedIn N') {D : Out → ℝ} {p : Loc → ℝ} {ε : ℝ}
    (h' : ∀ ν' : AdvNoise N' I, (∀ L, ν'.rate L ≤ p L) → statDist ν'.out D ≤ ε)
    (ν : AdvNoise N I) (hν : ∀ L, ν.rate L ≤ p L) : statDist ν.out D ≤ ε :=
  ν.statDist_law_le (fun _ r => N.out r) h h' hν

end RealizedIn

/-- **The rates tolerated by a tower are tolerated by every tower realized in it**, when the two
simulated circuits have the same ideal outcome distribution. -/
theorem RealizedIn.toleratesRate {Loc : ℕ → Type u} [∀ k, DecidableEq (Loc k)] {I : Type*}
    [Fintype I] {N : ∀ k, NoisyCircuit.{u, v, w} (Loc k) Out}
    {N' : ∀ k, NoisyCircuit.{u, v, w'} (Loc k) Out} (h : ∀ k, (N k).RealizedIn (N' k))
    (h0 : (N' 0).ideal = (N 0).ideal) {p : ℝ} (hN' : ToleratesRate I N' p) :
    ToleratesRate I N p := fun ε hε => by
  obtain ⟨l₀, hl₀⟩ := hN' ε hε
  refine ⟨l₀, fun l hl => ?_⟩
  rw [← h0]
  exact (h l).statDist_le (hl₀ l hl)

namespace RealizedAlong

variable [DecidableEq Loc] [DecidableEq Loc'] {N : NoisyCircuit.{u, v, w} Loc Out}
  {N' : NoisyCircuit.{u', v, w'} Loc' Out} {e : Loc ↪ Loc'} {S₀ : Finset Loc'}
  {I : Type*} [Fintype I]

open scoped Classical in
/-- **Adversarial noise on `N` is adversarial noise on the circuit `N'` containing it**, with the
same outcome distribution: the rate of the image of a location is the rate of the location, the
locations of `S₀` have rate one, and the other locations of `N'` have rate zero. -/
theorem exists_advNoise (h : N.RealizedAlong N' e S₀) (ν : AdvNoise N I) :
    ∃ ν' : AdvNoise N' I, ν'.out = ν.out ∧ ∀ L, ν'.rate L =
      if L ∈ S₀ then 1 else if hL : ∃ l, e l = L then ν.rate hL.choose else 0 := by
  choose path' rs hpath hrs using fun i => h (ν.real i)
  let rate' : Loc' → ℝ := fun L =>
    if L ∈ S₀ then 1 else if hL : ∃ l, e l = L then ν.rate hL.choose else 0
  have hr0 : ∀ L, 0 ≤ rate' L := fun L => by
    change 0 ≤ if L ∈ S₀ then (1 : ℝ) else _
    split_ifs
    · exact zero_le_one
    · exact ν.rate_nonneg _
    · exact le_rfl
  refine ⟨⟨ν.w, ν.w_nonneg, ν.w_sum, path', rs, rate', fun S => ?_⟩, funext fun o => ?_,
    fun L => rfl⟩
  · by_cases hS : ∀ L ∈ S, L ∉ S₀ → ∃ l, e l = L
    · let T : Finset Loc := S.preimage e e.injective.injOn |>.filter fun l => e l ∉ S₀
      have hT : T.map e = S.filter fun L => L ∉ S₀ := by
        ext L
        simp only [T, mem_map, mem_filter, mem_preimage]
        constructor
        · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨l, rfl⟩ := hS L h1 h2
          exact ⟨l, ⟨h1, h2⟩, rfl⟩
      have hprod : ∏ L ∈ S, rate' L = ∏ l ∈ T, ν.rate l := by
        rw [← prod_filter_mul_prod_filter_not S fun L => L ∉ S₀, ← hT, prod_map,
          prod_eq_one fun L hL => ite_eq_left (not_not.1 (mem_filter.1 hL).2), mul_one]
        refine prod_congr rfl fun l hl => ?_
        have hex : ∃ l', e l' = e l := ⟨l, rfl⟩
        change (if e l ∈ S₀ then (1 : ℝ) else _) = _
        rw [ite_eq_right (mem_filter.1 hl).2, dite_eq_left hex,
          e.injective hex.choose_spec]
      rw [hprod]
      refine (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ν.w_nonneg i).trans
        (ν.sum_superset_le T)
      refine mem_filter.2 ⟨mem_univ i, fun l hl => ?_⟩
      have hl' := mem_filter.1 hl
      rcases mem_union.1 (hpath i ((mem_filter.1 hi).2 (mem_preimage.1 hl'.1))) with h1 | h1
      · exact absurd h1 hl'.2
      · obtain ⟨l', h2, h3⟩ := mem_map.1 h1
        exact e.injective h3 ▸ h2
    · push Not at hS
      obtain ⟨L, hL, hL0, hLe⟩ := hS
      rw [filter_eq_empty_iff.2 fun i _ hi => ?_, sum_empty]
      · exact prod_nonneg fun L _ => hr0 L
      · rcases mem_union.1 (hpath i (hi hL)) with h1 | h1
        · exact hL0 h1
        · obtain ⟨l, -, h3⟩ := mem_map.1 h1
          exact hLe l h3
  · exact Finset.sum_congr rfl fun i _ => congrArg (ν.w i * ·) (congrFun (hrs i) o)

/-- **An accuracy bound for the circuit `N'` containing `N` is one for `N`**: if all noise on `N'`
of rate at most `p` outside `S₀` (and arbitrary on `S₀`) has an outcome distribution within `ε`
of `D`, so has all noise of rate `p` on `N`. -/
theorem statDist_le (h : N.RealizedAlong N' e S₀) {D : Out → ℝ} {p ε : ℝ} (hp : 0 ≤ p)
    (h' : ∀ ν' : AdvNoise N' I, (∀ L ∉ S₀, ν'.rate L ≤ p) → statDist ν'.out D ≤ ε)
    (ν : AdvNoise N I) (hν : ∀ L, ν.rate L ≤ p) : statDist ν.out D ≤ ε := by
  classical
  obtain ⟨ν', ho, hr⟩ := h.exists_advNoise ν
  rw [← ho]
  refine h' ν' fun L hL => ?_
  rw [hr, ite_eq_right hL]
  split_ifs
  · exact hν _
  · exact hp

end RealizedAlong

end NoisyCircuit

/-- **A level reduction between two descriptions is one between the descriptions realized in
them**: if `N₁` is realized in `N₁'` and `N₀'` in `N₀`, a level reduction of `N₁'` to `N₀'` is a
level reduction of `N₁` to `N₀` with the same bad and malignant sets. -/
def LevelReduction.transport {Loc₁ Loc₀ Out : Type*} [Fintype Out]
    {N₁ : NoisyCircuit Loc₁ Out} {N₁' : NoisyCircuit Loc₁ Out} {N₀ : NoisyCircuit Loc₀ Out}
    {N₀' : NoisyCircuit Loc₀ Out}
    (R : LevelReduction N₁' N₀') (h₁ : N₁.RealizedIn N₁') (h₀ : N₀'.RealizedIn N₀) :
    LevelReduction N₁ N₀ where
  bad := R.bad
  malignant := R.malignant
  sim r := by
    obtain ⟨r₁, hr₁⟩ := h₁ r
    obtain ⟨r₀, hr₀⟩ := R.sim r₁
    obtain ⟨r, hr⟩ := h₀ r₀
    exact ⟨r, hr.trans (hr₀.trans hr₁)⟩
  exists_disjoint_witness := R.exists_disjoint_witness
