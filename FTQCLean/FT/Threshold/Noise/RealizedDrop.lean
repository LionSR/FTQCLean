/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Noise.RealizedIn

/-!
# A noise class realized in a class with fewer locations

Some locations of a circuit may be left out without changing its outcome distribution under
noise, for instance locations at the end that act on systems no later location reads. The
circuit with these locations dropped has fewer locations; the location `l'` of the smaller
circuit is the location `g l'` of the larger one, for an embedding `g`. A realization of the
larger circuit confined to the fault path `Φ` is then a realization of the smaller one confined
to the faults of `Φ` that are kept.

* `N.RealizedDrop N' g`: every realization of `N` confined to `Φ` has the outcome distribution
  of a realization of `N'` confined to the preimage of `Φ` under `g`.

This is the converse direction of `NoisyCircuit.RealizedAlong`, in which the smaller circuit is
realized in the larger one.

## Main statements

* `NoisyCircuit.RealizedDrop.exists_advNoise`: adversarial noise on `N` is adversarial noise on
  `N'` with the same outcome distribution, the location `l'` of `N'` taking the rate of `g l'`.
* `NoisyCircuit.RealizedDrop.statDist_le`, `NoisyCircuit.RealizedDrop.toleratesRate`: accuracy
  bounds and tolerated rates of `N'` are those of `N`.
* `LevelReduction.comapDrop`: a level reduction of `N'` is one of `N`, its malignant sets carried
  along `g`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 14.1, Section 14.3.
-/

open Finset

universe u u' v w w' w''

namespace NoisyCircuit

variable {Loc : Type u} {Loc' : Type u'} {Out : Type v} [Fintype Out]

/-- **Every realization of `N` has the outcome distribution of a realization of `N'` confined to
the kept faults**: the location `l'` of `N'` is the location `g l'` of `N`, the other locations of
`N` are dropped, and a realization of `N` confined to `Φ` has the outcome distribution of a
realization of `N'` confined to the locations of `Φ` that are kept. -/
def RealizedDrop (N : NoisyCircuit.{u, v, w} Loc Out) (N' : NoisyCircuit.{u', v, w'} Loc' Out)
    (g : Loc' ↪ Loc) : Prop :=
  ∀ ⦃Φ : Finset Loc⦄ (r : N.Real Φ), ∃ r' : N'.Real (Φ.preimage g g.injective.injOn),
    N'.out r' = N.out r

/-- A realization inside one whose locations may be dropped. -/
theorem RealizedIn.trans_realizedDrop {N : NoisyCircuit.{u, v, w} Loc Out}
    {N₁ : NoisyCircuit.{u, v, w''} Loc Out} {N' : NoisyCircuit.{u', v, w'} Loc' Out}
    {g : Loc' ↪ Loc} (h : N.RealizedIn N₁) (h' : N₁.RealizedDrop N' g) : N.RealizedDrop N' g :=
  fun _ r => by
    obtain ⟨r₁, hr₁⟩ := h r
    obtain ⟨r', hr'⟩ := h' r₁
    exact ⟨r', hr'.trans hr₁⟩

namespace RealizedDrop

variable {N : NoisyCircuit.{u, v, w} Loc Out} {N' : NoisyCircuit.{u', v, w'} Loc' Out}
  {g : Loc' ↪ Loc}

/-- Dropped locations, then a realization inside another class. -/
theorem trans_realizedIn {N'' : NoisyCircuit.{u', v, w''} Loc' Out} (h : N.RealizedDrop N' g)
    (h' : N'.RealizedIn N'') : N.RealizedDrop N'' g := fun _ r => by
  obtain ⟨r', hr'⟩ := h r
  obtain ⟨r'', hr''⟩ := h' r'
  exact ⟨r'', hr''.trans hr'⟩

variable [DecidableEq Loc] [DecidableEq Loc'] {I : Type*} [Fintype I]

/-- **Adversarial noise on `N` is adversarial noise on `N'`** with the same outcome
distribution: the location `l'` of `N'` has the rate of the location `g l'` of `N`. -/
theorem exists_advNoise (h : N.RealizedDrop N' g) (ν : AdvNoise N I) :
    ∃ ν' : AdvNoise N' I, ν'.out = ν.out ∧ ∀ l', ν'.rate l' = ν.rate (g l') := by
  choose rs hrs using fun i => h (ν.real i)
  refine ⟨⟨ν.w, ν.w_nonneg, ν.w_sum, fun i => (ν.path i).preimage g g.injective.injOn, rs,
    fun l' => ν.rate (g l'), fun S' => ?_⟩, funext fun o => ?_, fun _ => rfl⟩
  · calc ∑ i with S' ⊆ (ν.path i).preimage g g.injective.injOn, ν.w i
        = ∑ i with S'.map g ⊆ ν.path i, ν.w i :=
          sum_congr (filter_congr fun i _ => map_subset_iff_subset_preimage.symm)
            fun _ _ => rfl
      _ ≤ ∏ l ∈ S'.map g, ν.rate l := ν.sum_superset_le _
      _ = ∏ l' ∈ S', ν.rate (g l') := prod_map _ _ _
  · exact Finset.sum_congr rfl fun i _ => congrArg (ν.w i * ·) (congrFun (hrs i) o)

/-- **An accuracy bound for `N'` is one for `N`**: if all noise with the rates `p` on `N'` has an
outcome distribution within `ε` of `D`, so has all noise on `N` whose rates at the kept locations
are those of `p`. -/
theorem statDist_le (h : N.RealizedDrop N' g) {D : Out → ℝ} {p : Loc' → ℝ} {ε : ℝ}
    (h' : ∀ ν' : AdvNoise N' I, (∀ l', ν'.rate l' ≤ p l') → statDist ν'.out D ≤ ε)
    (ν : AdvNoise N I) (hν : ∀ l', ν.rate (g l') ≤ p l') : statDist ν.out D ≤ ε := by
  obtain ⟨ν', ho, hr⟩ := h.exists_advNoise ν
  rw [← ho]
  exact h' ν' fun l' => by rw [hr]; exact hν l'

end RealizedDrop

/-- **The rates tolerated by a tower are tolerated by every tower from which it drops
locations**, when the two simulated circuits have the same ideal outcome distribution. -/
theorem RealizedDrop.toleratesRate {Loc : ℕ → Type u} {Loc' : ℕ → Type u'}
    [∀ k, DecidableEq (Loc k)] [∀ k, DecidableEq (Loc' k)] {I : Type*} [Fintype I]
    {N : ∀ k, NoisyCircuit.{u, v, w} (Loc k) Out} {N' : ∀ k, NoisyCircuit.{u', v, w'} (Loc' k) Out}
    {g : ∀ k, Loc' k ↪ Loc k} (h : ∀ k, (N k).RealizedDrop (N' k) (g k))
    (h0 : (N' 0).ideal = (N 0).ideal) {p : ℝ} (hN' : ToleratesRate I N' p) :
    ToleratesRate I N p := fun ε hε => by
  obtain ⟨l₀, hl₀⟩ := hN' ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  rw [← h0]
  exact (h l).statDist_le (hl₀ l hl) ν fun l' => hν _

end NoisyCircuit

namespace LevelReduction

variable {Loc₁ Loc₁' Loc₀ Out : Type*} [Fintype Out] {N₁ : NoisyCircuit Loc₁ Out}
  {N₁' : NoisyCircuit Loc₁' Out} {N₀ : NoisyCircuit Loc₀ Out} {g : Loc₁' ↪ Loc₁}

/-- **A level reduction of a circuit with dropped locations is one of the full circuit**: if the
realizations of `N₁` are realized in `N₁'` along `g`, a level reduction of `N₁'` to `N₀` is a
level reduction of `N₁` to `N₀`. The bad locations of a fault path are those of its kept
faults, and the malignant sets are carried along `g`. -/
noncomputable def comapDrop (R : LevelReduction N₁' N₀) (h : N₁.RealizedDrop N₁' g) :
    LevelReduction N₁ N₀ where
  bad Φ := R.bad (Φ.preimage g g.injective.injOn)
  malignant L := (R.malignant L).map (mapEmbedding g).toEmbedding
  sim r := by
    obtain ⟨r', hr'⟩ := h r
    obtain ⟨r₀, hr₀⟩ := R.sim r'
    exact ⟨r₀, hr₀.trans hr'⟩
  exists_disjoint_witness Φ := by
    obtain ⟨w, hw, hdis⟩ := R.exists_disjoint_witness (Φ.preimage g g.injective.injOn)
    refine ⟨fun L => (w L).map g, fun L hL => ⟨mem_map_of_mem _ (hw L hL).1, ?_⟩,
      fun L hL L' hL' hne => (disjoint_map g).2 (hdis L hL L' hL' hne)⟩
    exact map_subset_iff_subset_preimage.2 (hw L hL).2

theorem mem_malignant_comapDrop (R : LevelReduction N₁' N₀) (h : N₁.RealizedDrop N₁' g)
    {L : Loc₀} {S : Finset Loc₁} :
    S ∈ (R.comapDrop h).malignant L ↔ ∃ S' ∈ R.malignant L, S'.map g = S := by
  simp [comapDrop]

/-- **Carrying the malignant sets along `g` keeps their enumerator.** -/
theorem enumerator_comapDrop (R : LevelReduction N₁' N₀) (h : N₁.RealizedDrop N₁' g) (L : Loc₀)
    (q : ℝ) : (R.comapDrop h).enumerator L q = R.enumerator L q := by
  simp only [enumerator, comapDrop, sum_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    card_map]

end LevelReduction
