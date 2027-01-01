/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Listed
import FTQCLean.FT.NearestNeighbor.Routed.SharpRates
import FTQCLean.FT.NearestNeighbor.SafeSwap.Runs
import FTQCLean.FT.Universal.Program.ResetFirst

/-!
# The bounds for a scheduled circuit with its locations listed in the order of their steps

Gottesman, Definition 10.1 and Section 15.8.3. A circuit with safe SWAPs is built from a circuit
whose locations are listed in the order of their steps. The list of a compiled circuit is not of
this kind: the gadgets of locations of one step run side by side, and are listed one after the
other. Listing the locations in the order of their steps (`QSpec.relist`) keeps the runs with
faults, hence the bounds for coherent and for adversarial faults (`QSpec.SharpClose`), and the
resets.

## Main statements

* `HilbertMB.MemTower.QSpec.RunsIn.relist`, `HilbertMB.MemTower.QSpec.SharpRuns.relist`: the fault
  runs, and their outcome law on a family of fault paths.
* `HilbertMB.MemTower.QSpec.SharpClose.relist`: **the bounds for a circuit hold for the new list**.
* `HilbertMB.MemTower.QSpec.ResetFirst.relist`: the new list resets every qubit before using it.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1; Section 15.8.3, Lemma 15.7.
-/

open Finset

namespace HilbertMB

open HilbertStrip MemEC SteaneKit

namespace MemTower

namespace QSpec

universe w

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} {S : QSpec Q n Out}
  {τ : Fin (n + 2) → ℕ} {σ : Equiv.Perm (Fin (n + 2))}

/-- **The new list resets every qubit before using it**, if the circuit does. -/
theorem ResetFirst.relist (h : S.IsSched τ) (hσ : Monotone (τ ∘ σ)) (hR : S.ResetFirst) :
    (S.relist σ).ResetFirst := by
  intro q
  obtain ⟨j, hj, hb⟩ := hR q
  obtain ⟨j, rfl⟩ := σ.surjective j
  refine ⟨j, hj, fun i hi hq => hb (σ i) ((relist_lt_iff h hσ hq ?_).1 hi) hq⟩
  change q ∈ (S.kind (σ j)).supp
  rcases hj with hj | hj <;> rw [hj] <;> exact mem_singleton_self q

/-- **The fault runs of the new list are those of the circuit**: the fault runs on the path of the
new list at the same locations end in the same subspaces. -/
theorem RunsIn.relist (h : S.IsSched τ) (hσ : Monotone (τ ∘ σ))
    {Φ : Finset (Fin (n + 2))} {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)}
    (hr : S.RunsIn (Φ.map σ.toEmbedding) E) : (S.relist σ).RunsIn Φ E := by
  intro oo N hN
  have hex : ∀ y, ∃ o : (S.kind y).op.O,
      (S.kind y).op.bit o = ((S.relist σ).kind (σ.symm y)).op.bit (oo (σ.symm y)) := by
    intro y
    have key : ∀ z (_ : z = y) (o : (S.kind z).op.O), ∃ o' : (S.kind y).op.O,
        (S.kind y).op.bit o' = (S.kind z).op.bit o := by
      rintro z rfl o
      exact ⟨o, rfl⟩
    exact key _ (σ.apply_symm_apply y) (oo (σ.symm y))
  choose oo' hoo' using hex
  have hl : (S.relist σ).steps Φ oo = (List.finRange (n + 2)).map fun j =>
      ((S.kind (σ j)).op, σ j ∈ Φ.map σ.toEmbedding, (S.kind (σ j)).op.bit (oo' (σ j))) := by
    refine List.map_congr_left fun j _ => Prod.ext rfl (Prod.ext (propext ?_) ?_)
    · exact (mem_map' σ.toEmbedding).symm
    · exact ((hoo' (σ j)).trans (congrArg (fun z => ((S.relist σ).kind z).op.bit (oo z))
        (σ.symm_apply_apply j))).symm
  obtain ⟨h1, h2⟩ := run_relist h hσ (fun y => y ∈ Φ.map σ.toEmbedding)
    (fun y => (S.kind y).op.bit (oo' y)) 0
  rw [hl] at hN ⊢
  rw [h2] at hN
  rw [h1]
  exact hr oo' N hN

/-- **The outcome law of the fault runs on a family of fault paths** holds for the paths of the new
list at the same locations. -/
theorem SharpRuns.relist [DecidableEq Out] (h : S.IsSched τ) (hσ : Monotone (τ ∘ σ))
    {𝒢 : Set (Finset (Fin (n + 2)))} {ν : Out → ℝ} (hS : S.SharpRuns 𝒢 ν) :
    (S.relist σ).SharpRuns {Φ | Φ.map σ.toEmbedding ∈ 𝒢} ν := by
  obtain ⟨E, hE, hr⟩ := hS
  exact ⟨E, hE, fun Φ hΦ => (hr _ hΦ).relist h hσ⟩

/-- **The amplitude of the bad fault paths of a circuit is that of the new list**, at the rates of
its locations. -/
theorem _root_.HilbertMB.AmpLE.relist {𝒢 : Set (Finset (Fin (n + 2)))} {ρ : Fin (n + 2) → ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) {e : ℝ} (h : AmpLE.{w} 𝒢 ρ e) :
    AmpLE.{w} {Φ | Φ.map σ.toEmbedding ∈ 𝒢} (fun j => ρ (σ j)) e := by
  refine h.comap (fun Φ => Φ.map σ.toEmbedding)
    fun V _ _ W hW => AmplitudeRep.isLocallyBounded_attr (fun y => some (σ y))
      (fun Φ j => by
        simp only [mem_map, Option.some_inj]
        rfl) (fun y => hρ _) (fun j => le_of_eq ?_) hW
  have h1 : (univ.filter fun y => some (σ y) = some j) = {σ.symm j} := by
    ext y
    rw [mem_filter, mem_singleton, Option.some_inj, Equiv.eq_symm_apply]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [h1, prod_singleton, σ.apply_symm_apply]

/-- **The bounds for a circuit hold for the new list**, at the rates of its locations. -/
theorem SharpClose.relist [DecidableEq Out] (h : S.IsSched τ) (hσ : Monotone (τ ∘ σ))
    {ρ : Fin (n + 2) → ℝ} (hρ : ∀ j, 0 ≤ ρ j) {ν : Out → ℝ} {e : ℝ}
    (hS : SharpClose.{w} S ρ ν e) : SharpClose.{w} (S.relist σ) (fun j => ρ (σ j)) ν e := by
  obtain ⟨𝒢, hg, hA⟩ := hS
  exact ⟨_, (hg.sharpRuns.relist h hσ).sharpOn, hA.relist hρ⟩

end QSpec

end MemTower

end HilbertMB
