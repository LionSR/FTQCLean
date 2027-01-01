/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Budget
import FTQCLean.FT.Surface.Initialization.Packet

/-!
# Joint preparation law for a family of different patch shapes

All private outcomes are sampled conditionally on the complete fault
draw. The physical fault distribution itself can correlate all the
reservations. The disjoint regions enter the witness count only.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Register.Factory.Relay.Ledger (restrict lift)

variable {Ω I : Type} {r : ℝ}

theorem Charges.sum {X Y P Q : Type} [Fintype X] [Fintype Y] [DecidableEq (X ⊕ Y)]
    {path : Ω → Finset (X ⊕ Y)} {ρ : X ⊕ Y → ℝ}
    {a : Ω → Finset P} {b : Ω → Finset Q} (pos : ∀ i, 0 ≤ ρ i)
    (x : Charges (restrict (Layout.left X Y) path) (ρ ∘ Sum.inl) univ a r)
    (y : Charges (restrict (Layout.right X Y) path) (ρ ∘ Sum.inr) univ b r) :
    Charges path ρ univ (fun ω => (a ω).disjSum (b ω)) r := by
  intro U
  have dis : Disjoint (univ.map (Layout.left X Y)) (univ.map (Layout.right X Y)) := by
    simp [Finset.disjoint_left, Layout.left, Layout.right]
  refine ((lift (Layout.left X Y) (x U.toLeft)).and pos dis
    (lift (Layout.right X Y) (y U.toRight))).mono (subset_univ _)
      (fun _ h => subset_disjSum.mp h) ?_
  rw [← pow_add, card_toLeft_add_card_toRight]

variable [Fintype I] {X P : I → Type}

theorem Charges.parallel [∀ i, Fintype (X i)] [∀ i, Finite (P i)]
    [DecidableEq (Σ i, X i)] {path : Ω → Finset (Σ i, X i)} {ρ : (Σ i, X i) → ℝ}
    (a : ∀ i, Ω → Finset (P i)) (pos : ∀ x, 0 ≤ ρ x)
    (h : ∀ i, Charges (restrict (.sigmaMk i) path) (ρ ∘ Sigma.mk i) univ (a i) r) :
    Charges path ρ univ (fun ω => univ.sigma fun i => a i ω) r := by
  classical
  let _inst (i : I) : Fintype (P i) := Fintype.ofFinite (P i)
  intro U
  let u (i : I) := univ.filter fun p : P i => Sigma.mk i p ∈ U
  have eq : univ.sigma u = U := by ext ⟨i, p⟩; simp [u]
  have dis (i : I) (_ : i ∈ univ) (j : I) (_ : j ∈ univ) (ne : i ≠ j) :
      Disjoint (univ.map (.sigmaMk i : X i ↪ Σ k, X k)) (univ.map (.sigmaMk j)) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x, _, rfl⟩ := mem_map.mp hp
    obtain ⟨y, _, e⟩ := mem_map.mp hq
    exact ne (congrArg Sigma.fst e.symm)
  refine (Witnessed.biInter pos univ dis (fun i _ => lift (.sigmaMk i) (h i (u i)))).mono
    (subset_univ _) (fun ω hu i _ p hp => (mem_sigma.mp (hu (mem_filter.mp hp).2)).2) ?_
  rw [Finset.prod_pow_eq_pow_sum, ← card_sigma, eq]

variable [DecidableEq I]

noncomputable def together (D : ∀ i, Draw (P i)) : Draw (∀ i, P i) where
  Tape := ∀ i, (D i).Tape
  weight t := ∏ i, (D i).weight (t i)
  value t i := (D i).value (t i)
  nonneg _ := prod_nonneg fun i _ => (D i).nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp only [Draw.total, prod_const_one]

theorem protected_tapes {D : ∀ i, Draw (P i)} {Q : ∀ i, P i → Prop}
    (h : ∀ i, (D i).Ensures (Q i)) : (together D).Ensures (fun a => ∀ i, Q i (a i)) := by
  intro t ht i
  apply h i (t i)
  exact lt_of_le_of_ne ((D i).nonneg _) fun he =>
    ht.ne (prod_eq_zero (mem_univ i) he.symm).symm

end LatticeSurgery.Seam.Parallel.Initialization
