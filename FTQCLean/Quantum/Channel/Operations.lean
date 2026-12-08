/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Basic
import QICLean.Channel.KrausMap.KrausFamilyComp
import QICLean.Channel.KrausMap.KrausFamilyMixture

/-!
# Independent products of Kraus families

The product of operations acting independently on the sites of a register. Composition and
mixtures of finite Kraus families, and the basic facts about trace preservation and
positivity, come from the channel library (`QICLean.Channel.KrausMap`).

Source: Gottesman, Section 1.3, Definition 1.8 (p. 17).

## Main definitions

* `KrausFamily.pi K`: the operation `K i` on site `i`, independently for all sites.

## Main statements

* `KrausFamily.isTP_pi`: an independent product of quantum channels is a quantum channel.
* `KrausFamily.map_pi_piKron`: an independent product acts factorwise on product operators.
-/

open Matrix
namespace KrausFamily

section Pi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type}

/-- The independent product of Kraus families over the sites of a register: the family `K i`
acts on site `i` (Gottesman, Definition 1.8, p. 17). Its operators are the products over the
sites of one operator of each family. -/
def pi (K : ∀ i, KrausFamily (X i) (Y i)) : KrausFamily (∀ i, X i) (∀ i, Y i) :=
  ⟨∀ i, (K i).Index, fun j ↦ piKron fun i ↦ (K i).op (j i)⟩

@[simp]
theorem pi_op (K : ∀ i, KrausFamily (X i) (Y i)) (j : ∀ i, (K i).Index) :
    (pi K).op j = piKron fun i ↦ (K i).op (j i) :=
  rfl

/-- A sum over choice functions of product operators is the product operator of the sums:
`∑ j, ⨂ i, f i (j i) = ⨂ i, ∑ k, f i k`. -/
theorem sum_piKron {J : ι → Type} [∀ i, Fintype (J i)] {Z W : ι → Type}
    (f : ∀ i, J i → Matrix (Z i) (W i) ℂ) :
    ∑ j : ∀ i, J i, piKron (fun i ↦ f i (j i)) = piKron fun i ↦ ∑ k, f i k := by
  ext x y
  simp only [Matrix.sum_apply, piKron_apply]
  exact (Fintype.prod_sum fun i k ↦ f i k (x i) (y i)).symm

/-- An independent product of quantum channels is a quantum channel
(Gottesman, Definition 1.8, p. 17). -/
theorem isTP_pi [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
    {K : ∀ i, KrausFamily (X i) (Y i)} (h : ∀ i, (K i).IsTP) : (pi K).IsTP := by
  change ∑ j : ∀ i, (K i).Index, (piKron fun i ↦ (K i).op (j i))ᴴ *
    piKron (fun i ↦ (K i).op (j i)) = 1
  simp only [piKron_conjTranspose, piKron_mul]
  rw [sum_piKron (fun i k ↦ ((K i).op k)ᴴ * (K i).op k)]
  exact (congrArg piKron (funext h)).trans piKron_one

/-- The independent product of Kraus families sends a product operator to the product of the
images of its factors (Gottesman, Definition 1.8, p. 17). -/
theorem map_pi_piKron [∀ i, Fintype (X i)]
    (K : ∀ i, KrausFamily (X i) (Y i)) (ρ : ∀ i, Matrix (X i) (X i) ℂ) :
    (pi K).map (piKron ρ) = piKron fun i ↦ (K i).map (ρ i) := by
  change ∑ j : ∀ i, (K i).Index, (piKron fun i ↦ (K i).op (j i)) * piKron ρ *
    (piKron fun i ↦ (K i).op (j i))ᴴ = _
  simp only [piKron_conjTranspose, piKron_mul]
  exact sum_piKron (fun i k ↦ (K i).op k * ρ i * ((K i).op k)ᴴ)

end Pi

end KrausFamily
