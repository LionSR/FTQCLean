/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.PrefixMass

/-!
# Propagating a local completeness identity to a physical cut

The environment label stays the same when passing through clean
isometries, choosing a lane, or adjoining an untouched register.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open RepeatedExtraction (wordBasis addressedExtraction faultColumns)
open AddressedFaultSupport (eval eval_unitary)

noncomputable section

variable {J X Y Z : Type} [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]

theorem MatrixTP.congr {M N : J → Matrix Y X ℂ} (h : MatrixTP M)
    (he : ∀ j, M j = N j) : MatrixTP N := funext he ▸ h

theorem MatrixTP.follow [DecidableEq Y] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {U : Matrix Z Y ℂ} (hU : Uᴴ * U = 1) :
    MatrixTP (fun j => U * M j) := by
  change (followMatrix (KrausFamily.mk J M) U).IsTP
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ hU]
  exact KrausFamily.isTP_iff_effect_eq_one.mp h

theorem MatrixTP.start [DecidableEq Z] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {V : Matrix X Z ℂ} (hV : Vᴴ * V = 1) :
    MatrixTP (fun j => M j * V) :=
  afterMatrix_isTP (K := KrausFamily.mk J M) h hV

theorem MatrixTP.put {M : J → Matrix X X ℂ} (h : MatrixTP M)
    {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    MatrixTP (fun j => ManyBody.placeAt (X := fun _ : I => X) i (M j)) :=
  placeFamily_isTP (addressedHom i) (addressedHom_star i) (K := KrausFamily.mk J M) h

private theorem lane_entry {I : Type} [Fintype I] [DecidableEq I] (i : I)
    (U : I → Matrix X X ℂ) (A : Matrix X X ℂ) :
    Matrix.piKronecker (fun l => if l = i then 1 else U l) *
      ManyBody.placeAt (X := fun _ : I => X) i A =
      Matrix.piKronecker (fun l => if l = i then A else U l) := by
  rw [ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  congr 1
  funext l
  by_cases hl : l = i <;> simp [hl]

theorem MatrixTP.lane {M : J → Matrix X X ℂ} (h : MatrixTP M)
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (U : I → Matrix X X ℂ)
    (hU : ∀ l, U l ∈ Matrix.unitaryGroup X ℂ) :
    MatrixTP (fun j => Matrix.piKronecker (fun l => if l = i then M j else U l)) := by
  let V := fun l => if l = i then (1 : Matrix X X ℂ) else U l
  have hv : ∀ l, V l ∈ Matrix.unitaryGroup X ℂ := by
    intro l
    dsimp only [V]
    split
    · exact one_mem _
    exact hU l
  exact ((h.put i).follow (Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.piKronecker_mem_unitaryGroup hv))).congr (fun j => lane_entry i U (M j))

theorem MatrixTP.raw (S : Type) [Fintype S] [DecidableEq S]
    {M : J → Matrix (X × Y) X ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => Matrix.of fun (y : (S × X) × Y) (x : S × X) =>
      (1 : Matrix S S ℂ) y.1.1 x.1 * (M j) (y.1.2, y.2) x.2) :=
  reindexOutput_isTP (withLeftIdentity_isTP S (K := KrausFamily.mk J M) h)
    (Equiv.prodAssoc S X Y)

section Copy

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {p : ℕ} [Fact p.Prime]

local notation "Grid" => RepeatedExtraction.Basis I B p

theorem MatrixTP.copy {M : J → Matrix Grid Grid ℂ} (h : MatrixTP M)
    (before after : List (B × I)) :
    MatrixTP (fun j => faultColumns before after (M j)) := by
  have hl := h.follow (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (addressedExtraction (p := p) after)))
  have hr := hl.start (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (addressedExtraction (p := p) before)))
  have hi := hr.start (Matrix.basisInclusion_isIsometry (FactoryCopyInstrument.inputEmbedding p))
  let K := KrausFamily.mk J (fun j => eval (addressedExtraction after) *
    M j * eval (addressedExtraction before) *
    Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p))
  have hk : (reindexOutput K (wordBasis (p := p)).symm).IsTP :=
    reindexOutput_isTP hi _
  refine MatrixTP.congr (M := fun j => (reindexOutput K (wordBasis (p := p)).symm).op j) hk ?_
  intro j
  ext y x
  change (eval (addressedExtraction after) * M j * eval (addressedExtraction before) *
    Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p) :
      Matrix Grid (I → ZMod p) ℂ)
      ((wordBasis (p := p)).symm y) x = _
  rw [Matrix.mul_basisInclusion_apply]
  rfl

end Copy

end

end FTQCLean.AharonovBenOr.FactoryMass
