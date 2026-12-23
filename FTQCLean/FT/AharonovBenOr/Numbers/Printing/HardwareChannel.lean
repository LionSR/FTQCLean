/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Dilation
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Placement
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Target
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetChannel

/-!
# Printing a mixed operation into a Definition 19 target

The work ports are fixed for the chosen Kraus presentation.
The padding argument also covers empty input and output registers.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

open FinitePrecision

open CircuitCode

variable {Q : Ports} {X Y : Type}

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

variable (L : Layout Q X) (M : Layout Q Y) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

theorem print_poly_channel (h : T.Valid) (ha : PolySet T.letters)
    (K : KrausFamily X Y) (hk : K.IsTP) (he : Program.PolyKraus K) :
    Generates T₁ L M K.map := by
  classical
  let W := environment T K.Index
  let : Nonempty X := ⟨origin T L⟩
  let : Nonempty W.ports.Carrier := ⟨Sum.inr (none : Option K.Index)⟩
  let := occupied L W
  let := occupied M (L.pair W)
  let C := side M.ports (side L.ports (Ports.of (Option K.Index)))
  let : Nonempty C.Carrier := ⟨Sum.inr (Sum.inr (none : Option K.Index))⟩
  let : Nonempty (Y × (X × (Wire T.arity Q × (Option K.Index → Q)))) :=
    ⟨origin T (M.pair (L.pair W))⟩
  obtain ⟨B⟩ := builder T (M.pair (L.pair W)) C h
    (expose M.ports L.ports T.arity (Option K.Index))
  have ht : PolySet (letters T (M.pair (L.pair W)) C) := ha.placed.relabeling _
  have hs := print_poly_unitaries B (layerCost_pos _ _ _) ht
  obtain ⟨j⟩ := environment_code T h L K.Index
  have hb : (basisInclusion (inset T L M W))ᴴ * basisInclusion (inset T L M W) = 1 :=
    basisInclusion_isIsometry _
  exact hs.dilate (enter T L M W) (returnWork T M (L.pair W)) hb
    ((enter_exact T L M W).line.channel hb) (return_channel T M (L.pair W)) K hk
    (Program.algebraic_inclusion _).polynomial he j

theorem print_channel (h : T.Valid) (ha : AlgebraicSet T.letters)
    (K : KrausFamily X Y) (hk : K.IsTP) (he : Program.AlgebraicKraus K) :
    Generates T₁ L M K.map :=
  print_poly_channel T L M h ha.poly K hk he.poly

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
