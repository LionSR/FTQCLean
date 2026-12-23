/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialWiring
import FTQCLean.FT.AharonovBenOr.Network.Induction.TransverseProcedure

/-!
# Transverse procedures with the native polynomial recovery

Identify the proven polynomial correction sector with the span of
all local site errors. For a flat semitransversal recipe only the
clean intertwining equation and the two physical correction circuits
remain to be supplied.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

theorem sector_as_sites (n : ℕ) :
    f.sector n = siteImages (show Mat Ωb Σp from f.encodeWord) n := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, e, z, hs, he, hz, rfl⟩
    refine site_images_local _ _ hs ?_
    let P : QuditPauli p I := ⟨e, z, 0⟩
    refine (GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar p) P).mono ?_
    intro i hi
    rcases GenPauli.mem_support.mp hi with hx | ht
    · exact he ((mem_wordSupport _ _).mpr hx)
    exact hz ((mem_wordSupport _ _).mpr ht)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, R, hs, hr, rfl⟩
  exact f.site_sector ((product_support hr).mem_siteErrors hs)

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {G : Alphabet (fieldPorts p)} {m : ℕ} {A B : Ports}

theorem polynomial_site_code : SiteCode (f.polynomialCoding hp hk) f.budget := by
  intro R
  exact SetLike.ext_iff.mp (f.sector_as_sites _) R

theorem native_banked {u : Stage G m Γi A A} (hu : f.RoutedRepair hp u)
    (hd : u.events.Nodup) : Banked (f.polynomialCoding hp hk) u := by
  induction hu with
  | single a => exact .single (f.repair_from_wiring hp hk a hd)
  | index e _ a => exact .index (a (Net.only_once hd)) e
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

theorem native_transverse {u : Stage G m Γi A B} {x y : Stage G m Γi A A}
    {j : Γi ↪ Fin m} {L : Γi → Act Σp B A} {V : Act Σp B A} {U : Space Σp B A}
    (hv : V ∈ U) (h : Encodes (f.polynomialCoding hp hk) L V)
    (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
    (hu : Transverse j L u) (hd : (x.events ++ (y.events ++ u.events)).Nodup) :
    Procedure (f.polynomialCoding hp hk) U (x.thenDo (y.thenDo u)) := by
  have hs := List.nodup_append.mp hd
  exact hu.procedure h hv (f.polynomial_site_code hp hk) hk
    (f.routed_repair hp hk hx hs.1)
    (f.native_banked hp hk hy (List.nodup_append.mp hs.2.1).1) hs.2.1

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
