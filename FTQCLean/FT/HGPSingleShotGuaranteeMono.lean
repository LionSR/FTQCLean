/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotCliffordTTower

/-!
# The guarantees of a protocol at a larger failure probability

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts a failure probability of at
most `ε` for every `ε > 0`. The failure bounds of a protocol (`SingleShotCSS.CSSProtocol.FailBound`,
`SingleShotCSS.CSSProtocol.TowerBound`) bound a probability by `ε`, so they hold at every larger
`ε'`; so do the guarantees of a protocol (`SingleShotCSS.CSSProtocol.Guarantee`), whose other
fields do not involve `ε`. This lets a protocol built for a smaller failure probability, such as
`ε / 2`, be stated at `ε`.

## Main statements

* `SingleShotCSS.CSSProtocol.Guarantee.mono_eps`: the guarantees at a failure probability hold at
  every larger one.
-/

open Finset

namespace SingleShotCSS

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- The failure bound of the teleportation circuits with tower noise at a failure probability
`ε` holds at every larger `ε'`. -/
theorem TeleTowerBound.mono_eps {S T B s K' Vd Nt : ℕ} {θ c : ℝ} {φ : ℝ → ℝ} {p ε ε' : ℝ}
    (h : TeleTowerBound H S T B s K' Vd Nt θ c φ p ε) (hε : ε ≤ ε') :
    TeleTowerBound H S T B s K' Vd Nt θ c φ p ε' := by
  intro Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ Z Sp fail _
    hQ w hw κ' hκ0 hκ1 plX plZ hVX hVZ
  exact (h Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ Z Sp fail hQ
    w hw κ' hκ0 hκ1 plX plZ hVX hVZ).trans hε

namespace CSSProtocol

variable {B Nt Ni : ℕ} {Pr : CSSProtocol H B Nt Ni}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- The failure bound of a protocol with perfect initial blocks at a failure probability `ε`
holds at every larger `ε'`. -/
theorem FailBound.mono_eps {sc K' : ℕ} {p ε ε' : ℝ} (h : Pr.FailBound sc K' p ε)
    (hε : ε ≤ ε') : Pr.FailBound sc K' p ε' := by
  intro fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ w hw κ' hκ0 hκ1
  exact (h fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ w hw κ' hκ0
    hκ1).trans hε

/-- The tower bound of a protocol at a failure probability `ε` holds at every larger `ε'`. -/
theorem TowerBound.mono_eps {sc K' : ℕ} {p ε ε' : ℝ} (h : Pr.TowerBound sc K' p ε)
    (hε : ε ≤ ε') : Pr.TowerBound sc K' p ε' :=
  fun N hN => (h N hN).mono_eps hε

/-- **The guarantees of a protocol at a larger failure probability** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, lines 139–154): the guarantees at `ε` hold at every `ε' ≥ ε`. -/
theorem Guarantee.mono_eps {space : ℝ} {C : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε ε' : ℝ}
    (h : Pr.Guarantee space C C' sc K' pT ε) (hε : ε ≤ ε') :
    Pr.Guarantee space C C' sc K' pT ε' :=
  { h with
    failBound := fun p hp => (h.failBound p hp).mono_eps hε
    towerBound := fun p hp => (h.towerBound p hp).mono_eps hε }

end CSSProtocol

end SingleShotCSS
