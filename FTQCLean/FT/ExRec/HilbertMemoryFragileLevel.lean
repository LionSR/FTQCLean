/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryViewNoise
import FTQCLean.FT.ExRec.SimLevelFragile

/-!
# One level of a tower with a classical memory and fragile gadget locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (magic states
are produced with errors by a gadget that is not fault tolerant, then distilled) with
Section 14.3 (Procedure 14.1, Lemma 14.5, Theorem 14.6) and Theorem 10.4.

`HilbertMB.CMLevelF` is `HilbertMB.FragLevel` with the rule `HilbertMB.FragRule.union`, between two
noisy circuits; for circuits with a noiseless classical memory whose faults see the selected gate,
the case `frag = fun _ => ∅` is `HilbertMB.CMLevelV`. The rates of the simulated locations are
those of `HilbertMB.FragLevel.profileReduces`.

## Main declarations

* `HilbertMB.fragBad`, `HilbertMB.CMLevelF`: one level with fragile gadget locations.
* `HilbertMB.exists_advNoise_zero_cmTowerF`: `l` levels of a tower.
-/

open Finset

namespace HilbertMB

open HilbertStrip

/-! ### One level -/

section Level

variable {Out : Type} [Fintype Out]
  {n : ℕ} {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

/-- **The locations with a faulty fragile gadget location**: the locations `j` of `C` such that
the fault path `F'` of `C'`, laid out by `e`, contains one of the gadget locations `frag j`. -/
def fragBad {n' : ℕ} (e : Fin (n' + 2) ↪ Site n Lk Le Lg) (frag : Fin (n + 2) → Finset Lg)
    (F' : Finset (Fin (n' + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun j => ∃ a ∈ frag j, DagExRec.Site.gad (Lg := fun _ => Lg) j a ∈ F'.map e

/-- **One level of a tower with fragile gadget locations** (Gottesman, Sections 13.5, 14.3):
as `CMLevelV`, with a set `frag j` of gadget locations of every location `j` of the simulated
circuit, and the simulation confined to the bad locations of Procedure 14.1 together with the
locations one of whose fragile gadget locations is faulty (`fragBad`). This is `FragLevel` with the
rule `FragRule.union`. The two noisy circuits `𝒩'` and `𝒩` are parameters: `CMCircuit.noisyViewAny`
for block-local noise, `CMCircuit.noisyEnvAny` for noise with environment blocks. -/
abbrev CMLevelF {n' : ℕ} (𝒩' : NoisyCircuit.{0, 0, 1} (Fin (n' + 2)) Out)
    (𝒩 : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out) (Wr : DagExRec.Wiring (Fin (n + 2)) Lk)
    (t : ℕ) (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] : Type :=
  FragLevel 𝒩' 𝒩 (FragRule.union Wr t Le Lg)

/-- A location is in `fragBad` exactly when the fault path meets its fragile locations. -/
theorem CMLevelF.mem_fragBad_iff {n' : ℕ} {𝒩' : NoisyCircuit.{0, 0, 1} (Fin (n' + 2)) Out}
    {𝒩 : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out} {Wr : DagExRec.Wiring (Fin (n + 2)) Lk} {t : ℕ}
    (H : CMLevelF 𝒩' 𝒩 Wr t Le Lg) (F' : Finset (Fin (n' + 2)))
    (j : Fin (n + 2)) : j ∈ fragBad H.e H.frag F' ↔ ∃ x ∈ F', x ∈ H.fragPre j := by
  simp only [fragBad, FragLevel.mem_fragPre_iff, mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨a, ha, x, hx, hxa⟩
    exact ⟨x, hx, a, ha, hxa⟩
  · rintro ⟨x, hx, a, ha, hxa⟩
    exact ⟨a, ha, x, hx, hxa⟩

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, DecidableEq (Lk k)]

/-- **`l` levels of a tower with fragile locations** (Gottesman, Theorem 10.4 with
Theorems 14.6, 14.7 and Section 13.5, `t = 1`): noise of rate `p` with `C(A, 2) p ≤ 1 / 2` on
the level `l` is simulated by noise on the level `0` whose ordinary locations have the rate
`(C(A, 2) p) ^ (2 ^ l) / C(A, 2)` and whose injections have the rate `(2 N + 3) p`. -/
theorem exists_advNoise_zero_cmTowerF (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k))
    (H : ∀ k, CMLevelF ((C (k + 1)).noisyViewAny (Λ (k + 1)).blk)
      ((C k).noisyViewAny (Λ k).blk) (Λ k).W 1 (Le k) (Lg k))
    (kind : ∀ k, Fin (n k + 2) → Bool)
    (hfrag : ∀ k j, kind k j = false → (H k).frag j = ∅)
    (hord : ∀ k j, ∀ x ∈ (H k).exRecPre j, x ∉ (H k).fragPre j → kind (k + 1) x = false)
    {N : ℕ} (hone : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = true) ≤ 1)
    (hN : ∀ k j, #(((H k).fragPre j).filter fun x => kind (k + 1) x = false) ≤ N)
    {A : ℕ} (hA2 : 2 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : (A.choose 2 : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((C l).noisyViewAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise ((C 0).noisyViewAny (Λ 0).blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if kind 0 L = true then (2 * N + 3) * p
        else 1 / (A.choose 2 : ℝ) * ((A.choose 2 : ℝ) * p) ^ 2 ^ l :=
  FragLevel.exists_advNoise_zero (Nc := fun k => (C k).noisyViewAny (Λ k).blk)
    (W := fun k => (Λ k).W) H kind hfrag hord hone hN hA2 hA hp0 hp l ν hν

end Tower

end HilbertMB
