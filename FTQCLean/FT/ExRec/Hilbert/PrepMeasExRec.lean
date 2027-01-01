/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Correct

/-!
# Theorem 14.1 for preparation and measurement exRecs in Hilbert space

`FTQCLean.FT.ExRec.Hilbert.Correct` proves Gottesman's Theorem 14.1 in Hilbert space for one-block
gate exRecs with their leading EC gadget (`Gadget.exRec_rectCorrect_of_good`), and under
arbitrary faults at the faulty locations (`LocGadget.exRec_rectCorrect_of_realizes`). For
preparation and measurement exRecs it proves the statements for single branches satisfying the
Hilbert gadget properties (`Gadget.prepExRec_starDecode_eq`, `Gadget.prep_starDecode_eq`,
`Gadget.measExRec_outcome_eq`, the last one after an arbitrary operator with filtered outputs).
This file completes the two cases in the same form as the gate case:

* the measurement exRec with its leading EC gadget, from the Hilbert ECRP of the leading gadget
  and the Hilbert MCP of the measurement gadget (`Gadget.measExRec_outcome_eq_of_good`);
* preparation exRecs, truncated preparation exRecs and measurement exRecs built from gadget
  circuits whose Pauli branches realize fault-tolerant frame gadgets, under *arbitrary* fault
  operators (or arbitrary CP maps, for the measurement gadget) at the faulty locations of a
  good exRec, through Theorem 10.1 and Corollary 10.2 (`LocGadget.mem_of_forall_pauli`).

Correctness of a preparation exRec (Definition 14.5, eq. (14.3); Definition 14.6, eq. (14.8)) is
stated in the \*-decoded form of eq. (14.22): after the \*-decoder the prepared vector is the
logical target tensored with a syndrome vector; tracing out the syndrome gives eq. (14.3).
Correctness of a measurement exRec (eq. (14.4)) is the equality of outcome distributions of the
exRec and of the ideal measurement after the ideal decoder.

All statements concern one block of a stabilizer code with a frame; the multi-block forms of
Theorem 14.1 for gate and preparation exRecs are `HilbertMB.BlockCode.mbSim_correct`,
`HilbertMB.BlockCode.mbSimP_correct` and `HilbertMB.BlockCode.mbSimEnv_correct`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.4–14.6 and 14.8 (eqs. (14.3), (14.4), (14.8), (14.22)),
Theorem 14.1, with Theorem 10.1 and Corollary 10.2.

## Main statements

* `Gadget.measExRec_outcome_eq_of_good` (**Theorem 14.1, measurement exRec**).
* `LocGadget.prepExRec_starDecode_eq_of_realizes`, `LocGadget.prep_starDecode_eq_of_realizes`
  (**Theorem 14.1, preparation exRecs and truncated preparation exRecs, arbitrary faults**).
* `LocGadget.isPrep_of_realizesPrep`, `LocGadget.isMCPH_of_realizesMeas_reg`: Corollary 10.2 for
  the Hilbert PPP/PCP and MCP of circuits on any register.
* `LocGadget.measExRec_outcome_eq_of_realizes` (**Theorem 14.1, measurement exRecs, arbitrary
  faults**).
-/

open Finset Matrix

namespace Gadget

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

/-- **Theorem 14.1 for a good measurement exRec with its leading EC gadget** (Gottesman,
Definition 14.5, eq. (14.4), and Theorem 14.1). Let the leading EC gadget `op₁` have `s₁` faults
and satisfy the Hilbert ECRP and ECCP (`IsFTECH`), and let the measurement gadget, with `s_m`
faults, be a trace-preserving family of Kraus operators `K b` reporting the outcomes `out b`, each
satisfying the Hilbert MCP (`IsMCPH`) for the projector of the ideal measurement onto its
outcome. If the exRec is good, `s₁ + s_m ≤ t`, then for every input `ψ` the probability of each
outcome of the exRec equals its probability in the ideal measurement after the ideal decoder
following the leading EC gadget. -/
theorem measExRec_outcome_eq_of_good {B O X : Type*} [Fintype B] [Fintype O] [DecidableEq O]
    [Fintype X] (hMin : F.IsMinWeight) {t s₁ s_m : ℕ} (Pm : O → Matrix (ι → F2) (ι → F2) ℂ)
    (hcomplete : ∑ o, Pm o = 1) (horth : ∀ o o', o ≠ o' → Pm o' * Pm o = 0)
    (hcode : ∀ o, ∀ χ ∈ S.codeSpace, Pm o *ᵥ χ ∈ S.codeSpace)
    {op₁ : Matrix (ι → F2) (ι → F2) ℂ} (h₁ : IsFTECH F z t op₁ s₁)
    (K : B → Matrix X (ι → F2) ℂ) (out : B → O) (hK : ∑ b, (K b)ᴴ * K b = 1)
    (hm : ∀ b, IsMCPH F z t (Pm (out b)) (K b) s_m) (hs : s₁ + s_m ≤ t)
    (ψ : (ι → F2) → ℂ) (o : O) :
    ∑ b ∈ univ.filter (fun b => out b = o), star (K b *ᵥ (op₁ *ᵥ ψ)) ⬝ᵥ (K b *ᵥ (op₁ *ᵥ ψ)) =
      ∑ s : κ → F2, star (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ (op₁ *ᵥ ψ)))) ⬝ᵥ
        (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ (op₁ *ᵥ ψ)))) :=
  measExRec_outcome_eq F z hMin Pm hcomplete horth hcode K out hK (fun b => hm b s₁ hs)
    (fun ψ' => h₁.ecrp (by omega) ψ') ψ o

end Gadget

namespace LocGadget

open HilbertExRec PauliFrame

variable {ι lam κ Qp Q₁ Q₃ Qm Locp Loc₁ Loc₃ Locm Φp Φ₁ Φ₃ Φm Rm O : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype lam] [DecidableEq lam] [Fintype Qp]
  [DecidableEq Qp] [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₃] [DecidableEq Q₃] [Fintype Qm]
  [DecidableEq Qm] {S : StabCode ι}

/-- **Hilbert PPP and PCP under arbitrary faults** (Corollary 10.2 with Definitions 10.13 and
10.14): if the Pauli branches of the preparation circuit `C` on `Ψ` realize a frame preparation
gadget satisfying PPP and PCP for the target `v`, every family of fault operators faulty at most
on `Ψ` gives a Hilbert preparation branch. -/
theorem isPrep_of_realizesPrep [Finite Locp] [Finite κ] (C : LocGadget Qp Locp ((ι → F2) → ℂ))
    {T : StabCode ι} (hST : S ≤ T) {Gp : PrepGadget ι Φp} {t : ℕ} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    {v : (lam → F2) → ℂ} (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace) (hP : Gp.IsPPP S.hat t)
    (hC : Gp.IsPCP T.hat t) {Ψ : Finset Locp}
    (hreal : ∀ P, C.IsPauliFault Ψ P →
      RealizesPrep Gp Ψ.card (F.encoderMatrix z *ᵥ v) (C.pauliBranch P))
    {N : Locp → Matrix (Qp → F2) (Qp → F2) ℂ} (hN : C.IsFaultFamily Ψ N) :
    Gadget.IsPrep F z t v (C.eval N) Ψ.card :=
  Gadget.mem_prepSpace.1 (C.mem_of_forall_pauli (fun Pf hPf =>
    Gadget.mem_prepSpace.2 ((hreal Pf hPf).isPrep hST F z hMin hd hv hP hC)) hN)

/-- **Theorem 14.1 for a good preparation exRec under arbitrary faults** (Gottesman,
Definition 14.5, eq. (14.3), in the \*-decoded form of eq. (14.22), Theorem 14.1, with
Corollary 10.2). A preparation exRec consists of a preparation circuit `Cp` and a trailing EC
circuit `C₃`, whose Pauli branches on the fault paths `Ψp` and `Ψ₃` realize a frame preparation
gadget (PPP and PCP for the logical target `v`) and a fault-tolerant frame EC gadget. If the
exRec is good, `#Ψp + #Ψ₃ ≤ t`, then for arbitrary fault operators at the faulty locations the
\*-decoded output is `v` tensored with a syndrome vector: the ideal decoder after the exRec
returns the target. -/
theorem prepExRec_starDecode_eq_of_realizes [Finite Locp] [Finite Loc₃] [Finite κ]
    {T : StabCode ι}
    (hST : S ≤ T) (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) {Gp : PrepGadget ι Φp} {E₃ : ECGadget ι Φ₃}
    {v : (lam → F2) → ℂ} (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace) (hP : Gp.IsPPP S.hat t)
    (hC : Gp.IsPCP T.hat t) (hE₃ : E₃.IsFTEC S.hat t)
    (Cp : LocGadget Qp Locp ((ι → F2) → ℂ))
    (C₃ : LocGadget Q₃ Loc₃ (Matrix (ι → F2) (ι → F2) ℂ)) {Ψp : Finset Locp}
    {Ψ₃ : Finset Loc₃}
    (hp : ∀ P, Cp.IsPauliFault Ψp P →
      RealizesPrep Gp Ψp.card (F.encoderMatrix z *ᵥ v) (Cp.pauliBranch P))
    (h₃ : ∀ P, C₃.IsPauliFault Ψ₃ P → RealizesEC S E₃ Ψ₃.card (C₃.pauliBranch P))
    (hgood : Ψp.card + Ψ₃.card ≤ t) {Np : Locp → Matrix (Qp → F2) (Qp → F2) ℂ}
    {N₃ : Loc₃ → Matrix (Q₃ → F2) (Q₃ → F2) ℂ} (hNp : Cp.IsFaultFamily Ψp Np)
    (hN₃ : C₃.IsFaultFamily Ψ₃ N₃) :
    ∃ a : (κ → F2) → ℂ,
      (F.embed z)ᴴ *ᵥ (C₃.eval N₃ *ᵥ Cp.eval Np) = fun ys => v ys.1 * a ys.2 := by
  classical
  have := Fintype.ofFinite κ
  exact Gadget.prepExRec_starDecode_eq F z
    (isPrep_of_realizesPrep Cp hST F z hMin hd hv hP hC hp hNp)
    (isFTECH_of_realizesEC_reg C₃ F z hMin hd hE₃ h₃ hN₃).isEC hgood

/-- **Theorem 14.1 for a good truncated preparation exRec under arbitrary faults** (Gottesman,
Definition 14.6, eq. (14.8), in the \*-decoded form of eq. (14.22), Theorem 14.1, with
Corollary 10.2): with `#Ψ ≤ t`, the preparation circuit alone prepares, after the \*-decoder,
the target `v` tensored with a syndrome vector. -/
theorem prep_starDecode_eq_of_realizes [Finite Locp] [Finite κ] {T : StabCode ι} (hST : S ≤ T)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {Gp : PrepGadget ι Φp} {v : (lam → F2) → ℂ}
    (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace) (hP : Gp.IsPPP S.hat t)
    (hC : Gp.IsPCP T.hat t) (Cp : LocGadget Qp Locp ((ι → F2) → ℂ)) {Ψ : Finset Locp}
    (hp : ∀ P, Cp.IsPauliFault Ψ P →
      RealizesPrep Gp Ψ.card (F.encoderMatrix z *ᵥ v) (Cp.pauliBranch P))
    (hgood : Ψ.card ≤ t) {N : Locp → Matrix (Qp → F2) (Qp → F2) ℂ}
    (hN : Cp.IsFaultFamily Ψ N) :
    ∃ a : (κ → F2) → ℂ, (F.embed z)ᴴ *ᵥ Cp.eval N = fun ys => v ys.1 * a ys.2 :=
  Gadget.prep_starDecode_eq F z (isPrep_of_realizesPrep Cp hST F z hMin hd hv hP hC hp hN)
    hgood

/-- **Hilbert MCP under arbitrary faults** (Corollary 10.2 with Definition 10.15): if the Pauli
branches of the measurement circuit `C` (one Kraus operator per classical record) on `Ψ` realize
a frame measurement gadget reporting `o`, every family of fault operators faulty at most on `Ψ`
gives a Kraus branch with the Hilbert MCP for the projector `Pm o`. -/
theorem isMCPH_of_realizesMeas_reg [Finite Locm] [Finite κ] {X : Type*}
    (C : LocGadget Qm Locm (Matrix X (ι → F2) ℂ))
    {Gm : MeasGadget ι Rm Φm O} {ideal : Rm → Symp ι F2 → O}
    {Pm : O → Matrix (ι → F2) (ι → F2) ℂ} {t : ℕ} {o : O} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hG : Gm.IsMCP S.hat t ideal)
    {Ψ : Finset Locm}
    (hreal : ∀ P, C.IsPauliFault Ψ P → RealizesMeas S Gm ideal Pm Ψ.card o (C.pauliBranch P))
    {N : Locm → Matrix (Qm → F2) (Qm → F2) ℂ} (hN : C.IsFaultFamily Ψ N) :
    Gadget.IsMCPH F z t (Pm o) (C.eval N) Ψ.card :=
  Gadget.mem_mcpSpace.1 (C.mem_of_forall_pauli (fun Pf hPf =>
    Gadget.mem_mcpSpace.2 ((hreal Pf hPf).isMCPH F z hMin hG)) hN)

/-- **Theorem 14.1 for a good measurement exRec under arbitrary faults** (Gottesman,
Definition 14.5, eq. (14.4), Theorem 14.1, with Corollary 10.2 for CP maps). A measurement exRec
consists of a leading EC circuit `C₁`, whose Pauli branches on `Ψ₁` realize a fault-tolerant frame
EC gadget, and a measurement gadget given by one circuit `Cm m` for each classical record `m`
(reporting the outcome `out m`), whose Pauli branches on `Ψm` realize a frame measurement gadget
with the MCP. Let the faulty locations of the leading EC gadget carry arbitrary operators `N₁`,
and those of the measurement gadget arbitrary CP maps with Kraus operators `Kf`, the measurement
gadget being trace preserving. If the exRec is good, `#Ψ₁ + #Ψm ≤ t`, then for every input `ψ`
the probability of each outcome of the exRec equals its probability in the ideal measurement
after the ideal decoder following the leading EC gadget. -/
theorem measExRec_outcome_eq_of_realizes [Fintype κ] [DecidableEq κ] [Finite Loc₁] [Fintype Locm]
    [DecidableEq Locm] {X M : Type*} [Fintype X]
    [Fintype M] [Fintype O] [DecidableEq O] (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {E₁ : ECGadget ι Φ₁}
    {Gm : MeasGadget ι Rm Φm O} {ideal : Rm → Symp ι F2 → O}
    (Pm : O → Matrix (ι → F2) (ι → F2) ℂ) (hcomplete : ∑ o, Pm o = 1)
    (horth : ∀ o o', o ≠ o' → Pm o' * Pm o = 0)
    (hcode : ∀ o, ∀ χ ∈ S.codeSpace, Pm o *ᵥ χ ∈ S.codeSpace)
    (hE₁ : E₁.IsFTEC S.hat t) (hG : Gm.IsMCP S.hat t ideal)
    (C₁ : LocGadget Q₁ Loc₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (Cm : M → LocGadget Qm Locm (Matrix X (ι → F2) ℂ)) (out : M → O) {Ψ₁ : Finset Loc₁}
    {Ψm : Finset Locm}
    (h₁ : ∀ P, C₁.IsPauliFault Ψ₁ P → RealizesEC S E₁ Ψ₁.card (C₁.pauliBranch P))
    (hm : ∀ m P, (Cm m).IsPauliFault Ψm P →
      RealizesMeas S Gm ideal Pm Ψm.card (out m) ((Cm m).pauliBranch P))
    (hgood : Ψ₁.card + Ψm.card ≤ t) {N₁ : Loc₁ → Matrix (Q₁ → F2) (Q₁ → F2) ℂ}
    (hN₁ : C₁.IsFaultFamily Ψ₁ N₁) {A : Locm → Type*} [∀ l, Fintype (A l)]
    {Kf : ∀ l, A l → Matrix (Qm → F2) (Qm → F2) ℂ} (hKf : ∀ m, (Cm m).IsKrausFault Ψm Kf)
    (hTP : ∑ p : M × (∀ l, A l), ((Cm p.1).krausOp Kf p.2)ᴴ * (Cm p.1).krausOp Kf p.2 = 1)
    (ψ : (ι → F2) → ℂ) (o : O) :
    ∑ p ∈ univ.filter (fun p : M × (∀ l, A l) => out p.1 = o),
        star ((Cm p.1).krausOp Kf p.2 *ᵥ (C₁.eval N₁ *ᵥ ψ)) ⬝ᵥ
          ((Cm p.1).krausOp Kf p.2 *ᵥ (C₁.eval N₁ *ᵥ ψ)) =
      ∑ s : κ → F2,
        star (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ (C₁.eval N₁ *ᵥ ψ)))) ⬝ᵥ
          (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ (C₁.eval N₁ *ᵥ ψ)))) := by
  classical
  exact Gadget.measExRec_outcome_eq_of_good F z hMin Pm hcomplete horth hcode
    (isFTECH_of_realizesEC_reg C₁ F z hMin hd hE₁ h₁ hN₁)
    (fun p : M × (∀ l, A l) => (Cm p.1).krausOp Kf p.2) (fun p => out p.1) hTP
    (fun p => isMCPH_of_realizesMeas_reg (Cm p.1) F z hMin hG (hm p.1) (hKf p.1 p.2)) hgood ψ o

end LocGadget
