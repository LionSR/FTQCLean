/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.PeierlsDeltaReduction
import FTQCLean.FT.Tower.Codes.Steane.WaitTower

/-!
# Open-circuit δ-reduction for concatenated preparation and unencoding (T11, N3, U15 → U16)

This module bridges the library's unencoding-gadget and wait-complete concatenated Steane tower
formalization (`FTQCLean.FT.ConstantOverhead.Protocol.Ancilla`,
`FTQCLean.FT.Tower.Unencode.WaitTowerLev`, `FTQCLean.FT.Tower.Codes.Steane.WaitTower`) directly into
Tamiya–Koashi–Yamasaki's partial circuit `δ`-reducibility calculus
(`FTQCLean.FT.Threshold.Reduction.DeltaReduction`,
`FTQCLean.FT.Threshold.Reduction.PeierlsDeltaReduction`).

## Main results

1. **Abstract `UnencodeGadget` → `DeltaReduction` / `DeltaReduces` (`U15 → U16`, NP `N3`)**:
   * `IsLocalStochastic.isLocalStochasticSet_id`: bridges `IsLocalStochastic w (fun _ => p)` to
     `SmallSetFlip.IsLocalStochasticSet w id p`.
   * `CircuitMemory.UnencodeGadget.toDeltaReduction`, `toDeltaReduction_of_badFamily`,
     `deltaReduces`, `extend_deltaReduces`, `piReduce_deltaReduces`,
     `piReduce_extend_deltaReduces`: turns any unencoding gadget with per-qubit bad-family
     enumerator `≤ c * p` and failure bound `≤ δ` into a `DeltaReduction` / `DeltaReduces`
     morphism, composable with any disjoint surrounding circuit `C₀` and across `N` parallel
     ancilla factories under *one arbitrarily correlated joint local stochastic noise law*
     (removing the product-measure independence hypothesis between factories and LDPC blocks).

2. **Concrete semantic `IncompleteCircuit` for `OutCirc` output residuals**:
   * `FTQCLean.Tower.OutCirc.toResidualCircuit`: views an `OutCirc Out O` with tracking rule `fr`
     as an `IncompleteCircuit X.circ.Loc (Symp O F2 ⧸ S)` whose realizations on fault path `Φ`
     are admissible fault assignments `(F, s)` (`Adm Φ F`, `recLaw s ≠ 0`) and whose semantic
     value is the output Pauli residual `X.residual fr F s` modulo the stabilizer subspace `S`.
   * `FTQCLean.Tower.OutCirc.idealOutputCircuit`: the ideal prepared state on `O` subject to
     output Pauli errors supported on `Ψ` modulo `S`.
   * `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound.toDeltaReduction`: discharges the semantic
     simulation obligation of `DeltaReduction` directly from `IsUnencodingSound` with zero extra
     hypotheses.

3. **Wait-complete tower and concrete Steane open-circuit `δ`-reduction (TKY Appendix Thm `T11`)**:
   * `FTQCLean.Tower.Gadgets.Unenc.levW_deltaReduces`: general `t ≥ 1` wait-complete unencoding
     tower `δ`-reduction at level `n`.
   * `FTQCLean.Tower.Steane.tower_deltaReduces` & `tower_exists_level_deltaReduces`: **zero
     unproved certificates** — for any well-formed preparation `X` and `0 ≤ p ≤ steaneThreshold`,
     the level-`n` wait-complete Steane tower `Steane.tower X n` is
     `(towerBase X * (p * towerRatio p ^ (2 ^ n - 1)))`-reducible to `idealOutputCircuit O S` at
     constant residual rate `steaneBadConst * p` uniformly in `n`, achieving any target `δ > 0` at
     a finite concatenation level `n`.
   * `FTQCLean.Tower.Steane.tower_cssState_deltaReduces`,
     `tower_cssState_extend_deltaReduces`, and
     `tower_cssState_piReduce_extend_deltaReduces`: **hypothesis-free** correlated open-circuit
     `δ`-reduction for preparing `N` arbitrary CSS ancilla states `cssState (V i)` in parallel
     with any surrounding circuit `Circ₀` under arbitrarily correlated joint noise.

## References

* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  `arXiv:1310.2984v3`, Section 6 (lines 449–502).
* O. Fawzi, A. Grospellier, and A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, `arXiv:1808.03821`, Lemma 5 (`lem:concat`).
* S. Tamiya, M. Koashi, and H. Yamasaki, *Polylog-time- and constant-space-overhead
  fault-tolerant quantum computation with quantum low-density parity-check codes*,
  `arXiv:2411.03683v2`, Appendix A (Definitions 12–13, Lemmas 14–15, Appendix Theorem line 3485).
* Q. T. Nguyen and C. A. Pattison, *Quantum fault tolerance with constant-space and
  logarithmic-time overheads*, `arXiv:2411.03632v2`, `state-prep.tex` Lemma `ab-unencode`.
-/

open Finset SmallSetFlip CircuitMemory

/-! ### Part 1: General `UnencodeGadget` → `DeltaReduction` / `DeltaReduces` bridge -/

section UnencodeGadgetDelta

/-- Any uniform local stochastic fault-path law `IsLocalStochastic w (fun _ => p)` satisfies
`SmallSetFlip.IsLocalStochasticSet w id p`. -/
theorem IsLocalStochastic.isLocalStochasticSet_id {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {w : Finset Λ → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) :
    IsLocalStochasticSet w id p := fun A => by
  have h := hw.sum_superset_le A
  rwa [prod_const] at h

namespace CircuitMemory.UnencodeGadget

variable {Λ Q Sem : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype Q] [DecidableEq Q]

/-- **Unencoding gadget as an unconditional `DeltaReduction`** (`U15 → U16`, NP Lemma
`ab-unencode`):
given an `UnencodeGadget Λ Q`, a failure event `fail` bounded by `δ` under every local stochastic
law of rate `p ≥ 0`, per-qubit bad-family enumerators bounded by `c * p`, and semantic simulation
on normal fault paths (`¬ fail Φ`), `C` is `δ`-reducible to `C'` from rate `p` to rate `c * p`. -/
noncomputable def toDeltaReduction (U : UnencodeGadget Λ Q)
    {C : IncompleteCircuit Λ Sem} {C' : IncompleteCircuit Q Sem}
    (fail : Finset Λ → Prop) {p c δ : ℝ} (hp : 0 ≤ p)
    (henum : ∀ q : Q, (U.bad q).enumerator (fun _ => p) ≤ c * p)
    (hfail : ∀ {w : Finset Λ → ℝ}, IsLocalStochastic w (fun _ => p) →
      (open Classical in ∑ Φ : Finset Λ with fail Φ, w Φ) ≤ δ)
    (hsim : ∀ {Φ : Finset Λ}, ¬ fail Φ →
      ∀ r : C.Real Φ, ∃ r' : C'.Real (U.region Φ), C'.sem r' = C.sem r) :
    DeltaReduction C C' (fun _ => p) (fun _ => c * p) δ := by
  classical
  refine
    { flag := fun Φ => decide (fail Φ)
      mapPath := U.region
      sim := fun {Φ} hflag r => hsim (of_decide_eq_false hflag) r
      flag_le := fun {w} hw => by
        have hEq : (univ.filter fun Φ : Finset Λ => decide (fail Φ) = true) =
            univ.filter fun Φ : Finset Λ => fail Φ := by
          ext Φ; simp
        rw [hEq]
        exact hfail hw
      superset_le := fun {w} hw S => by
        rw [prod_const]
        have hdrop : ∑ Φ : Finset Λ with decide (fail Φ) = false ∧ S ⊆ U.region Φ, w Φ ≤
            ∑ Φ : Finset Λ with S ⊆ U.region Φ, w Φ :=
          sum_le_sum_of_subset_of_nonneg
            (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2.2⟩)
            fun Φ _ _ => hw.nonneg Φ
        have hreg := U.isLocalStochasticSet_region hw.nonneg hp hw.isLocalStochasticSet_id henum S
        exact hdrop.trans hreg }

/-- Construct an unencoding `DeltaReduction` directly from a failure `BadFamily` witness whose
enumerator at rate `p` is at most `δ`. -/
noncomputable def toDeltaReduction_of_badFamily (U : UnencodeGadget Λ Q)
    {C : IncompleteCircuit Λ Sem} {C' : IncompleteCircuit Q Sem}
    (fail : Finset Λ → Prop) (failBad : BadFamily Λ) {p c δ : ℝ} (hp : 0 ≤ p)
    (henum : ∀ q : Q, (U.bad q).enumerator (fun _ => p) ≤ c * p)
    (hwit : ∀ Φ : Finset Λ, fail Φ → ¬ failBad.Avoiding Φ)
    (hfail_enum : failBad.enumerator (fun _ => p) ≤ δ)
    (hsim : ∀ {Φ : Finset Λ}, ¬ fail Φ →
      ∀ r : C.Real Φ, ∃ r' : C'.Real (U.region Φ), C'.sem r' = C.sem r) :
    DeltaReduction C C' (fun _ => p) (fun _ => c * p) δ :=
  U.toDeltaReduction fail hp henum
    (fun {w} hw => by
      classical
      have hsub : (univ.filter fun Φ : Finset Λ => fail Φ) ⊆
          univ.filter fun Φ : Finset Λ => ¬ failBad.Avoiding Φ := fun Φ hΦ =>
        mem_filter.mpr ⟨mem_univ _, hwit Φ (mem_filter.mp hΦ).2⟩
      exact ((sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hw.nonneg Φ).trans
        (BadFamily.prob_not_avoiding_le hw failBad)).trans hfail_enum)
    hsim

/-- `DeltaReduces` form of `UnencodeGadget.toDeltaReduction`. -/
theorem deltaReduces (U : UnencodeGadget Λ Q)
    {C : IncompleteCircuit Λ Sem} {C' : IncompleteCircuit Q Sem}
    (fail : Finset Λ → Prop) {p c δ : ℝ} (hp : 0 ≤ p)
    (henum : ∀ q : Q, (U.bad q).enumerator (fun _ => p) ≤ c * p)
    (hfail : ∀ {w : Finset Λ → ℝ}, IsLocalStochastic w (fun _ => p) →
      (open Classical in ∑ Φ : Finset Λ with fail Φ, w Φ) ≤ δ)
    (hsim : ∀ {Φ : Finset Λ}, ¬ fail Φ →
      ∀ r : C.Real Φ, ∃ r' : C'.Real (U.region Φ), C'.sem r' = C.sem r) :
    DeltaReduces C C' (fun _ => p) (fun _ => c * p) δ :=
  ⟨U.toDeltaReduction fail hp henum hfail hsim⟩

/-- Correlated contextual extension of an unencoding gadget into any disjoint surrounding circuit
`C₀` under arbitrarily correlated joint local stochastic noise on `Λ ⊕ Loc₀`. -/
theorem extend_deltaReduces {Loc₀ Sem₀ SemOut : Type*} [Fintype Loc₀] [DecidableEq Loc₀]
    (U : UnencodeGadget Λ Q) {C : IncompleteCircuit Λ Sem} {C' : IncompleteCircuit Q Sem}
    (fail : Finset Λ → Prop) {p c δ : ℝ} (hp : 0 ≤ p)
    (henum : ∀ q : Q, (U.bad q).enumerator (fun _ => p) ≤ c * p)
    (hfail : ∀ {w : Finset Λ → ℝ}, IsLocalStochastic w (fun _ => p) →
      (open Classical in ∑ Φ : Finset Λ with fail Φ, w Φ) ≤ δ)
    (hsim : ∀ {Φ : Finset Λ}, ¬ fail Φ →
      ∀ r : C.Real Φ, ∃ r' : C'.Real (U.region Φ), C'.sem r' = C.sem r)
    (combine : Sem → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces (C.compose combine C₀) (C'.compose combine C₀)
      (Sum.elim (fun _ => p) p₀) (Sum.elim (fun _ => c * p) p₀) δ :=
  (U.deltaReduces fail hp henum hfail hsim).extend combine C₀ p₀

/-- **Simultaneous `N`-factory correlated unencoding `δ`-reduction** inside an arbitrary
surrounding circuit `C₀` (e.g., an LDPC computation): reduces `N` disjoint unencoding ancilla
factories simultaneously under *one arbitrarily correlated joint local stochastic noise law* on
`(Σ i : Fin N, Λ i) ⊕ Loc₀`, with total failure bound `∑ i, δ i` and **zero independence
assumption** between the factories and `C₀`. -/
theorem piReduce_extend_deltaReduces {N : ℕ}
    {ΛF : Fin N → Type*} [∀ i, Fintype (ΛF i)] [∀ i, DecidableEq (ΛF i)]
    {QF : Fin N → Type*} [∀ i, Fintype (QF i)] [∀ i, DecidableEq (QF i)]
    {SemF : Fin N → Type*} {SemFOut Loc₀ Sem₀ SemOut : Type*}
    [Fintype Loc₀] [DecidableEq Loc₀]
    (U : ∀ i : Fin N, UnencodeGadget (ΛF i) (QF i))
    {C : ∀ i : Fin N, IncompleteCircuit (ΛF i) (SemF i)}
    {C' : ∀ i : Fin N, IncompleteCircuit (QF i) (SemF i)}
    (fail : ∀ i : Fin N, Finset (ΛF i) → Prop) {p : ℝ} {c δ : Fin N → ℝ} (hp : 0 ≤ p)
    (henum : ∀ i (q : QF i), ((U i).bad q).enumerator (fun _ => p) ≤ c i * p)
    (hfail : ∀ i, ∀ {w : Finset (ΛF i) → ℝ}, IsLocalStochastic w (fun _ => p) →
      (open Classical in ∑ Φ : Finset (ΛF i) with fail i Φ, w Φ) ≤ δ i)
    (hsim : ∀ i, ∀ {Φ : Finset (ΛF i)}, ¬ fail i Φ →
      ∀ r : (C i).Real Φ, ∃ r' : (C' i).Real ((U i).region Φ), (C' i).sem r' = (C i).sem r)
    (combineF : (∀ i : Fin N, SemF i) → SemFOut)
    (combine : SemFOut → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces ((IncompleteCircuit.piCompose combineF C).compose combine C₀)
      ((IncompleteCircuit.piCompose combineF C').compose combine C₀)
      (Sum.elim (fun _ => p) p₀)
      (Sum.elim (fun x => c x.1 * p) p₀)
      (∑ i : Fin N, δ i) :=
  (DeltaReduces.piReduce combineF (C := C) (C' := C')
    (p := fun _ _ => p) (q := fun i _ => c i * p) (δ := δ)
    (fun i => (U i).deltaReduces (fail i) hp (henum i) (hfail i) (hsim i))).extend combine C₀ p₀

end CircuitMemory.UnencodeGadget

end UnencodeGadgetDelta

/-! ### Part 2: Concrete semantic `IncompleteCircuit` for `OutCirc` output residuals -/

namespace FTQCLean.Tower

section ResidualCircuit

variable {Out O : Type} [Fintype O] [DecidableEq O]

omit [Fintype O] [DecidableEq O] in
/-- A fault-free `OutCirc` has zero output residual at every ideal record `s`. -/
theorem OutCirc.residual_zero (X : OutCirc Out O) (fr : (X.circ.Loc → F2) → Symp O F2)
    (s : X.circ.Loc → F2) : X.residual fr 0 s = 0 := by
  have h0 : X.circ.frag.outFrame 0 0 = 0 := by
    have h := X.circ.frag.outFrame_add 0 0 0 0
    rw [add_zero, add_zero] at h
    exact add_eq_left.mp h.symm
  rw [OutCirc.residual, h0, Frag.flip_zero, add_zero, map_zero, zero_add]
  exact ZModModule.add_self _

/-- View an `OutCirc Out O` with tracking rule `fr` as an `IncompleteCircuit` on `X.circ.Loc`
whose semantic space is the output Pauli-error quotient `Symp O F2 ⧸ S` modulo the stabilizer
subspace `S` of the target prepared state. -/
noncomputable def OutCirc.toResidualCircuit (X : OutCirc Out O)
    (fr : (X.circ.Loc → F2) → Symp O F2) (S : Submodule F2 (Symp O F2)) :
    IncompleteCircuit X.circ.Loc (Symp O F2 ⧸ S) where
  Real Φ := { p : (X.circ.Loc → Symp X.circ.Q F2) × (X.circ.Loc → F2) //
    X.circ.frag.Adm Φ p.1 ∧ X.circ.frag.recLaw p.2 ≠ 0 }
  sem r := Submodule.Quotient.mk (X.residual fr r.val.1 r.val.2)
  ideal := 0
  sem_empty r := by
    have hF0 : r.val.1 = 0 := r.property.1.eq_zero
    rw [hF0, X.residual_zero fr r.val.2]
    rfl

/-- The ideal prepared state on `O` subject to output Pauli errors supported in `Ψ` modulo `S`,
as an `IncompleteCircuit O (Symp O F2 ⧸ S)`. -/
def OutCirc.idealOutputCircuit (O : Type) [Fintype O] [DecidableEq O]
    (S : Submodule F2 (Symp O F2)) :
    IncompleteCircuit O (Symp O F2 ⧸ S) where
  Real Ψ := { e : Symp O F2 // IsSupportedMod S e (sympRegion Ψ) }
  sem r := Submodule.Quotient.mk r.val
  ideal := 0
  sem_empty := fun ⟨e, he⟩ => by
    rw [CircuitMemory.sympRegion_empty] at he
    exact (Submodule.Quotient.mk_eq_zero S).mpr he.mem_of_empty

/-- **Unencoding soundness directly discharges `DeltaReduction`** between
`X.toResidualCircuit fr S` and `OutCirc.idealOutputCircuit O S` with zero extra semantic
hypotheses. -/
noncomputable def Gadgets.Unenc.IsUnencodingSound.toDeltaReduction {X : OutCirc Out O}
    {fr : (X.circ.Loc → F2) → Symp O F2} {U : UnencodeGadget X.circ.Loc O}
    {fail : Finset X.circ.Loc → Prop} {S : Submodule F2 (Symp O F2)}
    (hsound : Gadgets.Unenc.IsUnencodingSound X fr U.region fail S)
    {p c δ : ℝ} (hp : 0 ≤ p)
    (henum : ∀ o : O, (U.bad o).enumerator (fun _ => p) ≤ c * p)
    (hfail : ∀ {w : Finset X.circ.Loc → ℝ}, IsLocalStochastic w (fun _ => p) →
      (open Classical in ∑ Φ : Finset X.circ.Loc with fail Φ, w Φ) ≤ δ) :
    DeltaReduction (X.toResidualCircuit fr S) (OutCirc.idealOutputCircuit O S)
      (fun _ => p) (fun _ => c * p) δ :=
  U.toDeltaReduction fail hp henum hfail fun {Φ} hnfail r =>
    ⟨⟨X.residual fr r.val.1 r.val.2, hsound Φ r.val.1 r.property.1 hnfail r.val.2 r.property.2⟩,
      rfl⟩

/-- `DeltaReduces` form of `Gadgets.Unenc.IsUnencodingSound.toDeltaReduction`. -/
theorem Gadgets.Unenc.IsUnencodingSound.deltaReduces {X : OutCirc Out O}
    {fr : (X.circ.Loc → F2) → Symp O F2} {U : UnencodeGadget X.circ.Loc O}
    {fail : Finset X.circ.Loc → Prop} {S : Submodule F2 (Symp O F2)}
    (hsound : Gadgets.Unenc.IsUnencodingSound X fr U.region fail S)
    {p c δ : ℝ} (hp : 0 ≤ p)
    (henum : ∀ o : O, (U.bad o).enumerator (fun _ => p) ≤ c * p)
    (hfail : ∀ {w : Finset X.circ.Loc → ℝ}, IsLocalStochastic w (fun _ => p) →
      (open Classical in ∑ Φ : Finset X.circ.Loc with fail Φ, w Φ) ≤ δ) :
    DeltaReduces (X.toResidualCircuit fr S) (OutCirc.idealOutputCircuit O S)
      (fun _ => p) (fun _ => c * p) δ :=
  ⟨hsound.toDeltaReduction hp henum hfail⟩

end ResidualCircuit

/-! ### Part 3: General wait-complete tower `levW` open-circuit `δ`-reduction -/

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]

/-- **General wait-complete unencoding tower `δ`-reduction** (`t ≥ 1`, level `n`):
any sound wait-complete tower `U.levW t trX trZ D hD X n` below `levelRatioW t (4 * D) p ≤ 1 / 2`
is `(Fintype.card (wcBase X).circ.Loc * (p * G.levelRatioW t (4 * D) p ^ (2 ^ n - 1)))`-reducible
to `OutCirc.idealOutputCircuit O S` at uniform output residual rate
`2 * (Fintype.card U.frag.Loc * (4 * D : ℕ)) * p` — completely independent of `n`. -/
theorem levW_deltaReduces (t : ℕ) (trX trZ : (U.frag.Loc → F2) → F2) (D : ℕ)
    (hD : G.rectBound ≤ D) (ht : 1 ≤ t) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hU : Fintype.card U.frag.Loc ≤ D)
    (hec : ∀ b, ∃ e, (Sum.inl b : G.B ⊕ G.EAnc) ∈ (G.ec.op e).support)
    {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {S : Submodule F2 (Symp O F2)}
    (hT : (U.levW t trX trZ D hD X n).IsSound S)
    {p : ℝ} (hp : 0 ≤ p) (hc : G.levelRatioW t (4 * D) p ≤ 1 / 2) :
    DeltaReduces
      ((U.levW t trX trZ D hD X n).out.toResidualCircuit (U.levW t trX trZ D hD X n).fr S)
      (OutCirc.idealOutputCircuit O S)
      (fun _ => p)
      (fun _ => (2 * (Fintype.card U.frag.Loc * (4 * D : ℕ)) : ℝ) * p)
      (Fintype.card (wcBase X).circ.Loc * (p * G.levelRatioW t (4 * D) p ^ (2 ^ n - 1))) := by
  have hsound : IsUnencodingSound (U.levW t trX trZ D hD X n).out
      (U.levW t trX trZ D hD X n).fr ((U.levW t trX trZ D hD X n).gadget hT).region
      (U.levW t trX trZ D hD X n).fail S :=
    hT.sound.mono hT.reg_subset
  refine hsound.deltaReduces hp
    (fun o => by
      change ((U.levW t trX trZ D hD X n).regFam o).enumerator (fun _ => p) ≤ _
      exact (U.enumerator_regFam_levW_le_two_mul t trX trZ D hD ht hG hUW hU hec
        hX hXout hmeas n o hp hc).trans_eq (by push_cast; ring))
    (fun {w} hw => by
      classical
      exact U.prob_fail_levW_le t trX trZ D hD ht hG hUW hU hec hX hXout hmeas n hT
        hw.nonneg hp hw.isLocalStochasticSet_id (hc.trans (by norm_num)))

end Gadgets.Unenc

/-! ### Part 4: Concrete concatenated Steane open-circuit `δ`-reduction (TKY `T11`, NP `N3`) -/

namespace Steane

open Gadgets.Unenc

variable {Out O : Type} [Fintype O] [DecidableEq O]

/-- **TKY Appendix Theorem (`T11`) / NP Lemma `ab-unencode` (`N3`) for the concrete wait-complete
concatenated Steane tower** — **with zero unproved gadget certificates**:
for every well-formed preparation `X : OutCirc Out O` acting on every output qubit and never
measuring one, every stabilizer subspace `S` containing the images of `Z`-type input errors of
`X`, every concatenation level `n : ℕ`, and every physical error rate `0 ≤ p ≤ steaneThreshold`,
`Steane.tower X n` is `(towerBase X * (p * towerRatio p ^ (2 ^ n - 1)))`-reducible to
`OutCirc.idealOutputCircuit O S` at constant output residual rate `steaneBadConst * p` uniformly
in `n`. -/
theorem tower_deltaReduces {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {S : Submodule F2 (Symp O F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      Symp.comap X.out (X.circ.frag.outFrame v 0) ∈ S)
    {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold) :
    DeltaReduces
      ((tower X n).toResidualCircuit (towerFr X n) S)
      (OutCirc.idealOutputCircuit O S)
      (fun _ => p) (fun _ => (steaneBadConst : ℝ) * p)
      ((towerBase X : ℝ) * (p * towerRatio p ^ (2 ^ n - 1))) := by
  have hsound := tower_isUnencodingSound hX hXout hmeas n h0
  refine hsound.deltaReduces hp
    (fun o => enumerator_towerGadget_bad_le hX hXout hmeas n o hp hθ)
    (fun {w} hw => by
      classical
      exact sum_towerFail_le hX hXout hmeas n hw.nonneg hp hθ hw.isLocalStochasticSet_id)

/-- **Arbitrarily small `δ` open-circuit `δ`-reducibility for the concatenated Steane tower**:
for every target failure probability `δ > 0` and every physical rate `0 ≤ p ≤ steaneThreshold`,
there exists a concatenation level `n : ℕ` at which `Steane.tower X n` is `δ`-reducible to
`OutCirc.idealOutputCircuit O S` at constant output residual rate `steaneBadConst * p`. -/
theorem tower_exists_level_deltaReduces {X : OutCirc Out O} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    {S : Submodule F2 (Symp O F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      Symp.comap X.out (X.circ.frag.outFrame v 0) ∈ S)
    {p δ : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold) (hδ : 0 < δ) :
    ∃ n : ℕ, DeltaReduces
      ((tower X n).toResidualCircuit (towerFr X n) S)
      (OutCirc.idealOutputCircuit O S)
      (fun _ => p) (fun _ => (steaneBadConst : ℝ) * p) δ := by
  have hrat0 : 0 ≤ towerRatio p := towerRatio_nonneg hp
  have hrat_half : towerRatio p ≤ 1 / 2 := towerRatio_le_half hθ
  have hten : Filter.Tendsto (fun n : ℕ => (towerBase X : ℝ) * (p * (1 / 2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (hpow.const_mul p).const_mul (towerBase X : ℝ)
  have hev := (tendsto_order.mp hten).2 δ hδ
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hev
  have hpow_le : towerRatio p ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ n := by
    have h1 : towerRatio p ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ n - 1) :=
      pow_le_pow_left₀ hrat0 hrat_half (2 ^ n - 1)
    have h2 : n ≤ 2 ^ n - 1 := by
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2)
  have hδ_le : (towerBase X : ℝ) * (p * towerRatio p ^ (2 ^ n - 1)) ≤ δ := by
    have hle1 : (towerBase X : ℝ) * (p * towerRatio p ^ (2 ^ n - 1)) ≤
        (towerBase X : ℝ) * (p * (1 / 2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hp) (Nat.cast_nonneg _)
    exact hle1.trans (hn n le_rfl).le
  exact ⟨n, (tower_deltaReduces hX hXout hmeas n h0 hp hθ).mono (fun _ => le_rfl) (fun _ => le_rfl)
    hδ_le⟩

/-- **Hypothesis-free open-circuit `δ`-reduction for any CSS ancilla state `cssState V`**:
for every binary linear code `V : LinearCode F2 R`, every level `n : ℕ`, and every
`0 ≤ p ≤ steaneThreshold`, `Steane.tower (cssState V) n` is
`(towerBase (cssState V) * (p * towerRatio p ^ (2 ^ n - 1)))`-reducible to
`OutCirc.idealOutputCircuit R (cssPhase V)` at uniform residual rate `steaneBadConst * p`. -/
theorem tower_cssState_deltaReduces {R : Type} [Fintype R] [DecidableEq R]
    (V : LinearCode F2 R) (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold) :
    DeltaReduces
      ((tower (cssState V) n).toResidualCircuit (towerFr (cssState V) n)
        (SingleShotBlocks.BlockCSS.cssPhase V))
      (OutCirc.idealOutputCircuit R (SingleShotBlocks.BlockCSS.cssPhase V))
      (fun _ => p) (fun _ => (steaneBadConst : ℝ) * p)
      ((towerBase (cssState V) : ℝ) * (p * towerRatio p ^ (2 ^ n - 1))) :=
  tower_deltaReduces (cssState_wellFormed V) (cssState_out_mem V) (cssState_not_isMeas V) n
    (fun v hv => SingleShotBlocks.BlockCSS.mem_cssPhase.2 (cssState_mem V v hv)) hp hθ

/-- **Correlated contextual extension of a concatenated Steane CSS ancilla factory** into ANY
disjoint surrounding circuit `C₀` under arbitrarily correlated joint local stochastic noise. -/
theorem tower_cssState_extend_deltaReduces {R : Type} [Fintype R] [DecidableEq R]
    {Loc₀ Sem₀ SemOut : Type*} [Fintype Loc₀] [DecidableEq Loc₀]
    (V : LinearCode F2 R) (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold)
    (combine : (Symp R F2 ⧸ SingleShotBlocks.BlockCSS.cssPhase V) → Sem₀ → SemOut)
    (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces
      (((tower (cssState V) n).toResidualCircuit (towerFr (cssState V) n)
        (SingleShotBlocks.BlockCSS.cssPhase V)).compose combine C₀)
      ((OutCirc.idealOutputCircuit R (SingleShotBlocks.BlockCSS.cssPhase V)).compose combine C₀)
      (Sum.elim (fun _ => p) p₀)
      (Sum.elim (fun _ => (steaneBadConst : ℝ) * p) p₀)
      ((towerBase (cssState V) : ℝ) * (p * towerRatio p ^ (2 ^ n - 1))) :=
  (tower_cssState_deltaReduces V n hp hθ).extend combine C₀ p₀

/-- **`N` parallel concatenated Steane CSS ancilla factories composed with an arbitrary surrounding
circuit `C₀` under ONE arbitrarily correlated joint local stochastic noise law** (`U15` + `T11` +
`U18` — **zero independence assumption** between factories and the LDPC computation!):
simultaneously reduces all `N` factories to ideal CSS ancilla states with per-qubit residual rate
`steaneBadConst * p` and total failure bound
`∑ i : Fin N, towerBase (cssState (V i)) * (p * towerRatio p ^ (2 ^ (n i) - 1))`. -/
theorem tower_cssState_piReduce_extend_deltaReduces {N : ℕ}
    {RF : Fin N → Type} [∀ i, Fintype (RF i)] [∀ i, DecidableEq (RF i)]
    {SemFOut Loc₀ Sem₀ SemOut : Type*} [Fintype Loc₀] [DecidableEq Loc₀]
    (V : ∀ i : Fin N, LinearCode F2 (RF i)) (n : Fin N → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hθ : p ≤ steaneThreshold)
    (combineF : (∀ i : Fin N, Symp (RF i) F2 ⧸ SingleShotBlocks.BlockCSS.cssPhase (V i)) → SemFOut)
    (combine : SemFOut → Sem₀ → SemOut) (C₀ : IncompleteCircuit Loc₀ Sem₀) (p₀ : Loc₀ → ℝ) :
    DeltaReduces
      ((IncompleteCircuit.piCompose combineF fun i =>
        (tower (cssState (V i)) (n i)).toResidualCircuit (towerFr (cssState (V i)) (n i))
          (SingleShotBlocks.BlockCSS.cssPhase (V i))).compose combine C₀)
      ((IncompleteCircuit.piCompose combineF fun i =>
        OutCirc.idealOutputCircuit (RF i) (SingleShotBlocks.BlockCSS.cssPhase (V i))).compose
        combine C₀)
      (Sum.elim (fun _ => p) p₀)
      (Sum.elim (fun _ => (steaneBadConst : ℝ) * p) p₀)
      (∑ i : Fin N,
        (towerBase (cssState (V i)) : ℝ) * (p * towerRatio p ^ (2 ^ (n i) - 1))) :=
  (DeltaReduces.piReduce combineF
    (C := fun i => (tower (cssState (V i)) (n i)).toResidualCircuit
      (towerFr (cssState (V i)) (n i)) (SingleShotBlocks.BlockCSS.cssPhase (V i)))
    (C' := fun i => OutCirc.idealOutputCircuit (RF i) (SingleShotBlocks.BlockCSS.cssPhase (V i)))
    (p := fun _ _ => p) (q := fun _ _ => (steaneBadConst : ℝ) * p)
    (δ := fun i => (towerBase (cssState (V i)) : ℝ) * (p * towerRatio p ^ (2 ^ (n i) - 1)))
    (fun i => tower_cssState_deltaReduces (V i) (n i) hp hθ)).extend combine C₀ p₀

end Steane

end FTQCLean.Tower
