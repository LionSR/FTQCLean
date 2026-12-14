/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FTErrorCorrection
import FTQCLean.FT.Location.FaultExpansion

/-!
# From Pauli faults to arbitrary faults, and from the Pauli frame to Hilbert space

The fault-tolerance theorems of `FTQCLean.FT.FTMeasurement` and `FTQCLean.FT.FTErrorCorrection`
are proved in the *Pauli-frame model*: every fault is a Pauli operator and a code block is an
ideal codeword acted on by a Pauli error, recorded by its symplectic vector. Gottesman justifies
this reduction by Theorem 10.1 and Corollary 10.2 (the fault-tolerance properties are linear in
the operators at the faulty locations, and the Pauli operators supported on a location span all
its operators). This file proves both halves of that justification at the level of Hilbert-space
operators.

## The model

*Gadget circuits with locations* (`LocGadget`). A gadget acts on a register of qubits `Q`. Each
location `l` acts on the qubits `supp l`. The circuit is given by a multilinear map `eval` of the
operators placed at its locations, with values in any complex vector space `W` (operators of the
data block, linear functionals for a destructive measurement, vectors for a preparation, ...).
The ideal action of every location is part of `eval`; the operator put at a location is its
*fault* operator, inserted after the ideal action (Gottesman's Pauli error model; at a
measurement location, before the ideal measurement). A fault-free location carries a multiple of
the identity. A family `N` of operators is *faulty at most on the fault path `Φ`*
(`LocGadget.IsFaultFamily`) when `N l` is supported on `supp l` for `l ∈ Φ` and is a multiple of
the identity elsewhere; it is a *Pauli branch* (`LocGadget.IsPauliFault`) when moreover every
`N l` is the matrix of a Pauli operator supported on `supp l` (the identity off `Φ`). A CP map at
location `l` is given by a family of Kraus operators supported on `supp l`; the Kraus operators of
the whole noisy gadget are the values of `eval` at all choices of one Kraus operator per location
(`LocGadget.krausOp`).

*Fault-tolerance properties as subspaces.* Every property of Definitions 10.13–10.18 is, for a
fixed number of faults, membership of the gadget operator in a complex subspace of `W`:

* `Gadget.recoverySpace S s`: operators mapping every state into the `s`-filter space
  `S.errorSpace s` (ECRP, Definition 10.17, which has no input filter);
* `Gadget.correctSpace F z r U`: operators `op` with `Gadget.IdealDecodeCorrect F z r U op`, that
  is, after the ideal decoder of `F` they act on `r`-filtered inputs as `U` on the logical state,
  up to a transition of the syndrome register (ECCP, Definition 10.18; Definition 10.11);
* `Gadget.measSpace F z r Π`: linear maps `K` (a Kraus branch of a measurement reporting some
  outcome `o`) that vanish on every `r`-filtered input whose ideally decoded and re-encoded state
  is annihilated by the projector `Π` of the ideal measurement onto the outcome `o` (MCP,
  Definition 10.15: the branch reporting `o` only fires on states whose ideal measurement can
  give `o`);
* `S.errorSpace s` and `Gadget.prepCorrectSpace F z v`: PPP and PCP (Definitions 10.13, 10.14).

Each Hilbert property is the conjunction of these memberships over the relevant input error
counts: `Gadget.IsFTECH` (ECRP + ECCP, implying `Gadget.IsEC`), `Gadget.IsMCPH` and
`Gadget.IsPrep` of `FTQCLean.FT.FrameGadgets`.

*The Pauli frame in Hilbert space.* A frame `e : Symp ι F2` on an ideal codeword `χ` is the state
`toMatrix (GenPauli.ofSymp e) *ᵥ χ`. An operator realizes a frame EC gadget `G` with `s` faults
(`PauliFrame.RealizesEC`) if for every Pauli input error `E` it maps `E χ` to a scalar times
`out E φ · χ` for one frame branch `φ` with at most `s` faults, uniformly in the codeword `χ`.
A linear map realizes a frame measurement gadget (`PauliFrame.RealizesMeas`) if it can only fire
on an input `E χ` when some frame branch with at most `s` faults reports its outcome and the
ideal outcome of that branch has nonzero probability on `χ`.

## Main statements

* `LocGadget.eval_update_linearComb` and `LocGadget.mem_of_update_linearComb`
  (**Theorem 10.1**): a property holding with the operators `E` and `F` at a faulty location holds
  with `α E + β F`.
* `LocGadget.mem_of_forall_pauli` (**Corollary 10.2**): a property holding for every Pauli branch
  on a fault path holds for every family of operators faulty at most on that fault path, and
  `LocGadget.krausOp_mem_of_forall_pauli` for every Kraus operator of the gadget with arbitrary
  CP maps at the faulty locations.
* `Gadget.eq_sum_dec_mulVec`, `Gadget.eq_of_forall_mul_dec_mul_encoder`: every state is a sum of
  Pauli errors `dec s` on codewords; operators are determined by their action on these.
* `Gadget.mem_recoverySpace_of_blocks`, `Gadget.idealDecodeCorrect_of_blocks`,
  `Gadget.measCorrect_of_blocks`: the Hilbert ECRP, ECCP and MCP follow from their restrictions to
  the states `dec s · codeword`.
* `PauliFrame.RealizesEC.isFTECH`: a realization of a frame FTEC gadget (Gottesman,
  Definitions 10.17–10.18 in the frame model) satisfies the Hilbert ECRP and ECCP.
* `PauliFrame.RealizesMeas.isMCPH`: a realization of a frame measurement gadget with the MCP
  satisfies the Hilbert MCP.
* `PauliFrame.RealizesPrep.isPrep`: a realization of a frame preparation gadget with PPP and PCP
  satisfies the Hilbert PPP and PCP (`Gadget.IsPrep`).
* `Gadget.sum_measCorrect_eq`: for a trace-preserving family of measurement-correct Kraus
  operators, the probability of every outcome on an `r`-filtered state equals the probability of
  that outcome in the ideal measurement of the ideally decoded state (eq. (10.21) as an equality
  of outcome distributions).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.2 (Definitions 10.7, 10.8, 10.11–10.18, Theorem 10.1,
Corollary 10.2).
-/

open Finset Matrix
open scoped Kronecker

/-! ### Gadget circuits with locations: Theorem 10.1 and Corollary 10.2 -/

/-- A noisy gadget circuit on the qubits `Q` with locations `Loc`, at the operator level: the
location `l` acts on the qubits `supp l`, and `eval N` is the operator of the circuit (with values
in `W`) when the fault operator `N l` is inserted after the ideal action of every location `l`
(Gottesman, Definitions 10.2 and 10.9, the realization of a gadget for a fault path). -/
structure LocGadget (Q Loc W : Type*) [Fintype Q] [DecidableEq Q] [AddCommMonoid W]
    [Module ℂ W] where
  /-- The qubits of each location. -/
  supp : Loc → Finset Q
  /-- The operator of the circuit as a multilinear function of the fault operators. -/
  eval : MultilinearMap (RingHom.id ℂ) (fun _ : Loc => Matrix (Q → F2) (Q → F2) ℂ) W

namespace LocGadget

variable {Q Loc W : Type*} [Fintype Q] [DecidableEq Q] [AddCommMonoid W] [Module ℂ W]
  (G : LocGadget Q Loc W)

/-- The family `N` of fault operators is faulty at most on the fault path `Φ`: on `Φ` each
operator acts on the qubits of its location, and off `Φ` it is a multiple of the identity
(a fault-free location). -/
def IsFaultFamily (Φ : Finset Loc) (N : Loc → Matrix (Q → F2) (Q → F2) ℂ) : Prop :=
  (∀ l ∈ Φ, ManyBody.IsSupportedOn (N l) (G.supp l)) ∧
    ∀ l ∉ Φ, N l ∈ Submodule.span ℂ {(1 : Matrix (Q → F2) (Q → F2) ℂ)}

/-- A Pauli branch on the fault path `Φ`: a Pauli operator acting on the qubits of each faulty
location and the identity at every other location. -/
def IsPauliFault (Φ : Finset Loc) (P : Loc → Pauli Q) : Prop :=
  (∀ l ∈ Φ, (P l).support ⊆ G.supp l) ∧ ∀ l ∉ Φ, P l = 1

/-- The operator of a Pauli branch. -/
noncomputable def pauliBranch (P : Loc → Pauli Q) : W :=
  G.eval fun l => Pauli.toMatrix (P l)

theorem IsPauliFault.isFaultFamily {Φ : Finset Loc} {P : Loc → Pauli Q}
    (h : G.IsPauliFault Φ P) : G.IsFaultFamily Φ fun l => Pauli.toMatrix (P l) :=
  ⟨fun l hl => (Pauli.isSupportedOn_toMatrix (P l)).mono (h.1 l hl), fun l hl => by
    change Pauli.toMatrix (P l) ∈ _
    rw [h.2 l hl, map_one]
    exact Submodule.mem_span_singleton_self _⟩

/-- A family faulty at most on `Φ` is faulty at most on every larger fault path. -/
theorem IsFaultFamily.mono {Φ Ψ : Finset Loc} {N : Loc → Matrix (Q → F2) (Q → F2) ℂ}
    (h : G.IsFaultFamily Φ N) (hΦ : Φ ⊆ Ψ) : G.IsFaultFamily Ψ N := by
  refine ⟨fun l hl => ?_, fun l hl => h.2 l fun h' => hl (hΦ h')⟩
  by_cases hlΦ : l ∈ Φ
  · exact h.1 l hlΦ
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h.2 l hlΦ)
    rw [← hc]
    exact (ManyBody.isSupportedOn_one (G.supp l)).smul c

/-- **Theorem 10.1 (linearity of a gadget in one faulty location).** Replacing the operator at
one location `L` by a linear combination `α E + β F` gives the same linear combination of the
operators of the gadget with `E` and with `F` at `L`. -/
theorem eval_update_linearComb [DecidableEq Loc] (N : Loc → Matrix (Q → F2) (Q → F2) ℂ) (L : Loc)
    (α β : ℂ) (E F : Matrix (Q → F2) (Q → F2) ℂ) :
    G.eval (Function.update N L (α • E + β • F)) =
      α • G.eval (Function.update N L E) + β • G.eval (Function.update N L F) := by
  rw [G.eval.map_update_add, G.eval.map_update_smul, G.eval.map_update_smul, RingHom.id_apply,
    RingHom.id_apply]

/-- **Theorem 10.1 (Gottesman, p. 171).** Let `C₁` and `C₂` be two realizations of a gadget that
differ only at the location `L`, carrying `E` and `F` there, and let `C₃` carry `α E + β F`
at `L`. A fault-tolerance property (a subspace `P` of operators) that holds for `C₁` and `C₂`
holds for `C₃`. -/
theorem mem_of_update_linearComb [DecidableEq Loc] {P : Submodule ℂ W}
    (N : Loc → Matrix (Q → F2) (Q → F2) ℂ) (L : Loc) (α β : ℂ)
    {E F : Matrix (Q → F2) (Q → F2) ℂ} (hE : G.eval (Function.update N L E) ∈ P)
    (hF : G.eval (Function.update N L F) ∈ P) :
    G.eval (Function.update N L (α • E + β • F)) ∈ P := by
  rw [eval_update_linearComb]
  exact P.add_mem (P.smul_mem α hE) (P.smul_mem β hF)

/-- The Pauli matrices supported on `T` span the operators supported on `T`
(Gottesman, Corollary 2.5). -/
theorem isSupportedOn_mem_span_pauli {T : Finset Q} {A : Matrix (Q → F2) (Q → F2) ℂ}
    (hA : ManyBody.IsSupportedOn A T) :
    A ∈ Submodule.span ℂ (Pauli.toMatrix '' {P : Pauli Q | P.support ⊆ T}) := by
  have h := GenPauli.span_toMatrix_support_subset (φ := F2.toPhase) Pauli.phaseChar
    Pauli.isPrimitive_phaseChar_toPhase T
  change A ∈ Submodule.span ℂ ((fun P : Pauli Q => GenPauli.toMatrix Pauli.phaseChar P) ''
    {P | P.support ⊆ T})
  rw [h]
  exact hA

/-- **Corollary 10.2 (Gottesman, p. 171).** If a fault-tolerance property `P` (a subspace of
operators of the gadget) holds for every Pauli branch on the fault path `Φ`, it holds for every
family of fault operators that is faulty at most on `Φ`: arbitrary operators acting on the qubits
of the faulty locations. -/
theorem mem_of_forall_pauli [Finite Loc] {P : Submodule ℂ W} {Φ : Finset Loc}
    (h : ∀ Pf : Loc → Pauli Q, G.IsPauliFault Φ Pf → G.pauliBranch Pf ∈ P)
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : G.IsFaultFamily Φ N) : G.eval N ∈ P := by
  classical
  let B : Loc → Set (Matrix (Q → F2) (Q → F2) ℂ) := fun l =>
    if l ∈ Φ then Pauli.toMatrix '' {P : Pauli Q | P.support ⊆ G.supp l} else {1}
  refine G.eval.mem_of_forall_mem_span P B (fun N' hN' => ?_) N fun l => ?_
  · have hex : ∀ l, ∃ Pl : Pauli Q, (l ∈ Φ → Pl.support ⊆ G.supp l) ∧ (l ∉ Φ → Pl = 1) ∧
        Pauli.toMatrix Pl = N' l := by
      intro l
      by_cases hl : l ∈ Φ
      · have h1 := hN' l
        simp only [B, hl, ↓reduceIte] at h1
        obtain ⟨Pl, hPl, hPN⟩ := h1
        exact ⟨Pl, fun _ => hPl, fun h' => absurd hl h', hPN⟩
      · have h1 := hN' l
        simp only [B, hl, ↓reduceIte, Set.mem_singleton_iff] at h1
        exact ⟨1, fun h' => absurd h' hl, fun _ => rfl, by rw [map_one, h1]⟩
    choose Pf hPf₁ hPf₂ hPf₃ using hex
    have hbr := h Pf ⟨fun l hl => hPf₁ l hl, fun l hl => hPf₂ l hl⟩
    have hfun : (fun l => Pauli.toMatrix (Pf l)) = N' := funext hPf₃
    rw [pauliBranch, hfun] at hbr
    exact hbr
  · by_cases hl : l ∈ Φ
    · simp only [B, hl, ↓reduceIte]
      exact isSupportedOn_mem_span_pauli (hN.1 l hl)
    · simp only [B, hl, ↓reduceIte]
      exact hN.2 l hl

/-- The Kraus operator of a noisy gadget for one choice `a` of a Kraus operator `K l (a l)` at
every location: when every location `l` carries the CP map with Kraus operators `K l`, the noisy
gadget is the CP map whose Kraus operators are the `krausOp K a`. -/
def krausOp {A : Loc → Type*} (K : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ) (a : ∀ l, A l) : W :=
  G.eval fun l => K l (a l)

/-- The CP maps `K` (given by their Kraus operators) are faults on the fault path `Φ`: on `Φ`
every Kraus operator acts on the qubits of its location, and off `Φ` every Kraus operator is a
multiple of the identity (a Kraus representation of the ideal location). -/
def IsKrausFault {A : Loc → Type*} (Φ : Finset Loc)
    (K : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ) : Prop :=
  ∀ a : ∀ l, A l, G.IsFaultFamily Φ fun l => K l (a l)

/-- **Corollary 10.2 for CP maps.** If a fault-tolerance property holds for every Pauli branch on
the fault path `Φ`, it holds for every Kraus operator of the gadget in which the locations of `Φ`
carry arbitrary CP maps: the noisy gadget, as a CP map, satisfies the property. -/
theorem krausOp_mem_of_forall_pauli [Finite Loc] {P : Submodule ℂ W} {Φ : Finset Loc}
    (h : ∀ Pf : Loc → Pauli Q, G.IsPauliFault Φ Pf → G.pauliBranch Pf ∈ P)
    {A : Loc → Type*} {K : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ} (hK : G.IsKrausFault Φ K)
    (a : ∀ l, A l) : G.krausOp K a ∈ P :=
  G.mem_of_forall_pauli h (hK a)

end LocGadget

/-! ### Hilbert-space fault-tolerance properties as subspaces -/

namespace Gadget

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

section Spaces

/-- **ECRP in Hilbert space** (Gottesman, Definition 10.17): the operators mapping every state,
with no input filter, into the `s`-filter space `S.errorSpace s`. -/
def recoverySpace (S : StabCode ι) (s : ℕ) : Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) where
  carrier := {op | ∀ ψ, op *ᵥ ψ ∈ S.errorSpace s}
  add_mem' {a b} ha hb ψ := by
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem _ (ha ψ) (hb ψ)
  zero_mem' ψ := by
    rw [Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  smul_mem' c a ha ψ := by
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (ha ψ)

theorem mem_recoverySpace {S : StabCode ι} {s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ} :
    op ∈ recoverySpace S s ↔ ∀ ψ, op *ᵥ ψ ∈ S.errorSpace s :=
  Iff.rfl

/-- The operators satisfying `MapsErrorSpace S r s`, a subspace (Gottesman, Definition 10.10:
gate propagation from an `r`-filter to an `s`-filter). -/
def passesSpace (S : StabCode ι) (r s : ℕ) : Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) where
  carrier := {op | MapsErrorSpace S r s op}
  add_mem' {a b} ha hb ψ hψ := by
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem _ (ha ψ hψ) (hb ψ hψ)
  zero_mem' ψ _ := by
    rw [Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  smul_mem' c a ha ψ hψ := by
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ c (ha ψ hψ)

/-- **PCP as a subspace** (Gottesman, Definition 10.14): the prepared vectors whose every syndrome
branch of the ideal decoder is a multiple of the logical target `v`. -/
def prepCorrectSpace {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (v : (lam → F2) → ℂ) : Submodule ℂ ((ι → F2) → ℂ) where
  carrier := {ψ | ∀ s_out : κ → F2, ∃ c : ℂ, F.decodeKraus z s_out *ᵥ ψ = c • v}
  add_mem' {a b} ha hb s_out := by
    obtain ⟨c, hc⟩ := ha s_out
    obtain ⟨d, hd⟩ := hb s_out
    exact ⟨c + d, by rw [Matrix.mulVec_add, hc, hd, add_smul]⟩
  zero_mem' s_out := ⟨0, by rw [Matrix.mulVec_zero, zero_smul]⟩
  smul_mem' c a ha s_out := by
    obtain ⟨d, hd⟩ := ha s_out
    exact ⟨c * d, by rw [Matrix.mulVec_smul, hd, smul_smul]⟩

/-- The prepared vectors satisfying PPP and PCP with `s` faults (`Gadget.IsPrep`), a subspace. -/
noncomputable def prepSpace {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (t : ℕ) (v : (lam → F2) → ℂ) (s : ℕ) : Submodule ℂ ((ι → F2) → ℂ) :=
  if s ≤ t then S.errorSpace s ⊓ prepCorrectSpace F z v else ⊤

theorem mem_prepSpace {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {t s : ℕ} {v : (lam → F2) → ℂ} {ψ : (ι → F2) → ℂ} :
    ψ ∈ prepSpace F z t v s ↔ IsPrep F z t v ψ s := by
  rw [prepSpace]
  split_ifs with hs
  · rw [Submodule.mem_inf]
    exact ⟨fun h => ⟨fun _ => h.1, fun _ => h.2⟩, fun h => ⟨h.ppp hs, h.pcp hs⟩⟩
  · exact ⟨fun _ => ⟨fun h => absurd h hs, fun h => absurd h hs⟩, fun _ => Submodule.mem_top⟩

/-- **Measurement correctness for one Kraus branch** (Gottesman, Definition 10.15, as an operator
condition). Let `K` be a Kraus operator of a noisy measurement gadget whose classical outcome is
`o`, and let `Π` be the projector of the ideal measurement onto the outcome `o`, acting on
codewords. `K` is correct on the `r`-filtered inputs if it vanishes on every `ψ ∈ S.errorSpace r`
whose ideally corrected codewords `encoder (decodeKraus s ψ)`, on every syndrome branch `s` of the
ideal decoder, are annihilated by `Π`: the branch reporting `o` never fires on a state whose ideal
measurement cannot give `o`. -/
def MeasCorrect {X : Type*} {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (r : ℕ) (Pm : Matrix (ι → F2) (ι → F2) ℂ) (K : Matrix X (ι → F2) ℂ) : Prop :=
  ∀ ψ ∈ S.errorSpace r, (∀ s : κ → F2, Pm *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ ψ)) = 0) →
    K *ᵥ ψ = 0

/-- The Kraus branches that are measurement-correct, a subspace. -/
def measSpace (X : Type*) {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (r : ℕ) (Pm : Matrix (ι → F2) (ι → F2) ℂ) :
    Submodule ℂ (Matrix X (ι → F2) ℂ) where
  carrier := {K | MeasCorrect F z r Pm K}
  add_mem' {a b} ha hb ψ hψ h := by
    rw [Matrix.add_mulVec, ha ψ hψ h, hb ψ hψ h, add_zero]
  zero_mem' ψ _ _ := Matrix.zero_mulVec ψ
  smul_mem' c a ha ψ hψ h := by
    rw [Matrix.smul_mulVec, ha ψ hψ h, smul_zero]

/-- **The MCP for one Kraus branch in Hilbert space** (Gottesman, Definition 10.15): with `s`
faults the branch is measurement-correct on `S.errorSpace r` whenever `r + s ≤ t`. -/
def IsMCPH {X : Type*} {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (t : ℕ) (Pm : Matrix (ι → F2) (ι → F2) ℂ) (K : Matrix X (ι → F2) ℂ) (s : ℕ) : Prop :=
  ∀ r, r + s ≤ t → MeasCorrect F z r Pm K

/-- The Kraus branches satisfying the MCP with `s` faults, a subspace. -/
noncomputable def mcpSpace (X : Type*) {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (t : ℕ) (Pm : Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) :
    Submodule ℂ (Matrix X (ι → F2) ℂ) :=
  ⨅ (r : ℕ) (_ : r + s ≤ t), measSpace X F z r Pm

theorem mem_mcpSpace {X : Type*} {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} {t s : ℕ} {Pm : Matrix (ι → F2) (ι → F2) ℂ}
    {K : Matrix X (ι → F2) ℂ} : K ∈ mcpSpace X F z t Pm s ↔ IsMCPH F z t Pm K s := by
  simp only [mcpSpace, Submodule.mem_iInf]
  rfl

variable [Fintype κ] [DecidableEq κ]

/-- **Ideal-decoder correctness as a subspace** (Gottesman, Definitions 10.11 and 10.18): the
operators `op` with `IdealDecodeCorrect F z r U op`. -/
def correctSpace {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (r : ℕ)
    (U : Matrix (lam → F2) (lam → F2) ℂ) : Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) where
  carrier := {op | IdealDecodeCorrect F z r U op}
  add_mem' {a b} ha hb := by
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨A + B, fun s_out => ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s_in _ => ?_
    rw [Matrix.add_apply, add_smul]
  zero_mem' := ⟨0, fun s_out => by simp⟩
  smul_mem' c a ha := by
    obtain ⟨A, hA⟩ := ha
    refine ⟨c • A, fun s_out => ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hA, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s_in _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

theorem mem_correctSpace {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {r : ℕ} {U : Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ} :
    op ∈ correctSpace F z r U ↔ IdealDecodeCorrect F z r U op :=
  Iff.rfl

/-- **A fault-tolerant EC gadget branch in Hilbert space** (Gottesman, Definitions 10.16–10.18):
with `s` faults, `op` maps every state into the `s`-filter space when `s ≤ t` (ECRP, no input
filter), and acts as the logical identity under the ideal decoder on `S.errorSpace r` whenever
`r + s ≤ t` (ECCP). -/
structure IsFTECH {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ)
    (op : Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) : Prop where
  /-- FT Error Correction Recovery Property. -/
  ecrp : s ≤ t → op ∈ recoverySpace S s
  /-- FT Error Correction Correctness Property. -/
  eccp : ∀ r, r + s ≤ t → IdealDecodeCorrect F z r 1 op

/-- The Hilbert ECRP and ECCP imply the property `Gadget.IsEC` of `FTQCLean.FT.Gadgets` (whose
recovery part only asks for filtered inputs). -/
theorem IsFTECH.isEC {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {t s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ} (h : IsFTECH F z t op s) : IsEC F z t op s :=
  ⟨fun r hrs ψ _ => h.ecrp (by omega) ψ, h.eccp⟩

/-- The operators that are FT EC branches with `s` faults, a subspace. -/
noncomputable def ftecSpace {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (t s : ℕ) : Submodule ℂ (Matrix (ι → F2) (ι → F2) ℂ) :=
  (if s ≤ t then recoverySpace S s else ⊤) ⊓ ⨅ (r : ℕ) (_ : r + s ≤ t), correctSpace F z r 1

theorem mem_ftecSpace {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {t s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ} : op ∈ ftecSpace F z t s ↔ IsFTECH F z t op s := by
  rw [ftecSpace, Submodule.mem_inf, Submodule.mem_iInf]
  simp only [Submodule.mem_iInf, mem_correctSpace]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun hs => ?_, h₂⟩
    simpa only [hs, ↓reduceIte] using h₁
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, h₂⟩
    split_ifs with hs
    · exact h₁ hs
    · exact Submodule.mem_top

end Spaces

end Gadget

/-! ### Blocks of the decomposition by syndrome -/

namespace Gadget

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

theorem mul_submatrix_id {m n o p : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n o ℂ)
    (g : p → o) : (A * B).submatrix id g = A * B.submatrix id g := by
  ext a b
  simp [Matrix.mul_apply]

/-- The block of columns of `embed` at the syndrome `t` is the coset representative `dec t`
applied to the encoder: the states `dec t · codeword`. -/
theorem embed_submatrix_dec (t : κ → F2) :
    (F.embed z).submatrix id (fun y : lam → F2 => (y, t)) =
      Pauli.toMatrix (F.dec t) * F.encoderMatrix z := by
  ext c y
  rfl

/-- Two operators agree as soon as they agree on the states `dec t · codeword` for every
syndrome `t`: these blocks of columns make up the unitary `embed`. -/
theorem eq_of_forall_mul_dec_mul_encoder [Finite κ] {R : Type*} {A B : Matrix R (ι → F2) ℂ}
    (h : ∀ t : κ → F2, A * (Pauli.toMatrix (F.dec t) * F.encoderMatrix z) =
      B * (Pauli.toMatrix (F.dec t) * F.encoderMatrix z)) : A = B := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hAB : A * F.embed z = B * F.embed z := by
    ext r ⟨y, t⟩
    have h1 := congrFun (congrFun (h t) r) y
    rw [← embed_submatrix_dec, ← mul_submatrix_id, ← mul_submatrix_id] at h1
    exact h1
  calc A = A * (F.embed z * (F.embed z)ᴴ) := by rw [F.embed_mul_conjTranspose z, Matrix.mul_one]
    _ = B * (F.embed z * (F.embed z)ᴴ) := by rw [← Matrix.mul_assoc, hAB, Matrix.mul_assoc]
    _ = B := by rw [F.embed_mul_conjTranspose z, Matrix.mul_one]

/-- **Every state is a sum of Pauli errors on codewords**: `ψ` is the sum over the syndromes `t`
of `dec t` applied to the re-encoded output `decodeKraus t ψ` of the ideal decoder. -/
theorem eq_sum_dec_mulVec [Fintype κ] [DecidableEq κ] (ψ : (ι → F2) → ℂ) :
    ψ = ∑ t : κ → F2,
      Pauli.toMatrix (F.dec t) *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z t *ᵥ ψ)) := by
  classical
  have hw : ∀ t : κ → F2, F.decodeKraus z t *ᵥ ψ = fun y => ((F.embed z)ᴴ *ᵥ ψ) (y, t) := by
    intro t
    rw [F.decodeKraus_eq_submatrix z t]
    rfl
  have hcol : ∀ (t : κ → F2) (w : (lam → F2) → ℂ),
      Pauli.toMatrix (F.dec t) *ᵥ (F.encoderMatrix z *ᵥ w) =
        (F.embed z).submatrix id (fun y : lam → F2 => (y, t)) *ᵥ w := by
    intro t w
    rw [embed_submatrix_dec, Matrix.mulVec_mulVec]
  conv_lhs => rw [← Matrix.one_mulVec ψ, ← F.embed_mul_conjTranspose z, ← Matrix.mulVec_mulVec]
  simp only [hcol, hw]
  funext c
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, id_eq]
  exact Finset.sum_comm

/-- The ideal decoder on the states `dec t · codeword`: the syndrome branch `s` returns the
encoded logical state when `s = t` and vanishes otherwise. -/
theorem decodeKraus_mul_dec_mul_encoder [Fintype κ] (s t : κ → F2) :
    F.decodeKraus z s * (Pauli.toMatrix (F.dec t) * F.encoderMatrix z) =
      if s = t then 1 else 0 := by
  rw [← Matrix.mul_assoc, F.decodeKraus_mul_toMatrix_mul_encoderMatrix z (F.dec t) s]
  simp only [StabCode.Frame.syndrome, F.syndrome_dec, F.logicalAction_dec, map_one]

/-- The `r`-filter on the states `dec t · codeword`: for a correction table of least weight it
keeps them when `dec t` has weight at most `r` and removes them otherwise. -/
theorem projMatrix_mul_dec_mul_encoder [Finite κ] (hMin : F.IsMinWeight) (r : ℕ) (t : κ → F2) :
    (S.errorSpace r).projMatrix * (Pauli.toMatrix (F.dec t) * F.encoderMatrix z) =
      (if (F.dec t).weight ≤ r then (1 : ℂ) else 0) •
        (Pauli.toMatrix (F.dec t) * F.encoderMatrix z) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  set g : (lam → F2) → (lam → F2) × (κ → F2) := fun y => (y, t)
  set f : ℂ := if (F.dec t).weight ≤ r then (1 : ℂ) else 0
  have hD : ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
      (1 : Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ).submatrix id g =
      f • (1 : Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ).submatrix id g := by
    rw [← mul_submatrix_id, Matrix.mul_one, F.syndromeFilter_eq_of_isMinWeight hMin r]
    ext ⟨y', t'⟩ y
    simp only [Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq, g, f]
    by_cases hy : y' = y <;> by_cases ht : t' = t
    · subst hy ht; simp
    · simp [ht]
    · simp [hy]
    · simp [hy]
  set D := (1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r
  rw [← embed_submatrix_dec, F.projMatrix_errorSpace z r]
  calc F.embed z * D * (F.embed z)ᴴ * (F.embed z).submatrix id g
      = (F.embed z * D * (F.embed z)ᴴ * F.embed z).submatrix id g := (mul_submatrix_id _ _ _).symm
    _ = (F.embed z * D).submatrix id g := by
        rw [Matrix.mul_assoc (F.embed z * D), F.conjTranspose_embed_mul_embed z, Matrix.mul_one]
    _ = F.embed z * (D * (1 : Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ).submatrix
          id g) := by rw [← mul_submatrix_id D, Matrix.mul_one, ← mul_submatrix_id]
    _ = f • (F.embed z).submatrix id g := by
        rw [hD, Matrix.mul_smul, ← mul_submatrix_id, Matrix.mul_one]

/-- The ideal decoder after the `r`-filter: a syndrome branch `t` survives exactly when `dec t`
has weight at most `r` (correction table of least weight). -/
theorem decodeKraus_mul_projMatrix [Finite κ] (hMin : F.IsMinWeight) (r : ℕ) (t : κ → F2) :
    F.decodeKraus z t * (S.errorSpace r).projMatrix =
      (if (F.dec t).weight ≤ r then (1 : ℂ) else 0) • F.decodeKraus z t := by
  have hdk : F.decodeKraus z t = (Pauli.toMatrix (F.dec t) * F.encoderMatrix z)ᴴ := by
    rw [StabCode.Frame.decodeKraus, Matrix.conjTranspose_mul, Pauli.conjTranspose_toMatrix]
  have hH := Submodule.projMatrix_isHermitian (S.errorSpace r)
  rw [hdk, ← hH.eq, ← Matrix.conjTranspose_mul, projMatrix_mul_dec_mul_encoder F z hMin,
    Matrix.conjTranspose_smul]
  congr 1
  split_ifs <;> simp

/-- The ideal decoder returns zero on the syndrome branch `t` of a state with at most `r` errors
when `dec t` has weight larger than `r`. -/
theorem decodeKraus_mulVec_eq_zero_of_mem [Finite κ] (hMin : F.IsMinWeight) {r : ℕ}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.errorSpace r) {t : κ → F2} (ht : ¬ (F.dec t).weight ≤ r) :
    F.decodeKraus z t *ᵥ ψ = 0 := by
  rw [← (S.errorSpace r).projMatrix_mulVec_of_mem hψ, Matrix.mulVec_mulVec,
    decodeKraus_mul_projMatrix F z hMin, ite_eq_right_iff.2 (fun h => absurd h ht), zero_smul,
    Matrix.zero_mulVec]

/-- **Recovery from the blocks.** An operator maps every state into a subspace `V` as soon as it
maps every state `dec t · codeword` into `V`. -/
theorem forall_mulVec_mem_of_blocks [Finite κ] {R : Type*} {V : Submodule ℂ (R → ℂ)}
    {op : Matrix R (ι → F2) ℂ}
    (h : ∀ (t : κ → F2) (v : (lam → F2) → ℂ),
      op *ᵥ (Pauli.toMatrix (F.dec t) *ᵥ (F.encoderMatrix z *ᵥ v)) ∈ V)
    (ψ : (ι → F2) → ℂ) : op *ᵥ ψ ∈ V := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [eq_sum_dec_mulVec F z ψ, Matrix.mulVec_sum]
  exact Submodule.sum_mem _ fun t _ => h t _

/-- **ECRP from the blocks** (Gottesman, Definition 10.17). -/
theorem mem_recoverySpace_of_blocks [Finite κ] {s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (h : ∀ (t : κ → F2) (v : (lam → F2) → ℂ),
      op *ᵥ (Pauli.toMatrix (F.dec t) *ᵥ (F.encoderMatrix z *ᵥ v)) ∈ S.errorSpace s) :
    op ∈ recoverySpace S s :=
  forall_mulVec_mem_of_blocks F z h

/-- **Ideal-decoder correctness from the blocks** (Gottesman, Definitions 10.11 and 10.18). For
a correction table of least weight, `op` acts as `U` on the logical state under the ideal decoder
on `S.errorSpace r` as soon as, on every block `dec t · codeword` with `wt (dec t) ≤ r`, every
syndrome branch of the ideal decoder after `op` is a multiple of `U`. -/
theorem idealDecodeCorrect_of_blocks [Fintype κ] [DecidableEq κ] (hMin : F.IsMinWeight) {r : ℕ}
    {U : Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (b : (κ → F2) → (κ → F2) → ℂ)
    (h : ∀ t : κ → F2, (F.dec t).weight ≤ r → ∀ s_out : κ → F2,
      F.decodeKraus z s_out * op * (Pauli.toMatrix (F.dec t) * F.encoderMatrix z) =
        b s_out t • U) :
    IdealDecodeCorrect F z r U op := by
  refine ⟨fun s_out s_in => if (F.dec s_in).weight ≤ r then b s_out s_in else 0,
    fun s_out => eq_of_forall_mul_dec_mul_encoder F z fun t => ?_⟩
  rw [Matrix.mul_assoc, projMatrix_mul_dec_mul_encoder F z hMin, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_assoc, decodeKraus_mul_dec_mul_encoder]
  rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (fun h => absurd (mem_univ t) h)]
  simp only [↓reduceIte, Matrix.mul_one]
  split_ifs with ht
  · rw [← Matrix.mul_assoc (F.decodeKraus z s_out), h t ht s_out, one_smul]
  · rw [zero_smul, zero_smul]

/-- **Measurement correctness from the blocks** (Gottesman, Definition 10.15). For a correction
table of least weight, a Kraus branch `K` is measurement-correct for the projector `Pm` on
`S.errorSpace r` as soon as it vanishes on every block state `dec t · encoder v` with
`wt (dec t) ≤ r` whose codeword `encoder v` is annihilated by `Pm`. -/
theorem measCorrect_of_blocks [Finite κ] {X : Type*} (hMin : F.IsMinWeight) {r : ℕ}
    {Pm : Matrix (ι → F2) (ι → F2) ℂ} {K : Matrix X (ι → F2) ℂ}
    (h : ∀ t : κ → F2, (F.dec t).weight ≤ r → ∀ v : (lam → F2) → ℂ,
      Pm *ᵥ (F.encoderMatrix z *ᵥ v) = 0 →
        K *ᵥ (Pauli.toMatrix (F.dec t) *ᵥ (F.encoderMatrix z *ᵥ v)) = 0) :
    MeasCorrect F z r Pm K := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  intro ψ hψ hPm
  rw [eq_sum_dec_mulVec F z ψ, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : (F.dec t).weight ≤ r
  · exact h t ht _ (hPm t)
  · rw [decodeKraus_mulVec_eq_zero_of_mem F z hMin hψ ht, Matrix.mulVec_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero]

end Gadget

/-! ### Realizations of frame gadgets in Hilbert space -/

namespace PauliFrame

variable {ι lam κ Φ R O : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **The Pauli frame in Hilbert space.** The state of a code block whose Pauli frame is `e` and
whose ideal codeword is `χ`: the Pauli operator of `e` (with trivial phase) applied to `χ`. -/
noncomputable def frameState (e : Symp ι F2) (χ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp e) *ᵥ χ

theorem encoderMatrix_mulVec_mem_codeSpace {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (v : (lam → F2) → ℂ) :
    F.encoderMatrix z *ᵥ v ∈ S.codeSpace :=
  F.range_encoderMatrix z ▸ LinearMap.mem_range_self (F.encoderMatrix z).mulVecLin _

/-- A matrix is determined by its action on vectors. -/
theorem matrix_eq_of_forall_mulVec {m n : Type*} [Fintype n]
    {A B : Matrix m n ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  exact Matrix.mulVecLin_injective (LinearMap.ext fun v => by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, h v])

/-- **An operator realizes a frame EC gadget with `s` faults** (the frame semantics of a Pauli
branch). For every Pauli error `E` on the input there is one branch `φ` of the frame gadget `G`
with at most `s` faults such that, on every codeword `χ`, the operator maps the input `E χ` to a
multiple of the frame state `out E φ · χ`. The multiple (an amplitude, possibly zero) may depend
on `E` but not on the codeword. -/
def RealizesEC (S : StabCode ι) (G : ECGadget ι Φ) (s : ℕ) (op : Matrix (ι → F2) (ι → F2) ℂ) :
    Prop :=
  ∀ E : Pauli ι, ∃ φ : Φ, G.faults φ ≤ s ∧ ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
    op *ᵥ (Pauli.toMatrix E *ᵥ χ) = c • frameState (G.out E.toSymp φ) χ

/-- **Frame ECRP + ECCP give the Hilbert ECRP and ECCP.** Let `G` be a fault-tolerant EC gadget
in the Pauli-frame model (Gottesman, Definitions 10.17–10.18) for a stabilizer code of distance
at least `2 t + 1`, and let `op` realize `G` with `s` faults. Then `op` is a fault-tolerant EC
branch in Hilbert space: it maps every state into the `s`-filter space, and under the ideal
decoder of any frame of least weight it acts as the logical identity on `r`-filtered inputs,
`r + s ≤ t`. -/
theorem RealizesEC.isFTECH [Fintype κ] [DecidableEq κ] {S : StabCode ι} {G : ECGadget ι Φ}
    {t s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (hG : G.IsFTEC S.hat t) (h : RealizesEC S G s op) : Gadget.IsFTECH F z t op s := by
  refine ⟨fun hs => Gadget.mem_recoverySpace_of_blocks F z fun t' v => ?_, fun r hrs => ?_⟩
  · obtain ⟨φ, hφ, c, hc⟩ := h (F.dec t')
    rw [hc _ (encoderMatrix_mulVec_mem_codeSpace F z v)]
    refine Submodule.smul_mem _ c (S.errorSpace_mono hφ ?_)
    have hP := hG.ecrp (F.dec t').toSymp φ (hφ.trans hs)
    rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out (F.dec t').toSymp φ)] at hP
    exact passesFilter_toMatrix_mulVec_mem_errorSpace hP
      (encoderMatrix_mulVec_mem_codeSpace F z v)
  · have key : ∀ (t' s_out : κ → F2), ∃ b : ℂ, (F.dec t').weight ≤ r →
        F.decodeKraus z s_out * op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
          b • (1 : Matrix (lam → F2) (lam → F2) ℂ) := by
      intro t' s_out
      by_cases ht' : (F.dec t').weight ≤ r
      · obtain ⟨φ, hφ, c, hc⟩ := h (F.dec t')
        have hdec : Decodes S.hat t (G.out (F.dec t').toSymp φ) 0 :=
          hG.eccp r (F.dec t').toSymp 0 φ (Symp.dual S.hat).zero_mem
            (decodes_of_weight_le ht') (by omega)
        rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out (F.dec t').toSymp φ)] at hdec
        obtain ⟨E, c', hE, hPE⟩ := exists_toMatrix_mulVec_eq_of_decodes hdec
        obtain ⟨c'', hc''⟩ := Gadget.exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd
          (Pauli.toMatrix_mem_siteErrors hE) s_out
        have hop : op * (Pauli.toMatrix (F.dec t') * F.encoderMatrix z) =
            (c * c') • (Pauli.toMatrix E * F.encoderMatrix z) := by
          refine matrix_eq_of_forall_mulVec fun v => ?_
          have hχ := encoderMatrix_mulVec_mem_codeSpace F z v
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc _ hχ, frameState, hPE _ hχ,
            Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, smul_smul]
        refine ⟨(c * c') * c'', fun _ => ?_⟩
        rw [Matrix.mul_assoc, hop, Matrix.mul_smul, ← Matrix.mul_assoc, hc'', smul_smul]
      · exact ⟨0, fun h' => absurd h' ht'⟩
    choose b hb using key
    exact Gadget.idealDecodeCorrect_of_blocks F z hMin (fun s_out t' => b t' s_out)
      fun t' ht' s_out => hb t' s_out ht'

/-- **A Kraus branch realizes a frame measurement gadget with `s` faults.** `K` is a Kraus
operator of a noisy measurement gadget reporting the outcome `o`. Whenever it does not vanish on
an input `E χ` (a Pauli error `E` on a codeword `χ`), some branch `φ` of the frame gadget `G`
with at most `s` faults and some ideal randomness `ρ` report the outcome `o` on the frame of `E`,
and the ideal outcome of the codeword in that branch, `ideal ρ 0`, has nonzero projection
`Pm (ideal ρ 0) χ`. -/
def RealizesMeas {X : Type*} (S : StabCode ι) (G : MeasGadget ι R Φ O)
    (ideal : R → Symp ι F2 → O) (Pm : O → Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) (o : O)
    (K : Matrix X (ι → F2) ℂ) : Prop :=
  ∀ E : Pauli ι, ∀ χ ∈ S.codeSpace, K *ᵥ (Pauli.toMatrix E *ᵥ χ) ≠ 0 →
    ∃ (ρ : R) (φ : Φ), G.faults φ ≤ s ∧ G.outcome ρ E.toSymp φ = o ∧ Pm (ideal ρ 0) *ᵥ χ ≠ 0

/-- **Frame MCP gives the Hilbert MCP.** If the frame measurement gadget `G` satisfies the MCP
(Gottesman, Definition 10.15 in the frame model) and the Kraus branch `K` reporting `o` realizes
it with `s` faults, then `K` satisfies the MCP in Hilbert space for the projector `Pm o` of the
ideal measurement onto `o`, under the ideal decoder of any frame of least weight. -/
theorem RealizesMeas.isMCPH [Finite κ] {X : Type*} {S : StabCode ι} {G : MeasGadget ι R Φ O}
    {ideal : R → Symp ι F2 → O} {Pm : O → Matrix (ι → F2) (ι → F2) ℂ} {t s : ℕ} {o : O}
    {K : Matrix X (ι → F2) ℂ} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hG : G.IsMCP S.hat t ideal) (h : RealizesMeas S G ideal Pm s o K) :
    Gadget.IsMCPH F z t (Pm o) K s := by
  intro r hrs
  refine Gadget.measCorrect_of_blocks F z hMin fun t' ht' v hv => ?_
  by_contra hne
  obtain ⟨ρ, φ, hφ, hout, hPm⟩ := h (F.dec t') _ (encoderMatrix_mulVec_mem_codeSpace F z v) hne
  have hideal := hG ρ r (F.dec t').toSymp 0 φ (Symp.dual S.hat).zero_mem
    (decodes_of_weight_le ht') (by omega)
  rw [hout] at hideal
  rw [← hideal] at hPm
  exact hPm hv

/-- **A prepared vector realizes a frame preparation gadget with `s` faults**: it is a multiple of
the frame state `out φ · χ` on the ideal output `χ`, for one branch `φ` with at most `s`
faults. -/
def RealizesPrep (G : PrepGadget ι Φ) (s : ℕ) (χ ψ : (ι → F2) → ℂ) : Prop :=
  ∃ φ : Φ, G.faults φ ≤ s ∧ ∃ c : ℂ, ψ = c • frameState (G.out φ) χ

/-- **Frame PPP + PCP give the Hilbert PPP and PCP** (Gottesman, Definitions 10.13–10.14): a
realization of a frame preparation gadget satisfying PPP and PCP for the target stabilizer
`T ≥ S` of the logical state `v` is a Hilbert preparation branch in the sense of
`Gadget.IsPrep`. -/
theorem RealizesPrep.isPrep [Finite κ] {S T : StabCode ι} (hST : S ≤ T) {G : PrepGadget ι Φ}
    {t s : ℕ} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace)
    (hP : G.IsPPP S.hat t) (hC : G.IsPCP T.hat t) {ψ : (ι → F2) → ℂ}
    (h : RealizesPrep G s (F.encoderMatrix z *ᵥ v) ψ) : Gadget.IsPrep F z t v ψ s := by
  obtain ⟨φ, hφ, c, rfl⟩ := h
  refine ⟨fun hs => ?_, fun hs s_out => ?_⟩ <;>
  · have hdec := G.decodes_of_isPPP_of_isPCP S.hat_le_dual (StabCode.hat_mono hST)
      ((T.hat_le_dual).trans (Symp.dual_le_dual (StabCode.hat_mono hST)))
      (StabCode.distGE_iff_frame.1 hd) hP hC φ (hφ.trans hs)
    rw [← GenPauli.toSymp_ofSymp (φ := F2.toPhase) (G.out φ)] at hdec
    have hprep := isPrep_of_decodes hST F z hMin hd hv hdec
    first
    | exact Submodule.smul_mem _ c (S.errorSpace_mono hφ (hprep.ppp (hφ.trans hs)))
    | obtain ⟨d, hd'⟩ := hprep.pcp (hφ.trans hs) s_out
      exact ⟨c * d, by rw [frameState, Matrix.mulVec_smul, hd', smul_smul]⟩

end PauliFrame

/-! ### Outcome statistics of a measurement satisfying the MCP -/

namespace Gadget

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

omit [Fintype κ] [DecidableEq κ] in
/-- The re-encoding of the logical part of a codeword is the codeword. -/
theorem encoderMatrix_mulVec_conjTranspose_mulVec {χ : (ι → F2) → ℂ} (hχ : χ ∈ S.codeSpace) :
    F.encoderMatrix z *ᵥ ((F.encoderMatrix z)ᴴ *ᵥ χ) = χ := by
  obtain ⟨v, rfl⟩ := (LinearMap.mem_range).1 (F.range_encoderMatrix z ▸ hχ :
    χ ∈ LinearMap.range (F.encoderMatrix z).mulVecLin)
  simp only [Matrix.mulVecLin_apply]
  congr 1
  rw [Matrix.mulVec_mulVec, F.conjTranspose_encoderMatrix_mul_self z, Matrix.one_mulVec]

/-- The ideal decoder on a superposition of the blocks `dec s · encoder v_s` returns `v_t` on the
syndrome branch `t`. -/
theorem decodeKraus_mulVec_sum_dec (v : (κ → F2) → (lam → F2) → ℂ) (t : κ → F2) :
    F.decodeKraus z t *ᵥ
        (∑ s, Pauli.toMatrix (F.dec s) *ᵥ (F.encoderMatrix z *ᵥ v s)) = v t := by
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc, decodeKraus_mul_dec_mul_encoder]
  rw [Finset.sum_eq_single t (fun s _ hs => by simp [Ne.symm hs])
    (fun h => absurd (mem_univ t) h)]
  simp

/-- The squared length of a superposition of the blocks `dec s · encoder v_s` is the sum of the
squared lengths of the logical vectors `v_s`: the blocks are the columns of the unitary
`embed`. -/
theorem star_dotProduct_sum_dec (v : (κ → F2) → (lam → F2) → ℂ) :
    star (∑ s, Pauli.toMatrix (F.dec s) *ᵥ (F.encoderMatrix z *ᵥ v s)) ⬝ᵥ
        (∑ s, Pauli.toMatrix (F.dec s) *ᵥ (F.encoderMatrix z *ᵥ v s)) =
      ∑ s, star (v s) ⬝ᵥ v s := by
  set W : (lam → F2) × (κ → F2) → ℂ := fun ys => v ys.2 ys.1
  have hW : (∑ s, Pauli.toMatrix (F.dec s) *ᵥ (F.encoderMatrix z *ᵥ v s)) = F.embed z *ᵥ W := by
    funext c
    simp only [Matrix.mulVec_mulVec, ← embed_submatrix_dec, Finset.sum_apply, Matrix.mulVec,
      dotProduct, Matrix.submatrix_apply, id_eq, Fintype.sum_prod_type, W]
    exact Finset.sum_comm
  rw [hW, Matrix.star_mulVec_dotProduct_mulVec_of_isometry (F.conjTranspose_embed_mul_embed z)]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, W]
  exact Finset.sum_comm

/-- **Outcome statistics of a measurement gadget satisfying the MCP** (Gottesman,
Definition 10.15, eq. (10.21), as an equality of outcome distributions). Let `Pm` be a complete
family of mutually annihilating projectors of an ideal measurement with outcomes `O`, each
mapping the code space into itself, and let the Kraus operators `K b` of a noisy measurement
gadget (a trace-preserving family, `∑ b, (K b)ᴴ * K b = 1`) report the outcomes `out b` and be
measurement-correct on `S.errorSpace r`. Then on every state `ψ` with at most `r` errors, the
probability (unnormalized: the squared length) of the outcome `o` is the probability of `o` in the
ideal measurement of the ideally decoded and re-encoded state, summed over the syndrome branches
of the ideal decoder. -/
theorem sum_measCorrect_eq {B O X : Type*} [Fintype B] [Fintype O] [DecidableEq O] [Fintype X]
    (hMin : F.IsMinWeight) {r : ℕ} (Pm : O → Matrix (ι → F2) (ι → F2) ℂ)
    (hcomplete : ∑ o, Pm o = 1) (horth : ∀ o o', o ≠ o' → Pm o' * Pm o = 0)
    (hcode : ∀ o, ∀ χ ∈ S.codeSpace, Pm o *ᵥ χ ∈ S.codeSpace)
    (K : B → Matrix X (ι → F2) ℂ) (out : B → O) (hK : ∑ b, (K b)ᴴ * K b = 1)
    (hmcp : ∀ b, MeasCorrect F z r (Pm (out b)) (K b)) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.errorSpace r) (o : O) :
    ∑ b ∈ univ.filter (fun b => out b = o), star (K b *ᵥ ψ) ⬝ᵥ (K b *ᵥ ψ) =
      ∑ s : κ → F2, star (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ ψ))) ⬝ᵥ
        (Pm o *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ ψ))) := by
  set enc := F.encoderMatrix z
  set w : (κ → F2) → (lam → F2) → ℂ := fun s => F.decodeKraus z s *ᵥ ψ
  set L : O → Matrix (lam → F2) (lam → F2) ℂ := fun o => encᴴ * Pm o * enc
  set ψo : O → (ι → F2) → ℂ := fun o =>
    ∑ s, Pauli.toMatrix (F.dec s) *ᵥ (enc *ᵥ (L o *ᵥ w s))
  have hencL : ∀ o' u, enc *ᵥ (L o' *ᵥ u) = Pm o' *ᵥ (enc *ᵥ u) := by
    intro o' u
    simp only [L, ← Matrix.mulVec_mulVec]
    exact encoderMatrix_mulVec_conjTranspose_mulVec F z
      (hcode o' _ (PauliFrame.encoderMatrix_mulVec_mem_codeSpace F z u))
  -- the decomposition of `ψ` by ideal outcome
  have hsum : ψ = ∑ o', ψo o' := by
    have hL : ∑ o', L o' = 1 := by
      change ∑ o', encᴴ * Pm o' * enc = 1
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hcomplete, Matrix.mul_one,
        F.conjTranspose_encoderMatrix_mul_self z]
    conv_lhs => rw [eq_sum_dec_mulVec F z ψ]
    simp only [ψo]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Matrix.mulVec_sum, ← Matrix.mulVec_sum, ← Matrix.sum_mulVec, hL, Matrix.one_mulVec]
  have hmem : ∀ o', ψo o' ∈ S.errorSpace r := by
    intro o'
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hs : (F.dec s).weight ≤ r
    · exact StabCode.toMatrix_mulVec_mem_errorSpace hs
        (PauliFrame.encoderMatrix_mulVec_mem_codeSpace F z _)
    · simp only [w, decodeKraus_mulVec_eq_zero_of_mem F z hMin hψ hs, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
  have hdec : ∀ o' s, F.decodeKraus z s *ᵥ ψo o' = L o' *ᵥ w s := fun o' s =>
    decodeKraus_mulVec_sum_dec F z (fun s => L o' *ᵥ w s) s
  -- a branch reporting `o'` vanishes on the component of a different ideal outcome
  have hvanish : ∀ b o', out b ≠ o' → K b *ᵥ ψo o' = 0 := by
    intro b o' hne
    refine hmcp b _ (hmem o') fun s => ?_
    rw [hdec, hencL, Matrix.mulVec_mulVec, horth o' (out b) (Ne.symm hne), Matrix.zero_mulVec]
  have hKψ : ∀ b, K b *ᵥ ψ = K b *ᵥ ψo (out b) := by
    intro b
    conv_lhs => rw [hsum]
    rw [Matrix.mulVec_sum, Finset.sum_eq_single (out b) (fun o' _ ho' => hvanish b o' (Ne.symm ho'))
      (fun h => absurd (mem_univ _) h)]
  -- the probability of `o`
  calc ∑ b ∈ univ.filter (fun b => out b = o), star (K b *ᵥ ψ) ⬝ᵥ (K b *ᵥ ψ)
      = ∑ b ∈ univ.filter (fun b => out b = o), star (K b *ᵥ ψo o) ⬝ᵥ (K b *ᵥ ψo o) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hKψ b, (Finset.mem_filter.1 hb).2]
    _ = ∑ b, star (K b *ᵥ ψo o) ⬝ᵥ (K b *ᵥ ψo o) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hb
        · rfl
        · rw [hvanish b o hb, star_zero, zero_dotProduct]
    _ = star (ψo o) ⬝ᵥ ψo o := by
        simp only [Matrix.star_mulVec_dotProduct_mulVec]
        rw [← dotProduct_sum, ← Matrix.sum_mulVec, hK, Matrix.one_mulVec]
    _ = ∑ s, star (L o *ᵥ w s) ⬝ᵥ (L o *ᵥ w s) := star_dotProduct_sum_dec F z _
    _ = ∑ s, star (Pm o *ᵥ (enc *ᵥ w s)) ⬝ᵥ (Pm o *ᵥ (enc *ᵥ w s)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← hencL, Matrix.star_mulVec_dotProduct_mulVec_of_isometry
          (F.conjTranspose_encoderMatrix_mul_self z)]

end Gadget
