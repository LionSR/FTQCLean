/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lemma135Gadgets
import FTQCSkel.FT.Lemma135.MeasRound
import FTQCSkel.FT.Lemma135.QuditVerifiedCat

/-!
# Lemma 13.5 for fault-tolerant gadgets of unitary gates with scratch qudits

The last part of the proof of Lemma 13.5 measures a logical operator `Ū` that has a
fault-tolerant gadget made of unitary gates, possibly on scratch systems, by controlling each
gate of the gadget by its own qudit of a verified cat state.

* `CtrlGadget.IsFTCtrl`: the hypothesis on the gadget. Its gates `g p` act on a register that
  contains the block and the scratch systems; `In` brings the scratch systems in and `Out` reads
  them out. For every cat value `a` the gates active at `a` implement `Ū^a` on the code, and with
  arbitrary operators of the locations of a set `A` in place of their gates the circuit is a
  fault-tolerant gate gadget for `Ū^a` with `#A` faults (Definitions 10.10 and 10.11). For
  `r = 2` these are the gate gadget of `Ū` and the idle circuit with faults.
* `IsFTCtrl.round_isMeasRound`: one round with a cat state passing the `s`-filter of the cat code
  and faults at the locations `T` is a round of the measurement of `Ū` with `s + #T` faults.
* `IsCtrlImpl.isFTCtrl`: the gadgets of `CtrlGadget.IsCtrlImpl` (no scratch, errors of weight
  `#A` times a power of the implementation) are of this kind.
* `IsFTCtrl.rounds_isFTMeas`, `IsFTCtrl.rounds_isFTPrep`, `IsFTCtrl.rounds_correct_isFTPrep`:
  Lemma 13.5 for such a gadget with verified cat states of qudits of dimension `r`: no
  hypothesis on the cat states remains.
* `catRoundsQ_verified_isFTMeas`, `catRoundsQ_verified_isFTPrep`: the same for a transversal
  implementation of order `r`.
* `lemma135_deterministic_of_isMeasRound`: the deterministic form of Lemma 13.5 for rounds of
  either kind.

Gadgets with measurements and classical processing (which the book converts to unitary gadgets
in Section 15.3) are not treated.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 13.5 and its proof, Section 12.1.3, Definitions 10.10–10.12 and 10.15.
-/

open Finset Matrix QCode
open CliffordMeasurement (ω eigProj zpowMod)
open PauliFrame.CatMeasCircuit (repProd)

namespace CtrlGadget

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {σ : Type} [Fintype σ] [DecidableEq σ] {Y : σ → Type}
  [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {r : ℕ} [NeZero r] {n : ℕ}
  {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- **A fault-tolerant gadget for the logical operator `Ū` of order `r`, controlled by one cat
qudit per gate** (Gottesman, proof of Lemma 13.5, last part). The gates `g p` act on the register
`∀ j, Y j` of the block and the scratch systems, `In` brings the scratch systems in and `Out`
reads them out; the gate `p` is active at the cat value `a` when `a > θ p`. Without faults the
gates active at `a` implement `Ū^a` on the code. With arbitrary operators of `locOps p` in place
of the gates of a set `A` of locations, the circuit is a fault-tolerant gate gadget for `Ū^a` with
`#A` faults. -/
structure IsFTCtrl (D : IdealDecoder C t L) (Ubar : Matrix L L ℂ)
    (In : Matrix (∀ j, Y j) (∀ i, X i) ℂ) (Out : Matrix (∀ i, X i) (∀ j, Y j) ℂ)
    (g : Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ) (θ : Fin n → ℕ)
    (locOps : Fin n → Submodule ℂ (Matrix (∀ j, Y j) (∀ j, Y j) ℂ)) : Prop where
  pow_eq_one : Ubar ^ r = 1
  clean : ∀ a : ZMod r, Out * (List.ofFn fun p => act g θ p a).prod * In * D.enc.toMatrix =
    D.enc.toMatrix * zpowMod Ubar a
  act_mem : ∀ p (a : ZMod r), act g θ p a ∈ locOps p
  faultProp : ∀ (A : Finset (Fin n)) (a : ZMod r) (R : Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ),
    (∀ p ∉ A, R p = act g θ p a) → (∀ p ∈ A, R p ∈ locOps p) →
      D.IsFTGate (zpowMod Ubar a) (Out * (List.ofFn R).prod * In) A.card

variable {D : IdealDecoder C t L} {Ubar : Matrix L L ℂ} {In : Matrix (∀ j, Y j) (∀ i, X i) ℂ}
  {Out : Matrix (∀ i, X i) (∀ j, Y j) ℂ} {g : Fin n → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
  {θ : Fin n → ℕ} {locOps : Fin n → Submodule ℂ (Matrix (∀ j, Y j) (∀ j, Y j) ℂ)}

-- SKEL unit=g13.ctrl_rounds size=M route=as round_piKron_catVec: per cat value b use faultProp
/-- **One round of a fault-tolerant controlled gadget with a cat state passing the `s`-filter of
the qudit cat code** and faults at the locations `T` is a round of the measurement of `Ū` with
`s + #T` faults reporting `∑ m`: an error of a cat qudit reaches the block through the gate of
that qudit only, as a fault of that gate would. -/
theorem IsFTCtrl.round_isMeasRound [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (m : Fin n → ZMod r) {s : ℕ}
    {γ : (Fin n → ZMod r) → ℂ}
    (hγ : γ ∈ filterSpace (X := fun _ : Fin n => ZMod r) (QuditCat.catCode r (Fin n)) s)
    {T : Finset (Fin n)} {Λ : Fin n → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ p ∉ T, IsClean g θ p (Λ p)) (hΛT : ∀ p ∈ T, ∀ x y, Λ p x y ∈ locOps p) :
    D.IsMeasRound Ubar (s + T.card) (∑ p, m p) (Out * round Λ γ m * In) := by
  sorry

omit [NeZero r] in
/-- **A controlled implementation without scratch systems whose faults are errors of weight
`#A` times a power of the implementation** (`CtrlGadget.IsCtrlImpl`, for example a staircase of
one-qubit gates) **is a fault-tolerant controlled gadget.** -/
theorem IsCtrlImpl.isFTCtrl [Nonempty L] {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : D.IsLogicalOrder r U Ubar) {g : Fin n → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {θ : Fin n → ℕ} {locOps : Fin n → Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ)}
    (hI : IsCtrlImpl (r := r) U g θ locOps) :
    IsFTCtrl (r := r) D Ubar 1 1 g θ locOps := by
  refine ⟨hU.pow_eq_one, fun a => ?_, hI.act_mem, fun A a R hR hRA => ?_⟩
  · rw [Matrix.one_mul, Matrix.mul_one, hI.prod_act a, zpowMod, hU.pow_mul_enc, zpowMod]
  · obtain ⟨F, hF, hFR⟩ := hI.faultProp A a R hR hRA
    rw [Matrix.one_mul, Matrix.mul_one, hFR]
    refine D.isFTGate_of_forall_mul_enc fun w hw E hE => ?_
    obtain ⟨E', hE', h⟩ := hU.push_pow (by omega) hE a.val
    refine ⟨F * E', by rw [add_comm]; exact mul_mem_siteErrors hF hE', ?_⟩
    calc F * zpowMod U a * E * D.enc.toMatrix
        = F * (U ^ a.val * E * D.enc.toMatrix) := by rw [zpowMod]; simp only [Matrix.mul_assoc]
      _ = F * E' * D.enc.toMatrix * zpowMod Ubar a := by
          rw [h, zpowMod]; simp only [Matrix.mul_assoc]

/-! ### Lemma 13.5 with verified qudit cat states -/

section Verified

open QuditVerifiedCat

variable {m₀ : ℕ} {g : Fin (m₀ + 1) → Matrix (∀ j, Y j) (∀ j, Y j) ℂ} {θ : Fin (m₀ + 1) → ℕ}
  {locOps : Fin (m₀ + 1) → Submodule ℂ (Matrix (∀ j, Y j) (∀ j, Y j) ℂ)}

/-- **Lemma 13.5 (measurement form) for a fault-tolerant gadget of unitary gates, with verified
cat states.** Let the logical operator `Ū` of order `r` have a fault-tolerant controlled gadget
with `m₀ + 1` gates (`IsFTCtrl`). Run `2 t + 1` rounds (round `i`: the accepted state of a branch
`cb i` of the verified preparation of the cat state of `m₀ + 1` qudits with `tv` rounds of
checks, faults at the locations `T i`, readout record `m i`) interleaved with `2 t` EC branches.
Every Kraus operator satisfies the MCP for the spectral projector of `Ū` for the reported value,
with the total number of faults. -/
theorem IsFTCtrl.rounds_isFTMeas [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T : ℕ → Finset (Fin (m₀ + 1))}
    {Λ : ℕ → Fin (m₀ + 1) → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p))
    (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p) (m : ℕ → Fin (m₀ + 1) → ZMod r)
    {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) :
    D.IsFTMeas (eigProj Ubar (qmaj t fun i => ∑ p, m i p))
      (repProd (fun i => Out * round (Λ i) ((cb i).state tv) (m i) * In) B (2 * t))
      (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card) + ∑ j ∈ range (2 * t), sB j) :=
  IdealDecoder.IsMeasRound.repProd_isFTMeas hI.pow_eq_one
    (fun i _ => hI.round_isMeasRound (m i) ((cb i).mem_filterSpace tv) (hΛ i) (hΛT i)) hB

/-- **Lemma 13.5 (post-selected preparation) for a fault-tolerant gadget of unitary gates, with
verified cat states**: an EC branch on any input, then the rounds of `IsFTCtrl.rounds_isFTMeas`,
kept when the eigenspace of the reported value is spanned by `v`, prepare `v`
fault-tolerantly. -/
theorem IsFTCtrl.rounds_isFTPrep [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T : ℕ → Finset (Fin (m₀ + 1))}
    {Λ : ℕ → Fin (m₀ + 1) → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p))
    (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p) (m : ℕ → Fin (m₀ + 1) → ZMod r)
    {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ}
    (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t fun i => ∑ p, m i p) *ᵥ y = a • v)
    (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v
      (repProd (fun i => Out * round (Λ i) ((cb i).state tv) (m i) * In) B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card) +
        ∑ j ∈ range (2 * t), sB j)) :=
  IdealDecoder.IsMeasRound.repProd_isFTPrep hI.pow_eq_one
    (fun i _ => hI.round_isMeasRound (m i) ((cb i).mem_filterSpace tv) (hΛ i) (hΛT i)) hB hB₀ hv ψ

/-- **Lemma 13.5 (deterministic preparation) for a fault-tolerant gadget of unitary gates, with
verified cat states**: as `IsFTCtrl.rounds_isFTPrep`, with a fault-tolerant gate branch for a
logical correction mapping the eigenspace of the reported value into `ℂ v` in place of the
post-selection. -/
theorem IsFTCtrl.rounds_correct_isFTPrep [Nonempty L]
    (hI : IsFTCtrl (r := r) D Ubar In Out g θ locOps) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T : ℕ → Finset (Fin (m₀ + 1))}
    {Λ : ℕ → Fin (m₀ + 1) → ZMod r → ZMod r → Matrix (∀ j, Y j) (∀ j, Y j) ℂ}
    (hΛ : ∀ i, ∀ p ∉ T i, IsClean g θ p (Λ i p))
    (hΛT : ∀ i, ∀ p ∈ T i, ∀ x y, Λ i p x y ∈ locOps p) (m : ℕ → Fin (m₀ + 1) → ZMod r)
    {B : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, D.IsFTEC (B j) (sB j)) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, Uc *ᵥ (eigProj Ubar (qmaj t fun i => ∑ p, m i p) *ᵥ y) = a • v)
    (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v
      (Cop *ᵥ (repProd (fun i => Out * round (Λ i) ((cb i).state tv) (m i) * In) B (2 * t) *ᵥ
        (B₀ *ᵥ ψ)))
      (f₀ + ((∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card) +
        ∑ j ∈ range (2 * t), sB j) + sC)) :=
  IdealDecoder.IsMeasRound.repProd_correct_isFTPrep hI.pow_eq_one
    (fun i _ => hI.round_isMeasRound (m i) ((cb i).mem_filterSpace tv) (hΛ i) (hΛT i)) hB hC hB₀
    hv ψ

end Verified

end CtrlGadget

/-! ### Transversal implementations of order `r` with verified qudit cat states -/

section Transversal

open QuditCat QuditVerifiedCat

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r] {m₀ : ℕ}

/-- **Lemma 13.5 (measurement form) for a transversal operator of order `r` of a stabilizer
code, with verified qudit cat states** (Gottesman, Lemma 13.5 and Section 12.1.3). As
`StabCode.Frame.catRoundsQ_isFTMeas`, the cat state of round `i` being the accepted output of a
branch `cb i` of the verified preparation with `tv` rounds of checks, read on the qubits of the
block through `e`. No hypothesis on the cat states remains. -/
theorem StabCode.Frame.catRoundsQ_verified_isFTMeas {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    (e : Fin (m₀ + 1) ≃ ι) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → ZMod r)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j)) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (eigProj Ubar (qmaj t fun i => ∑ j, m i j))
      (repProd (fun i => QuditCat.round W (QuditVerifiedCat.reindex e ((cb i).state tv)) (G i)
        (M i) (m i)) B (2 * t))
      (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j) :=
  F.catRoundsQ_isFTMeas z hMin hd hW hU
    (fun i => QuditVerifiedCat.reindex_mem_filterSpace e ((cb i).mem_filterSpace tv)) hG hM m hB

/-- **Lemma 13.5 (preparation form) for a transversal operator of order `r` of a stabilizer
code, with verified qudit cat states**: an EC branch on any input, then the rounds of
`StabCode.Frame.catRoundsQ_verified_isFTMeas`, kept when the eigenspace of the reported value is
spanned by `v`, prepare `v` fault-tolerantly. -/
theorem StabCode.Frame.catRoundsQ_verified_isFTPrep {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i ^ r = 1)
    {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar)
    (e : Fin (m₀ + 1) ≃ ι) (cb : ℕ → QVerCat r m₀) (tv : ℕ)
    {T T' : ℕ → Finset ι} {G : ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ i, ∀ j ∉ T i, G i j = 1) {M : ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ i, ∀ j ∉ T' i, M i j = 1) (m : ℕ → ι → ZMod r)
    {B : ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ}
    (hB : ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B j) (sB j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {v : (lam → F2) → ℂ}
    (hv : ∀ y, ∃ a : ℂ, eigProj Ubar (qmaj t fun i => ∑ j, m i j) *ᵥ y = a • v)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (repProd (fun i => QuditCat.round W (QuditVerifiedCat.reindex e ((cb i).state tv)) (G i)
        (M i) (m i)) B (2 * t) *ᵥ (B₀ *ᵥ ψ))
      (f₀ + (∑ i ∈ range (2 * t + 1), ((cb i).faults tv + (T i).card + (T' i).card) +
        ∑ j ∈ range (2 * t), sB j)) :=
  F.catRoundsQ_isFTPrep z hMin hd hW hU
    (fun i => QuditVerifiedCat.reindex_mem_filterSpace e ((cb i).mem_filterSpace tv)) hG hM m hB
    hB₀ hv ψ

end Transversal

/-! ### The deterministic form of Lemma 13.5 for rounds of either kind -/

namespace Lemma135Derived

open HierarchyTeleportation

variable {lam : Type} [Fintype lam] [DecidableEq lam] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
  {D : IdealDecoder C t (lam → F2)}

/-- **Lemma 13.5 (Gottesman), deterministic form, for rounds described by their action on
corrupted encoders.** Let `V ∈ C₃`, let `P_0, …, P_{k-1}` be a basis of the stabilizer of a
stabilizer state `|ξ⟩`, and let the code have a fault-tolerant gate branch `gad W` (with `sC`
faults) for every logical Clifford gate `W`. Measure the Clifford operators `U_a = V P_a V†` in
sequence, block `a` consisting of `2 t + 1` rounds of the measurement of `U_a`
(`IdealDecoder.IsMeasRound`: rounds of a transversal implementation, or of a fault-tolerant
controlled gadget by `CtrlGadget.IsFTCtrl.round_isMeasRound`, with verified cat states)
interleaved with EC. Then for the reported values there is a Pauli `Q` with that syndrome, the
correction `V Q V†` is a Clifford gate, and applying its gadget prepares `V |ξ⟩` fault-tolerantly
from any input, whatever the outcomes. -/
theorem lemma135_deterministic_of_isMeasRound {V : Matrix.unitaryGroup (lam → F2) ℂ}
    (hV3 : V ∈ Clifford.hierarchy lam 3) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsBasis fun i : Fin k => M i) (hS : S.numLogical = 0) {ξ : (lam → F2) → ℂ}
    (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0)
    (gad : Matrix.unitaryGroup (lam → F2) ℂ → Matrix (∀ i, X i) (∀ i, X i) ℂ) {sC : ℕ}
    (hgad : ∀ W ∈ Clifford lam, D.IsFTGate (W : Matrix (lam → F2) (lam → F2) ℂ) (gad W) sC)
    {A B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sA sB : ℕ → ℕ → ℕ} {oA : ℕ → ℕ → ZMod 2}
    (hA : ∀ a < k, ∀ i ≤ 2 * t, D.IsMeasRound
      (conjOps (V : Matrix (lam → F2) (lam → F2) ℂ) M a) (sA a i) (oA a i) (A a i))
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) (ψ : (∀ i, X i) → ℂ) :
    (∀ a, teleportCorr V (M a) ∈ Clifford lam) ∧
      ∃ Q : Pauli lam, Pauli.syndrome (fun i : Fin k => M i) Q = (fun i : Fin k => qmaj t (oA i)) ∧
        teleportCorr V Q ∈ Clifford lam ∧
        D.IsFTPrep ((V : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ ξ)
          (gad (teleportCorr V Q) *ᵥ (IdealDecoder.measBlocks A B t k *ᵥ (B₀ *ᵥ ψ)))
          (f₀ + (IdealDecoder.blockFaults sA sB t k + sC)) := by
  refine ⟨fun a => teleportCorr_mem_clifford hV3 (M a), ?_⟩
  obtain ⟨Q, hQ⟩ := hM.exists_syndrome_eq fun i : Fin k => qmaj t (oA i)
  have hcl := teleportCorr_mem_clifford hV3 Q
  refine ⟨Q, hQ, hcl, ?_⟩
  have hC := hgad _ hcl
  rw [coe_teleportCorr] at hC
  exact IdealDecoder.measBlocks_correct_isFTPrep_of_isMeasRound
    (fun a ha => by
      rw [pow_two, conjOps_mul_self V.2 (S.isHermitian (hM.isGeneratedBy.mem ⟨a, ha⟩))])
    hA hB hC hB₀ (fun y => correction_mulVec V.2 hM.isGeneratedBy hS hξ hξ0 oA hQ y) ψ

end Lemma135Derived
