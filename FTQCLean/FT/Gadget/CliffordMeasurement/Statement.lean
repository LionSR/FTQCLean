/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.ShorLemma
import FTQCLean.FT.Gadget.TeleportedClifford.StairRound

/-!
# Lemma 13.5

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3): a state
that is the only joint eigenstate of some Clifford operators `U_a` has a fault-tolerant
preparation gadget on every code with a fault-tolerant implementation of the Clifford group, and
when `U_a = V P_a V†` for the generators `P_a` of a stabilizer and `V` in the third level of the
Clifford hierarchy, the preparation needs no post-selection.

The preparation measures each `U_a` by `2 t + 1` rounds with verified cat states and error
correction between the rounds, and keeps the majority of each block of rounds. A round couples
every location of a gadget of `U_a` to its own cat qudit. The results are stated for an arbitrary
code relative to its ideal decoder, with gadgets of the measured operators that stay
fault-tolerant when their gates are switched off by the cat qudits
(`CtrlGadget.IsFTCtrl`), and for every stabilizer code with the teleported gadgets of
Theorem 13.2, which need no hypothesis.

## Main statements

* `CtrlGadget.lemma135_postselected_of_isFTCtrl`: the post-selected clause, for any code and
  commuting operators of any finite order.
* `CtrlGadget.lemma135_deterministic_of_isFTCtrl`: the deterministic clause, for any code.
* `Magic133Det.lemma135_postselected_of_stabCode`: the post-selected clause for every stabilizer
  code and commuting Clifford operators of any finite order, with teleported measurements.
* `StabProtocol.Multi.Magic133.Det.StateBranch.isFTPrep` (in
  `FTQCLean.FT.Gadget.TeleportedClifford.ShorLemma`): the deterministic clause for every stabilizer
  code.
* `Staircase.isFTCtrl`: a transversal implementation is a gadget of the kind assumed here.

**Book erratum (gates controlled by cat qubits):** the proof measures `U` with a gadget that is
not transversal by controlling every gate of the gadget by its own cat qubit, and says that a
fault in a controlled gate has the same effect as a fault in that gate. This holds when the cat
qubit is `1`, not when it is `0`: the circuit is then the gadget with every gate switched off,
and a fault at a switched-off gate acts on all the qubits of that gate, which in the gadget need
not hold data at the same time. For example, on a block of the seven-qubit code take three
qubits `a`, `b`, `c` supporting a logical `X̄` and a scratch qubit `s` in `|0⟩`, and the gadget
for the identity: swap `b` and `s`, a `CNOT` from `a` to `b` twice, swap `b` and `s` again.
Every fault of this gadget leaves an error on at most one data qubit, because the `CNOT` gates
act while `b` holds the scratch qubit. With the cat qubit `0` a fault of a switched-off `CNOT`
may act as `X_a X_b = X_c X̄` on the data: one fault produces a logical error, so the round is
not a fault-tolerant measurement. The theorems here therefore assume `CtrlGadget.IsFTCtrl`, in
which the circuits with switched-off gates are fault-tolerant too; it holds for transversal gates
(`Staircase.isFTCtrl`), and for stabilizer codes the teleported gadgets of
`FTQCLean.FT.Gadget.TeleportedClifford.Selection` select between two fault-tolerant circuits
instead.

As in the proof of the book (L11716), a Clifford operator is measured through a multiple of it of
finite order, which exists for every Clifford operator
(`CliffordMeasurement.exists_rephase_pow_eq_one`) and has the same eigenvectors. The book proves
the lemma for transversal implementations of the Clifford group and only asserts the general case
(L11708–11709). For an arbitrary code the gadgets here are unitary and stay fault-tolerant when
switched off, as transversal ones do; for every stabilizer code no hypothesis on the gadgets is
made.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 13.5 and its proof, Theorem 13.2, Section 12.1.3, Definitions 10.10–10.12.
-/

open Finset Matrix QCode
open CliffordMeasurement (eigProj zpowMod)

local notation "ω" => ZMod.stdAddChar

/-! ### The joint eigenspace after measurements of commuting operators -/

/-- **After the measurements of commuting operators the logical state is a joint eigenvector**
with the reported eigenvalues: `Ū_a Π̄_{k-1} ⋯ Π̄_0 = ω^{c_a} Π̄_{k-1} ⋯ Π̄_0`. -/
theorem QCode.IdealDecoder.mul_blockProjQ {r : ℕ} [NeZero r] {L : Type} [Fintype L] [DecidableEq L]
    {Ubar : ℕ → Matrix L L ℂ} {t k : ℕ} (hr : ∀ a < k, Ubar a ^ r = 1)
    (hcomm : ∀ a < k, ∀ b < k, Commute (Ubar a) (Ubar b)) (oA : ℕ → ℕ → ZMod r) :
    ∀ a < k, Ubar a * IdealDecoder.blockProjQ oA Ubar t k =
      ω (qmaj t (oA a)) • IdealDecoder.blockProjQ oA Ubar t k := by
  induction k with
  | zero => intro a ha; omega
  | succ k ih =>
    intro a ha
    change Ubar a * (eigProj (Ubar k) (qmaj t (oA k)) * IdealDecoder.blockProjQ oA Ubar t k) =
      _ • (eigProj (Ubar k) (qmaj t (oA k)) * IdealDecoder.blockProjQ oA Ubar t k)
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hak | rfl
    · have h1 : ∀ b : ZMod r, Commute (Ubar a) (zpowMod (Ubar k) b) := fun b =>
        (hcomm a ha k (by omega)).pow_right _
      have hc : Commute (Ubar a) (eigProj (Ubar k) (qmaj t (oA k))) := by
        rw [eigProj]
        exact (Commute.sum_right _ _ _ fun b _ => (h1 b).smul_right _).smul_right _
      rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc,
        ih (fun b hb => hr b (by omega)) (fun b hb c hc => hcomm b (by omega) c (by omega)) a hak,
        Matrix.mul_smul]
    · rw [← Matrix.mul_assoc, CliffordMeasurement.mul_eigProj (hr a ha), Matrix.smul_mul]

/-- **The output of the measurements lies on the line of `v`** when `v` is, up to a scalar, the
only joint eigenvector of the commuting operators `Ū_a` with the eigenvalues `ω^{c_a}` and these
are the reported values. -/
theorem QCode.IdealDecoder.blockProjQ_mulVec_mem_span {r : ℕ} [NeZero r] {L : Type} [Fintype L]
    [DecidableEq L] {Ubar : ℕ → Matrix L L ℂ} {t k : ℕ} (hr : ∀ a < k, Ubar a ^ r = 1)
    (hcomm : ∀ a < k, ∀ b < k, Commute (Ubar a) (Ubar b)) {v : L → ℂ} {c : ℕ → ZMod r}
    (hv : ∀ y, (∀ a < k, Ubar a *ᵥ y = ω (c a) • y) → ∃ s : ℂ, y = s • v)
    {oA : ℕ → ℕ → ZMod r} (hm : ∀ a < k, qmaj t (oA a) = c a) (y : L → ℂ) :
    ∃ s : ℂ, IdealDecoder.blockProjQ oA Ubar t k *ᵥ y = s • v :=
  hv _ fun a ha => by
    rw [Matrix.mulVec_mulVec, IdealDecoder.mul_blockProjQ hr hcomm oA a ha, hm a ha,
      Matrix.smul_mulVec]

/-! ### Gadgets controlled by cat qudits, for any code -/

namespace CtrlGadget

open QuditVerifiedCat

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  {D : IdealDecoder C t L} {r : ℕ} [NeZero r]
  {σ : ℕ → Type} [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] {Y : ∀ a, σ a → Type}
  [∀ a j, Fintype (Y a j)] [∀ a j, DecidableEq (Y a j)] {n : ℕ → ℕ} {Ubar : ℕ → Matrix L L ℂ}
  {In : ∀ a, Matrix (∀ j, Y a j) (∀ i, X i) ℂ} {Out : ∀ a, Matrix (∀ i, X i) (∀ j, Y a j) ℂ}
  {g : ∀ a, Fin (n a + 1) → Matrix (∀ j, Y a j) (∀ j, Y a j) ℂ} {θ : ∀ a, Fin (n a + 1) → ℕ}
  {locOps : ∀ a, Fin (n a + 1) → Submodule ℂ (Matrix (∀ j, Y a j) (∀ j, Y a j) ℂ)}
  {T : ∀ a, ℕ → Finset (Fin (n a + 1))}
  {Λ : ∀ a, ℕ → Fin (n a + 1) → ZMod r → ZMod r → Matrix (∀ j, Y a j) (∀ j, Y a j) ℂ}

/-- **The rounds of the measurements of the operators `Ū_a`** (Lemma 13.5): round `i` of the
measurement of `Ū_a` couples the gadget of `Ū_a` to the accepted output of a branch `cb a i` of
the verified preparation of its cat state, with faults at the locations `T a i` and the readout
record `m a i`. It is a round of the measurement of `Ū_a` with the faults of the cat state and
of the locations, reporting the sum of the readout. -/
theorem isMeasRound_blocks [Nonempty L] {k : ℕ}
    (hI : ∀ a < k, IsFTCtrl (r := r) D (Ubar a) (In a) (Out a) (g a) (θ a) (locOps a))
    (cb : ∀ a, ℕ → QVerCat r (n a)) (tv : ℕ)
    (hΛ : ∀ a i, ∀ p ∉ T a i, IsClean (g a) (θ a) p (Λ a i p))
    (hΛT : ∀ a i, ∀ p ∈ T a i, ∀ x y, Λ a i p x y ∈ locOps a p)
    (m : ∀ a, ℕ → Fin (n a + 1) → ZMod r) :
    ∀ a < k, ∀ i ≤ 2 * t, D.IsMeasRound (Ubar a) ((cb a i).faults tv + (T a i).card)
      (∑ p, m a i p) (Out a * round (Λ a i) ((cb a i).state tv) (m a i) * In a) :=
  fun a ha i _ => (hI a ha).round_isMeasRound (m a i) ((cb a i).mem_filterSpace tv) (hΛ a i)
    (hΛT a i)

/-- **Lemma 13.5 (Gottesman), post-selected clause, for any code.** Let `v` be, up to a scalar,
the only logical state with the eigenvalues `ω^{c_a}` under the commuting operators
`Ū_0, …, Ū_{k-1}` (`Ū_a^r = 1`), and let every `Ū_a` have a gadget that stays fault-tolerant
when its gates are switched off by cat qudits (`IsFTCtrl`). Start from an EC branch on any input
and measure `Ū_0, …, Ū_{k-1}` in sequence, each by `2 t + 1` rounds with verified cat states of
order `r` interleaved with EC branches, with arbitrary faults at the locations `T a i`. When the
reported values are `c_0, …, c_{k-1}`, the output is a fault-tolerant preparation of `v`
(Definition 10.12) with as many faults as the branch has.

**Correction (commuting operators):** the book does not say that the `Ū_a` commute, but its
sequential measurements need it. The state `|00⟩` is the only state fixed by `Z ⊗ 1` and by the
controlled `X` from the second to the first qubit; these do not commute, and the outcomes `+1`,
`+1` of their measurements, in either order, leave other states as well.

**Book erratum (gates controlled by cat qubits):** the gadgets are assumed to stay
fault-tolerant when their gates are switched off; the book's claim that this follows from the
fault tolerance of the gadget fails, see the module docstring. -/
theorem lemma135_postselected_of_isFTCtrl [Nonempty L] {k : ℕ}
    (hI : ∀ a < k, IsFTCtrl (r := r) D (Ubar a) (In a) (Out a) (g a) (θ a) (locOps a))
    (hcomm : ∀ a < k, ∀ b < k, Commute (Ubar a) (Ubar b)) {v : L → ℂ} {c : ℕ → ZMod r}
    (hv : ∀ y, (∀ a < k, Ubar a *ᵥ y = ω (c a) • y) → ∃ s : ℂ, y = s • v)
    (cb : ∀ a, ℕ → QVerCat r (n a)) (tv : ℕ)
    (hΛ : ∀ a i, ∀ p ∉ T a i, IsClean (g a) (θ a) p (Λ a i p))
    (hΛT : ∀ a i, ∀ p ∈ T a i, ∀ x y, Λ a i p x y ∈ locOps a p)
    {m : ∀ a, ℕ → Fin (n a + 1) → ZMod r} (hm : ∀ a < k, (qmaj t fun i => ∑ p, m a i p) = c a)
    {B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j)) {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v
      (IdealDecoder.measBlocks (fun a i => Out a * round (Λ a i) ((cb a i).state tv) (m a i) *
        In a) B t k *ᵥ (B₀ *ᵥ ψ))
      (f₀ + IdealDecoder.blockFaults (fun a i => (cb a i).faults tv + (T a i).card) sB t k) :=
  have hr : ∀ a < k, Ubar a ^ r = 1 := fun a ha => (hI a ha).pow_eq_one
  IdealDecoder.measBlocks_isFTPrep_of_isMeasRound hr (isMeasRound_blocks hI cb tv hΛ hΛT m) hB
    hB₀ (IdealDecoder.blockProjQ_mulVec_mem_span hr hcomm hv hm) ψ

end Blocks

section Deterministic

open HierarchyTeleportation Lemma135Derived

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {lam : Type} [Fintype lam]
  [DecidableEq lam] {D : IdealDecoder C t (lam → F2)}
  {σ : ℕ → Type} [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] {Y : ∀ a, σ a → Type}
  [∀ a j, Fintype (Y a j)] [∀ a j, DecidableEq (Y a j)] {n : ℕ → ℕ}
  {In : ∀ a, Matrix (∀ j, Y a j) (∀ i, X i) ℂ} {Out : ∀ a, Matrix (∀ i, X i) (∀ j, Y a j) ℂ}
  {g : ∀ a, Fin (n a + 1) → Matrix (∀ j, Y a j) (∀ j, Y a j) ℂ} {θ : ∀ a, Fin (n a + 1) → ℕ}
  {locOps : ∀ a, Fin (n a + 1) → Submodule ℂ (Matrix (∀ j, Y a j) (∀ j, Y a j) ℂ)}
  {T : ∀ a, ℕ → Finset (Fin (n a + 1))}
  {Λ : ∀ a, ℕ → Fin (n a + 1) → ZMod 2 → ZMod 2 → Matrix (∀ j, Y a j) (∀ j, Y a j) ℂ}

/-- **Lemma 13.5 (Gottesman), deterministic clause, for any code.** Let `V` be in the third level
of the Clifford hierarchy, let `P_0, …, P_{k-1}` be independent generators of the stabilizer of
a stabilizer state `|ξ⟩` of the logical qubits, and let the code have a fault-tolerant gate
branch `gad W` (with `sC` faults) for every logical Clifford gate `W`, and for every
`U_a = V P_a V†` a gadget that stays fault-tolerant when its gates are switched off by cat qubits
(`IsFTCtrl`). Start from an EC branch on any input and measure `U_0, …, U_{k-1}` in sequence,
each by `2 t + 1` rounds with verified cat states interleaved with EC branches, with arbitrary
faults at the locations `T a i`. Then there is a Pauli operator `Q` whose syndrome is the
majorities of the reported values, `V Q V†` is a Clifford gate, and its gadget completes a
fault-tolerant preparation of `V |ξ⟩` (Definition 10.12), whatever the outcomes.

**Book erratum (gates controlled by cat qubits):** the gadgets of the `U_a` are assumed to stay
fault-tolerant when their gates are switched off; the book's claim that this follows from the
fault tolerance of the gadget fails, see the module docstring. For a stabilizer code the
teleported gadgets need no such hypothesis
(`StabProtocol.Multi.Magic133.Det.StateBranch.isFTPrep`). -/
theorem lemma135_deterministic_of_isFTCtrl {V : Matrix.unitaryGroup (lam → F2) ℂ}
    (hV3 : V ∈ Clifford.hierarchy lam 3) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsBasis fun i : Fin k => M i) (hS : S.numLogical = 0) {ξ : (lam → F2) → ℂ}
    (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0)
    (gad : Matrix.unitaryGroup (lam → F2) ℂ → Matrix (∀ i, X i) (∀ i, X i) ℂ) {sC : ℕ}
    (hgad : ∀ W ∈ _root_.Clifford lam,
      D.IsFTGate (W : Matrix (lam → F2) (lam → F2) ℂ) (gad W) sC)
    (hI : ∀ a < k, IsFTCtrl (r := 2) D (conjOps (V : Matrix (lam → F2) (lam → F2) ℂ) M a)
      (In a) (Out a) (g a) (θ a) (locOps a))
    (cb : ∀ a, ℕ → QVerCat 2 (n a)) (tv : ℕ)
    (hΛ : ∀ a i, ∀ p ∉ T a i, IsClean (g a) (θ a) p (Λ a i p))
    (hΛT : ∀ a i, ∀ p ∈ T a i, ∀ x y, Λ a i p x y ∈ locOps a p)
    (m : ∀ a, ℕ → Fin (n a + 1) → ZMod 2) {B : ℕ → ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {sB : ℕ → ℕ → ℕ} (hB : ∀ a < k, ∀ j < 2 * t, D.IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀)
    (ψ : (∀ i, X i) → ℂ) :
    (∀ a, teleportCorr V (M a) ∈ _root_.Clifford lam) ∧
      ∃ Q : Pauli lam, Pauli.syndrome (fun i : Fin k => M i) Q =
          (fun i : Fin k => qmaj t fun j => ∑ p, m i j p) ∧
        teleportCorr V Q ∈ _root_.Clifford lam ∧
        D.IsFTPrep ((V : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ ξ)
          (gad (teleportCorr V Q) *ᵥ (IdealDecoder.measBlocks
            (fun a i => Out a * round (Λ a i) ((cb a i).state tv) (m a i) * In a) B t k *ᵥ
              (B₀ *ᵥ ψ)))
          (f₀ + (IdealDecoder.blockFaults (fun a i => (cb a i).faults tv + (T a i).card) sB t k +
            sC)) :=
  lemma135_deterministic_of_isMeasRound hV3 hM hS hξ hξ0 gad hgad
    (isMeasRound_blocks hI cb tv hΛ hΛT m) hB hB₀ ψ

end Deterministic

end CtrlGadget

/-! ### Transversal gates -/

namespace Staircase

open CtrlGadget

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r] {n : ℕ}

omit [NeZero r] in
/-- **A transversal implementation is a gadget that stays fault-tolerant when its gates are
switched off**: on a stabilizer code of distance at least `2 t + 1`, the staircase of the
one-qubit gates `W_i` of a transversal `⨂ W_i` implementing `Ū` (`Ū^r = 1`), with `a` active
positions on every qubit at the cat value `a`, satisfies `CtrlGadget.IsFTCtrl`. -/
theorem isFTCtrl {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {W : ι → Matrix F2 F2 ℂ}
    (hW : ∀ i, IsUnit (W i)) {Ubar : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar) (hr : Ubar ^ r = 1)
    (site : Fin n → ι) (θ : Fin n → ℕ)
    (hcount : ∀ i (a : ZMod r), (univ.filter fun p => i = site p ∧ θ p < a.val).card = a.val) :
    IsFTCtrl (r := r) (Y := fun _ : ι => F2) (F.toIdealDecoder z hMin hd) Ubar 1 1
      (fun p => embed (site p) (W (site p))) θ (fun p => LinearMap.range (embedLin (site p))) :=
  IsCtrlImpl.isFTCtrl (X := fun _ : ι => F2) (n := n) (r := r)
    (IdealDecoder.isLogicalOrder_piKron (D := F.toIdealDecoder z hMin hd) hW hU hr)
    (isCtrlImpl hW site θ hcount)

end Staircase

/-! ### Clifford operators of a stabilizer code, with teleported measurements -/

namespace Magic133Det

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype lam]
  [DecidableEq lam] [Fintype κ] [DecidableEq κ] {S : StabCode ι} {t : ℕ}

/-- **Lemma 13.5 (Gottesman), post-selected clause, for every stabilizer code.** Let `v` be, up to
a scalar, the only logical state with the eigenvalues `ω^{c_a}` under the commuting logical
Clifford operators `C_0, …, C_{k-1}` (`C_a^r = 1`) of a stabilizer code of distance at least
`2 t + 1`. Start from an EC branch on any input and measure `C_0, …, C_{k-1}` in sequence, each by
`2 t + 1` rounds of the teleported measurement with a verified cat state of qudits of dimension
`r` (`StairRound`, in `n ≥ r - 1` teleported steps) interleaved with EC branches. When the
reported values are `c_0, …, c_{k-1}`, the output is a fault-tolerant preparation of `v`
(Definition 10.12) with as many faults as the branch has. No implementation of the `C_a` is
assumed: the teleported gadgets of Theorem 13.2 exist for every stabilizer code. The commutation
of the `C_a` is the correction recorded at `CtrlGadget.lemma135_postselected_of_isFTCtrl`. -/
theorem lemma135_postselected_of_stabCode (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    {r n k : ℕ} [NeZero r] [NeZero n] (hn : r ≤ n + 1) {Cl : ℕ → _root_.Clifford lam}
    (hr : ∀ a < k, Cl a ^ r = 1) (hcomm : ∀ a < k, ∀ b < k, Commute (Cl a) (Cl b))
    {v : (lam → F2) → ℂ} {c : ℕ → ZMod r}
    (hv : ∀ y, (∀ a < k, ((Cl a : Matrix.unitaryGroup (lam → F2) ℂ) :
      Matrix (lam → F2) (lam → F2) ℂ) *ᵥ y = ω (c a) • y) → ∃ s : ℂ, y = s • v)
    (rd : ∀ a, ResetData S (TeleData.ofClifford F z hMin hd (Cl a)).Ubar)
    (b : ∀ a, ℕ → StairRound (TeleData.ofClifford F z hMin hd (Cl a)) (rd a) n r)
    (hm : ∀ a < k, (qmaj t fun i => (b a i).outcome) = c a)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a < k, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    (ψ : (ι → F2) → ℂ) :
    (F.toIdealDecoder z hMin hd).IsFTPrep v
      (IdealDecoder.measBlocks (fun a i => (b a i).op) B t k *ᵥ (B₀ *ᵥ ψ))
      (f₀ + IdealDecoder.blockFaults (fun a i => (b a i).faults) sB t k) := by
  set U : ℕ → Matrix (lam → F2) (lam → F2) ℂ := fun a =>
    ((Cl a : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
  have hU : ∀ a < k, U a ^ r = 1 := fun a ha => by
    simpa [U] using congrArg (fun x : _root_.Clifford lam =>
      ((x : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)) (hr a ha)
  have hc : ∀ a < k, ∀ b < k, Commute (U a) (U b) := fun a ha b hb => by
    have h := congrArg (fun x : _root_.Clifford lam =>
      ((x : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ))
      (hcomm a ha b hb).eq
    exact h
  exact IdealDecoder.measBlocks_isFTPrep_of_isMeasRound (Ubar := U) hU
    (fun a ha i _ => (b a i).isMeasRound (hU a ha) hn) hB hB₀
    (IdealDecoder.blockProjQ_mulVec_mem_span hU hc hv hm) ψ

end Magic133Det
