import FTQCLean.FT.Lemma135.DerivedCorrection
import FTQCLean.FT.Lemma135.QuditVerifiedCat
import FTQCLean.FT.Lemma135.MeasRound

/-!
# Lemma 13.5, deterministic form, for transversal factors of any finite order (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3). The
deterministic clause on main (`StabCode.Frame.lemma135_deterministic_of_involutions`) assumes
that the one-qubit factors of the transversal implementations of the measured operators square
to the identity. Here the factors have order dividing `r`: the measured logical operators
`U_a = V P_a V†` are still involutions, the cat states and the rounds are those of order `r`
(`QuditCat.round`), and a reported value `o : ZMod r` is read as the bit `orderBit o`
(`0 ↦ 0`, `r / 2 ↦ 1`; no other value survives the logical projector).

**Scope restriction (finite order):** the factors are assumed to have finite order (`hord`).
This cannot be removed for a measurement with finite cat states: a transversal implementation
may use factors of infinite order.

Unit `g13.td_order`.
-/

open Finset Matrix QCode HierarchyTeleportation Lemma135Derived
open CliffordMeasurement (eigProj)

namespace Magic133Det

variable {r : ℕ} [NeZero r]

/-- The bit reported by a measurement of an involution with cat states of order `r`: the value
`r / 2` is the eigenvalue `-1`, every other value is read as `+1`. -/
def orderBit (o : ZMod r) : ZMod 2 := if 2 * o.val = r then 1 else 0

variable {n : Type*} [Fintype n] [DecidableEq n]

-- SKEL unit=g13.td_order size=M route=r odd gives U = 1; r even: split ∑_b by parity of b.val
/-- **The spectral projector of order `r` of an involution**: it is the projector of order `2`
onto the eigenvalue `orderBit o` when `o` is `0` or `r / 2`, and vanishes otherwise. -/
theorem eigProj_of_mul_self {U : Matrix n n ℂ} (hU : U * U = 1) (hr : U ^ r = 1) (o : ZMod r) :
    eigProj U o = if o = 0 ∨ 2 * o.val = r then eigProj U (orderBit o) else 0 := by
  sorry

variable {lam : Type} [Fintype lam] [DecidableEq lam] {t : ℕ}

-- SKEL unit=g13.td_order size=M route=descProd factor by eigProj_of_mul_self; correction_mulVec
/-- **The derived correction for outcomes of order `r`**: with `Q` a Pauli operator whose
syndrome is the bits of the reported values, `V Q V†` maps the measured logical state into
`ℂ V|ξ⟩` (the state is zero when some reported value is neither `0` nor `r / 2`). -/
theorem correction_mulVec_of_order {V : Matrix (lam → F2) (lam → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (lam → F2) ℂ) {S : StabCode lam} {k : ℕ} {M : ℕ → Pauli lam}
    (hM : S.IsGeneratedBy fun i : Fin k => M i) (hS : S.numLogical = 0)
    {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0)
    (hpow : ∀ a < k, conjOps V M a ^ r = 1) (oA : ℕ → ℕ → ZMod r) {Q : Pauli lam}
    (hQ : Pauli.syndrome (fun i : Fin k => M i) Q = fun i : Fin k => orderBit (qmaj t (oA i)))
    (y : (lam → F2) → ℂ) :
    ∃ c : ℂ, (V * Pauli.toMatrix Q * Vᴴ) *ᵥ
      (IdealDecoder.blockProjQ oA (conjOps V M) t k *ᵥ y) = c • (V *ᵥ ξ) := by
  sorry

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

-- SKEL unit=g13.td_order size=M route=as lemma135_deterministic_of_involutions, round_isQuditRound
/-- **Lemma 13.5 (Gottesman), deterministic clause, for a stabilizer code with a transversal
implementation of the Clifford group whose factors have order dividing `r`, with verified cat
states of order `r`.** Let the code have distance at least `2 t + 1` and a transversal
implementation `⨂ w U` of every logical Clifford gate `U`. Let `V ∈ C₃` and let
`P_0, …, P_{k-1}` be a basis of the stabilizer of a stabilizer state `|ξ⟩`. Starting from an EC
branch on any input, measure the Clifford operators `U_a = V P_a V†` in sequence, each by
`2 t + 1` rounds with cat states of order `r` interleaved with EC branches, the cat state of
round `i` of block `a` being the accepted output of the branch `cb a i` of the verified
preparation, with arbitrary gate and readout faults. Then there is a Pauli operator `Q` whose
syndrome is the bits of the reported values, `V Q V†` is a Clifford gate, and its transversal
implementation (followed by any error `E` on `s` qubits) completes a fault-tolerant preparation
of `V |ξ⟩`, whatever the outcomes.

**Scope restriction (finite order):** the factors of the implementations of the measured
operators are assumed to have order dividing `r` (`hord`). -/
theorem _root_.StabCode.Frame.lemma135_deterministic_of_order {S : StabCode ι}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {k m : ℕ}
    (hd : S.DistGE (2 * t + 1))
    (w : Matrix.unitaryGroup (lam → F2) ℂ → ι → Matrix F2 F2 ℂ)
    (hwu : ∀ U ∈ Clifford lam, ∀ i, w U i ∈ Matrix.unitaryGroup F2 ℂ)
    (hw : ∀ U ∈ Clifford lam, Matrix.piKron (w U) * F.encoderMatrix z =
      F.encoderMatrix z * (U : Matrix (lam → F2) (lam → F2) ℂ))
    {V : Matrix.unitaryGroup (lam → F2) ℂ} (hV3 : V ∈ Clifford.hierarchy lam 3)
    {S' : StabCode lam} {P : ℕ → Pauli lam} (hP : S'.IsBasis fun i : Fin k => P i)
    (hS' : S'.numLogical = 0) {ξ : (lam → F2) → ℂ} (hξ : ξ ∈ S'.codeSpace) (hξ0 : ξ ≠ 0)
    (hord : ∀ a < k, ∀ i, w (teleportCorr V (P a)) i ^ r = 1)
    (e : Fin (m + 1) ≃ ι) (cb : ℕ → ℕ → QuditVerifiedCat.QVerCat r m) (tv : ℕ)
    {T T' : ℕ → ℕ → Finset ι} {G : ℕ → ℕ → ι → Matrix (F2 × ZMod r) (F2 × ZMod r) ℂ}
    (hG : ∀ a i, ∀ j ∉ T a i, G a i j = 1) {M : ℕ → ℕ → ι → Matrix (ZMod r) (ZMod r) ℂ}
    (hM : ∀ a i, ∀ j ∉ T' a i, M a i j = 1) (mm : ℕ → ℕ → ι → ZMod r)
    {B : ℕ → ℕ → Matrix (ι → F2) (ι → F2) ℂ} {sB : ℕ → ℕ → ℕ}
    (hB : ∀ a < k, ∀ j < 2 * t, (F.toIdealDecoder z hMin hd).IsFTEC (B a j) (sB a j))
    {B₀ : Matrix (ι → F2) (ι → F2) ℂ} {f₀ : ℕ} (hB₀ : (F.toIdealDecoder z hMin hd).IsFTEC B₀ f₀)
    {E : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ} (hE : E ∈ siteErrors (fun _ : ι => F2) s)
    (ψ : (ι → F2) → ℂ) :
    (∀ a, teleportCorr V (P a) ∈ Clifford lam) ∧
      ∃ Q : Pauli lam,
        Pauli.syndrome (fun i : Fin k => P i) Q =
          (fun i : Fin k => orderBit (qmaj t fun j => ∑ q, mm i j q)) ∧
        teleportCorr V Q ∈ Clifford lam ∧
        (F.toIdealDecoder z hMin hd).IsFTPrep ((V : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ ξ)
          ((E * FT.transversal1 (w (teleportCorr V Q))) *ᵥ
            (IdealDecoder.measBlocks (fun a i => QuditCat.round (w (teleportCorr V (P a)))
              (QuditVerifiedCat.reindex e ((cb a i).state tv)) (G a i) (M a i) (mm a i))
              B t k *ᵥ (B₀ *ᵥ ψ)))
          (f₀ + (IdealDecoder.blockFaults
            (fun a i => (cb a i).faults tv + (T a i).card + (T' a i).card) sB t k + s)) := by
  sorry

end Magic133Det
