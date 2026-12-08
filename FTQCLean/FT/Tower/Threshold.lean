/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.FrameReduction
import FTQCLean.FT.Tower.Noiseless.Support

/-!
# The threshold theorem for concatenated gadgets

This file states the threshold theorem for iterated encoding by a fixed set of gadgets `G`,
with every hypothesis a property of the fixed fragments of `G`. No hypothesis refers to the
circuit being simulated or to a level of the tower.

**Setting.**
* Circuits are non-adaptive Clifford circuits with Pauli-basis preparations and measurements
  (`Circ`). The classical output is a function of the whole measurement record, computed after
  the circuit. A circuit is well formed (`Frag.WellFormed`): every qubit is prepared before it is
  used, never prepared twice, and not used after it is measured.
* Noise is adversarial local stochastic Pauli noise with classical correlations (`pauliModel`,
  `AdvNoise`). Each location fails with a Pauli fault, and the faults on a set of locations occur
  with probability at most the product of the rates.
* One level of encoding replaces every location by its rectangle (`Gadgets.compile`): the gate
  fragment of its kind followed by error correction of every block it leaves. A classical
  decoder tracks a Pauli frame per block. The code corrects `t` errors: its distance is at least
  `2 t + 1`.

**Hypotheses on the gadgets.** Each is a statement about the fixed fragments `G.gate k` and
`G.ec`:
* `Gadgets.IsWellFormed`: the fragments are well formed and the encoded circuit is well formed.
* `Gadgets.IsFT t V w T ideal`: fault tolerance of the fragments for `t` errors, for a code
  with stabilizer space `V` of distance at least `2 t + 1` (`DistGE V (2 * t + 1)`; Gottesman,
  Definitions 10.10–10.18).
* `Gadgets.IsFrameLogical V w T ideal lx lz`: the logical action of the fragments on Pauli
  frames.
* `Gadgets.IsTracked R Rec`: the classical frame rules are frame-aware and additive on the
  records `R k` and `Rec`.
* `Gadgets.IsLogical`: the fragments act, without faults, as the logical operations on encoded
  blocks. These are identities of matrices on the qubits of each fragment.
* `Gadgets.IsLogical.SupportedIn R Rec`: the fault-free records of each fragment, corrected by
  the flip of its input frame, lie in `R k` or `Rec`.

**Conclusion.** For every well-formed circuit `C₀`, the tower `k ↦ pauliModel (G.compile^[k] C₀)`
tolerates every physical rate `0 ≤ p` with `c p ^ t < 1`, where `c` is the number of sets of
`t + 1` locations of the largest extended rectangle. Quantitatively, at level `l` the output
distribution is within `|C₀| p (c p ^ t) ^ (∑ j < l, (t + 1) ^ j)` of the ideal output
distribution of `C₀`, where `|C₀|` is the number of locations of `C₀`. For `t = 1` the bound
is `|C₀| p (c p) ^ (2 ^ l - 1)` (the `_one` forms).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Sections 14.3 and 14.6; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3–§5
(`t = 1`) and §9 (general `t`).

## Main statements

* `FTQCLean.Tower.Gadgets.toleratesRate_iterate`: the threshold theorem.
* `FTQCLean.Tower.Gadgets.totalVariationDistance_out_ideal_le_iterate`: the accuracy at
  level `l`.
* `FTQCLean.Tower.Gadgets.toleratesRate_iterate_one`,
  `FTQCLean.Tower.Gadgets.totalVariationDistance_out_ideal_le_iterate_one`: the case `t = 1`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Gadgets

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]
  {G : Gadgets} {V : Submodule F2 (Symp G.B F2)}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
  {Rec : Set (G.ec.Loc → F2)}

/-- **Level reduction of one level of encoding** under the hypotheses on the gadgets: noise of
rate `q` on the encoded circuit is simulated by noise of rate `c q ^ (t + 1)` on the circuit,
`c = exRecBound.choose (t + 1)` (Gottesman, Theorem 14.6 with eq. (14.49);
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9). -/
theorem levelReduces_compile {t : ℕ} (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (H : G.IsLogical)
    (hS : H.SupportedIn R Rec) (C : Circ Out) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (pauliModel (G.compile C)) (pauliModel C) q
      (G.exRecBound.choose (t + 1) * q ^ (t + 1)) :=
  G.levelReduces_compile_of_frame C t (H.simRel hC).sum_decode_recLaw
    (fun Φ F₁ hF₁ => hframe_of_isFT hFT hd hlog hT hC (fun s hs => hS.recordsIdeal H hC s hs)
      Φ F₁ hF₁) hq

/-- **Level reduction at every level of the tower** `k ↦ G.compile^[k] C₀` of a well-formed
circuit: `Gadgets.levelReduces_compile` applied to the level `k` circuit, which is well formed. -/
theorem levelReduces_compile_iterate {t : ℕ} (hG : G.IsWellFormed) (hFT : G.IsFT t V w T ideal)
    (hd : DistGE V (2 * t + 1)) (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hT : G.IsTracked R Rec) (H : G.IsLogical) (hS : H.SupportedIn R Rec) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (pauliModel (G.compile^[k + 1] C₀)) (pauliModel (G.compile^[k] C₀)) q
      (G.exRecBound.choose (t + 1) * q ^ (t + 1)) := by
  have hW : ∀ k, (G.compile^[k] C₀).frag.WellFormed := fun k => by
    induction k with
    | zero => exact hC₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hG.wellFormed_compile ih
  rw [Function.iterate_succ_apply']
  exact levelReduces_compile hFT hd hlog hT H hS _ (hW k) hq

/-- **The threshold theorem for concatenated gadgets** (Gottesman, Theorem 10.4 and
Section 14.6, threshold eq. (14.50); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3–§5 for
`t = 1` and §9, Theorem 4, for general `t`). Assume gadgets that are well formed, fault tolerant
for `t` errors for a code of distance at least `2 t + 1`, logical on frames, tracked, logical
without faults, and supported on ideal records. Then for every well-formed circuit `C₀`, the
tower `k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate `0 ≤ p` with
`exRecBound.choose (t + 1) * p ^ t < 1`, that is `p < exRecBound.choose (t + 1) ^ (-1 / t)`. -/
theorem toleratesRate_iterate {t : ℕ} (hG : G.IsWellFormed) (hFT : G.IsFT t V w T ideal)
    (hd : DistGE V (2 * t + 1)) (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hT : G.IsTracked R Rec) (H : G.IsLogical) (hS : H.SupportedIn R Rec) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  hG.toleratesRate_iterate_of_isFT hFT hd hlog hT
    (fun _ hC s₀ => (H.simRel hC).sum_decode_recLaw s₀)
    (fun _ hC s hs => hS.recordsIdeal H hC s hs) C₀ hC₀ hp hθ

/-- **The accuracy of the level `l` of the tower** (Gottesman, Theorem 10.4 and eq. (14.57);
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, Theorem 1 and §9). Under the hypotheses of
`Gadgets.toleratesRate_iterate`, assume `c p ^ t ≤ 1` with `c = exRecBound.choose (t + 1)`. Then
any adversarial noise of rates at most `p` on the level `l` circuit `G.compile^[l] C₀` gives an
output distribution within `|C₀| p (c p ^ t) ^ (∑ j < l, (t + 1) ^ j)` of the ideal output
distribution of `C₀`; the exponent is `((t + 1) ^ l - 1) / t` for `t ≥ 1`. -/
theorem totalVariationDistance_out_ideal_le_iterate {t : ℕ} (hG : G.IsWellFormed)
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (H : G.IsLogical)
    (hS : H.SupportedIn R Rec) (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((G.exRecBound.choose (t + 1) : ℝ) * p ^ t) ^
        ∑ j ∈ range l, (t + 1) ^ j) := by
  exact totalVariationDistance_out_ideal_le_of_levelReduces
    (Loc := fun k => (G.compile^[k] C₀).frag.Loc) (fun k => pauliModel (G.compile^[k] C₀))
    (t := t) (Nat.cast_nonneg _) hp hθ
    (fun k q hq _ => levelReduces_compile_iterate hG hFT hd hlog hT H hS C₀ hC₀ k hq) l ν hν

/-! ### The case `t = 1` -/

/-- **The threshold theorem for concatenated gadgets, `t = 1`** (Gottesman, Theorem 10.4;
Aliferis–Gottesman–Preskill, §3–§5): `Gadgets.toleratesRate_iterate` for a code of distance at
least three, below the threshold `exRecBound.choose 2 * p < 1`. -/
theorem toleratesRate_iterate_one (hG : G.IsWellFormed) (hFT : G.IsFT 1 V w T ideal)
    (hd : DistGE V 3) (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (H : G.IsLogical) (hS : H.SupportedIn R Rec) (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed)
    {p : ℝ} (hp : 0 ≤ p) (hθ : (G.exRecBound.choose 2 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  toleratesRate_iterate hG hFT hd hlog hT H hS C₀ hC₀ hp (by rwa [pow_one])

/-- **The accuracy of the level `l` of the tower, `t = 1`** (Gottesman, Theorem 10.4 and
eq. (14.57)): `Gadgets.totalVariationDistance_out_ideal_le_iterate` with `c = exRecBound.choose 2`
and the bound `|C₀| p (c p) ^ (2 ^ l - 1)`. -/
theorem totalVariationDistance_out_ideal_le_iterate_one (hG : G.IsWellFormed)
    (hFT : G.IsFT 1 V w T ideal) (hd : DistGE V 3) (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hT : G.IsTracked R Rec) (H : G.IsLogical) (hS : H.SupportedIn R Rec) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose 2 : ℝ) * p ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((G.exRecBound.choose 2 : ℝ) * p) ^ (2 ^ l - 1)) := by
  have h := totalVariationDistance_out_ideal_le_iterate hG hFT hd hlog hT H hS C₀ hC₀ hp
    (by rwa [pow_one]) l ν hν
  have hsum : ∑ j ∈ range l, (1 + 1) ^ j = 2 ^ l - 1 := by
    rw [Nat.geomSum_eq le_rfl l]
    simp
  rw [hsum, pow_one] at h
  exact h

end FTQCLean.Tower.Gadgets
