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
  decoder tracks a Pauli frame per block. The code corrects one error (`t = 1`).

**Hypotheses on the gadgets.** Each is a statement about the fixed fragments `G.gate k` and
`G.ec`:
* `Gadgets.IsWellFormed`: the fragments are well formed and the encoded circuit is well formed.
* `Gadgets.IsFT V w T ideal`: fault tolerance of the fragments for a code of distance three
  with stabilizer space `V` (Gottesman, Definitions 10.8–10.10).
* `Gadgets.IsFrameLogical V w T ideal lx lz`: the logical action of the fragments on Pauli
  frames.
* `Gadgets.IsTracked R Rec`: the classical frame rules are frame-aware and additive on the
  records `R k` and `Rec`.
* `Gadgets.IsLogical`: the fragments act, without faults, as the logical operations on encoded
  blocks. These are identities of matrices on the qubits of each fragment.
* `Gadgets.IsLogical.SupportedIn R Rec`: the fault-free records of each fragment, corrected by
  the flip of its input frame, lie in `R k` or `Rec`.

**Conclusion.** For every well-formed circuit `C₀`, the tower `k ↦ pauliModel (G.compile^[k] C₀)`
tolerates every physical rate `0 ≤ p` with `c p < 1`, where `c` is the number of pairs of
locations of the largest extended rectangle. Quantitatively, at level `l` the output
distribution is within `|C₀| p (c p) ^ (2 ^ l - 1)` of the ideal output distribution of `C₀`,
where `|C₀|` is the number of locations of `C₀`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3; Aliferis–Gottesman–Preskill, quant-ph/0504218, §3–§5.

## Main statements

* `FTQCLean.Tower.Gadgets.toleratesRate_iterate`: the threshold theorem.
* `FTQCLean.Tower.Gadgets.totalVariationDistance_out_ideal_le_iterate`: the accuracy at
  level `l`.
-/

open Finset

namespace FTQCLean.Tower.Gadgets

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]
  {G : Gadgets} {V : Submodule F2 (Symp G.B F2)}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
  {Rec : Set (G.ec.Loc → F2)}

/-- **Level reduction of one level of encoding** under the hypotheses on the gadgets: noise of
rate `q` on the encoded circuit is simulated by noise of rate `c q ^ 2` on the circuit
(Gottesman, Theorem 14.6 with eq. (14.54), `t = 1`). -/
theorem levelReduces_compile (hFT : G.IsFT V w T ideal) (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hT : G.IsTracked R Rec) (H : G.IsLogical) (hS : H.SupportedIn R Rec) (C : Circ Out)
    (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (pauliModel (G.compile C)) (pauliModel C) q
      (G.exRecBound.choose 2 * q ^ 2) :=
  G.levelReduces_compile_of_frame C (H.simRel hC).sum_decode_recLaw
    (fun Φ F₁ hF₁ => hframe_of_isFT hFT hlog hT hC (fun s hs => hS.recordsIdeal H hC s hs)
      Φ F₁ hF₁) hq

/-- **The threshold theorem for concatenated gadgets** (Gottesman, Theorem 10.4, for `t = 1`;
Aliferis–Gottesman–Preskill, §3–§5). Assume gadgets that are well formed, fault tolerant,
logical on frames, tracked, logical without faults, and supported on ideal records. Then for
every well-formed circuit `C₀`, the tower `k ↦ pauliModel (G.compile^[k] C₀)` tolerates every
rate `0 ≤ p` with `exRecBound.choose 2 * p < 1`. -/
theorem toleratesRate_iterate (hG : G.IsWellFormed) (hFT : G.IsFT V w T ideal)
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (H : G.IsLogical)
    (hS : H.SupportedIn R Rec) (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose 2 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  hG.toleratesRate_iterate_of_isFT hFT hlog hT (fun _ hC s₀ => (H.simRel hC).sum_decode_recLaw s₀)
    (fun _ hC s hs => hS.recordsIdeal H hC s hs) C₀ hC₀ hp hθ

/-- **The accuracy of the level `l` of the tower** (Gottesman, Theorem 10.4 and eq. (14.57),
`t = 1`). Under the hypotheses of `Gadgets.toleratesRate_iterate`, assume `c p ≤ 1` with
`c = exRecBound.choose 2`. Then any adversarial noise of rates at most `p` on the level `l`
circuit `G.compile^[l] C₀` gives an output distribution within `|C₀| p (c p) ^ (2 ^ l - 1)` of
the ideal output distribution of `C₀`. -/
theorem totalVariationDistance_out_ideal_le_iterate (hG : G.IsWellFormed)
    (hFT : G.IsFT V w T ideal) (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hT : G.IsTracked R Rec) (H : G.IsLogical) (hS : H.SupportedIn R Rec) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose 2 : ℝ) * p ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((G.exRecBound.choose 2 : ℝ) * p) ^ (2 ^ l - 1)) := by
  have hW : ∀ k, (G.compile^[k] C₀).frag.WellFormed := fun k => by
    induction k with
    | zero => exact hC₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hG.wellFormed_compile ih
  have key : ∀ C' C : Circ Out, C' = G.compile C → C.frag.WellFormed → ∀ q, 0 ≤ q →
      LevelReduces I (pauliModel C') (pauliModel C) q (G.exRecBound.choose 2 * q ^ 2) := by
    rintro _ C rfl hC q hq
    exact levelReduces_compile hFT hlog hT H hS C hC hq
  have h := totalVariationDistance_out_ideal_le_of_levelReduces
    (Loc := fun k => (G.compile^[k] C₀).frag.Loc) (fun k => pauliModel (G.compile^[k] C₀))
    (t := 1) (Nat.cast_nonneg _) hp (by rwa [pow_one])
    (fun k q hq _ => key _ _ (Function.iterate_succ_apply' G.compile k C₀) (hW k) q hq) l ν hν
  have hsum : ∑ j ∈ range l, (1 + 1) ^ j = 2 ^ l - 1 := by
    rw [Nat.geomSum_eq le_rfl l]
    simp
  rw [hsum, pow_one] at h
  exact h

end FTQCLean.Tower.Gadgets
