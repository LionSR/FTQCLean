/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.BeforeUse
import FTQCLean.FT.ConstantOverhead.Protocol.Compile
import FTQCLean.FT.ConstantOverhead.Protocol.Word

/-!
# Constant overhead for all Clifford + `T` circuits

## Main statements

* `ConstantOverheadProtocol.Encoding`: qubits encoded in blocks of a code, with their readout.
* `ConstantOverheadProtocol.exists_controller`: every circuit of Hadamard, `T`, `T†` and
  controlled-NOT gates runs on encoded qubits by teleported gates. One controller, which knows only
  the measurement outcomes, chooses the gates for every noise. The ideal final state is the encoded
  state of the circuit, up to a Pauli operator that the controller knows.
* `ConstantOverheadProtocol.Encoding.state_nil_eq_prod`: the first state is the product of the
  outputs of one factory for each block.
* `ConstantOverheadProtocol.constant_overhead_universal_law`: **Gottesman's Main Theorem**, for the
  outcome law of all these circuits, with total variation distance at most `ε`. The restrictions are
  in its docstring.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Main Theorem and Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadTeleport
  ConstantOverheadCircuit ConstantOverheadCSS ConstantOverheadMemory ExtractionSchedule STower
  MagicRealize CDist DistillTower

open CSSTower (towerThreshold)

namespace ConstantOverheadProtocol

section Runs

variable {β Q : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]

theorem length_le_of {a c n : ℕ} (h : a ≤ 4 * (78 * c ^ 2) + 2) (hc : c ≤ n)
    (hn : 1 ≤ n) : a ≤ 314 * n ^ 2 := by
  have h2 := Nat.pow_le_pow_left hc 2
  have h3 := Nat.one_le_pow 2 _ hn
  omega

theorem sum_ket0 {n : ℕ} (L : List (RGate (Fin n))) :
    ∑ v, ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2 = 1 := by
  rw [← vecNormSq_eq_sum_norm_sq]
  refine (vecNormSq_wordMat L _).trans ?_
  rw [vecNormSq_eq_sum_norm_sq, sum_eq_single 0 (fun y _ h => by
    rw [Pi.single_eq_of_ne h, norm_zero, zero_pow two_ne_zero]) fun h => (h (mem_univ _)).elim,
    Pi.single_eq_same, norm_one, one_pow]

/-- **An encoding of `n` qubits in blocks of the code `C`**, with a readout of their `Z` values. -/
structure Encoding (β : Type) [Fintype β] [DecidableEq β] (C : CSSCode Q) (n : ℕ) where
  /-- The word that prepares the encoded state of `|0…0⟩` on one block. -/
  blockWord : List (RGate Q)
  /-- The encoding operation. It defines the encoded states. No step of a computation runs it. -/
  word : List (RGate (β × Q))
  /-- The places of the bare qubits before the encoding. The others start in `|0⟩`. -/
  place : Fin n ↪ β × Q
  /-- The logical `Z` values, from the outcomes of the physical qubits. -/
  out : (β × Q → F2) → Fin n → F2
  /-- The encoded states of all circuits on the bare qubits are in the code space. -/
  mem : ∀ L : List (RGate (Fin n)), wordMat word *ᵥ (wordMat (L.map (RGate.map place)) *ᵥ
    Pi.single 0 1) ∈ (blockCSS β C).toStabCode.codeSpace
  length_blockWord : blockWord.length ≤ 78 * Fintype.card Q ^ 2
  /-- The encoded state of `|0…0⟩` is the product of the states of the blocks. -/
  prod : ∀ y : β × Q → F2, (wordMat word *ᵥ Pi.single 0 1) y =
    ∏ b, (wordMat blockWord *ᵥ Pi.single 0 1) fun q => y (b, q)
  out_add : ∀ y, ∀ c ∈ (blockCSS β C).C_X, out (y + c) = out y
  /-- The readout of an encoded state has the law of the bare qubits. -/
  law : ∀ (Ξ : (β × Q → F2) → ℂ) (v : Fin n → F2),
    ∑ y with out y = v, ‖(wordMat word *ᵥ Ξ) y‖ ^ 2 = ∑ x with x ∘ place = v, ‖Ξ x‖ ^ 2

/-- The encoded state of the circuit `L` on qubits that start in `|0⟩`. -/
noncomputable def Encoding.state {C : CSSCode Q} {n : ℕ} (E : Encoding β C n)
    (L : List (RGate (Fin n))) : (β × Q → F2) → ℂ :=
  wordMat E.word *ᵥ (wordMat (L.map (RGate.map E.place)) *ᵥ Pi.single 0 1)

theorem Encoding.vecNormSq_state {C : CSSCode Q} {n : ℕ} (E : Encoding β C n)
    (L : List (RGate (Fin n))) : vecNormSq (E.state L) = 1 := by
  rw [Encoding.state, vecNormSq_wordMat, vecNormSq_wordMat, vecNormSq_eq_sum_norm_sq,
      sum_eq_single 0 (fun y _ h => by
    rw [Pi.single_eq_of_ne h, norm_zero, zero_pow two_ne_zero]) fun h => (h (mem_univ _)).elim,
    Pi.single_eq_same, norm_one, one_pow]

/-- The readout of the encoded state of a circuit has the outcome law of the circuit. -/
theorem Encoding.law_state {C : CSSCode Q} {n : ℕ} (E : Encoding β C n)
    (L : List (RGate (Fin n))) (v : Fin n → F2) :
    ∑ y with E.out y = v, ‖E.state L y‖ ^ 2 = ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2 := by
  rw [Encoding.state, E.law, wordMat_map]
  exact sum_liftMat_ket0 E.place _ v

/-- **A logical circuit of Clifford and `T` gates runs on encoded qubits** with one controller for
all noises. The gate of the step `t` is `G t (ctrl r t)`, where `ctrl` depends only on the outcomes
before the step. It is the encoded gate `core L t (ctrl r t)`: a gate of `L` or its correction. The
ideal final state is the encoded state of `L`, up to the Pauli operator `frame r`, which depends
only on the outcomes. -/
theorem exists_controller (C : CSSCode Q) {k n : ℕ} (hk : k ≤ C.toStabCode.numLogical)
    (s : Fin n ↪ β × Fin k) (N : ℕ) :
    ∃ E : Encoding β C n,
      ∀ L : List (Option (RGate (Fin n))), L.length ≤ N → ∀ [∀ t, DecidablePred (actOf s L t)],
        ∃ G : ∀ t, Fin 2 → List (RGate ({b // actOf s L t b} × Q)),
          (∀ t i, (G t i).length ≤ 4 * (78 * Fintype.card Q ^ 2) + 2) ∧
          (∀ t i, liftMat (actE Q (actOf s L t)) (wordMat (G t i)) * wordMat E.word =
            wordMat E.word * wordMat ((core L t i).map (RGate.map E.place))) ∧
          ∀ {Cp Cb Op Ob : Type} [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb]
            [Fintype Op] [Fintype Ob] {S : ℕ} {Pp : DistProblem Cp Op Q} {τp : Cp → Q → Fin S}
            {Pb : DistProblem Cb Ob Q} {τb : Cb → Q → Fin S}
            (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T)),
            ∃ (ctrl : Record β Q Cp Cb (actOf s L) (2 * (N + 1)) → ℕ → Fin 2)
              (frame : Record β Q Cp Cb (actOf s L) (2 * (N + 1)) → Symp (β × Q) F2),
              (∀ (t : ℕ) r r', (∀ i : Fin (2 * (N + 1)), i.val < t → r i = r' i) →
                ctrl r t = ctrl r' t) ∧
              ∀ e : Record β Q Cp Cb (actOf s L) (2 * (N + 1)) →
                  RegLoc β Q Cp Cb S (2 * (N + 1)) → Pauli2,
                (IsCausal e → ∃ run :
                    AdaptiveRun Pp τp Pb τb C decP decB (actOf s L) e (Fin n → F2),
                  (∀ r (t : Fin (2 * (N + 1))), (run.steps r t).U = wordMat (G t (ctrl r t))) ∧
                  run.read = fun r y => E.out (y + Symp.x (frame r))) ∧
                ∀ run : AdaptiveRun Pp τp Pb τb C decP decB (actOf s L) e (Fin n → F2),
                  (∀ r (t : Fin (2 * (N + 1))), (run.steps r t).U = wordMat (G t (ctrl r t))) →
                  run.HasIdealState (E.state []) frame (E.state L.reduceOption) := by
  obtain ⟨V₀, l, g, hV₀, hE⟩ := exists_isEncoder C hk
  let E : Encoding β C n :=
    { blockWord := V₀.flatMap ofGate
      length_blockWord := hV₀
      prod := encAll_ket0_eq_prod _
      word := encAll (V₀.flatMap ofGate)
      place := site s l hE.inj
      out := fun y a => g (s a).2 ⬝ᵥ fun q => y ((s a).1, q)
      mem := hE.encAll_word_mem s
      out_add := fun y c hc => funext fun a => by
        have h1 := LinearCode.mem_dual.1 (hE.dual (s a).2) _ (mem_blockCSS_X.1 hc (s a).1)
        have h2 : (fun q => (y + c) ((s a).1, q)) =
          (fun q => y ((s a).1, q)) + fun q => c ((s a).1, q) := rfl
        rw [h2, dotProduct_add, dotProduct_comm (g _) fun q => c _, h1, add_zero]
      law := fun Ξ v => hE.sum_law s v Ξ }
  refine ⟨E, fun L hL _ => ?_⟩
  obtain ⟨G, hG1, hG2, R, hU, hW', hG3, ht⟩ := hE.exists_compiled s L
  refine ⟨G, fun t i => (hG1 t i).trans (by omega), hG3,
    fun {Cp Cb Op Ob} _ _ _ _ _ _ {S Pp τp Pb τb} decP decB => ?_⟩
  obtain ⟨ctrl, frame, hc, h⟩ := R.exists_controller (τp := τp) (τb := τb) (S := S) (N := N + 1) rfl
    (C := C) (fun j => by rw [hU]; exact hG2 _ _) (fun j i => by rw [hW']; exact hG2 _ _) decP decB
    E.out E.out_add (E.state [])
  have h0 : E.state [] = wordMat (encAll (V₀.flatMap ofGate)) *ᵥ Pi.single 0 1 := by
    rw [Encoding.state, List.map_nil, wordMat_nil, Matrix.one_mulVec]
  have hev : ∀ j, 2 * j % 2 = 0 := fun j => by omega
  have hodd : ∀ j, ¬ (2 * j + 1) % 2 = 0 := fun j => by omega
  have hhalf : ∀ j, (2 * j + 1) / 2 = j := fun j => by omega
  refine ⟨fun r t => if t % 2 = 0 then 0 else ctrl r (t / 2), frame, fun t r r' hr => ?_,
    fun e => ⟨fun he => ?_, fun run hr1 => ?_⟩⟩
  · beta_reduce
    split_ifs with h0
    · rfl
    · exact hc _ r r' fun i hi => hr i (by omega)
  · obtain ⟨run, hr1, hr2⟩ := (h e).1 he
    refine ⟨run, fun r t => ?_, hr2⟩
    obtain ⟨t, ht⟩ := t
    obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
    · simp only [hev, ite_true]
      exact (hr1 r j).1.trans (hU j)
    · simp only [hodd, ite_false, hhalf]
      exact (hr1 r j).2.trans (hW' j _)
  · have h1 := (h e).2 run fun r j hj => ⟨?_, ?_⟩
    · rw [h0, ht (N + 1) (by omega), ← h0] at h1
      exact h1
    · have h1 := hr1 r ⟨2 * j, by omega⟩
      simp only [hev, ite_true] at h1
      exact h1.trans (hU j).symm
    · have h1 := hr1 r ⟨2 * j + 1, by omega⟩
      simp only [hodd, ite_false, hhalf] at h1
      exact h1.trans (hW' j _).symm

/-- The first state of the computation is the product of the outputs of factories, one for each
block, over the word `E.blockWord`. -/
theorem Encoding.state_nil_eq_prod {C : CSSCode Q} {n : ℕ} (E : Encoding β C n) (y : β × Q → F2) :
    E.state [] y = ∏ b, wordState E.blockWord.get fun q => y (b, q) := by
  have h0 : (Pi.single 0 1 : (Q → F2) → ℂ) = Pi.single 0 1 := by
    funext u
    simp [Pi.single_apply]
  have h : wordState E.blockWord.get = wordMat E.blockWord *ᵥ Pi.single 0 1 := by
    rw [wordMat_eq_wordVec, ← h0]
    exact foldl_finRange_get _ _
  rw [Encoding.state, List.map_nil, wordMat_nil, Matrix.one_mulVec, E.prod, h]

/-- The layers of the computation of `L` on `n` qubits: first `n` layers without a gate, in which
the blocks are prepared, then the gates of `L`. -/
def layers {n : ℕ} (L : List (RGate (Fin n))) : List (Option (RGate (Fin n))) :=
  List.replicate n none ++ L.map some

theorem reduceOption_layers {n : ℕ} (L : List (RGate (Fin n))) : (layers L).reduceOption = L := by
  simp [layers, List.reduceOption]

theorem length_layers {n : ℕ} (L : List (RGate (Fin n))) : (layers L).length = n + L.length := by
  simp [layers]

omit [Fintype β] [DecidableEq β] in
/-- No block is active while the blocks are prepared. -/
theorem not_actOf_layers {κ : Type} {n : ℕ} (s : Fin n → β × κ) (L : List (RGate (Fin n))) {t : ℕ}
    (ht : t < 2 * n) (b : β) : ¬ actOf s (layers L) t b := by
  rintro ⟨g, hg, -⟩
  rw [seg, layers, List.getElem?_append_left (by rw [List.length_replicate]; omega),
    List.getElem?_replicate_of_lt (by omega)] at hg
  exact absurd hg List.not_mem_nil

end Runs

section Universal

variable (F : CSSLDPCFamily)

/-- The blocks have room for `W` logical qubits. -/
theorem exists_place (m W : ℕ) :
    Nonempty (Fin W ↪ Fin ((F.spacetimeFamily 0).numBlocks m W) × Fin (F.k m)) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hk : (0 : ℝ) < F.k m := Nat.cast_pos.2 (F.hk_pos m)
  have h : (W : ℝ) / F.k m ≤ (F.spacetimeFamily 0).numBlocks m W := Nat.le_ceil _
  rw [div_le_iff₀ hk] at h
  exact_mod_cast h

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for all Clifford + `T` circuits** (Gottesman
`1310.2984v3`, Main Theorem). Let `L` be a circuit of at most `N` Hadamard, `T`, `T†` and
controlled-NOT gates on `W` qubits that start in `|0⟩`, with `N + 1 ≤ A W ^ β` and `W` large. The
code family `C` has at least `F.k m` logical qubits in the block `m`. Then there is a computation by
teleported gates in the blocks of one code of the family, such that:

* in every step the blocks, their checks and the factories of two steps need at most
  `(κ / R + η) W` qubits (with the meaning of `κ` in `physQubits`). The bound `facQubits` holds for
  the factories of the possible gates of a step, and for the factory of a block;
* if the noise at all listed locations is local stochastic with a rate `p` below a constant, and an
  adversary that sees the faults chooses the Pauli errors, then the law of the `W` outcomes, summed
  over all measurement records and averaged over the noise, differs from that of `L` by at most
  `2 ε` in the sum of the absolute values: by at most `ε` in total variation distance.

The computation has `2 (W + N + 1)` steps. In the first `2 W` steps there are no gates, and the
blocks are prepared, the block `b` at the start of the step `pt b`. There are at most `W` blocks,
and at most one is prepared in a step. This makes the computation longer, but it needs no more
qubits. Then the gates of `L` act one after the other, each in two steps: the encoded gate, and one
of two possible corrections. The last two steps have no gate. `G (t, i)` are the possible gates of
the step `t`, and `V (t, i)` the words that prepare their ancillas in the factories (as in
`constant_overhead_word_output`).

`E` encodes the `W` qubits in the blocks. It does not depend on `L`. The first state `E.state []` is
the product of the outputs of one factory for each block, all over the same word `E.blockWord` of at
most `78 n ^ 2` gates (`Encoding.state_nil_eq_prod`). The faults of these factories belong to the
same law as all others, and `facPlace` says where their output errors sit. The word `E.word` of the
encoding defines the encoded states. No step runs it.

Before its preparation a block does not exist. The model lists its locations all the same, and the
theorem holds for every noise on them. So it covers the noise without faults there. Then the
check outcomes of the block before its preparation are zero (`outP_eq_zero`, `outB_eq_zero`), and
the controller needs no record of them.

`G (t, i)` is the encoded gate `core (layers L) t i`: a gate of `L` in an even step, and in an odd
step the identity (`i = 0`) or its correction (`i = 1`), a phase gate
after `T` or `T†` and nothing after the other gates.

There is one controller for all noises: the gate of the step `t` is `G (t, ctrl r t)`, and
`ctrl r t` depends only on the outcomes in the record `r` before the step. The ideal final state is
the encoded state of `L`, up to a phase and the Pauli operator `frame r`
(`AdaptiveRun.HasIdealState`). The result is the readout `E.out` of the outcomes of the final
measurement, after the corrections by `recDecode` and `frame r`. So the classical computation finds
only Pauli corrections and the choice of the phase gates.

The faulty locations have the law `μ`. At them an adversary chooses the Pauli errors by a strategy
with the law `adv Φ`, and the errors may depend on the earlier outcomes of the computation
(`Strategy`, `IsCausal`). For every such noise there are computations `run` with this controller,
and the bound holds for all of them.

Restrictions:

* The waits that the factories need are not listed as locations, so they have no faults.
  `constant_overhead_universal_timed_law` does not have this restriction.
* The errors of the factories sit at the places `facPlace` by `CDist.word_out`, which is for faults
  that do not depend on the measurement outcomes of the factory.
* The places of the faults do not depend on outcomes.
* The classical computation has no faults and takes no time. Its size is not bounded.
* The time that a factory needs is not compared with the length of a step of the computation. The
  bound on the space is for the factories of two steps.
  `constant_overhead_universal_timed_law` has a bound at every time. -/
theorem constant_overhead_universal_law {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m))
    (hCk : ∀ m, F.k m ≤ (C m).toStabCode.numLogical) (S κ c : ℕ)
    {α β A ε η p : ℝ} (hα0 : 0 < α) (hα : α * 2 < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ towerThreshold / 2)
    (hp : (c + 3288) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W N : ℕ, W₀ ≤ W → (N + 1 : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits (wordConst (2 * (314 + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (2 * (W + N + 1) + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∃ (pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin (2 * (W + N + 1)))
          (E : Encoding (Fin ((F.spacetimeFamily 0).numBlocks m W)) (C m) W),
          Function.Injective pt ∧ (∀ b, (pt b).val < W) ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ L : List (RGate (Fin W)), L.length ≤ N →
        ∃ (act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop)
          (G : ∀ x : Fin (2 * (W + N + 1)) × Fin 2, List (RGate (ActReg act (F.Q m) x.1)))
          (V : ∀ x : Fin (2 * (W + N + 1)) × Fin 2, List (RGate (Fin 2 × ActReg act (F.Q m) x.1))),
          (∀ t, #(univ.filter (act t)) ≤ 2) ∧ (∀ t < 2 * W, ∀ b, ¬ act t b) ∧
          (∀ x, (G x).length ≤ 314 * F.n m ^ 2) ∧
          (∀ x, liftMat (actE (F.Q m) (act x.1)) (wordMat (G x)) * wordMat E.word =
            wordMat E.word * wordMat ((core (layers L) x.1 x.2).map (RGate.map E.place))) ∧
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) *
              (blockCSS {b // act x.1 b} (C m)).toStabCode.projector)) ∧
          (∀ t, ∑ i, (#(((wordConsumer (V (t, i)).get).distilled (Fac.depth k)).tower k).C.used : ℝ)
            ≤ facQubits (wordConst (2 * (314 + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (2 * (W + N + 1) + 1) ^ 2))) ∧
          (#(((wordConsumer E.blockWord.get).distilled (Fac.depth k)).tower k).C.used : ℝ) ≤
            facQubits (wordConst (2 * (314 + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (2 * (W + N + 1) + 1) ^ 2)) ∧
        ∃ (ctrl : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (2 * (W + N + 1)) → ℕ → Fin 2)
          (frame : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (2 * (W + N + 1)) → Symp (Fin ((F.spacetimeFamily 0).numBlocks m W) × F.Q m) F2),
          (∀ (t : ℕ) r r', (∀ i : Fin (2 * (W + N + 1)), i.val < t → r i = r' i) →
            ctrl r t = ctrl r' t) ∧
          (∀ e, (IsCausal e → ∃ run :
              AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act e (Fin W → F2),
            (∀ r (t : Fin (2 * (W + N + 1))), (run.steps r t).U = wordMat (G (t, ctrl r t))) ∧
              run.read = fun r y => E.out (y + Symp.x (frame r))) ∧
            ∀ run : AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act e (Fin W → F2),
              (∀ r (t : Fin (2 * (W + N + 1))), (run.steps r t).U = wordMat (G (t, ctrl r t))) →
              run.HasIdealState (E.state []) frame (E.state L)) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S (2 * (W + N + 1))), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (((wordConsumer (facWord V E.blockWord x).get).distilled
              (Fac.depth k)).tower k).C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ {adv : Finset (X ⊕ Σ x, (((wordConsumer (facWord V E.blockWord x).get).distilled
              (Fac.depth k)).tower k).C.L) →
              Strategy (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m)
                act S (2 * (W + N + 1)) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
          ∀ run : ∀ Φ e, AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (fun r => regRealize
                (Consumer.errPlaces (fun x => wordConsumer (facWord V E.blockWord x).get)
                (fun _ => Fac.depth k) k d (facPlace act pt) Φ) (e.val r)) (Fin W → F2),
            (∀ Φ e r (t : Fin (2 * (W + N + 1))),
              ((run Φ e).steps r t).U = wordMat (G (t, ctrl r t))) →
            (∀ Φ e, (run Φ e).read = fun r y => E.out (y + Symp.x (frame r))) →
            ∑ v, |∑ Φ, ∑ e, μ Φ * adv Φ e * (run Φ e).law (E.state []) v -
              ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2| ≤ 2 * ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_word_law F hC S κ c 2 314 one_le_two hα0 hα
    (β := max β 1) (A := 2 * (A + 1)) (hβ.trans (le_max_left _ _)) (by positivity) hε0 hε1 hη hp0
    hp1 (by push_cast; linarith)
  refine ⟨max W₀ 1, fun W N hW hN => ?_⟩
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast (le_max_right W₀ 1).trans hW
  have hD : ((2 * (W + N + 1) : ℕ) : ℝ) ≤ 2 * (A + 1) * (W : ℝ) ^ max β 1 := by
    have h1 : (W : ℝ) ^ β ≤ (W : ℝ) ^ max β 1 :=
      Real.rpow_le_rpow_of_exponent_le hW1 (le_max_left _ _)
    have h2 : (W : ℝ) ≤ (W : ℝ) ^ max β 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hW1 (le_max_right β 1)
    have h3 := mul_le_mul_of_nonneg_left h1 hA
    push_cast
    linarith
  obtain ⟨m, k, hk, hn1, hn2, hspace, h⟩ := hW₀ W (2 * (W + N + 1)) ((le_max_left _ _).trans hW) hD
  have hb : (F.spacetimeFamily 0).numBlocks m W ≤ W :=
    Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg W) (by exact_mod_cast F.hk_pos m))
  let pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin (2 * (W + N + 1)) := fun b =>
    ⟨b.val, by omega⟩
  have hpt : Function.Injective pt := fun b b' h =>
    Fin.ext (show (pt b).val = (pt b').val from congrArg Fin.val h)
  obtain ⟨s⟩ := exists_place F m W
  obtain ⟨E, hc⟩ := exists_controller (C m) (hCk m) s (W + N)
  refine ⟨m, k, hk, hn1, hn2, hspace, pt, E, hpt, fun b => b.isLt.trans_le hb,
    fun τp τb decP decB hτ hdP hdB L hL => ?_⟩
  have hL' : (layers L).length ≤ W + N := by rw [length_layers]; omega
  obtain ⟨G, hG1, hG3, hrun⟩ := hc (layers L) hL'
  rw [reduceOption_layers] at hrun
  have hn : 1 ≤ F.n m := (F.hk_pos m).trans_le (F.hk_le_n m)
  have hlen : ∀ t i, (G t i).length ≤ 314 * F.n m ^ 2 := fun t i =>
    length_le_of (hG1 t i) (F.card_Q m) hn
  have hact : ∀ t, #(univ.filter (actOf s (layers L) t)) ≤ 2 := fun t => card_actOf_le s _ t
  have hP : E.blockWord.length ≤ 314 * F.n m ^ 2 := E.length_blockWord.trans
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (F.card_Q m) 2))
  obtain ⟨V, hV, hs, hsP, h⟩ := h τp τb decP decB hτ hdP hdB (actOf s (layers L)) hact (by omega)
    (fun b => not_actOf s _ (by omega) b) (fun x => G x.1 x.2) (fun x => hlen _ _) pt hpt
    E.blockWord hP
  obtain ⟨ctrl, frame, hc1, hc2⟩ := hrun (Pp := F.Pp m) (τp := τp) (Pb := F.Pb m) (τb := τb)
    decP decB
  exact ⟨actOf s (layers L), fun x => G x.1 x.2, V, hact, fun t ht b => not_actOf_layers s L ht b,
    fun x => hlen _ _, fun x => hG3 _ _, hV, hs, hsP, ctrl, frame, hc1, hc2,
    fun {X} _ _ d hd μ hw adv ha0 ha1 run hr1 hr2 =>
      h d hd hw ha0 ha1 run (fun Φ e r t => ⟨_, hr1 Φ e r t⟩) (E.state []) (E.mem [])
        (E.vecNormSq_state []) _ (fun v => sq_nonneg _) (sum_ket0 L) fun Φ e =>
          cast (congrArg _ (funext (E.law_state L)))
            (((hc2 _).2 _ (hr1 Φ e)).hasIdealLaw (hr2 Φ e))⟩

end Universal

end ConstantOverheadProtocol
