/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCompile
import FTQCLean.FT.ConstantOverheadWord

/-!
# Constant overhead for all Clifford + `T` circuits

## Main statements

* `ConstantOverheadProtocol.exists_controller`: every circuit of Hadamard, `T`, `T†` and
  controlled-NOT gates runs on encoded qubits by teleported gates. One controller, which knows only
  the measurement outcomes, chooses the gates for every noise.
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
  refine (sqNorm_wordMat L _).trans ?_
  rw [sqNorm, sum_eq_single 0 (fun y _ h => by
    rw [Pi.single_eq_of_ne h, norm_zero, zero_pow two_ne_zero]) fun h => (h (mem_univ _)).elim,
    Pi.single_eq_same, norm_one, one_pow]

/-- **A logical circuit of Clifford and `T` gates runs on encoded qubits** with one controller for
all noises: the gate of the step `t` is `G t (ctrl r t)`, where `ctrl` depends only on the outcomes
before the step, and the readout `read` depends only on the outcomes. -/
theorem exists_controller (C : CSSCode Q) {k n : ℕ} (hk : k ≤ C.toStabCode.numLogical)
    (s : Fin n ↪ β × Fin k) (N : ℕ) :
    ∃ Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace, sqNorm Ψ₀ = 1 ∧
      ∀ L : List (RGate (Fin n)), L.length ≤ N → ∀ [∀ t, DecidablePred (actOf s L t)],
        ∃ G : ∀ t, Fin 2 → List (RGate ({b // actOf s L t b} × Q)),
          (∀ t i, (G t i).length ≤ 4 * (78 * Fintype.card Q ^ 2) + 2) ∧
          ∀ {Cp Cb Op Ob : Type} [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb]
            [Fintype Op] [Fintype Ob] {S : ℕ} {Pp : DistProblem Cp Op Q} {τp : Cp → Q → Fin S}
            {Pb : DistProblem Cb Ob Q} {τb : Cb → Q → Fin S}
            (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T)),
            ∃ (ctrl : Record β Q Cp Cb (actOf s L) (2 * (N + 1)) → ℕ → Fin 2)
              (read : Record β Q Cp Cb (actOf s L) (2 * (N + 1)) → (β × Q → F2) → Fin n → F2),
              (∀ (t : ℕ) r r', (∀ i : Fin (2 * (N + 1)), i.val < t → r i = r' i) →
                ctrl r t = ctrl r' t) ∧
              ∀ e : RegLoc β Q Cp Cb S (2 * (N + 1)) → Pauli2,
                (∃ run : AdaptiveRun Pp τp Pb τb C decP decB (actOf s L) e (Fin n → F2),
                  (∀ r (t : Fin (2 * (N + 1))), (run.steps r t).U = wordMat (G t (ctrl r t))) ∧
                  run.read = read) ∧
                ∀ run : AdaptiveRun Pp τp Pb τb C decP decB (actOf s L) e (Fin n → F2),
                  (∀ r (t : Fin (2 * (N + 1))), (run.steps r t).U = wordMat (G t (ctrl r t))) →
                  run.read = read →
                  run.HasIdealLaw Ψ₀ fun v => ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2 := by
  obtain ⟨V₀, l, g, hV₀, hE⟩ := exists_isEncoder C hk
  refine ⟨_, hE.encAll_ket0_mem, sqNorm_ket0, fun L hL _ => ?_⟩
  obtain ⟨G, hG1, hG2, R, hU, hW', ht⟩ := hE.exists_compiled s L
  refine ⟨G, fun t i => (hG1 t i).trans (by omega), fun {Cp Cb Op Ob} _ _ _ _ _ _ {S Pp τp Pb τb}
    decP decB => ?_⟩
  obtain ⟨ctrl, read, hc, h⟩ := R.exists_controller (τp := τp) (τb := τb) (S := S) (N := N + 1) rfl
    (C := C) (fun j => by rw [hU]; exact hG2 _ _) (fun j i => by rw [hW']; exact hG2 _ _) decP decB
    (fun y (a : Fin n) => g (s a).2 ⬝ᵥ fun q => y ((s a).1, q))
    (fun y c hc => funext fun a => by
      have h1 := LinearCode.mem_dual.1 (hE.dual (s a).2) _ (mem_blockCSS_X.1 hc (s a).1)
      have h2 : (fun q => (y + c) ((s a).1, q)) =
        (fun q => y ((s a).1, q)) + fun q => c ((s a).1, q) := rfl
      rw [h2, dotProduct_add, dotProduct_comm (g _) fun q => c _, h1, add_zero])
    (wordMat (encAll (V₀.flatMap ofGate)) *ᵥ Pi.single 0 1)
  have hev : ∀ j, 2 * j % 2 = 0 := fun j => by omega
  have hodd : ∀ j, ¬ (2 * j + 1) % 2 = 0 := fun j => by omega
  have hhalf : ∀ j, (2 * j + 1) / 2 = j := fun j => by omega
  refine ⟨fun r t => if t % 2 = 0 then 0 else ctrl r (t / 2), read, fun t r r' hr => ?_,
    fun e => ⟨?_, fun run hr1 hr2 => ?_⟩⟩
  · beta_reduce
    split_ifs with h0
    · rfl
    · exact hc _ r r' fun i hi => hr i (by omega)
  · obtain ⟨run, hr1, hr2⟩ := (h e).1
    refine ⟨run, fun r t => ?_, hr2⟩
    obtain ⟨t, ht⟩ := t
    obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
    · simp only [hev, ite_true]
      exact (hr1 r j).1.trans (hU j)
    · simp only [hodd, ite_false, hhalf]
      exact (hr1 r j).2.trans (hW' j _)
  · refine cast (congrArg _ (funext fun v => ?_)) ((h e).2 run (fun r j hj => ⟨?_, ?_⟩) hr2)
    · rw [ht (N + 1) (by omega), hE.sum_law, wordMat_map]
      exact sum_liftMat_ket0 (site s l hE.inj) _ v
    · have h1 := hr1 r ⟨2 * j, by omega⟩
      simp only [hev, ite_true] at h1
      exact h1.trans (hU j).symm
    · have h1 := hr1 r ⟨2 * j + 1, by omega⟩
      simp only [hodd, ite_false, hhalf] at h1
      exact h1.trans (hW' j _).symm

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

* the blocks, their checks and the factories of the ancillas, two steps at a time, need at most
  `(κ / R + η) W` qubits (with the meaning of `κ` in `physQubits`);
* if the noise at all listed locations is local stochastic with a rate `p` below a constant, and an
  adversary that sees the faults chooses the Pauli errors, then the law of the `W` outcomes, summed
  over all measurement records and averaged over the noise, differs from that of `L` by at most
  `2 ε` in the sum of the absolute values: by at most `ε` in total variation distance.

The computation has `2 (N + 1)` steps. The gates of `L` act one after the other, each in two steps:
the encoded gate, and one of two possible corrections. The last two steps have no gate. `G (t, i)`
are the possible gates of the step `t`, and `V (t, i)` the words that prepare their ancillas in the
factories (as in `constant_overhead_word_output`).

There is one controller for all noises: the gate of the step `t` is `G (t, ctrl r t)`, and
`ctrl r t` depends only on the outcomes in the record `r` before the step. The result is
`read r (recDecode r y)`, a function of the record and of the outcomes `y` of the final measurement
(`AdaptiveRun.law`). For every noise there are computations `run` with this controller, and the
bound holds for all of them.

Restrictions:

* The computation starts in the encoded state `Ψ₀` of `|0…0⟩`. Its preparation is not part of the
  theorem.
* The waits that the factories need are not listed as locations, so they have no faults.
* The faults of a factory do not depend on its measurement outcomes.
* The classical computation has no faults and takes no time. -/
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
              (ancTarget ε (2 * (2 * (N + 1) + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∃ Ψ₀ ∈ (blockCSS (Fin ((F.spacetimeFamily 0).numBlocks m W)) (C m)).toStabCode.codeSpace,
          sqNorm Ψ₀ = 1 ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ L : List (RGate (Fin W)), L.length ≤ N →
        ∃ (act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop)
          (G : ∀ x : Fin (2 * (N + 1)) × Fin 2, List (RGate (ActReg act (F.Q m) x.1)))
          (V : ∀ x : Fin (2 * (N + 1)) × Fin 2, List (RGate (Fin 2 × ActReg act (F.Q m) x.1))),
          (∀ t, #(univ.filter (act t)) ≤ 2) ∧ (∀ x, (G x).length ≤ 314 * F.n m ^ 2) ∧
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) *
              (blockCSS {b // act x.1 b} (C m)).toStabCode.projector)) ∧
          (∀ t, ∑ i, (#(((wordConsumer (V (t, i)).get).distilled (Fac.depth k)).tower k).C.used : ℝ)
            ≤ facQubits (wordConst (2 * (314 + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (2 * (N + 1) + 1) ^ 2))) ∧
        ∃ (ctrl : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (2 * (N + 1)) → ℕ → Fin 2)
          (read : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (2 * (N + 1)) → (Fin ((F.spacetimeFamily 0).numBlocks m W) × F.Q m → F2) →
                Fin W → F2),
          (∀ (t : ℕ) r r', (∀ i : Fin (2 * (N + 1)), i.val < t → r i = r' i) →
            ctrl r t = ctrl r' t) ∧
          (∀ e, ∃ run : AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act e (Fin W → F2),
            (∀ r (t : Fin (2 * (N + 1))), (run.steps r t).U = wordMat (G (t, ctrl r t))) ∧
              run.read = read) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S (2 * (N + 1))), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (((wordConsumer (V x).get).distilled
              (Fac.depth k)).tower k).C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ {adv : Finset (X ⊕ Σ x, (((wordConsumer (V x).get).distilled
              (Fac.depth k)).tower k).C.L) →
              (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
                (F.Cb m) S (2 * (N + 1)) → Pauli2) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
          ∀ run : ∀ Φ e, AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (regRealize (Consumer.errPlaces (fun x => wordConsumer (V x).get)
                (fun _ => Fac.depth k) k d (ancPlaceC act) Φ) e) (Fin W → F2),
            (∀ Φ e r (t : Fin (2 * (N + 1))),
              ((run Φ e).steps r t).U = wordMat (G (t, ctrl r t))) →
            (∀ Φ e, (run Φ e).read = read) →
            ∑ v, |∑ Φ, ∑ e, μ Φ * adv Φ e * (run Φ e).law Ψ₀ v -
              ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2| ≤ 2 * ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_word_law F hC S κ c 2 314 one_le_two hα0 hα hβ
    (A := 2 * A) (by positivity) hε0 hε1 hη hp0 hp1 (by push_cast; linarith)
  refine ⟨W₀, fun W N hW hN => ?_⟩
  obtain ⟨m, k, hk, hn1, hn2, hspace, h⟩ := hW₀ W (2 * (N + 1)) hW (by push_cast; linarith)
  obtain ⟨s⟩ := exists_place F m W
  obtain ⟨Ψ₀, hΨ, hΨ1, hc⟩ := exists_controller (C m) (hCk m) s N
  refine ⟨m, k, hk, hn1, hn2, hspace, Ψ₀, hΨ, hΨ1, fun τp τb decP decB hτ hdP hdB L hL => ?_⟩
  obtain ⟨G, hG1, hrun⟩ := hc L hL
  have hn : 1 ≤ F.n m := (F.hk_pos m).trans_le (F.hk_le_n m)
  have hlen : ∀ t i, (G t i).length ≤ 314 * F.n m ^ 2 := fun t i =>
    length_le_of (hG1 t i) (F.card_Q m) hn
  have hact : ∀ t, #(univ.filter (actOf s L t)) ≤ 2 := fun t => card_actOf_le s L t
  obtain ⟨V, hV, hs, h⟩ := h τp τb decP decB hτ hdP hdB (actOf s L) hact (by omega)
    (fun b => not_actOf s L (by omega) b) (fun x => G x.1 x.2) fun x => hlen _ _
  obtain ⟨ctrl, read, hc1, hc2⟩ := hrun (Pp := F.Pp m) (τp := τp) (Pb := F.Pb m) (τb := τb)
    decP decB
  exact ⟨actOf s L, fun x => G x.1 x.2, V, hact, fun x => hlen _ _, hV, hs, ctrl, read, hc1,
    fun e => (hc2 e).1, fun {X} _ _ d hd μ hw adv ha0 ha1 run hr1 hr2 =>
      h d hd hw ha0 ha1 run (fun Φ e r t => ⟨_, hr1 Φ e r t⟩) Ψ₀ hΨ hΨ1 _ (fun v => sq_nonneg _)
        (sum_ket0 L) fun Φ e => (hc2 _).2 _ (hr1 Φ e) (hr2 Φ e)⟩

end Universal

end ConstantOverheadProtocol
