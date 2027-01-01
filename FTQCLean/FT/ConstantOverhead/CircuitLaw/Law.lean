/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.BornLaw
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Timed
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Total

/-!
# Constant overhead with the outcome law of one circuit

`constant_overhead_universal_timed_law` is about the joint law of the factories and the main
computation, which is defined as a product. Here the law is the Born rule in one circuit on all
qubits (`circuitProb`).

## Main statements

* `ConstantOverheadProtocol.mem_codeSpace_of_prodBlk`: the factors of a product code state are code
  states.
* `ConstantOverheadProtocol.constant_overhead_universal_circuit_law` (**Gottesman's Main Theorem**).
  The restrictions are in its docstring.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Main Theorem and Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadTeleport
  ConstantOverheadCircuit ConstantOverheadCSS ConstantOverheadMemory ExtractionSchedule STower
  MagicRealize CDist DistillTower
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Blocks

variable {β Q : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]

/-- If a product of block states is a code state of the block code and not zero, then every factor
is a code state. -/
theorem mem_codeSpace_of_prodBlk {C : CSSCode Q} {χ : β → (Q → F2) → ℂ}
    (h : prodBlk χ ∈ (blockCSS β C).toStabCode.codeSpace) (h0 : prodBlk χ ≠ 0) (b : β) :
    χ b ∈ C.toStabCode.codeSpace := by
  refine StabCode.mem_codeSpace.2 fun P hP => ?_
  obtain ⟨hx, hz, hp⟩ := CSSCode.mem_toStabCode.1 hP
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  let P' : Pauli (β × Q) := ⟨fun c => if c.1 = b then P.x c.2 else 0,
    fun c => if c.1 = b then P.z c.2 else 0, 0⟩
  have hP' : P' ∈ (blockCSS β C).toStabCode := by
    refine CSSCode.mem_toStabCode.2 ⟨mem_blockCSS_X.2 fun c => ?_,
      mem_blockCSS_Z.2 fun c => ?_, rfl⟩
    · by_cases hc : c = b
      · simpa [P', hc] using hx
      · simp only [P', hc, ite_false]
        exact C.C_X.zero_mem
    · by_cases hc : c = b
      · simpa [P', hc] using hz
      · simp only [P', hc, ite_false]
        exact C.C_Z.zero_mem
  funext t
  have h1 := congrFun (StabCode.mem_codeSpace.1 h P' hP') fun c => if c.1 = b then t c.2 else y c
  have h2 : ∏ c ∈ univ.erase b, χ c (fun q => y (c, q)) ≠ 0 := fun h3 => hy (by
    rw [prodBlk, ← mul_prod_erase univ _ (mem_univ b), h3, mul_zero]
    rfl)
  have h3 : ∀ f : β × Q → F2, (∀ c, c.1 ≠ b → f c = y c) → prodBlk χ f =
      χ b (fun q => f (b, q)) * ∏ c ∈ univ.erase b, χ c fun q => y (c, q) := fun f hf => by
    rw [prodBlk, ← mul_prod_erase univ _ (mem_univ b)]
    exact congrArg _ (prod_congr rfl fun c hc => congrArg _ (funext fun q =>
      hf (c, q) (ne_of_mem_erase hc)))
  rw [toMatrix_mulVec_apply, h3 _ fun c hc => by simp [P', hc],
    h3 _ fun c hc => by simp [hc], ← mul_assoc] at h1
  refine Eq.trans ?_ ((mul_right_cancel₀ h2 h1).trans (congrArg _
    (funext fun q => ite_eq_left rfl)))
  rw [toMatrix_mulVec_apply, hp]
  have h4 : P'.z ⬝ᵥ ((fun c => if c.1 = b then t c.2 else y c) + P'.x) = P.z ⬝ᵥ (t + P.x) := by
    rw [dotProduct, Fintype.sum_prod_type, sum_eq_single b (fun c _ hc => by simp [P', hc])
      (by simp)]
    simp [P', dotProduct]
  rw [h4]
  refine congrArg₂ _ rfl (congrArg _ (funext fun q => ?_))
  simp [P']

end Blocks

variable (F : CSSLDPCFamily)

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for all Clifford + `T` circuits, with the outcome law of
one circuit on all qubits** (Gottesman `1310.2984v3`, Main Theorem, Sections 3–7). The computation,
the factories and the bounds are those of `constant_overhead_universal_timed_law`. The symbols are
explained there.

**The law.** `circuitProb` is the Born probability of a record of all measurements and a value of
the output. The circuit acts on the qubits of all factories: the locations of the factories with
their faults, the extraction rounds and the teleportations act on one state, in any order `w` that
follows the common clock (`IsOrder`). An adversary that sees all faulty locations `Φ` chooses the
Pauli errors, which may depend on all outcomes at earlier times (`JointStrategy`). The error at the
output of a teleportation may depend on all outcomes before the next round. `foldl_ext` proves that
it can act at that time.

* For every `Φ` and every strategy, the sums of `circuitProb` over all records are a probability law
  on the outputs, also if a factory fails. The theorem proves this. It is not a hypothesis.
  `circuitProb` has complex values. A sum is nonnegative in the order of `ℂ`, so it is real and at
  least `0`, and the next bound uses the real parts.
* The mean law of the outputs differs from that of `L` by at most `2 ε` in the sum of the absolute
  differences, so by at most `ε` in total variation distance.

Restrictions, in addition to those on the places of the faults, the classical computation and the
count of the qubits in `constant_overhead_universal_timed_law`:

* No location `d z` is on a block before the round `pt b` in which the block is there. In the
  circuit there is nothing at such a place.
* The check qubits are fresh in every round. They are part of the operator of the round
  (`extractionRound`) and not of the register.
* The known corrections of the outputs of the factories are Pauli operators without faults, and
  they take no time.
* The faults of the gates and measurements of a teleportation are errors at the two halves of the
  ancilla (`RegLoc`).
* The records of the factories that are not used are part of the record. -/
theorem constant_overhead_universal_circuit_law {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m))
    (hCk : ∀ m, F.k m ≤ (C m).toStabCode.numLogical) (S κ c : ℕ)
    {α β A ε η p : ℝ} (hα0 : 0 < α) (hα : α * 4 < 1) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ TInj.waitThreshold / 2)
    (hp : (c + 3554328) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W N : ℕ, W₀ ≤ W → (N + 1 : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k u : ℕ, u = ⌈(κ / F.R + η) * W⌉₊ ∧ F.k m ≤ W ∧
        (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ∃ (pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin (numSteps u W N))
          (E : Encoding (Fin ((F.spacetimeFamily 0).numBlocks m W)) (C m) W),
          (∀ b, (pt b).val = u * (b.val + 1)) ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ L : List (RGate (Fin W)), L.length ≤ N →
        ∃ (act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop)
          (G : ∀ x : Fin (numSteps u W N) × Fin 2, List (RGate (ActReg act (F.Q m) x.1)))
          (V : ∀ x : Fin (numSteps u W N) × Fin 2, List (RGate (Fin 2 × ActReg act (F.Q m) x.1))),
          (∀ t, #(univ.filter (act t)) ≤ 2) ∧ (∀ t < 2 * (u * W), ∀ b, ¬ act t b) ∧
          (∀ x, (G x).length ≤ 314 * F.n m ^ 2) ∧
          (∀ x, liftMat (actE (F.Q m) (act x.1)) (wordMat (G x)) * wordMat E.word =
            wordMat E.word * wordMat ((core (spread u L) x.1 x.2).map (RGate.map E.place))) ∧
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) *
              (blockCSS {b // act x.1 b} (C m)).toStabCode.projector)) ∧
          (∀ x, (wordTower (facWord V E.blockWord x).get k k).Tight ∧
            (wordTower (facWord V E.blockWord x).get k k).Lag (270 ^ k + 3) ∧
            ∀ s, (wordTower (facWord V E.blockWord x).get k k).tm s ≤
              (wordTower (facWord V E.blockWord x).get k k).tE) ∧
          (∀ x, #(wordTower (facWord V E.blockWord x).get k k).X.C.used ≠ 0 →
            (wordTower (facWord V E.blockWord x).get k k).tE + 1 ≤ useStep pt x) ∧
          (∀ σ, 1 ≤ σ → ∀ τ,
            ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
              ∑ x with Runs σ (useStep pt) (fun x =>
                  (wordTower (facWord V E.blockWord x).get k k).tE + 1) τ x,
                (#(wordTower (facWord V E.blockWord x).get k k).X.C.used : ℝ) ≤
              (κ / F.R + η) * W) ∧
        ∃ (ctrl : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (numSteps u W N) → ℕ → Fin 2)
          (frame : Record (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m) act
              (numSteps u W N) → Symp (Fin ((F.spacetimeFamily 0).numBlocks m W) × F.Q m) F2),
          (∀ (t : ℕ) r r', (∀ i : Fin (numSteps u W N), i.val < t → r i = r' i) →
            ctrl r t = ctrl r' t) ∧
          (∀ e, (IsCausal e → ∃ run :
              AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act e (Fin W → F2),
            (∀ r (t : Fin (numSteps u W N)), (run.steps r t).U = wordMat (G (t, ctrl r t))) ∧
              run.read = fun r y => E.out (y + Symp.x (frame r))) ∧
            ∀ run : AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act e (Fin W → F2),
              (∀ r (t : Fin (numSteps u W N)), (run.steps r t).U = wordMat (G (t, ctrl r t))) →
              run.HasIdealState (E.state []) frame (E.state L)) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S (numSteps u W N)), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (wordTower (facWord V E.blockWord x).get k k).X.C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ clk : JointClock (facWord V E.blockWord) k pt,
          -- no fault is on a block before the block is there
          (∀ z b l, d z = .inl (b, l) → (pt b).val ≤ roundOf l) →
          ∀ {w : List (Event (facWord V E.blockWord) k)}, IsOrder clk w →
            (∀ Φ (s : JointStrategy clk d Φ),
              (∀ v, 0 ≤ ∑ y, circuitProb (F.Pp m) τp (F.Pb m) τb decB ctrl
                (fun r y => E.out (y + Symp.x (frame r))) s w y v) ∧
              ∑ v, ∑ y, circuitProb (F.Pp m) τp (F.Pb m) τb decB ctrl
                (fun r y => E.out (y + Symp.x (frame r))) s w y v = 1) ∧
            ∀ {Ξ : Type} [Fintype Ξ]
              {adv : Finset (X ⊕ Σ x, (wordTower (facWord V E.blockWord x).get k k).X.C.L) →
                Ξ → ℝ}, (∀ Φ ξ, 0 ≤ adv Φ ξ) → (∀ Φ, ∑ ξ, adv Φ ξ = 1) →
            ∀ s : ∀ Φ, Ξ → JointStrategy clk d Φ,
              ∑ v, |∑ Φ, ∑ ξ, μ Φ * adv Φ ξ * (∑ y, circuitProb (F.Pp m) τp (F.Pb m) τb decB ctrl
                  (fun r y => E.out (y + Symp.x (frame r))) (s Φ ξ) w y v).re -
                ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2| ≤ 2 * ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_universal_timed_law F hC hCk S κ c hα0 hα hA hε0 hε1 hη hp0
    hp1 hp
  refine ⟨max W₀ 1, fun W N hW hN => ?_⟩
  have hWn : 1 ≤ W := (le_max_right W₀ 1).trans hW
  obtain ⟨m, k, u, hu, hk, hn1, hn2, pt, E, hpt, h⟩ := hW₀ W N ((le_max_left _ _).trans hW) hN
  refine ⟨m, k, u, hu, hk, hn1, hn2, pt, E, hpt, fun τp τb decP decB hτ hdP hdB L hL => ?_⟩
  obtain ⟨act, G, V, h1, h2, h3, h4, h5, h6, h7, h8, ctrl, frame, h9, h10, h11⟩ :=
    h τp τb decP decB hτ hdP hdB L hL
  refine ⟨act, G, V, h1, h2, h3, h4, h5, h6, h7, h8, ctrl, frame, h9, h10,
    fun {X} _ _ d hdc {μ} hμ clk hd {w} hw => ?_⟩
  obtain ⟨h12, h13⟩ := (h11 d hdc hμ).2 clk
  have hb : (F.spacetimeFamily 0).numBlocks m W ≤ W :=
    Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg W) (by exact_mod_cast F.hk_pos m))
  have hact : ∀ t b, act t b → (pt b).val < t + 1 := fun t b hab => by
    have h14 : 2 * (u * W) ≤ t := not_lt.1 fun h => h2 t h b hab
    have h15 : u * (b.val + 1) ≤ u * W := Nat.mul_le_mul_left _ (b.isLt.trans_le hb)
    rw [hpt]
    omega
  have hΨ : E.state [] = prodBlk fun _ => wordState E.blockWord.get :=
    funext E.state_nil_eq_prod
  have hχ : ∀ b : Fin ((F.spacetimeFamily 0).numBlocks m W),
      wordState E.blockWord.get ∈ (C m).toStabCode.codeSpace := by
    refine fun b => mem_codeSpace_of_prodBlk (β := Fin ((F.spacetimeFamily 0).numBlocks m W))
      (χ := fun _ => wordState E.blockWord.get) (hΨ ▸ E.mem []) (fun h => ?_) b
    have h14 := E.vecNormSq_state []
    rw [hΨ, h] at h14
    simp [vecNormSq_eq_sum_norm_sq] at h14
  have hnn : ∀ Φ (s : JointStrategy clk d Φ) v, 0 ≤ ∑ y, circuitProb (F.Pp m) τp (F.Pb m) τb decB
      ctrl (fun r y => E.out (y + Symp.x (frame r))) s w y v := fun Φ s v =>
    sum_nonneg fun y _ => circuitProb_nonneg _ _ _ _ _ _ _ _ _ _ _
  have hone : ∀ Φ (s : JointStrategy clk d Φ), ∑ v, ∑ y, circuitProb (F.Pp m) τp (F.Pb m) τb decB
      ctrl (fun r y => E.out (y + Symp.x (frame r))) s w y v = 1 := fun Φ s =>
    sum_circuitProb_eq_one (F.Pp m) τp (F.Pb m) τb h9 hτ hact decB _ s hw.isCausalOrder
  refine ⟨fun Φ s => ⟨hnn Φ s, hone Φ s⟩, fun {Ξ} _ {adv} ha0 ha1 s => h13 ha0 ha1 s
    (fun Φ ξ v => (Complex.le_def.1 (hnn Φ (s Φ ξ) v)).1) (fun Φ ξ => ?_) fun Φ ξ hΦ => ?_⟩
  · rw [← Complex.re_sum, hone, Complex.one_re]
  · obtain ⟨P, hP⟩ := h12 Φ hΦ (s Φ ξ)
    obtain ⟨B, J, hJ1, hJ2, hJ3⟩ := id hP
    convert hP using 1
    funext v
    rw [sum_circuitProb (F.Pp m) τp (F.Pb m) τb (hC m) hτ hact hd (s Φ ξ) B hΦ
      (fun x => (h5 x).imp fun _ h => h.2) hχ J hJ1 hJ2 hw.isCausalOrder v, Complex.ofReal_re, hJ3,
      hΨ]
    rfl

end ConstantOverheadProtocol
