/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Adaptive
import FTQCLean.FT.ConstantOverhead.Protocol.Clifford
import FTQCLean.FT.Tower.Magic.WordMap
import FTQCLean.FT.Tower.Magic.WordSize

/-!
# Constant overhead for Clifford + `T` circuits, with circuits for the factories

`FTQCLean.FT.ConstantOverhead.Protocol.Clifford` has the theorem for Clifford gates. Here the gates
are words of Hadamard, `T`, `T†` and controlled-NOT gates, which are universal. The magic states are
distilled inside the factories. In every step there are `a` possible gates, and the gate that is
used may depend on earlier outcomes. The first state of every block also comes from a factory.

## Main statements

* `ConstantOverheadProtocol.word_size_le`: the size of a factory in the form
  `ConstantOverheadTeleport.facQubits`.
* `ConstantOverheadProtocol.constant_overhead_word_output` (**constant overhead for Clifford + `T`
  circuits**).
* `ConstantOverheadProtocol.constant_overhead_word_law`: the outcome law of a circuit whose gates
  depend on outcomes, within total variation distance `ε` of the ideal one.

The restrictions are listed at the theorem.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Main Theorem and Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadTeleport
  ConstantOverheadCircuit ConstantOverheadCSS ConstantOverheadMemory ExtractionSchedule STower
  MagicRealize CDist DistillTower

open CSSTower (towerThreshold)

namespace ConstantOverheadProtocol

/-- The constant in the size of the factories of a step, for circuits of at most `N n ^ 2` gates and
qubits, summed over the possible gates of the step. -/
noncomputable def wordConst (N : ℕ) : ℝ :=
  48 * N * (4 * (Real.log N / Real.log 2 + 2) / Real.log 2) ^ (13 : ℝ)

theorem wordConst_nonneg {N : ℕ} (hN : 1 ≤ N) : 0 ≤ wordConst N := by
  have h1 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold wordConst
  positivity

/-- The size of a factory in the form of `facQubits`. -/
theorem word_size_le {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) {ε₀ : ℝ} (h0 : 0 < ε₀)
    (h1 : ε₀ ≤ 1 / 2) :
    2 * (24 * (N * n ^ 2 : ℕ) * (4 * Real.logb 2 ((N * n ^ 2 : ℕ) / ε₀)) ^ 13) ≤
      facQubits (wordConst N) 2 13 n ε₀ := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy : Real.log 2 ≤ Real.log (n / ε₀) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ h0).2 (by linarith))
  have hy0 : 0 < Real.log (n / ε₀) := l2.trans_le hy
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hNr
  have hln : 0 ≤ Real.log n := Real.log_nonneg hnr
  have hle : 0 ≤ -Real.log ε₀ := neg_nonneg.2 (Real.log_nonpos h0.le (by linarith))
  have e1 : Real.log (n / ε₀) = Real.log n - Real.log ε₀ :=
    Real.log_div (by positivity) h0.ne'
  have e2 : Real.log ((N * n ^ 2 : ℕ) / ε₀) = Real.log N + 2 * Real.log n - Real.log ε₀ := by
    rw [Real.log_div (by positivity) h0.ne']
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have h2 : Real.log ((N * n ^ 2 : ℕ) / ε₀) ≤
      (Real.log N / Real.log 2 + 2) * Real.log (n / ε₀) := by
    have h3 : Real.log N ≤ Real.log N / Real.log 2 * Real.log (n / ε₀) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ l2]
      exact mul_le_mul_of_nonneg_left hy hlN
    rw [e2, add_mul]
    linarith
  have h4 : 0 ≤ Real.log ((N * n ^ 2 : ℕ) / ε₀) := by rw [e2]; linarith
  have h5 : 4 * Real.logb 2 ((N * n ^ 2 : ℕ) / ε₀) ≤
      4 * (Real.log N / Real.log 2 + 2) / Real.log 2 * Real.log (n / ε₀) := by
    rw [Real.logb, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right l2]
    linarith
  have h6 : 0 ≤ 4 * Real.logb 2 ((N * n ^ 2 : ℕ) / ε₀) := by
    rw [Real.logb]
    positivity
  have h7 := pow_le_pow_left₀ h6 h5 13
  rw [mul_pow _ (Real.log (n / ε₀))] at h7
  unfold facQubits wordConst
  rw [show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ 2 from Real.rpow_two _,
    show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  calc _ = 48 * N * (n : ℝ) ^ 2 * (4 * Real.logb 2 ((N * n ^ 2 : ℕ) / ε₀)) ^ 13 := by
        push_cast; ring
    _ ≤ 48 * N * (n : ℝ) ^ 2 * ((4 * (Real.log N / Real.log 2 + 2) / Real.log 2) ^ 13 *
        Real.log (n / ε₀) ^ 13) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

section Word

variable {β Q Cp Cb : Type} {S D a : ℕ}

/-- The place of a qubit of an ancilla for one of the `a` possible gates of a step: that of the
ancilla which is used. -/
def ancPlaceC (act : ℕ → β → Prop) :
    (Σ x : Fin D × Fin a, Fin 2 × ActReg act Q x.1) → RegLoc β Q Cp Cb S D :=
  fun j => ancPlace act ⟨j.1.1, j.2⟩

theorem card_ancPlaceC_le [Fintype β] [Fintype Q] [DecidableEq β] [DecidableEq Q] [DecidableEq Cp]
    [DecidableEq Cb] (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (r : RegLoc β Q Cp Cb S D) : #{j | ancPlaceC (a := a) act j = r} ≤ a := by
  refine (card_le_card_of_injOn (fun j => j.1.2) (fun _ _ => mem_univ _)
    fun x hx y hy h => ?_).trans (card_fin a).le
  have h1 := ancPlace_injective act ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  obtain ⟨⟨t, i⟩, x⟩ := x
  obtain ⟨⟨t', i'⟩, y⟩ := y
  obtain rfl : i = i' := h
  cases h1
  rfl

/-! ### The factories: one for each possible gate, and one for the first state of each block -/

/-- The outputs of a factory: the ancilla of a possible gate of a step, or the first state of a
block. -/
def FacReg (act : ℕ → β → Prop) (Q : Type) (D a : ℕ) : (Fin D × Fin a) ⊕ β → Type
  | .inl x => Fin 2 × ActReg act Q x.1
  | .inr _ => Q

instance [Fintype β] [Fintype Q] (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] :
    ∀ x, Fintype (FacReg act Q D a x)
  | .inl x => inferInstanceAs (Fintype (Fin 2 × ActReg act Q x.1))
  | .inr _ => inferInstanceAs (Fintype Q)

instance [DecidableEq β] [DecidableEq Q] (act : ℕ → β → Prop) :
    ∀ x, DecidableEq (FacReg act Q D a x)
  | .inl x => inferInstanceAs (DecidableEq (Fin 2 × ActReg act Q x.1))
  | .inr _ => inferInstanceAs (DecidableEq Q)

/-- The words of the factories: `V` for the gates, and `P` for the first state of every block. -/
def facWord {act : ℕ → β → Prop} (V : ∀ x : Fin D × Fin a, List (RGate (Fin 2 × ActReg act Q x.1)))
    (P : List (RGate Q)) : ∀ x, List (RGate (FacReg act Q D a x))
  | .inl x => V x
  | .inr _ => P

/-- The place of an output of a factory. The first state of the block `b` is delivered at the start
of the round `pt b`: an error sits on the data qubits of the block before the first gates of the
round. -/
def facPlace (act : ℕ → β → Prop) (pt : β → Fin D) :
    (Σ x, FacReg act Q D a x) → RegLoc β Q Cp Cb S D
  | ⟨.inl x, j⟩ => ancPlaceC act ⟨x, j⟩
  | ⟨.inr b, q⟩ => .inl (b, .inl (q, 0, pt b))

theorem card_facPlace_le [Fintype β] [Fintype Q] [DecidableEq β] [DecidableEq Q] [DecidableEq Cp]
    [DecidableEq Cb] (ha : 1 ≤ a) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (pt : β → Fin D) (r : RegLoc β Q Cp Cb S D) :
    #{j | facPlace (a := a) act pt j = r} ≤ a := by
  classical
  rcases r with r | r
  · refine le_trans (card_le_one.2 fun x hx y hy => ?_) ha
    have h := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    have hx := (mem_filter.1 hx).2
    have hy := (mem_filter.1 hy).2
    obtain ⟨x | b, q⟩ := x
    · simp only [facPlace, ancPlaceC, ancPlace] at hx
      split_ifs at hx
    · obtain ⟨y | b', q'⟩ := y
      · simp only [facPlace, ancPlaceC, ancPlace] at hy
        split_ifs at hy
      · have h1 := Prod.ext_iff.1 (Sum.inl_injective h)
        obtain rfl : b = b' := h1.1
        have h2 := (Prod.ext_iff.1 (Sum.inl_injective h1.2)).1
        exact congrArg _ h2
  · let f : (Σ x : Fin D × Fin a, Fin 2 × ActReg act Q x.1) → Σ x, FacReg act Q D a x :=
      fun j => ⟨.inl j.1, j.2⟩
    refine (card_le_card (t := (univ.filter fun j => ancPlaceC (Cp := Cp) (Cb := Cb) (S := S)
        (a := a) act j = .inr r).image f)
      fun x hx => ?_).trans (card_image_le.trans (card_ancPlaceC_le act _))
    have hx := (mem_filter.1 hx).2
    obtain ⟨x | b, q⟩ := x
    · exact mem_image.2 ⟨⟨x, q⟩, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
    · cases hx

variable (F : CSSLDPCFamily)

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for Clifford + `T` circuits, with factories that are
circuits** (Gottesman `1310.2984v3`, Main Theorem, Sections 3–7). It is
`constant_overhead_clifford_output` for a universal set of gates, and the gate of a step may be
chosen from earlier outcomes.

For step `t` there are `a` possible gates `G (t, i)`, words of Hadamard, `T`, `T†` and
controlled-NOT gates on the active blocks, of length at most `K n ^ 2`. For each there is a factory
of the ancilla `vecState (U Π)`, `U` the matrix of the word and `Π` the projector on a stabilizer
code `Sg t`. It is the Steane tower with `k` levels over the word `V (t, i)`, whose magic states are
distilled inside it in `k` rounds from raw ones (`CDist.word_out`). The factories of two steps, for
all `a` gates, fit in the space bound.

The first state of the block `b` is the output of a factory of the same kind, over the word `P`. It
is delivered at the start of the round `pt b` (`facPlace`), and at most one is delivered in a round.
Before this round the block does not exist. The model lists its locations all the same, and
bounds the failures for every noise on them. So it covers the noise that has no faults there.

All listed locations are faulty under one local stochastic law of rate `p`: those of the factories
and the others `X`. An adversary that sees all faults chooses the Pauli errors at the places
`DistillTower.Consumer.errPlaces` that can have one (all places, if a factory fails). That the
errors of the factories sit there is `CDist.word_out`. The place of an output of a factory is the
same for all `a` gates of its step, so a fault in a factory that is not used counts too. The map `d`
charges a location outside the factories to the place of the register where its fault acts, at most
`c` to one place.

`CircuitExactOutput` is a statement for every sequence of gates that preserve the code space, on
every branch. So it covers gates that depend on earlier outcomes, such as the correction after a
teleported `T`: that is a Clifford gate, and the possible gates of the next step are the words with
the correction and without it.

Restrictions:

* The waits that the towers need are not listed as locations, so they have no faults
  (`constant_overhead_waits_output` has them). The waits of the outputs before their use can be put
  in `X`.
* The time that a factory needs is not compared with the length of a step of the computation. The
  bound on the space is for the factories of two steps.
* The faults of a factory do not depend on its measurement outcomes.
* The classical computation has no faults and takes no time.
* The active blocks of a step do not depend on the outcomes.
* The theorem does not sum over the branches. `constant_overhead_word_law` does, and gives the
  outcome law of the whole circuit. -/
theorem constant_overhead_word_output {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m)) (S κ c a K : ℕ) (ha : 1 ≤ a)
    {α β A ε η p : ℝ} (hα0 : 0 < α) (hα : α * 2 < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ towerThreshold / 2)
    (hp : (c + a * 1644) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits (wordConst (a * (K + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) → 0 < D → (∀ b, ¬ act (D - 1) b) →
        ∀ (Sg : ∀ t : Fin D, StabCode (ActReg act (F.Q m) t))
          (G : ∀ x : Fin D × Fin a, List (RGate (ActReg act (F.Q m) x.1))),
          (∀ x, (G x).length ≤ K * F.n m ^ 2) →
        ∀ pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin D, Function.Injective pt →
        ∀ P : List (RGate (F.Q m)), P.length ≤ K * F.n m ^ 2 →
        ∃ V : ∀ x : Fin D × Fin a, List (RGate (Fin 2 × ActReg act (F.Q m) x.1)),
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) * (Sg x.1).projector)) ∧
          (∀ t, ∑ i, (#(((wordConsumer (V (t, i)).get).distilled (Fac.depth k)).tower k).C.used : ℝ)
            ≤ facQubits (wordConst (a * (K + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2))) ∧
          (#(((wordConsumer P.get).distilled (Fac.depth k)).tower k).C.used : ℝ) ≤
            facQubits (wordConst (a * (K + 956))) 2 13 (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S D), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (((wordConsumer (facWord V P x).get).distilled
              (Fac.depth k)).tower k).C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ {adv : Finset (X ⊕ Σ x, (((wordConsumer (facWord V P x).get).distilled
              (Fac.depth k)).tower k).C.L) →
              (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
                (F.Cb m) S D → Pauli2) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
            ∑ Φ, ∑ e, (if ¬ CircuitExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (regRealize (Consumer.errPlaces (fun x => wordConsumer (facWord V P x).get)
                (fun _ => Fac.depth k) k d (facPlace act pt) Φ) e)
              then μ Φ * adv Φ e else 0) ≤ ε := by
  set N : ℕ := a * (K + 956) with hNd
  have hN : 1 ≤ N := Nat.mul_pos ha (by omega)
  obtain ⟨W₀, hW₀⟩ := constant_overhead_circuit_output F hC S κ
    (Cf := wordConst N) (b := 2) (a := 13) hα0 (by linarith) hβ hA (wordConst_nonneg hN)
    (by norm_num) hα (by norm_num) hε0 hε1 hη (by positivity) hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  have hn : 1 ≤ F.n m := (F.hk_pos m).trans_le (F.hk_le_n m)
  set ε₀ := ancTarget ε (2 * (D + 1) ^ 2) with hε₀
  have hD0 : (0 : ℝ) ≤ (2 * (D + 1) ^ 2 : ℕ) := Nat.cast_nonneg _
  have hε₀0 : 0 < ε₀ := by rw [hε₀, ancTarget]; positivity
  have hε₀1 : ε₀ ≤ 1 / 2 := by
    rw [hε₀, ancTarget, div_le_iff₀ (by positivity)]
    linarith
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := one_pos.trans_le har
  have hM1 : 1 ≤ (K + 956) * F.n m ^ 2 := Nat.mul_pos (by omega) (pow_pos hn 2)
  obtain ⟨k, hk'⟩ := exists_level hM1 (div_pos hε₀0 ha0)
    ((div_le_self hε₀0.le har).trans hε₀1)
  refine ⟨m, k, hk, hn1, hn2, hspace,
    fun τp τb decP decB hτ hdP hdB act hact hDpos hlast Sg G hG pt hpt P hP => ?_⟩
  have hcard : ∀ t, Fintype.card (ActReg act (F.Q m) t) ≤ 2 * F.n m := fun t => by
    rw [Fintype.card_prod, Fintype.card_subtype]
    exact Nat.mul_le_mul (hact t) (F.card_Q m)
  choose V z hz hl hV using fun x => exists_word_ancilla (Sg x.1) (G x)
  have hL : ∀ x, (V x).length + Fintype.card (Fin 2 × ActReg act (F.Q m) x.1) ≤
      (K + 956) * F.n m ^ 2 := fun x => by
    have h1 := hcard x.1
    have h2 := Nat.pow_le_pow_left h1 2
    have h3 : F.n m ≤ F.n m ^ 2 := Nat.le_self_pow (by norm_num) _
    have h4 := hl x
    have h5 := hG x
    rw [Fintype.card_prod, Fintype.card_fin]
    rw [mul_pow] at h2
    nlinarith
  have hLP : P.length + Fintype.card (F.Q m) ≤ (K + 956) * F.n m ^ 2 := by
    have h1 := F.card_Q m
    have h3 : F.n m ≤ F.n m ^ 2 := Nat.le_self_pow (by norm_num) _
    nlinarith
  refine ⟨V, fun x => ⟨z x, hz x, (foldl_finRange_get (V x) _).trans (hV x)⟩, fun t => ?_, ?_, ?_⟩
  · refine (sum_le_card_nsmul _ _ (2 * (24 * ((K + 956) * F.n m ^ 2 : ℕ) *
      (4 * Real.logb 2 (((K + 956) * F.n m ^ 2 : ℕ) / (ε₀ / a))) ^ 13)) fun i _ => ?_).trans ?_
    · have h1 : (#(((wordConsumer (V (t, i)).get).distilled (Fac.depth k)).tower k).C.used : ℝ) ≤
          2 * Fintype.card (((wordConsumer (V (t, i)).get).distilled
            (Fac.depth k)).tower k).C.L := by exact_mod_cast Circuit.card_used_le _
      exact h1.trans (mul_le_mul_of_nonneg_left (hk' (V (t, i)).get (hL (t, i))).2 (by norm_num))
    · refine le_trans (le_of_eq ?_) (word_size_le hN hn hε₀0 hε₀1)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul, div_div_eq_mul_div, hNd]
      push_cast
      ring_nf
  · have h1 : (#(((wordConsumer P.get).distilled (Fac.depth k)).tower k).C.used : ℝ) ≤
        2 * Fintype.card (((wordConsumer P.get).distilled (Fac.depth k)).tower k).C.L := by
      exact_mod_cast Circuit.card_used_le _
    refine (h1.trans (mul_le_mul_of_nonneg_left (hk' P.get hLP).2 (by norm_num))).trans
      (le_trans ?_ (word_size_le hN hn hε₀0 hε₀1))
    have h2 : 2 * (24 * ((K + 956) * F.n m ^ 2 : ℕ) *
        (4 * Real.logb 2 (((K + 956) * F.n m ^ 2 : ℕ) / (ε₀ / a))) ^ 13) * a =
        2 * (24 * (N * F.n m ^ 2 : ℕ) * (4 * Real.logb 2 ((N * F.n m ^ 2 : ℕ) / ε₀)) ^ 13) := by
      rw [div_div_eq_mul_div, hNd]
      push_cast
      ring_nf
    rw [← h2]
    refine le_mul_of_one_le_right ?_ har
    have h3 : (1 : ℝ) ≤ ((K + 956) * F.n m ^ 2 : ℕ) := by exact_mod_cast hM1
    have h4 : 0 ≤ Real.logb 2 (((K + 956) * F.n m ^ 2 : ℕ) / (ε₀ / a)) :=
      Real.logb_nonneg (by norm_num) ((one_le_div (div_pos hε₀0 ha0)).2
        (((div_le_self hε₀0.le har).trans (hε₀1.trans (by norm_num))).trans h3))
    positivity
  · intro X _ _ d hd μ hw adv ha0' ha1
    obtain ⟨adv', h0, h1, h2⟩ := exists_adversary
      (Consumer.errPlaces (fun x => wordConsumer (facWord V P x).get) (fun _ => Fac.depth k) k d
        (facPlace act pt)) hw.nonneg ha0' ha1
    rw [h2 fun ω e => ¬ CircuitExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
      (regRealize ω e)]
    have hNear := Consumer.isNearLS_errPlaces (fun x => wordConsumer (facWord V P x).get)
      (fun _ => Fac.depth k) k hw hp0 hp1 d hd (card_facPlace_le ha act pt)
    refine h τp τb decP decB hτ hdP hdB act hact hDpos hlast hNear ?_ h0 h1
    have hfac : ∀ x, (wordConsumer (facWord V P x).get).failWeight (Fac.depth k) k p ≤ ε₀ / a
      | .inl x => (hk' (V x).get (hL x)).1 p hp0 hp1
      | .inr _ => (hk' P.get hLP).1 p hp0 hp1
    refine (sum_le_card_nsmul _ _ (ε₀ / a) fun x _ => hfac x).trans ?_
    have hcD : (Fintype.card (Fin ((F.spacetimeFamily 0).numBlocks m W)) : ℝ) ≤ D := by
      exact_mod_cast (Fintype.card_le_of_injective pt hpt).trans (Fintype.card_fin D).le
    have h5 : ε₀ / a ≤ ε₀ := div_le_self hε₀0.le har
    have h6 : 0 ≤ ε₀ / a := (div_pos hε₀0 ha0).le
    rw [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [add_mul, mul_assoc, mul_div_cancel₀ _ ha0.ne', two_mul, add_mul]
    exact add_le_add le_rfl (mul_le_mul hcD h5 h6 (Nat.cast_nonneg D))

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for the outcome law of adaptive Clifford + `T`
circuits** (Gottesman `1310.2984v3`, Main Theorem, Sections 3–7). The setting is that of
`constant_overhead_word_output`, with ancillas for the code of the active blocks. For every fault
path `Φ` and every strategy `e` of the adversary (`Strategy`: the Pauli errors may depend on the
earlier outcomes of the computation) let `run Φ e` be a computation with this noise, whose gate in
step `t` is one of the `a` words `G (t, i)`. The index `i`, and the readout, may depend on the
earlier outcomes. If the ideal computation has the outcome law `l` on every record that the noise
can cause (`AdaptiveRun.HasIdealLaw`), then the outcome law of the noisy computation, summed over
all records and averaged over the noise, differs from `l` by at most `2 ε` in the sum of the
absolute values, that is by at most `ε` in total variation distance.

The restrictions are those of `constant_overhead_word_output`, except the last one. The hypothesis
`HasIdealLaw` says that the gates correct the logical Pauli operators of the Bell outcomes.
Every circuit has such a choice of gates, see `constant_overhead_universal_law`. -/
theorem constant_overhead_word_law {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m)) (S κ c a K : ℕ) (ha : 1 ≤ a)
    {α β A ε η p : ℝ} (hα0 : 0 < α) (hα : α * 2 < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ towerThreshold / 2)
    (hp : (c + a * 1644) * p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m k : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits (wordConst (a * (K + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) → 0 < D → (∀ b, ¬ act (D - 1) b) →
        ∀ (G : ∀ x : Fin D × Fin a, List (RGate (ActReg act (F.Q m) x.1))),
          (∀ x, (G x).length ≤ K * F.n m ^ 2) →
        ∀ pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin D, Function.Injective pt →
        ∀ P : List (RGate (F.Q m)), P.length ≤ K * F.n m ^ 2 →
        ∃ V : ∀ x : Fin D × Fin a, List (RGate (Fin 2 × ActReg act (F.Q m) x.1)),
          (∀ x, ∃ z : ℂ, z ≠ 0 ∧ wordState (V x).get =
            z • vecState (wordMat (G x) *
              (blockCSS {b // act x.1 b} (C m)).toStabCode.projector)) ∧
          (∀ t, ∑ i, (#(((wordConsumer (V (t, i)).get).distilled (Fac.depth k)).tower k).C.used : ℝ)
            ≤ facQubits (wordConst (a * (K + 956))) 2 13 (F.n m)
              (ancTarget ε (2 * (D + 1) ^ 2))) ∧
          (#(((wordConsumer P.get).distilled (Fac.depth k)).tower k).C.used : ℝ) ≤
            facQubits (wordConst (a * (K + 956))) 2 13 (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ∧
          ∀ {X : Type} [Fintype X] [DecidableEq X]
            (d : X → RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
              (F.Cb m) S D), (∀ r, #{x | d x = r} ≤ c) →
          ∀ {μ : Finset (X ⊕ Σ x, (((wordConsumer (facWord V P x).get).distilled
              (Fac.depth k)).tower k).C.L) → ℝ},
            IsLocalStochastic μ (fun _ => p) →
          ∀ {adv : Finset (X ⊕ Σ x, (((wordConsumer (facWord V P x).get).distilled
              (Fac.depth k)).tower k).C.L) →
              Strategy (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m)
                act S D → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
          ∀ {O : Type} [Fintype O] [DecidableEq O]
            (run : ∀ Φ e, AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (fun r => regRealize (Consumer.errPlaces (fun x => wordConsumer (facWord V P x).get)
                (fun _ => Fac.depth k) k d (facPlace act pt) Φ) (e.val r)) O),
            (∀ Φ e r (t : Fin D), ∃ i, ((run Φ e).steps r t).U = wordMat (G (t, i))) →
          ∀ Ψ₀ ∈ (blockCSS (Fin ((F.spacetimeFamily 0).numBlocks m W)) (C m)).toStabCode.codeSpace,
            vecNormSq Ψ₀ = 1 →
          ∀ l : O → ℝ, (∀ v, 0 ≤ l v) → ∑ v, l v = 1 →
            (∀ Φ e, (run Φ e).HasIdealLaw Ψ₀ l) →
            ∑ v, |∑ Φ, ∑ e, μ Φ * adv Φ e * (run Φ e).law Ψ₀ v - l v| ≤ 2 * ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_word_output F hC S κ c a K ha hα0 hα hβ hA hε0 hε1 hη hp0
    hp1 hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, k, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  refine ⟨m, k, hk, hn1, hn2, hspace,
    fun τp τb decP decB hτ hdP hdB act hact hDpos hlast G hG pt hpt P hP => ?_⟩
  obtain ⟨V, hV, hs, hsP, h⟩ := h τp τb decP decB hτ hdP hdB act hact hDpos hlast
    (fun t => (blockCSS {b // act t b} (C m)).toStabCode) G hG pt hpt P hP
  refine ⟨V, hV, hs, hsP, fun {X} _ _ d hd μ hw adv ha0 ha1 O _ _ run hrun Ψ₀ hΨ₀ h1 l hl hl1
    hid => ?_⟩
  exact AdaptiveRun.sum_abs_mean_strategy_le hτ hw.nonneg hw.sum_eq_one
    (fun κ h0 h1 => h d hd hw (adv := κ) h0 h1) ha0 ha1 run (fun Φ e r t => by
      obtain ⟨i, hi⟩ := hrun Φ e r t
      rw [hi]
      exact wordMat_mem _) hΨ₀ h1 hl hl1 hid

end Word

end ConstantOverheadProtocol
