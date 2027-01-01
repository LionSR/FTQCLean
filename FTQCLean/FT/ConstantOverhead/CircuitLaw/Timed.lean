/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Joint
import FTQCLean.FT.ConstantOverhead.Protocol.Waits

/-!
# Constant overhead at every time

A factory runs for longer than one step of the computation. Here the gates have a distance, with
steps without gates between them, so that a factory can run in the time before its outputs are used.
Then the bound on the number of qubits holds at every time.

## Main statements

* `ConstantOverheadProtocol.spread`: a circuit with `u` empty layers before every gate.
* `ConstantOverheadProtocol.Runs`: a factory runs at a time of the clock.
* `ConstantOverheadProtocol.sum_runs_le`: at every time only the factories of one gate and its
  correction run, or that of one block.
* `ConstantOverheadProtocol.constant_overhead_universal_timed_law` (**Gottesman's Main Theorem**).
  The restrictions are in its docstring.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Main Theorem and Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadTeleport
  ConstantOverheadCircuit ConstantOverheadCSS ConstantOverheadMemory ExtractionSchedule STower
  MagicRealize CDist DistillTower

namespace ConstantOverheadProtocol

section Spread

/-- The number of steps of the computation of `N` gates on `W` qubits, with the distance `u`. -/
abbrev numSteps (u W N : ℕ) : ℕ := 2 * (u * W + N * (u + 1) + 1)

/-- The number of steps is polynomial in the number of qubits. -/
theorem numSteps_le {W N u : ℕ} {C₀ A β : ℝ} (hC0 : 0 ≤ C₀) (hA : 0 ≤ A) (hW1 : (1 : ℝ) ≤ W)
    (hu1 : (u : ℝ) ≤ (C₀ + 1) * W) (hN : (N + 1 : ℝ) ≤ A * (W : ℝ) ^ β) :
    (numSteps u W N : ℝ) ≤ 2 * ((C₀ + 1) + A * (C₀ + 2)) * (W : ℝ) ^ (max β 1 + 1) := by
  set w : ℝ := (W : ℝ) ^ max β 1 with hw
  have h1 : (W : ℝ) ^ β ≤ w := Real.rpow_le_rpow_of_exponent_le hW1 (le_max_left _ _)
  have h2 : (W : ℝ) ≤ w := by
    simpa using Real.rpow_le_rpow_of_exponent_le hW1 (le_max_right β 1)
  have h3 : (N + 1 : ℝ) ≤ A * w := hN.trans (mul_le_mul_of_nonneg_left h1 hA)
  have h4 : (u + 1 : ℝ) ≤ (C₀ + 2) * W := by linarith
  have h5 : (N + 1 : ℝ) * (u + 1) ≤ A * w * ((C₀ + 2) * W) :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  have h6 : (u : ℝ) * W ≤ (C₀ + 1) * W * w := mul_le_mul hu1 h2 (by positivity) (by positivity)
  rw [Real.rpow_add (by positivity), Real.rpow_one]
  push_cast
  nlinarith

/-- **The layers with a distance**: first `u W` layers without a gate, in which the blocks are
prepared. Then every gate of `L`, after `u` layers without a gate. -/
def spread {W : ℕ} (u : ℕ) (L : List (RGate (Fin W))) : List (Option (RGate (Fin W))) :=
  List.replicate (u * W) none ++ L.flatMap fun g => List.replicate u none ++ [some g]

theorem reduceOption_spread {W : ℕ} (u : ℕ) (L : List (RGate (Fin W))) :
    (spread u L).reduceOption = L := by
  have h : ∀ n, (List.replicate n (none : Option (RGate (Fin W)))).reduceOption = [] := fun n => by
    simp [List.reduceOption]
  rw [spread, List.reduceOption_append, h, List.nil_append]
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.flatMap_cons, List.reduceOption_append, List.reduceOption_append, h, ih]
    rfl

theorem length_spread {W : ℕ} (u : ℕ) (L : List (RGate (Fin W))) :
    (spread u L).length = u * W + L.length * (u + 1) := by
  simp [spread, List.length_flatMap]

/-- The gates are in every `(u + 1)`-st layer after the first `u W` layers. -/
theorem exists_of_getElem?_spread {W u l : ℕ} {L : List (RGate (Fin W))} {g : RGate (Fin W)}
    (h : (spread u L)[l]? = some (some g)) : ∃ j, l = u * W + (j * (u + 1) + u) := by
  have key : ∀ (L : List (RGate (Fin W))) (i : ℕ),
      (L.flatMap fun g => List.replicate u none ++ [some g])[i]? = some (some g) →
        ∃ j, i = j * (u + 1) + u := by
    intro L
    induction L with
    | nil => exact fun i h => by simp at h
    | cons g' L ih =>
      intro i h
      rw [List.flatMap_cons] at h
      rcases Nat.lt_or_ge i (u + 1) with hi | hi
      · rw [List.getElem?_append_left (by simpa using hi)] at h
        rcases Nat.lt_or_ge i u with h1 | h1
        · rw [List.getElem?_append_left (by simpa using h1),
            List.getElem?_replicate_of_lt h1] at h
          cases h
        · exact ⟨0, by omega⟩
      · rw [List.getElem?_append_right (by simpa using hi)] at h
        obtain ⟨j, hj⟩ := ih _ h
        rw [List.length_append, List.length_replicate, List.length_singleton] at hj
        exact ⟨j + 1, by rw [Nat.succ_mul]; omega⟩
  rcases Nat.lt_or_ge l (u * W) with hl | hl
  · rw [spread, List.getElem?_append_left (by simpa using hl),
      List.getElem?_replicate_of_lt hl] at h
    cases h
  · rw [spread, List.getElem?_append_right (by simpa using hl), List.length_replicate] at h
    obtain ⟨j, hj⟩ := key _ _ h
    exact ⟨j, by omega⟩

/-- Only the steps of a gate and its correction have active blocks. -/
theorem exists_of_actOf_spread {β κ : Type} {W u t : ℕ} {s : Fin W → β × κ}
    {L : List (RGate (Fin W))} {b : β} (h : actOf s (spread u L) t b) :
    ∃ j, t / 2 = u * W + (j * (u + 1) + u) := by
  obtain ⟨g, hg, -⟩ := h
  rw [seg] at hg
  rcases hl : (spread u L)[t / 2]? with _ | _ | g'
  · rw [hl] at hg
    exact absurd hg List.not_mem_nil
  · rw [hl] at hg
    exact absurd hg List.not_mem_nil
  · exact exists_of_getElem?_spread hl

end Spread

/-! ### The clock -/

section Clock

/-- **A factory runs at the time `τ`** of the clock, on which a step of the computation takes `σ`
time units. The factory `x` needs `T x` time units, and its last one is just before the step `st x`,
at whose start its outputs are used. So the outputs do not wait. -/
def Runs {X : Type} (σ : ℕ) (st T : X → ℕ) (τ : ℕ) (x : X) : Prop :=
  σ * st x ≤ τ + T x ∧ τ < σ * st x

open scoped Classical in
/-- **At every time only the factories of one gate and its correction run, or that of one block.**
`c x` is the number of qubits of the factory `x`. -/
theorem sum_runs_le {B D a u W σ : ℕ} (hσ : 1 ≤ σ) (hB : B ≤ W) {pt : Fin B → Fin D}
    (hpt : ∀ b, (pt b).val = u * (b.val + 1)) {T : (Fin D × Fin a) ⊕ Fin B → ℕ}
    (hT : ∀ x, T x ≤ u) {c : (Fin D × Fin a) ⊕ Fin B → ℝ} (h0 : ∀ x, 0 ≤ c x) {q : ℝ}
    (hg : ∀ t i, c (.inl (t, i)) ≠ 0 → ∃ j, t.val / 2 = u * W + (j * (u + 1) + u))
    (h1 : ∀ t, ∑ i, c (.inl (t, i)) ≤ q) (h2 : ∀ b, c (.inr b) ≤ q) (hq : 0 ≤ q) (τ : ℕ) :
    ∑ x with Runs σ (useStep pt) T τ x, c x ≤ 2 * q := by
  have near : ∀ x y, Runs σ (useStep pt) T τ x → Runs σ (useStep pt) T τ y →
      useStep pt x < useStep pt y + u := fun x y hx hy => by
    have h3 := hT x
    have h4 : u ≤ σ * u := Nat.le_mul_of_pos_left _ hσ
    refine lt_of_mul_lt_mul_left (a := σ) ?_ (Nat.zero_le _)
    rw [Nat.mul_add]
    have := hx.1
    have := hy.2
    omega
  have sub : ∀ A : Finset ((Fin D × Fin a) ⊕ Fin B),
      (∀ x, Runs σ (useStep pt) T τ x → c x ≠ 0 → x ∈ A) →
        ∑ x with Runs σ (useStep pt) T τ x, c x ≤ ∑ x ∈ A, c x := fun A hA => by
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h0 x
    rw [mem_filter, mem_filter] at hx
    exact hA x hx.1.2 hx.2
  by_cases hx : ∃ x, Runs σ (useStep pt) T τ x ∧ c x ≠ 0
  swap
  · refine (sub ∅ fun x h3 h4 => absurd ⟨x, h3, h4⟩ hx).trans ?_
    rw [sum_empty]
    positivity
  have hbg : ∀ t i b, Runs σ (useStep pt) T τ (.inl (t, i)) → c (.inl (t, i)) ≠ 0 →
      ¬ Runs σ (useStep pt) T τ (.inr b) := fun t i b h3 h4 h5 => by
    obtain ⟨j, hj⟩ := hg t i h4
    have h6 : t.val < (pt b).val + u := near _ _ h3 h5
    have h7 : u * (b.val + 1) ≤ u * W := Nat.mul_le_mul_left _ (b.isLt.trans_le hB)
    rw [hpt] at h6
    omega
  obtain ⟨⟨t, i⟩ | b, hr, hc⟩ := hx
  · obtain ⟨j, hj⟩ := hg t i hc
    let P : Finset (Fin D) := univ.filter fun t' => t'.val / 2 = t.val / 2
    refine (sub ((P ×ˢ univ).image Sum.inl) fun x h3 h4 => ?_).trans ?_
    · rcases x with ⟨t', i'⟩ | b'
      · obtain ⟨j', hj'⟩ := hg t' i' h4
        replace hj' : t'.val / 2 = u * W + (j' * (u + 1) + u) := hj'
        replace hj : t.val / 2 = u * W + (j * (u + 1) + u) := hj
        have h5 : t'.val < t.val + u := near _ _ h3 hr
        have h6 : t.val < t'.val + u := near _ _ hr h3
        refine mem_image_of_mem _ (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩)
        change t'.val / 2 = t.val / 2
        rcases lt_trichotomy j j' with h | rfl | h
        · have := Nat.mul_le_mul_right (u + 1) (Nat.succ_le_of_lt h)
          rw [Nat.succ_mul] at this
          omega
        · omega
        · have := Nat.mul_le_mul_right (u + 1) (Nat.succ_le_of_lt h)
          rw [Nat.succ_mul] at this
          omega
      · exact absurd h3 (hbg t i b' hr hc)
    · rw [sum_image fun _ _ _ _ h => Sum.inl_injective h, sum_product]
      refine (sum_le_card_nsmul _ _ q fun t' _ => h1 t').trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hq
      have h3 : #P ≤ #(range 2) := card_le_card_of_injOn (fun t' => t'.val % 2)
        (fun t' _ => by simpa using Nat.mod_lt _ two_pos) fun x hx y hy h => by
          have h4 := (mem_filter.1 hx).2
          have h5 := (mem_filter.1 hy).2
          have h : x.val % 2 = y.val % 2 := h
          exact Fin.ext (by omega)
      exact_mod_cast h3
  · refine (sub {.inr b} fun x h3 h4 => ?_).trans ?_
    · rcases x with ⟨t', i'⟩ | b'
      · exact absurd hr (hbg t' i' b h3 h4)
      · have h5 : (pt b').val < (pt b).val + u := near _ _ h3 hr
        have h6 : (pt b).val < (pt b').val + u := near _ _ hr h3
        rw [hpt, hpt] at h5 h6
        rw [mem_singleton]
        refine congrArg _ (Fin.ext ?_)
        rcases lt_trichotomy b.val b'.val with h | h | h
        · have h7 : u * (b.val + 1 + 1) ≤ u * (b'.val + 1) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_succ] at h7
          omega
        · exact h.symm
        · have h7 : u * (b'.val + 1 + 1) ≤ u * (b.val + 1) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_succ] at h7
          omega
    · rw [sum_singleton]
      linarith [h2 b]

end Clock

/-- The factory of a word without gates on no qubits is empty. -/
theorem card_used_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (L : List (RGate ι))
    (r n : ℕ) : #(wordTower L.get r n).X.C.used = 0 := by
  have hL : L.length = 0 := by
    cases L with
    | nil => rfl
    | cons g L => cases g <;> exact isEmptyElim (α := ι) (by assumption)
  have h1 := card_wordTower_le L.get r n
  have h3 : L.length + Fintype.card ι = 0 := by rw [hL, Fintype.card_eq_zero]
  rw [h3] at h1
  have h2 := (wordTower L.get r n).X.C.card_used_le
  rw [zero_pow two_ne_zero, mul_zero, mul_zero] at h1
  omega

section Timed

variable (F : CSSLDPCFamily)

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for all Clifford + `T` circuits, with a bound on the
qubits at every time** (Gottesman `1310.2984v3`, Main Theorem, Sections 3–7). `F` is a family of CSS
LDPC codes of the rate `R`, and `L` a circuit of at most `N` gates `H`, `T`, `T†` and `CNOT` on `W`
qubits that start in `|0…0⟩`, with `N + 1 ≤ A W ^ β`. The symbols are explained at
`constant_overhead_universal_law`.

**The computation.** It has `numSteps u W N` steps, with `u = ⌈(κ / R + η) W⌉`. The first `2 u W`
steps have no gates, and the block `b` is prepared by the start of the step `pt b = u (b + 1)`. Then
every gate of `L` and its correction take two steps, after `2 u` steps without gates (`spread`).

**The factories** prepare the ancillas of the gates and the blocks. They are the towers
`CDist.wordTower`.

* Every qubit has a location in every time unit from its first to its last location (`Tight`), so a
  qubit that waits can have a fault at any time.
* A gate that depends on outcomes acts more than `270 ^ k` time units after them (`Lag`), in a
  factory with `k` levels. The classical computer has this time to decode.
* The factory `x` takes `tE + 1` time units. It ends just before the step `useStep pt x` in which
  its outputs are used, so they do not wait. If it has qubits, it does not start before the time
  `0`.

**The space.** A step takes `σ` time units, for any `σ ≥ 1`. At every time `τ` the blocks with their
checks and all factories that run at this time (`Runs`) have at most `(κ / R + η) W` qubits.

**The overhead is constant in space, not in time.** The gates act one after another, as in the
source, and `u` grows like `W`. So the number of steps is of the order `W ^ 2 + N W`, for constant
`κ`, `R` and `η`. The bound on the time of a factory is that on its size. A smaller `u` needs a
better bound on the time.

**The noise.** All locations have local stochastic noise with a rate `p` below a constant. An
adversary that sees the set `Φ` of all faulty locations chooses the Pauli errors. The law of the
outcomes differs from that of `L` by at most `ε` in total variation distance, in two models:

* **Main computation alone.** The errors sit at the places `Consumer.errPlacesW`, which include the
  outputs of the factories, and may depend on the earlier outcomes of the main computation. So
  `adv Φ` is a law on strategies (`Strategy`, `IsCausal`).
* **All parts together.** The factories and the main computation have a common clock `clk`, for
  example that of the schedule above (`JointClock.ofSchedule`). The error at a location, also in a
  factory, may depend on the outcomes of **all** parts at earlier times (`JointStrategy`). The
  adversary chooses the strategy `s Φ ξ` with the probability `adv Φ ξ`. If no factory fails, the
  outcomes have a law `P Φ ξ` of the joint computation (`IsJointLaw`), and every strategy has one.
  If a factory fails, `P Φ ξ` is any probability law.

As in the basic model of the source, the classical computation is free and has no faults. In the
main computation it also takes no time. Its size is not bounded, so it is not proved that `270 ^ k`
time units are enough for it in the factories.

Restrictions:

* The places of the faults do not depend on outcomes, and the faults are Pauli operators.
* The joint law of the factories and the main computation is defined as a product
  (`JointRun.law`): the probability of the record of every factory, times that of the main
  computation with the errors of the outputs that it uses. It is not derived from the state of one
  circuit on all qubits.
* All qubits of a factory count while it runs, and all blocks count from the start. A factory uses
  every ancilla once. -/
theorem constant_overhead_universal_timed_law {C : ∀ m, CSSCode (F.Q m)}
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
          (∀ {adv : Finset (X ⊕ Σ x, (wordTower (facWord V E.blockWord x).get k k).X.C.L) →
              Strategy (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m) (F.Cb m)
                act S (numSteps u W N) → ℝ},
            (∀ Φ e, 0 ≤ adv Φ e) → (∀ Φ, ∑ e, adv Φ e = 1) →
          ∀ run : ∀ Φ e, AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
              (fun r => regRealize
                (Consumer.errPlacesW (fun x => wordEnd (facWord V E.blockWord x).get)
                (fun _ => Fac.depth k) k d (facPlace act pt) Φ) (e.val r)) (Fin W → F2),
            (∀ Φ e r (t : Fin (numSteps u W N)),
              ((run Φ e).steps r t).U = wordMat (G (t, ctrl r t))) →
            (∀ Φ e, (run Φ e).read = fun r y => E.out (y + Symp.x (frame r))) →
            ∑ v, |∑ Φ, ∑ e, μ Φ * adv Φ e * (run Φ e).law (E.state []) v -
              ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2| ≤ 2 * ε) ∧
          ∀ clk : JointClock (facWord V E.blockWord) k pt,
            (∀ Φ, (∀ x, ¬ Fails (facWord V E.blockWord x).get k k (inPart Φ x)) →
              ∀ s : JointStrategy clk d Φ, ∃ P, IsJointLaw (F.Pp m) τp (F.Pb m) τb (C m) decP decB
                (fun x => wordMat (G x)) ctrl (fun r y => E.out (y + Symp.x (frame r)))
                (E.state []) s P) ∧
            ∀ {Ξ : Type} [Fintype Ξ]
              {adv : Finset (X ⊕ Σ x, (wordTower (facWord V E.blockWord x).get k k).X.C.L) →
                Ξ → ℝ}, (∀ Φ ξ, 0 ≤ adv Φ ξ) → (∀ Φ, ∑ ξ, adv Φ ξ = 1) →
            ∀ (s : ∀ Φ, Ξ → JointStrategy clk d Φ)
              {P : Finset (X ⊕ Σ x, (wordTower (facWord V E.blockWord x).get k k).X.C.L) →
                Ξ → (Fin W → F2) → ℝ},
              (∀ Φ ξ v, 0 ≤ P Φ ξ v) → (∀ Φ ξ, ∑ v, P Φ ξ v = 1) →
              (∀ Φ ξ, (∀ x, ¬ Fails (facWord V E.blockWord x).get k k (inPart Φ x)) →
                IsJointLaw (F.Pp m) τp (F.Pb m) τb (C m) decP decB (fun x => wordMat (G x)) ctrl
                  (fun r y => E.out (y + Symp.x (frame r))) (E.state []) (s Φ ξ) (P Φ ξ)) →
              ∑ v, |∑ Φ, ∑ ξ, μ Φ * adv Φ ξ * P Φ ξ v -
                ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2| ≤ 2 * ε := by
  set C₀ : ℝ := κ / F.R + η with hC₀
  have hC0 : 0 < C₀ := by
    have := F.hR_pos
    positivity
  obtain ⟨W₀, hW₀⟩ := constant_overhead_waits_output F hC S κ c 2 314 one_le_two hα0 hα
    (β := max β 1 + 1) (A := 2 * ((C₀ + 1) + A * (C₀ + 2))) (by positivity) (by positivity)
    (half_pos hε0) ((half_le_self hε0.le).trans hε1) hη hp0 hp1 (by push_cast; linarith)
  refine ⟨max W₀ 1, fun W N hW hN => ?_⟩
  have hWn : 1 ≤ W := (le_max_right W₀ 1).trans hW
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hWn
  set u : ℕ := ⌈C₀ * W⌉₊ with hu
  have hu0 : 0 < u := Nat.ceil_pos.2 (by positivity)
  have hu1 : (u : ℝ) ≤ (C₀ + 1) * W := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C₀ * W)).le
    linarith
  have hD := numSteps_le hC0.le hA hW1 hu1 hN
  obtain ⟨m, k, hk, hn1, hn2, hspace, h⟩ := hW₀ W (numSteps u W N) ((le_max_left _ _).trans hW) hD
  set q := facQubits (waitConst (2 * (314 + 956))) 4 27 (F.n m)
    (ancTarget (ε / 2) (2 * (numSteps u W N + 1) ^ 2)) with hq
  have hb : (F.spacetimeFamily 0).numBlocks m W ≤ W :=
    Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg W) (by exact_mod_cast F.hk_pos m))
  let pt : Fin ((F.spacetimeFamily 0).numBlocks m W) → Fin (numSteps u W N) := fun b =>
    ⟨u * (b.val + 1), by
      have h1 : u * (b.val + 1) ≤ u * W := Nat.mul_le_mul_left _ (b.isLt.trans_le hb)
      change _ < 2 * (u * W + N * (u + 1) + 1)
      omega⟩
  have hpt : Function.Injective pt := fun b b' h => Fin.ext (Nat.succ_injective
    (Nat.eq_of_mul_eq_mul_left hu0 (show u * (b.val + 1) = u * (b'.val + 1) from
      congrArg Fin.val h)))
  obtain ⟨s⟩ := exists_place F m W
  obtain ⟨E, hc⟩ := exists_controller (C m) (hCk m) s (u * W + N * (u + 1))
  refine ⟨m, k, u, rfl, hk, hn1, hn2, pt, E, fun _ => rfl,
    fun τp τb decP decB hτ hdP hdB L hL => ?_⟩
  have hL' : (spread u L).length ≤ u * W + N * (u + 1) := by
    rw [length_spread]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _
  obtain ⟨G, hG1, hG3, hrun⟩ := hc (spread u L) hL'
  rw [reduceOption_spread] at hrun
  have hn : 1 ≤ F.n m := (F.hk_pos m).trans_le (F.hk_le_n m)
  have hlen : ∀ t i, (G t i).length ≤ 314 * F.n m ^ 2 := fun t i =>
    length_le_of (hG1 t i) (F.card_Q m) hn
  have hact : ∀ t, #(univ.filter (actOf s (spread u L) t)) ≤ 2 := fun t => card_actOf_le s _ t
  have hP : E.blockWord.length ≤ 314 * F.n m ^ 2 := E.length_blockWord.trans
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (F.card_Q m) 2))
  obtain ⟨V, hV, hs, hsP, hT, hfail, h⟩ := h τp τb decP decB hτ hdP hdB (actOf s (spread u L)) hact
    (by change 0 < 2 * (_ + 1); omega)
    (fun b => not_actOf s _ (by change _ ≤ (2 * (_ + 1) - 1) / 2; omega) b)
    (fun t => (blockCSS {b // actOf s (spread u L) t b} (C m)).toStabCode) (fun x => G x.1 x.2)
    (fun x => hlen _ _) pt hpt E.blockWord hP
  obtain ⟨ctrl, frame, hc1, hc2⟩ := hrun (Pp := F.Pp m) (τp := τp) (Pb := F.Pb m) (τb := τb)
    decP decB
  have hlaw : ∀ e (R : AdaptiveRun (F.Pp m) τp (F.Pb m) τb (C m) decP decB (actOf s (spread u L)) e
      (Fin W → F2)), (∀ r (t : Fin (numSteps u W N)),
        (R.steps r t).U = wordMat (G t (ctrl r t))) →
      (R.read = fun r y => E.out (y + Symp.x (frame r))) →
        R.HasIdealLaw (E.state []) fun v => ‖(wordMat L *ᵥ Pi.single 0 1) v‖ ^ 2 :=
    fun e R h1 h2 => cast (congrArg _ (funext (E.law_state L))) (((hc2 e).2 R h1).hasIdealLaw h2)
  have hq0 : 0 ≤ q := (Nat.cast_nonneg _).trans hsP
  have hph : (0 : ℝ) ≤ (F.spacetimeFamily 0).physQubits κ m W := Nat.cast_nonneg _
  -- a factory runs for at most `u` time units
  have hTu : ∀ x, (wordTower (facWord V E.blockWord x).get k k).tE + 1 ≤ u := fun x => by
    have h1 := (hT x).trans (by linarith : q ≤ C₀ * W)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  -- the steps without gates need no factory
  have hg : ∀ t i, #(wordTower (facWord V E.blockWord (.inl (t, i))).get k k).X.C.used ≠ 0 →
      ∃ j, t.val / 2 = u * W + (j * (u + 1) + u) := fun t i hne => by
    by_contra hj
    have : IsEmpty (FacReg (actOf s (spread u L)) (F.Q m) (numSteps u W N) 2 (.inl (t, i))) :=
      ⟨fun x : Fin 2 × ActReg (actOf s (spread u L)) (F.Q m) t =>
        hj (exists_of_actOf_spread x.2.1.property)⟩
    exact hne (card_used_eq_zero (facWord V E.blockWord (.inl (t, i))) k k)
  have hge : ∀ x, #(wordTower (facWord V E.blockWord x).get k k).X.C.used ≠ 0 →
      u ≤ useStep pt x := by
    rintro (⟨t, i⟩ | b) hne
    · obtain ⟨j, hj⟩ := hg t i hne
      change u ≤ t.val
      omega
    · exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨actOf s (spread u L), fun x => G x.1 x.2, V, hact, fun t ht b hb' => ?_,
    fun x => hlen _ _, fun x => hG3 _ _, hV,
    fun _ => ⟨tight_wordTower _ _ _, lag_wordTower _ _ _, inTime_wordTower _ _ _⟩,
    fun x hx => (hTu x).trans (hge x hx), fun σ hσ τ => ?_, ctrl, frame, hc1, hc2,
    fun {X} _ _ d hd μ hw => ⟨fun {adv} ha0 ha1 run hr1 hr2 => ?_, fun clk =>
      ⟨fun Φ hΦ st => ?_, fun {Ξ} _ adv ha0 ha1 st P hP hP1 hJ => ?_⟩⟩⟩
  · obtain ⟨j, hj⟩ := exists_of_actOf_spread hb'
    omega
  · refine (add_le_add le_rfl ?_).trans hspace
    exact sum_runs_le hσ hb (pt := pt) (fun _ => rfl) hTu
      (c := fun x => (#(wordTower (facWord V E.blockWord x).get k k).X.C.used : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun t i hne => hg t i (Nat.cast_ne_zero.1 hne)) hs
      (fun _ => hsP) hq0 τ
  · refine (AdaptiveRun.sum_abs_mean_strategy_le hτ hw.nonneg hw.sum_eq_one
      (fun κ h0 h1 => h d hd hw (adv := κ) h0 h1) ha0 ha1 run (fun Φ e r t => by
        rw [hr1 Φ e r t]
        exact wordMat_mem _) (E.mem []) (E.vecNormSq_state []) (fun v => sq_nonneg _) (sum_ket0 L)
        fun Φ e => hlaw _ _ (hr1 Φ e) (hr2 Φ e)).trans (by linarith)
  · obtain ⟨R, hR1, hR2⟩ := (hc2 fun _ => 0).1 (isCausal_const 0)
    rw [← hR2]
    exact exists_isJointLaw hΦ hc1 R hR1 _ st
  · have hbad := (sum_exists_fails_le (facWord V E.blockWord) k k hw hp0 hp1).trans hfail
    have hbad' := sum_exists_bad_le (fun κ h0 h1 => h d hd hw (adv := κ) h0 h1)
    refine sum_abs_mean_joint_le hτ (fun x => wordMat_mem _) (E.mem []) (E.vecNormSq_state [])
      (fun v => sq_nonneg _) (sum_ket0 L) hlaw hw.nonneg hw.sum_eq_one ?_ ha0 ha1 st hP hP1 hJ
    refine le_trans ?_ ((add_le_add hbad hbad').trans (add_halves ε).le)
    rw [← sum_add_distrib]
    refine sum_le_sum fun Φ _ => ?_
    have h0 := hw.nonneg Φ
    split_ifs <;> first | linarith | tauto

end Timed

end ConstantOverheadProtocol
