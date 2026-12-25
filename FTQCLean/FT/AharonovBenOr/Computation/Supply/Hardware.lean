/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Threshold

/-!
# A supplied code on arbitrary universal hardware

One schedule for the two noise models after the second compilation, its space, time and size, and
the threshold for a supplied finite code.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

/-!
## A translation and its charged packed execution
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ} {p : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I] [DecidableEq I]

namespace InputCompiler

variable (Y : InputCompiler W S 1)

theorem supply {u : Net K J A B} {y : Net (alphabet W).clocked I A B}
    (tr : Translation u y w d (min ε 1)) (hε : 0 < ε) :
    SupplyPlan Y.book Y.loader Y.reader u y w d Y.period Y.width
      (registerPrice W w) (depth 1 (volume y) (precision ε)) ε := by
  let ho := Y.expense Nat.one_pos y tr.numbered tr.timed ε
  exact ⟨tr, rfl, physical_numbered Y.book Y.loader Y.reader ho.once,
    (physical_resources Y.book Y.loader Y.reader _ y).2.2.2.mpr ho.timed,
    Y.footprint hε (price_translation tr) rfl ho⟩

end InputCompiler

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

section

open PhysicalClock Entrance Target

variable {W : SetUp Q} {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

/-!
## Calibrate the target hardware once before source arity and accuracy are chosen
-/

theorem clocked_arity (hw : W.Valid) : (alphabet W).clocked.Bounded (maxPorts W) := by
  let _ := hw.fan_in
  intro i
  refine ⟨?_, ports_bound i⟩
  rcases i with _ | (_ | _ | _ | _)
  · exact Nat.one_pos
  · exact (show 0 < Fintype.card W.arity from Fintype.card_pos).trans_le (le_max_left _ _)
  · exact Nat.one_pos
  · exact Nat.one_pos
  exact Nat.one_pos

namespace InputCompiler

variable (Y : InputCompiler W S 1)

def cycle := cycleTime Y.loader Y.reader Y.period

def columns := workspace Y.loader Y.reader Y.width

/-- **One schedule for all inputs and both noise models on arbitrary complete hardware**, with its
space, time, size and input and output lengths. `deploy` compiles a supplied plan with the backend
at `κ` slots; it is given by `SupplyPlan.deploy` for a code whose rules have spread one. -/
theorem hardware_of [Nonempty S] (h : Definition20 (alphabet W) W S q ℓ) (κ : ℕ)
    (V : Alphabet T) (ht : Nontrivial T) (hw : Script.Complete V)
    (deploy : ∀ {g : Adapter Q (words Q T)} {a : Adapter T (words T Q)} {K : Alphabet T}
      {J : Type} {A B I : Ports} [Nonempty A] [Nonempty B] [Fintype I] [DecidableEq I]
      {u : Net K J A B} {v : Net (alphabet W).clocked I (grid A T) (grid B T)}
      {w d n r : ℕ} {ε : ℝ},
      SupplyPlan Y.book Y.loader Y.reader (a.expand u) v w d Y.period Y.width n r ε → 0 < ε →
      ∀ (Z : JointBackend (InputMap.alphabet (g.gates (alphabet W).clocked)) V κ)
        (P : Z.compiler.Schedule ((g.expand (physical Y.book Y.loader Y.reader r v)).primeInputs
          (selection S r A a g))),
      JointCompiled u P.rows (Entrance.copies S T Q r)
        (a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read)
        n d (Fintype.card S) Y.slots Y.cycle Y.columns
        (Fintype.card T * Fintype.card Q) Z.slots Z.ticks
        (Fintype.card T * (Fintype.card Q * Z.width)) Z.threshold ε) :
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Strategy F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let _ := h.universal.alphabet_size
  let _ : Nonempty T := @Nontrivial.to_nonempty T ht
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T ht
  obtain ⟨Z⟩ := JointBackend.exists_of_complete inferInstance hw
    (InputMap.bounded (g.bounded (clocked_arity h.universal))) κ
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  refine ⟨g, a, Z.threshold, Z.positive, fun b => ?_⟩
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries (b * Fintype.card T)
  let n := registerPrice W w
  let l := Fintype.card T * (Fintype.card Q * Z.width)
  let e := charge n d (Fintype.card S) (Fintype.card T * Fintype.card Q)
  refine ⟨(charges n d Y.columns Y.cycle Y.slots l Z.ticks Z.slots).increase, e.increase, ?_⟩
  intro K hk J A B _ _ u hu ε he
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨I, v, tr⟩ := translate (all _ (a.bounded hk)) (a.expand u) ((a.timed u).mpr hu)
    (lt_min hp zero_lt_one)
  have hv := Y.supply tr hp
  let r := depth 1 (volume v) (precision (ε / 2))
  let z := g.expand (physical Y.book Y.loader Y.reader r v)
  let P := Z.clock (z.primeInputs (selection S r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  have hr := deploy hv hp Z P
  have ha (X : Ports) := (absorb u.events_pos hp n d (Fintype.card S)
    (Fintype.card T * Fintype.card Q) (Fintype.card X)).trans
      (mul_le_mul_of_nonneg_left (e.half u.events_pos he) (by positivity))
  exact ⟨r, Ports.of (Occurrence Y.book Y.loader Y.reader r v × Fin Z.slots), P.rows,
    hr.once, hr.timed, (hr.cost.budget hp).half he,
    hr.cost.input.trans (ha A), hr.cost.output.trans (ha B), fun x O _ _ f =>
      let ⟨hs, hl⟩ := hr.robust x O f
      ⟨fun _ _ p => hs.recorded p, fun _ => hl.physical⟩⟩

/-- A code whose rules have spread one and recover from more than `radius` errors. -/
theorem hardware (h : Definition20 (alphabet W) W S q ℓ) (hc : Y.Verified h radius)
    (hq : radius + 1 ≤ q) (V : Alphabet T) (ht : Nontrivial T) (hw : Script.Complete V) :
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Strategy F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) :=
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let _ : Nonempty T := @Nontrivial.to_nonempty T ht
  Y.hardware_of h Y.slots V ht hw fun hv he Z P =>
    hv.deploy he (fun x _ _ _ f X hX j y hy _ hM =>
      h.corrects.selected_hardware _ h.range hq hc.localRule hc.loads hc.readerRule hc.alignment
        _ (source_completed _) x f X hX j y hy hM) Z P

end InputCompiler

end

end

/-!
## Universal physical threshold with a supplied finite self-recursive code
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open PhysicalClock Entrance Target

variable {W : SetUp Q} {E : Ports} {V : Alphabet T}

attribute [local irreducible] SignedClock.limit

/-- The target hardware may use a different local dimension and a
different universal family from the computation code. Hardware receives
literal copies of the input letters. One execution and one ballot are
shared across all inputs, reports and noise experiments. -/
theorem Definition20.theorem14_hardware
    (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite) (hq : 2 ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank)
    (V : Alphabet T) (hw : V.UniversalFamily) :
    let Y := h.library D hf (show 2 * 1 ≤ q from hq)
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q)) (μ : ℝ), 0 < μ ∧
      ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
      ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A T)) Q) (grid (region S r (grid B T)) Q)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        (Fintype.card (grid (region S r (grid A T)) Q) : ℝ) ≤
          Fintype.card A * E.cost u.events.length ε ∧
        (Fintype.card (grid (region S r (grid B T)) Q) : ℝ) ≤
          Fintype.card B * E.cost u.events.length ε ∧
        ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
          let x' := Entrance.copies S T Q r x
          let f' := f ∘ a.read ∘ Y.reader.ballot r (grid B T) ∘ g.read
          (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Strategy F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) :=
  (h.library D hf hq).hardware h (h.library_verified D hf hq hd) hq V hw.dimension hw.complete

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
