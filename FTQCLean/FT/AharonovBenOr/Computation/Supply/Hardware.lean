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

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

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

structure SupplyPlan (P : Book G S m) (L R : Reader G S m) (u : Net K J A B)
    (v : Net G I A B) (w d t p n r : ℕ) (ε : ℝ) : Prop where
  translation : Translation u v w d (min ε 1)
  depth_eq : r = depth 1 (volume v) (min ε 1 / 2 / 2)
  packed : (physical P L R r v).Numbered
  clock : (physical P L R r v).Timed
  cost : Resources u (physical P L R r v) n d (Fintype.card S) m
    (cycleTime L R t) (workspace L R p) (min ε 1)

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

open PhysicalClock Entrance

/-!
## Calibrated hardware with joint faults and shared occurrence labels
-/

section

variable {E : Ports} {V : Alphabet T} {p : ℕ} {ε : ℝ}
    {P : Book G S m} {L R : Reader G S m} {c : Code Q S} {Z : Companion G}
    {ρ : Script H S S} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I] [DecidableEq O] [Fintype O]

theorem SupplyPlan.joint_inputs {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε)
    (hc : Corrects c q ρ) (hr : RecoveryRange c ρ) (hb : radius + 1 ≤ q)
    (l : P.LocalRule (cut c radius) 1) (hl : Loads L c 1 radius) (hd : Consistent R c 1 radius)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    {g : Adapter Q (words F T)} (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (j : InputMap.Plan T (grid (region S r A) F)) (y : Wire (grid (region S r A) F) T)
    (z : Y.compiler.Schedule ((g.expand (physical P L R r v)).primeInputs j) true)
    (x : Wire A Q) (f : Wire B Q → O)
    (hy : InputMap.value j y = g.load (repetition S r x)) :
    z.rows.Accurate y (f ∘ R.ballot r B ∘ g.read)
      (expected u x f) Y.threshold ε := by
  have hn : ((g.expand (physical P L R r v)).primeInputs j).Numbered := by
    constructor
    · rw [Net.prime_events, g.events]
      exact h.packed.once
    rw [Net.prime_events, g.events]
    exact h.packed.covered
  have hq := jointLimit_pos m
  have hu := jointLimit_le m
  have hg := Y.calibration.transfer z hn y
    (f ∘ R.ballot r B ∘ g.read) (expected_dist v x f)
    (locate P L R r v) (once P L R r v) 1
    (fun F hF _ hM => hc.selected_hardware g hr hb l hl hd ha v hv x f F hF j y hy hM)
    (by positivity) (by linarith) Y.positive.le (cap_pos m 1).le (cap_le_one m 1) Y.stochastic
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  intro Ω _ law hb e
  obtain ⟨ht, hδ⟩ := hg Ω law hb e
  refine ⟨ht, (statDist_triangle _ (expected v x f) _).trans ?_⟩
  refine (add_le_add hδ (source_error u v h.translation.close hμ.le x f)).trans ?_
  rw [← volume_eq v h.translation.numbered, h.depth_eq]
  have hp := bound_at_depth m (volume v) (by decide : 0 < 1)
    (by positivity : 0 < min ε 1 / 2 / 2)
  linarith [min_le_left ε 1]

end

/-!
## Independent signed estimate on the very same expanded net
-/

section

variable {E : Ports} {V : Alphabet T} {p : ℕ} {ε : ℝ}
    {P : Book G S m} {L R : Reader G S m} {c : Code Q S} {Z : Companion G}
    {ρ : Script H S S} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

open SignedClock

theorem SupplyPlan.local_inputs (a : Adapter Q (words E T))
    {u : Net K J A B} {v : Net G I A B}
    (h : SupplyPlan P L R u v w d t p n r ε)
    (hc : Corrects c q ρ) (hr : RecoveryRange c ρ) (hb : radius + 1 ≤ q)
    (l : P.LocalRule (cut c radius) 1) (hl : Loads L c 1 radius) (hd : Consistent R c 1 radius)
    (ha : P.Aligned Z) (hv : Completed Z (front v))
    (x : Wire A Q) (f : Wire B Q → O)
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x)) (he : 0 < ε) :
    ((a.expand (physical P L R r v)).primeInputs j).LocalOutput y
      (f ∘ R.ballot r B ∘ a.read) (expected u x f) (limit m) ε := by
  have hμ : 0 < min ε 1 := lt_min he zero_lt_one
  have hδ : min ε 1 / 2 / 2 ≤ 1 / 2 := by linarith [min_le_right ε 1]
  have ht : r = SignedClock.depth 1 (volume v) (min ε 1 / 2) := by
    rw [SignedClock.depth, min_eq_left hδ, h.depth_eq]
  have hg := hc.selected_diamond a hr hb l hl hd ha (by decide) v hv
    h.translation.numbered h.packed x f j y hy (by positivity) ht
  exact hg.transfer (source_error u v h.translation.close hμ.le x f)
    (by linarith [min_le_left ε 1])

end

/-!
## One complete timed schedule for the two physical noise experiments
-/

section

variable {E : Ports} {V : Alphabet T} {p : ℕ} {ε : ℝ}
    {P : Book G S m} {L R : Reader G S m} {c : Code Q S} {Z : Companion G}
    {ρ : Script H S S} [Nonempty Q] [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I]
    {U : Alphabet T} {a : Adapter T (words E Q)} {g : Adapter Q (words F T)} [Nonempty E]

theorem SupplyPlan.deploy_copies {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : SupplyPlan P L R (a.expand u) v w d t p n r ε)
    (hc : Corrects c q ρ) (hr : RecoveryRange c ρ) (hb : radius + 1 ≤ q)
    (l : P.LocalRule (cut c radius) 1) (hl : Loads L c 1 radius) (hd : Consistent R c 1 radius)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : JointBackend (InputMap.alphabet (g.gates G)) V m)
    (P' : Y.compiler.Schedule
      ((g.expand (physical P L R r v)).primeInputs (selection S r A a g)) true) :
    JointCompiled u P'.rows
      (copies S E F r)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      n d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := primed_bill _ Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hh := Entrance.selected S r a g x
  have hg := h.joint_inputs hc hr hb l hl hd ha hv he Y _ _ P' (a.load x) (f ∘ a.read) hh
  have hx := h.local_inputs g hc hr hb l hl hd ha hv (a.load x) (f ∘ a.read) _ _ hh he
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' hx⟩

end

end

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

theorem registers [Nonempty F]
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Y.Verified h radius) (hq : radius + 1 ≤ q)
    (V : Alphabet T) (ht : Nonempty T) (hw : Script.Complete V)
    (g : Adapter Q (words F T)) :
    ∃ Z : JointBackend (InputMap.alphabet (g.gates (alphabet W).clocked)) V Y.slots,
      0 < Z.threshold ∧
      ∀ (E : Ports) [Nonempty E] (a : Adapter T (words E Q)) (b : ℕ),
      ∃ n d : ℕ, ∀ K : Alphabet T, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows V I
        (grid (region S r (grid A E)) F) (grid (region S r (grid B E)) F)),
        JointCompiled u z (Entrance.copies S E F r)
          (a.read ∘ Y.reader.ballot r (grid B E) ∘ g.read)
          n d (Fintype.card S) Y.slots Y.cycle Y.columns
          (Fintype.card E * Fintype.card F) Z.slots Z.ticks
          (Fintype.card E * (Fintype.card F * Z.width)) Z.threshold ε := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  obtain ⟨Z⟩ := JointBackend.exists_of_complete ht hw
    (InputMap.bounded (g.bounded (clocked_arity h.universal))) Y.slots
  refine ⟨Z, Z.positive, ?_⟩
  intro E _ a b
  obtain ⟨w, d, _, all⟩ := (clocked_complete h.universal).libraries (b * Fintype.card E)
  refine ⟨registerPrice W w, d, ?_⟩
  intro K hk J A B _ _ u hu ε he
  obtain ⟨I, v, tr⟩ := translate (all _ (a.bounded hk)) (a.expand u) ((a.timed u).mpr hu)
    (lt_min he zero_lt_one)
  have hv := Y.supply tr he
  let r := depth 1 (volume v) (precision ε)
  let z := g.expand (physical Y.book Y.loader Y.reader r v)
  let e := Z.clock (z.primeInputs (selection S r A a g))
    ((Net.prime_timed _ _).mpr ((g.timed _).mpr hv.clock))
    (by rw [Net.prime_events, g.events]; exact hv.packed.once)
  let U := Occurrence Y.book Y.loader Y.reader r v
  refine ⟨r, Ports.of (U × Fin Z.slots), e.rows, ?_⟩
  exact hv.deploy_copies h.corrects h.range hq hc.localRule hc.loads hc.readerRule
    hc.alignment (source_completed _) he Z e

end InputCompiler

/-!
## Space, time, size and input and output lengths on arbitrary complete hardware
-/

theorem InputCompiler.hardware (Y : InputCompiler W S 1)
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Y.Verified h radius) (hq : radius + 1 ≤ q)
    (V : Alphabet T) (ht : Nontrivial T) (hw : Script.Complete V) :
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
          z.Accurate x' f' (expected u x f) μ (ε / 2) ∧
          z.net.LocalOutput x' f' (expected u x f) μ (ε / 2) := by
  let _ := h.universal.alphabet_size
  let _ := h.sites
  let _ : Nonempty T := @Nontrivial.to_nonempty T ht
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T ht
  obtain ⟨Z, hz, hs⟩ := Y.registers h hc hq V inferInstance hw g
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  refine ⟨g, a, Z.threshold, hz, fun b => ?_⟩
  obtain ⟨n, d, hall⟩ := hs T a b
  let l := Fintype.card T * (Fintype.card Q * Z.width)
  let e := charge n d (Fintype.card S) (Fintype.card T * Fintype.card Q)
  refine ⟨(charges n d Y.columns Y.cycle Y.slots l Z.ticks Z.slots).increase, e.increase, ?_⟩
  intro K hk J A B _ _ u hu ε he
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨r, I, z, hr⟩ := hall K hk J A B u hu (ε / 2) hp
  have ha (X : Ports) := (absorb u.events_pos hp n d (Fintype.card S)
    (Fintype.card T * Fintype.card Q) (Fintype.card X)).trans
      (mul_le_mul_of_nonneg_left (e.half u.events_pos he) (by positivity))
  exact ⟨r, I, z, hr.once, hr.timed, (hr.cost.budget hp).half he,
    hr.cost.input.trans (ha A), hr.cost.output.trans (ha B), hr.robust⟩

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
            (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.Fault F,
            let out := z.law x' f' p d
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
          (∀ η : ℝ, 0 ≤ η → η < μ →
            ∀ d : PostGate V I, d.Within η →
            let out := z.net.noisy d.after (density x') f'
            IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  intro Y
  obtain ⟨g, a, μ, hp, hall⟩ :=
    Y.hardware h (h.library_verified D hf (show 2 * 1 ≤ q from hq) hd)
      hq V hw.dimension hw.complete
  refine ⟨g, a, μ, hp, fun b => ?_⟩
  obtain ⟨C, E, hr⟩ := hall b
  refine ⟨C, E, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hi, ho, hz⟩ := hr K hk J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, hi, ho, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hl⟩ := hz x O f
  exact ⟨fun _ _ p => hs.recorded p, fun _ => hl.physical⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
