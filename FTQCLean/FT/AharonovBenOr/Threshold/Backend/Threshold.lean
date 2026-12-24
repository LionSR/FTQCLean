/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayedNoise
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Threshold
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Universality

/-!
# One circuit for stochastic and general local noise

A calibrated hardware library with one threshold for both noise models, for qubits, for finite
registers and for the CSS gate set.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

/-!
## A calibrated implementation for any bounded alphabet

Choose a single synthesis tolerance using the maximum input and
output dimensions. Apply the proved target compiler to the smoothed
channels. The scheduled implementation then has an exact split at
every transition, including preparation and discard.
-/

namespace Calibrate

variable [Nonempty Q]

def size (Q : Ports) (b : ℕ) : ℝ := (Fintype.card Q : ℝ) ^ b

theorem size_pos (Q : Ports) [Nonempty Q] (b : ℕ) : 0 < size Q b := by
  unfold size
  positivity

theorem size_le (h : Fintype.card A ≤ b) : (Fintype.card (Wire A Q) : ℝ) ≤ size Q b := by
  rw [size, Fintype.card_fun, Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast (Fintype.card_pos (α := Q))) h

def tolerance (Q : Ports) (b : ℕ) (δ : ℝ) := min (δ / (size Q b * size Q b)) 1

theorem margin (h : arity A B ≤ b) (hp : 0 ≤ δ) :
    tolerance Q b δ * Fintype.card (Wire A Q) ≤ δ / Fintype.card (Wire B Q) := by
  have hs := size_pos Q b
  have ht : 0 ≤ tolerance Q b δ := by unfold tolerance; positivity
  rw [le_div_iff₀ (by positivity), mul_assoc]
  have hb : (Fintype.card (Wire A Q) : ℝ) * Fintype.card (Wire B Q) ≤
      size Q b * size Q b :=
    mul_le_mul (size_le (max_le_iff.mp h).1) (size_le (max_le_iff.mp h).2)
      (by positivity) hs.le
  exact (mul_le_mul_of_nonneg_left hb ht).trans
    ((le_div_iff₀ (by positivity)).mp (min_le_left _ _))

def interior (G : Alphabet Q) (hd : 0 < δ) (hu : δ ≤ 1) : Alphabet Q where
  Symbol := G.Symbol
  input := G.input
  output := G.output
  gate g := (smooth_channel (G.complete g) hd.le hu).choose
  complete g := (smooth_channel (G.complete g) hd.le hu).choose_spec.1

theorem install (h : Script.Complete H) (hk : G.Bounded b)
    (hd : 0 < δ) (hu : δ ≤ 1) :
    ∃ (s t w : ℕ) (L : Implementation G H s), L.Fits t w ∧ Nonempty (L.Calibration δ) := by
  let K := interior G hd hu
  have hb : K.Bounded b := hk
  obtain ⟨w, d, _, hl⟩ := h.library hb
  have hp := size_pos Q b
  obtain ⟨N, hc, ha⟩ := hl (tolerance Q b δ) (by unfold tolerance; positivity) (min_le_right _ _)
  let L : Implementation G H _ := ⟨N.body⟩
  have hr (g : G.Symbol) : ∃ R : Device Q (G.input g) (G.output g), R.IsTP ∧
      (L.body g).ideal.map =
        (↑(1 - δ : ℝ) : ℂ) • (G.gate g).map + (↑δ : ℂ) • R.map :=
    residual (G.complete g) (L.body g).ideal_tp hd
      (smooth_channel (G.complete g) hd.le hu).choose_spec.2 (ha g)
      (margin (hk g).2 hd.le)
  choose R hR using hr
  exact ⟨_, _, _, L, ⟨hc.once, hc.timed, hc.ticks, hc.space⟩,
    ⟨R, fun g => (hR g).1, fun g => (hR g).2⟩⟩

end Calibrate

/-!
## The same schedule for location-specific diamond noise

The post-gate model is a special case of arbitrary close replacement
channels. Interchanging simultaneous gates preserves the whole map
for the actual locations, including the waits.
-/

section

variable (d : Hardware G J)

theorem Net.powered_seq (u : Net G J A B) (v : Net G J B C) :
    ((u.thenDo v).powered d).adjoint.map =
      (u.powered d).adjoint.map.comp (v.powered d).adjoint.map :=
  LinearMap.ext (pull_comp _ _)

theorem Net.powered_par (u : Net G J A B) (v : Net G J C D) :
    ((u.both v).powered d).adjoint.map =
      pullPair (u.powered d).adjoint.map (v.powered d).adjoint.map :=
  (pullPair_pull _ _).symm

theorem Net.powered_ports (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    ((u.wires i o).powered d).adjoint.map = realign i o (u.powered d).adjoint.map :=
  (realign_pull _ _ _).symm

theorem Reorders.powered {u v : Net G J A B} (h : Reorders u v) :
    (u.powered d).adjoint.map = (v.powered d).adjoint.map := by
  induction h with
  | refl => rfl
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => rw [Net.powered_seq, Net.powered_seq, a, b]
  | par _ _ a b => rw [Net.powered_par, Net.powered_par, a, b]
  | ports _ _ _ a => rw [Net.powered_ports, Net.powered_ports, a]
  | assoc => simp only [Net.powered_seq, LinearMap.comp_assoc]
  | swap => simp only [Net.powered_seq, Net.powered_par, pullPair_comp]
  | spread =>
    simp only [Net.powered_seq, Net.powered_ports]
    exact realign_comp _ _ _ _ _

theorem Reorders.run {u v : Net G J A B} (h : Reorders u v) :
    (v.run (fun _ => true) d).map = (u.run (fun _ => true) d).map :=
  map_of_pull (h.powered d).symm

theorem Implementation.Calibration.close {L : Implementation G H s}
    (c : L.Calibration δ) (hd : 0 ≤ δ) : L.Approximates (2 * δ) := by
  intro g
  have he : (L.body g).ideal.map - (G.gate g).map =
      (↑δ : ℂ) • ((c.residual g).map - (G.gate g).map) := by
    rw [c.identity, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  have hp := ((Diamond.tp (c.complete g)).sub (Diamond.tp (G.complete g))).scale (↑δ : ℂ)
  exact hp.mono (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]; linarith)

theorem Implementation.Schedule.local_output {L : Implementation G H s}
    {u : Net G J A B} (p : L.Schedule u)
    (hl : L.Fits t w) (c : L.Calibration δ) (hd : 0 ≤ δ)
    [Fintype O] [DecidableEq O] {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}
    (h : u.LocalOutput x f ideal q ε) :
    p.rows.net.LocalOutput x f ideal (reducedRate q (2 * δ) s) ε := by
  intro η hη hr d' hh
  have hx := h _ (by positivity : 0 ≤ (s : ℝ) * η + 2 * δ)
    (effective_rate hη hr) _ (hl.contract_close (c.close hd) hη hh)
  rw [Net.noisy, p.orders.run d', L.run_expand]
  exact hx

end

/-!
## One hardware library and a positive common threshold

Reserve a quarter of the smaller of the signed and stochastic
budgets for the exact mixture. The physical slot multiplier appears
only on the actual hardware noise.
-/

section

open PhysicalClock

def jointLimit (m : ℕ) := min (cap m 1) (SignedClock.limit m)

theorem jointLimit_pos (m : ℕ) : 0 < jointLimit m :=
  lt_min (cap_pos _ _) (SignedClock.limit_pos _)

theorem jointLimit_le (m : ℕ) : jointLimit m ≤ 1 :=
  (min_le_left _ _).trans (cap_le_one _ _)

structure JointBackend (G H : Alphabet Q) (m : ℕ) where
  blank : Q
  slots : ℕ
  ticks : ℕ
  width : ℕ
  compiler : Implementation G H slots
  schedule : compiler.Fits ticks width
  calibration : compiler.Calibration (jointLimit m / 4)

namespace JointBackend

theorem exists_of_valid {T : Target.SetUp Q} (h : T.Valid) (hk : G.Bounded b) (m : ℕ) :
    Nonempty (JointBackend G (Target.alphabet T) m) := by
  let : Nonempty Q := ⟨T.blank⟩
  have hp := jointLimit_pos m
  have hn := jointLimit_le m
  obtain ⟨_, _, _, L, hc, ⟨ha⟩⟩ := Calibrate.install (Target.complete T h) hk
    (by positivity : 0 < jointLimit m / 4) (by linarith)
  exact ⟨T.blank, _, _, _, L, hc, ha⟩

variable (Y : JointBackend G H m)

def threshold := reducedRate (jointLimit m) (2 * (jointLimit m / 4)) Y.slots

theorem positive : 0 < Y.threshold :=
  reducedRate_pos _ (by linarith [jointLimit_pos m])

theorem stochastic : Y.slots * Y.threshold + jointLimit m / 4 ≤ cap m 1 := by
  have h : Y.threshold * (Y.slots + 1) = jointLimit m - 2 * (jointLimit m / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hq : jointLimit m ≤ cap m 1 := min_le_left _ _
  linarith [Y.positive, jointLimit_pos m]

variable {u : Net G J A B}

def clock (u : Net G J A B) (ht : u.Timed) (hn : u.events.Nodup) :
    Y.compiler.Schedule u := Implementation.plan Y.blank Y.schedule u ht hn

theorem costs (p : Y.compiler.Schedule u) (hn : u.events.Nodup) (ht : u.Timed) :
    p.rows.net.events.Nodup ∧ p.rows.net.Timed ∧
    p.rows.net.ticks = u.ticks * Y.ticks ∧ p.rows.net.space ≤ u.space * Y.width ∧
    p.rows.net.events.length ≤ u.events.length * Y.slots :=
  ⟨p.orders.events.nodup_iff.mp (Y.schedule.nodup u hn),
    p.orders.timed (Y.schedule.timed_expand u ht),
    p.orders.ticks.symm.trans (Y.schedule.ticks_expand u),
    p.orders.space.trans (Y.schedule.space_expand u),
    p.orders.events.length_eq.symm.trans_le (Y.schedule.volume u)⟩

theorem coherent [Fintype O] [DecidableEq O] (p : Y.compiler.Schedule u)
    {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}
    (h : u.LocalOutput x f ideal (SignedClock.limit m) ε) :
    p.rows.net.LocalOutput x f ideal Y.threshold ε := by
  have hp := jointLimit_pos m
  refine p.local_output Y.schedule Y.calibration (by positivity) ?_
  intro η hη hr
  exact h η hη (hr.trans_le (min_le_right _ _))

end JointBackend

end

section

variable {T X Y Z : Ports}

/-!
## Actual alphabet membership for same-family simulations

A gate family can contain other instructions besides the universal
letters and the three lab operations. The source and every occupied
target location will use that same family.
-/

namespace Alphabet

def UniversalFamily (H : Alphabet Q) :=
  ∃ T : Target.SetUp Q, T.Valid ∧ H.Contains (Target.alphabet T)

theorem universal_target {T : Target.SetUp Q} (h : T.Valid) :
    (Target.alphabet T).UniversalFamily := ⟨T, h, contains_self _⟩

theorem UniversalFamily.dimension (h : H.UniversalFamily) : Nontrivial Q := by
  obtain ⟨_, hT, _⟩ := h
  exact hT.alphabet_size

end Alphabet

theorem JointBackend.exists_of_family (hh : H.UniversalFamily) (hk : G.Bounded b) (m : ℕ) :
    Nonempty (JointBackend G H m) := by
  obtain ⟨T, h, hc⟩ := hh
  let : Nonempty Q := ⟨T.blank⟩
  have hp := jointLimit_pos m
  have hn := jointLimit_le m
  obtain ⟨_, _, _, L, hc, ⟨ha⟩⟩ := Calibrate.install (hc.complete (Target.complete T h)) hk
    (by positivity : 0 < jointLimit m / 4) (by linarith)
  exact ⟨T.blank, _, _, _, L, hc, ha⟩

/-!
## Installing mixed-arity hardware after bounded synthesis

The complete library need not have one primitive for each letter
of a common-arity generating set. The native instructions may
instead realize each such letter by a finite timed circuit.
-/

theorem Alphabet.UniversalFamily.complete (h : H.UniversalFamily) : Script.Complete H := by
  obtain ⟨T, ht, hc⟩ := h
  exact hc.complete (Target.complete T ht)

theorem JointBackend.exists_of_complete (hp : Nonempty Q) (hh : Script.Complete H)
    (hk : G.Bounded b) (m : ℕ) : Nonempty (JointBackend G H m) := by
  have ha := jointLimit_pos m
  have hn := jointLimit_le m
  obtain ⟨_, _, _, L, hc, ⟨hv⟩⟩ :=
    Calibrate.install hh hk (by positivity : 0 < jointLimit m / 4) (by linarith)
  exact ⟨Classical.arbitrary Q, _, _, _, L, hc, hv⟩

/-!
## Stochastic correctness through both alphabet changes

Apply the physical ledger estimate to the actual sparse theorem.
The protected computation uses the same depth as the signed bound.
Account separately for approximation of the source computation.
-/

section

open PhysicalClock

namespace Entrance

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} {V : Alphabet T}
    {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq O] [Fintype O]

theorem Simulation.joint_digits {u : Net K J A B} {v : Net G I A B}
    (h : Simulation P L R u v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    {g : Adapter Q (words F T)} (Y : JointBackend (g.gates G) V m)
    (z : Y.compiler.Schedule (g.expand (physical P L R r v)))
    (x : Wire A Q) (f : Wire B Q → O) :
    z.rows.Accurate (g.load (repetition S r x)) (f ∘ R.ballot r B ∘ g.read)
      (expected u x f) Y.threshold ε := by
  have hn : (g.expand (physical P L R r v)).Numbered := by
    constructor
    · rw [g.events]
      exact h.packed.once
    rw [g.events]
    exact h.packed.covered
  have hq := jointLimit_pos m
  have hu := jointLimit_le m
  have hg := Y.calibration.transfer z hn (g.load (repetition S r x))
    (f ∘ R.ballot r B ∘ g.read) (expected_dist v x f)
    (locate P L R r v) (once P L R r v) 1
    (fun F hF _ hM => sparse_digits P L R g l hc hl hr ha v hv x f F hF hM)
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

end Entrance

end

/-!
## One deployment for both noise guarantees

The clock and all locations precede the input, readout and hardware
faults. The recorded joint law and location-specific diamond channels
are separate alternatives with a common strictly positive threshold.
-/

namespace Entrance

structure JointCompiled {T : Ports} {V : Alphabet T} {I : Type} [DecidableEq I]
    (u : Net K J A B) (z : Rows V I C D)
    (load : Wire A Q → Wire C T) (read : Wire D T → Wire B Q)
    (w d s m t p a k r b : ℕ) (q ε : ℝ) : Prop where
  once : z.net.events.Nodup
  timed : z.net.Timed
  cost : Estimate u z.net w d s m t p a k r b (min ε 1)
  robust : ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.Accurate (load x) (f ∘ read) (expected u x f) q ε ∧
    z.net.LocalOutput (load x) (f ∘ read) (expected u x f) q ε

section

variable {U : Alphabet X} {V : Alphabet T} {I : Type}
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem joint_bill (Y : JointBackend (g.gates G) V m)
    (P : Y.compiler.Schedule (g.expand z))
    (hn : z.events.Nodup) (ht : z.Timed)
    (h : Resources (a.expand u) z w d s m t p ε) :
    P.rows.net.events.Nodup ∧ P.rows.net.Timed ∧
      Estimate u P.rows.net w d s m t p
        (Fintype.card E * Fintype.card F) Y.slots Y.ticks
        (Fintype.card E * (Fintype.card F * Y.width)) ε := by
  obtain ⟨hn', ht', he, hs, hv⟩ := Y.costs P (by rw [g.events]; exact hn)
    ((g.timed z).mpr ht)
  refine ⟨hn', ht', change_bill h (grid_card _ _) (grid_card _ _)
    (congrArg List.length (a.events u)) (a.ticks u) (a.space u)
    (grid_card _ _).le (grid_card _ _).le ?_ ?_ ?_⟩
  · rw [g.events] at hv
    exact hv
  · rw [g.ticks] at he
    exact he.le
  rw [g.space, Nat.mul_assoc] at hs
  exact hs

end

variable {U : Alphabet X} {V : Alphabet T} {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty E] [Nonempty A] [Nonempty B]

theorem Simulation.deploy_both {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : Simulation P L R (a.expand u) v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : JointBackend (g.gates G) V m)
    (P' : Y.compiler.Schedule (g.expand (physical P L R r v))) :
    JointCompiled u P'.rows
      (g.load ∘ repetition S r ∘ a.load)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := joint_bill Y P' h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hg := h.joint_digits l hc hl hr ha hv he Y P' (a.load x) (f ∘ a.read)
  have hx := h.guarded g l hc hl hr ha hv (a.load x) (f ∘ a.read) he
  rw [a.expected] at hg hx
  exact ⟨hg, Y.coherent P' (Net.LocalOutput.unroll (L := G.guard g) hx)⟩

end Entrance

end

/-!
## The physical noise experiment of Definition 8

Each path is weighted on the occupied locations. Conditional on the
whole path a single CPTP map acts on the damaged outputs in each
time step. Both conclusions use the unhalved distance of page 1223.
-/

section

open SupportedChannel PhysicalClock

namespace Rows

variable [DecidableEq J] [DecidableEq O] (z : Rows G J A B)

def sampled (x : Wire A Q) (f : Wire B Q → O) (η : ℝ)
    (d : ∀ F, z.Strategy F) : O → ℝ :=
  independent η fun F => born f ((d F).channel.map (Entrance.density x))

variable [Fintype O] {z} {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}

theorem Accurate.recorded (h : z.Accurate x f ideal q (ε / 2))
    {Ω : Type} [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω)
    (hp : ∀ i, p.rates i ≤ q) (d : ∀ F, Ω → z.Strategy F) :
    IsProbDist (z.law x f p d) ∧ Entrance.variation (z.law x f p d) ideal ≤ ε := by
  obtain ⟨ho, he⟩ := h Ω p hp d
  exact ⟨ho, Entrance.variation_le he⟩

theorem Accurate.sampled (h : z.Accurate x f ideal q (ε / 2))
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hr : η < q) (d : ∀ F, z.Strategy F) :
    IsProbDist (z.sampled x f η d) ∧ Entrance.variation (z.sampled x f η d) ideal ≤ ε := by
  rw [Rows.sampled, independent_eq h₀ h₁]
  exact h.recorded (coins _ η h₀ h₁) (fun _ => hr.le) (fun F _ => d F)

end Rows

theorem Net.LocalOutput.physical [Fintype O] [DecidableEq O]
    {u : Net G J A B} {x : Wire A Q} {f : Wire B Q → O} {ideal : O → ℝ}
    (h : u.LocalOutput x f ideal q (ε / 2)) (h₀ : 0 ≤ η) (hr : η < q)
    (d : PostGate G J) (hd : d.Within η) :
    let out := u.noisy d.after (Entrance.density x) f
    IsProbDist out ∧ Entrance.variation out ideal ≤ ε := by
  obtain ⟨ho, he⟩ := h η h₀ hr d.after (hd.close h₀)
  exact ⟨ho, Entrance.variation_le he⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {I J : Type}

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

/-!
## Universal compilation with one schedule for two noise models

The hardware library and noise rate precede every source dimension,
source alphabet, computation and tolerance. Both guarantees concern
the actual schedule over the target alphabet.
-/

section

local instance jrjoint2004Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem joint_registers_of_complete {T F : Ports} [Nonempty F]
    (W : Alphabet T) (hn : Nonempty T) (h : Script.Complete W)
    (g : Adapter (fieldPorts 17) (words F T)) :
    ∃ Y : JointBackend (g.gates G₁) W Count, 0 < Y.threshold ∧
      ∀ (X E : Ports) [Nonempty E] (a : Adapter X (words E Q₁)) (b : ℕ),
      ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I
        (grid (LevelReduction.region Sites r (grid A E)) F)
        (grid (LevelReduction.region Sites r (grid B E)) F)),
        Entrance.JointCompiled u z (g.load ∘ Entrance.repetition Sites r ∘ a.load)
          (a.read ∘ sourceDecoder.ballot r (grid B E) ∘ g.read)
          w d (Fintype.card Sites) Count Period Storage
          (Fintype.card E * Fintype.card F) Y.slots Y.ticks
          (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨Y⟩ := JointBackend.exists_of_complete hn h
    (g.bounded (polynomial_bounded 17)) Count
  refine ⟨Y, Y.positive, ?_⟩
  intro X E _ a b
  obtain ⟨_, _, w, d, hw, hs⟩ := universal_source (b * Fintype.card E)
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨I, v, r, hv⟩ := hs _ (a.bounded hk) J _ _ (a.expand u) ((a.timed u).mpr ht) ε he
  let z := g.expand (Entrance.physical sourceBook sourceLoader sourceDecoder r v)
  let e := Y.clock z ((g.timed _).mpr hv.clock)
    (by rw [g.events]; exact hv.packed.once)
  let U := Entrance.Occurrence sourceBook sourceLoader sourceDecoder r v
  refine ⟨r, Ports.of (U × Fin Y.slots), e.rows, ?_⟩
  exact hv.deploy_both (c := polynomialCoding frame positive radius)
    (frame.full_rule positive radius Thirteen.single) (frame.polynomial_margin positive radius)
    (frame.full_writes positive radius Thirteen.single)
    (frame.full_correct positive radius Thirteen.single)
    (frame.full_aligned positive radius Thirteen.single) (polynomial_complete _) he Y e

theorem joint_registers {T F : Ports} [Nonempty F]
    (W : Target.SetUp T) (h : W.Valid) (g : Adapter (fieldPorts 17) (words F T)) :
    ∃ Y : JointBackend (g.gates G₁) (Target.alphabet W) Count, 0 < Y.threshold ∧
      ∀ (X E : Ports) [Nonempty E] (a : Adapter X (words E Q₁)) (b : ℕ),
      ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I
        (grid (LevelReduction.region Sites r (grid A E)) F)
        (grid (LevelReduction.region Sites r (grid B E)) F)),
        Entrance.JointCompiled u z (g.load ∘ Entrance.repetition Sites r ∘ a.load)
          (a.read ∘ sourceDecoder.ballot r (grid B E) ∘ g.read)
          w d (Fintype.card Sites) Count Period Storage
          (Fintype.card E * Fintype.card F) Y.slots Y.ticks
          (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε :=
  joint_registers_of_complete _ ⟨W.blank⟩ (Target.complete W h) g

end

/-!
## Recorded stochastic and local diamond thresholds for finite registers

Both dimension-changing encoders are constructed. For unequal
dimensions the physical input is a specified repeated register
encoding. The readout decodes the same digits after the timed vote.
-/

section

local instance jrjoint1758Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem joint_finite {T : Ports} (W : Target.SetUp T) (hw : W.Valid) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (q : ℝ), 0 < q ∧
      ∀ (X : Ports) [Nonempty X], ∃ a : Adapter X (words X Q₁),
      ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet X, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I
        (grid (LevelReduction.region Sites r (grid A X)) Q₁)
        (grid (LevelReduction.region Sites r (grid B X)) Q₁)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A X) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B X → O),
          let x' := g.load (Entrance.repetition Sites r (a.load x))
          let f' := f ∘ a.read ∘ sourceDecoder.ballot r (grid B X) ∘ g.read
          z.Accurate x' f' (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput x' f' (Entrance.expected u x f) q (ε / 2) := by
  have hd : Nontrivial (fieldPorts 17).Carrier := inferInstanceAs (Nontrivial (ZMod 17))
  obtain ⟨g⟩ := indicator_adapter (fieldPorts 17) T hw.alphabet_size
  obtain ⟨Y, hy, hs⟩ := joint_registers W hw g
  refine ⟨g, Y.threshold, hy, ?_⟩
  intro X _
  obtain ⟨a⟩ := indicator_adapter X (fieldPorts 17) hd
  refine ⟨a, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs X X a b
  let l := Fintype.card X * (Fintype.card (fieldPorts 17) * Y.width)
  refine ⟨(Entrance.charges w d Storage Period Count l Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.once, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

end

/-!
## A single qubit circuit for both error models

Inputs are repeated physical bits. A fixed positive threshold and
fixed polynomial factors suffice for all bounded mixed source gates.
The exposed joint draw contains only live occurrence numbers.
-/

section

local instance jrjoint2383Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

local instance jrjoint34one : Nonempty LevelReduction.one.Carrier :=
  inferInstanceAs (Nonempty Unit)

local instance jrjoint34five : Nonempty five.Carrier := inferInstanceAs (Nonempty (Fin 5))

theorem joint_qubits_of_complete (W : Alphabet bit) (h : Script.Complete W) :
    ∃ Y : JointBackend (panel.gates G₁) W Count, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        Entrance.JointCompiled u z (supply r) (tallyBits r B)
          w d 13 Count Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε := by
  obtain ⟨Y, hy, hall⟩ := joint_registers_of_complete W ⟨false⟩ h panel
  refine ⟨Y, hy, fun b => ?_⟩
  obtain ⟨w, d, hw, hs⟩ := hall bit LevelReduction.one liftBit b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hs K hk J A B u ht ε he
  rw [supply_eq, show Fintype.card LevelReduction.one = 1 by decide,
    show Fintype.card five = 5 by decide, show Fintype.card Sites = 13 by decide,
    Nat.one_mul, Nat.one_mul] at hz
  exact ⟨r, I, z, hz⟩

theorem joint_mixed_of_complete (W : Alphabet bit) (hw : Script.Complete W) :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows W I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
          z.Accurate (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q
            (ε / 2) := by
  obtain ⟨Y, hy, hs⟩ := joint_qubits_of_complete W hw
  refine ⟨Y.threshold, hy, fun b => ?_⟩
  obtain ⟨w, d, _, hall⟩ := hs b
  refine ⟨(Entrance.charges w d Storage Period Count (5 * Y.width) Y.ticks Y.slots).increase, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hall K hk J A B u ht (ε / 2) (by positivity)
  exact ⟨r, I, z, hz.once, hz.timed, (hz.cost.budget (by positivity)).half he, hz.robust⟩

theorem joint_qubits (W : Target.SetUp bit) (h : W.Valid) :
    ∃ Y : JointBackend (panel.gates G₁) (Target.alphabet W) Count, 0 < Y.threshold ∧
      ∀ b : ℕ, ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        Entrance.JointCompiled u z (supply r) (tallyBits r B)
          w d 13 Count Period Storage 5 Y.slots Y.ticks (5 * Y.width) Y.threshold ε :=
  joint_qubits_of_complete _ (Target.complete W h)

theorem joint_mixed (W : Target.SetUp bit) (hw : W.Valid) :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
          z.Accurate (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q (ε / 2) ∧
          z.net.LocalOutput (supply r x) (f ∘ tallyBits r B) (Entrance.expected u x f) q
            (ε / 2) :=
  joint_mixed_of_complete _ (Target.complete W hw)

end

/-!
## One end-to-end simulation for probabilistic and general noise

The first conclusion allows any recorded locally stochastic law and
one arbitrary joint channel of each tick on the struck outputs and an
environment that persists between ticks.
The second uses the tensor product model of Section 8. The hardware
letters, waits, fresh blanks and discards are those of Section 9.
-/

section

local instance jrjoint2822Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem theorem14_joint (K W : Target.SetUp bit) (hk : K.Valid) (hw : W.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet W) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := z.law (supply r x) (f ∘ tallyBits r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate (Target.alphabet W) I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨q, hq, hs⟩ := joint_mixed W hw
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hd.physical⟩

/-- The probabilistic conclusion over the same universal letters with
the blank, discard and wait operations. No code supplied by the user
or assumed local correction criterion enters this theorem. -/
theorem theorem12_qubits (K : Target.SetUp bit) (hk : K.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows (Target.alphabet K) I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        ∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
        ∀ d : ∀ F, z.Strategy F,
          let out := z.sampled (supply r x) (f ∘ tallyBits r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨q, C, hq, hs⟩ := theorem14_joint K K hk hk
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ := hs J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f η h₀ h₁ hr d
  dsimp only [Rows.sampled]
  rw [independent_eq h₀ h₁]
  exact (hz x O f).1 Unit (coins _ η h₀ h₁) (fun _ => hr.le) (fun F _ => d F)

end

/-!
## The threshold on the actual elementary operations of G₂

The inputs are literal copies of the source bits. The cost is
charged after the placement into one-, two- and three-qubit
locations. The threshold is chosen before the source alphabet.
-/

section

local instance btcss1699Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem css_mixed :
    ∃ q : ℝ, 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ K : Alphabet bit, K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net u.space ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := z.law (supply r x) (f ∘ tallyBits r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
          ∀ d : ∀ F, z.Strategy F,
          let out := z.sampled (supply r x) (f ∘ tallyBits r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate CSSGates.alphabet I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨q, hq, hs⟩ := joint_mixed_of_complete CSSGates.alphabet CSSGates.complete
  refine ⟨q, hq, ?_⟩
  intro b
  obtain ⟨C, hall⟩ := hs b
  refine ⟨C, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ := hall K hk J A B u ht ε he
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun _ _ => hs.recorded, fun _ => hs.sampled, fun _ => hd.physical⟩

end

/-!
## Theorem 14 for the explicit CSS target

The source uses any Definition 19 family. The target is exactly
the native operations of section 5.2 with the one-site idle of
Definition 5. The same physical schedule satisfies the independent
path sum, its recorded extension and the signed local bound.
-/

section

local instance btcss1618Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

theorem theorem14_css (K : Target.SetUp bit) (hk : K.Valid) :
    ∃ (q : ℝ) (C : Entrance.Budget), 0 < q ∧
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source K) J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows CSSGates.alphabet I (bundle r A) (bundle r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A bit) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B bit → O),
        (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.net.Live Ω),
          (∀ i, p.rates i ≤ q) → ∀ d : ∀ F, Ω → z.Strategy F,
          let out := z.law (supply r x) (f ∘ tallyBits r B) p d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η ≤ 1 → η < q →
          ∀ d : ∀ F, z.Strategy F,
          let out := z.sampled (supply r x) (f ∘ tallyBits r B) η d
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
        (∀ η : ℝ, 0 ≤ η → η < q →
          ∀ d : PostGate CSSGates.alphabet I, d.Within η →
          let out := z.net.noisy d.after (Entrance.density (supply r x)) (f ∘ tallyBits r B)
          IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨q, hq, hs⟩ := css_mixed
  obtain ⟨C, hall⟩ := hs (Fintype.card K.arity)
  refine ⟨q, C, hq, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Target.source_ports hk u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (Target.source_bounded hk) J A B u ht ε he
  rw [(Target.source_width u).1] at hc
  exact ⟨r, I, z, hn, ht', hc, hz⟩

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
