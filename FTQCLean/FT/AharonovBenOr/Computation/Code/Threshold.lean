/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.GateSpread
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Threshold

/-!
# The one-pass rectangle and Theorems 12 and 13

The rectangle with a single recovery pass on correctable inputs, and the threshold theorems for a
computation code with clean correction and a universal gate set.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## Exact logical action of the scheduled noisy gate on a reference
-/

section

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem gate_channel (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity) :
    let z := h.gateRows r g
    ∀ (F : Finset z.net.Live), F.card ≤ k →
    ∀ d : z.Fault F, let K := z.operate (z.flags F) d
    ((compareBlocks h.code h.recovery W.arity).comp (K.comp D)).map =
      (KrausFamily.single g.val.val).map := by
  let _ := h.universal.alphabet_size
  intro z F hn d K
  have ht : (KrausFamily.single g.val.val).IsTP :=
    Target.Instruction.tp (T := W) (.apply g)
  refine line_agreement (fun _ => W.blank)
    ((h.range.compare_tp _).comp ((z.operate_tp _ d).comp hd)) ht g.val.val
    (fun i => ?_) (fun _ => ⟨1, (one_smul _ _).symm⟩)
  let Y := Submodule.span ℂ ({g.val.val} : Set (Act Q W.arity W.arity))
  have hg : g.val.val ∈ Y := Submodule.subset_span (Set.mem_singleton _)
  have he := h.corrects.correlated_cut (show k ≤ q by omega)
    (h.physical_gate g hr hq hg F hn d i.2.1) i.1 (hs i.2.2)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
  rw [Matrix.mul_assoc] at ha
  exact ⟨a, ha.symm⟩

theorem gate_reference (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity) :
    let z := h.gateRows r g
    ∀ (F : Finset z.net.Live), F.card ≤ k →
    ∀ (d : z.Fault F) (ρ : Act Q (side W.arity R) (side W.arity R)),
    let K := z.operate (z.flags F) d
    withReference ((compareBlocks h.code h.recovery W.arity).comp (K.comp D)) ρ =
      withReference (KrausFamily.single g.val.val) ρ := by
  intro z F hn d ρ K
  rw [withReference, withReference, ← forward_product, ← forward_product,
    h.gate_channel g hr hq hd hs F hn d]

end Definition20

end

/-!
## The printed single recovery pass for correctable inputs

For unit spread and correctable inputs, the sum charged to the
gate is bounded by the actual faults in this rectangle alone.
-/

section

theorem group_correlated (c : Code Q S) {M : Act Q (grid A S) A}
    (hm : M ∈ neighborhood (blocksOf A S) k (KrausFamily.single (c.columns A))) :
    groupOutputs M ∈ correlated c k A := by
  let V := correlated c k A
  refine Submodule.span_induction (p := fun H _ => groupOutputs H ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) hm
  rintro _ ⟨s, hs, d, b, _, rfl⟩
  rw [KrausFamily.single_op, patch_factor, group_error]
  exact Submodule.subset_span ⟨_, factors_write c hs d b, rfl⟩

theorem block_apply (M : Act Q S S) (T : Act Q S one) :
    (show Mat (words S Q) (words S Q) from M) * outputBlock T = outputBlock (M * T) :=
  Matrix.submatrix_mul_equiv M T (Equiv.refl _) (Equiv.refl _) (oneBasis Q).symm

theorem stacked_apply (H : A → Act Q S S) (R : A → Act Q S one) :
    bank (Q := words S Q) (X := words S Q) H * bank (fun i => outputBlock (R i)) =
    bank (fun i => outputBlock (H i * R i)) :=
  (bank_mul (Q := words S Q) (X := words S Q) H (fun i => outputBlock (R i))).trans
    (congrArg bank (funext fun i => block_apply (H i) (R i)))

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem first_pass (g : W.letters) {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y)
    (hk : k + n ≤ q) {M : Act Q (grid W.arity S) (grid W.arity S)}
    (hm : Branch (h.guarded 0 g) n M)
    {T : Act Q (grid W.arity S) W.arity} (ht : groupOutputs T ∈ correlated h.code k W.arity) :
    groupOutputs (M * T) ∈ (cut h.code n).sent Y := by
  let _ := h.universal.alphabet_size
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs h.recovery W.arity).split hp
  rw [group_mul, blocks_mul, he, Matrix.mul_assoc]
  let V := (cut h.code ((∑ i, w i) + b)).sent Y
  refine Submodule.span_induction (p := fun N _ =>
    blocks R * (bank H * N) ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    choose X hx e using hl
    rw [funext e, stacked_apply H X]
    have lt : ∀ i, w i ≤ ∑ j, w j :=
      fun i => single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have ht' : ∀ i, H i * X i ∈ sector h.code (w i) :=
      fun i => h.unit_spread (by have := lt i; omega) (hh i) (hx i)
    have hy := (h.gateSpread rfl g).columns hg (h.realizes g) hr ht'
      (show b + ∑ i, w i ≤ (∑ i, w i) + b by omega) (by omega)
    rw [mul_one] at hy
    exact hy
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul, Matrix.mul_smul]
  exact V.smul_mem a hx

end Definition20

end

/-!
## Clean parallel recovery preserves the logical channel on correlated inputs
-/

section

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.clean_columns [Nonempty A] (hc : Corrects c q u) (hk : k ≤ q)
    {M : Act Q (grid A S) (grid A S)} (hm : Branch (parallelRecovery u A) 0 M)
    {T : Act Q (grid A S) A} (ht : groupOutputs T ∈ correlated c k A) :
    ∃ a : ℂ, M * T = a • c.columns A := by
  obtain ⟨w, H, hw, hh, he⟩ := (parallel_runs u A).split hm
  have h₀ : ∀ i, w i = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans hw.le)
  let X := bank (fun _ : A => outputBlock c.embed)
  let V := Submodule.span ℂ ({X} : Set (Matrix (Wire A (words S Q)) (Wire A Q) ℂ))
  have hy : groupOutputs (M * T) ∈ V := by
    rw [group_mul, he]
    refine Submodule.span_induction (p := fun N _ => bank H * N ∈ V) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨L, hl, rfl⟩
      choose R hr e using hl
      choose a ha using fun i => hc.restored hk (h₀ i ▸ hh i : Branch u 0 (H i)) (hr i)
      have hv : bank H * bank L = (∏ i, a i) • X := by
        rw [funext e, stacked_apply H R]
        simp_rw [ha]
        ext x y
        change (∏ i, a i * c.embed (x i) ((oneBasis Q).symm (y i))) =
          (∏ i, a i) * ∏ i, c.embed (x i) ((oneBasis Q).symm (y i))
        exact prod_mul_distrib
      exact Submodule.mem_span_singleton.mpr ⟨_, hv.symm⟩
    · simp
    · intro a b _ _ ha hb
      rw [Matrix.mul_add]
      exact V.add_mem ha hb
    intro a x _ hx
    rw [Matrix.mul_smul]
    exact V.smul_mem a hx
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨a, ?_⟩
  have e := congrArg flattenOutputs ha.symm
  rw [flat_group] at e
  exact e

theorem Corrects.parallel_channel [Nonempty Q] [Nonempty A]
    (hc : Corrects c q u) (hk : k ≤ q) {D : Device Q A (grid A S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated c k A) :
    ((parallelRecovery u A).ideal.comp D).map = (KrausFamily.single (c.columns A)).map := by
  have hg : (KrausFamily.single (c.columns A)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, c.columns_gram]
  exact line_agreement (fun _ => Classical.arbitrary Q)
    ((parallelRecovery u A).ideal_tp.comp hd) hg (c.columns A)
    (fun i => hc.clean_columns hk (ideal_branch _ i.1) (hs i.2))
    (fun _ => ⟨1, (one_smul _ _).symm⟩)

end

/-!
## The single recovery and gate of the published rectangle
-/

section

theorem Code.columns_tp (c : Code Q S) (A : Ports) :
    (KrausFamily.single (c.columns A)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, c.columns_gram]

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q ℓ)

def step (g : W.letters) :=
  rectangle h.recovery (h.procedure g) h.universal.fan_in

theorem step_timed (g : W.letters) : (h.step g).Timed := by
  let _ := h.universal.fan_in
  exact ⟨parallel_timed h.repairTime W.arity, h.timed g⟩

def stepRows (g : W.letters) := schedule (h.step g) (h.step_timed g)

theorem step_channel (g : W.letters) (hk : k ≤ q)
    {D : Device Q W.arity (grid W.arity S)} (hd : D.IsTP)
    (hs : ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity) :
    ((h.step g).ideal.comp D).map =
      (KrausFamily.single (h.code.columns W.arity * g.val.val)).map := by
  let _ := h.universal.fan_in
  let _ := h.universal.alphabet_size
  let E := KrausFamily.single (h.code.columns W.arity)
  let K := (parallelRecovery h.recovery W.arity).ideal
  have he : (K.comp D).map = E.map := h.corrects.parallel_channel hk hd hs
  apply LinearMap.ext
  intro M
  change (((h.procedure g).ideal.comp K).comp D).map M = _
  rw [KrausFamily.map_comp, KrausFamily.map_comp, ← KrausFamily.map_comp K D,
    he, ← KrausFamily.map_comp]
  exact LinearMap.congr_fun (h.realizes g).channel M

theorem step_encoded (g : W.letters) :
    ((h.step g).ideal.comp (KrausFamily.single (h.code.columns W.arity))).map =
      (KrausFamily.single (h.code.columns W.arity * g.val.val)).map :=
  h.step_channel g (Nat.zero_le _) (h.code.columns_tp _)
    (fun _ => columns_correlated _ _ _)

theorem probe_blocks [Nonempty Q] {D : Device Q W.arity (grid W.arity S)}
    (hin : Deviation (blocksOf W.arity S) (fun _ => k)
      (probe D) (probe (KrausFamily.single (h.code.columns W.arity)))) :
    ∀ i, groupOutputs (D.op i) ∈ correlated h.code k W.arity :=
  fun i => group_correlated h.code (probe_support hin i)

end Definition20

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

/-!
## Removing multiplicative constants in the printed resource estimate

For nontrivial error budgets and a logarithm of at least two, an
increased constant exponent absorbs both the coefficient and the
regularization of the logarithm. At argument one the bare positive
power would bound the duration of a nonempty circuit by zero.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {T X Y Z : Ports}

namespace Entrance

theorem log_window {v : ℕ} (hv : 0 < v) (he : 0 < ε) (hb : ε ≤ 2)
    (hl : 2 ≤ Real.log (v / ε)) :
    0 ≤ logSize v ε ∧ logSize v ε ≤ 2 * Real.log (v / ε) := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0 : ℝ) < min ε (1 / 2) := by positivity
  have h₁ : ε / 4 ≤ min ε (1 / 2) := le_min (by linarith) (by linarith)
  have h₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) v)
    (by positivity : 0 < ε / 4) h₁
  rw [div_div_eq_mul_div, mul_div_right_comm] at h₂
  have hh := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by positivity) (by norm_num), show (4 : ℝ) = 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at hh
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith [min_le_right ε ((1 : ℝ) / 2)]))
  unfold logSize
  linarith [Real.log_two_lt_d9]

def Polylog.exponent (p : Polylog) : ℕ :=
  ⌈p.factor * (2 : ℝ) ^ p.degree⌉₊ + p.degree

theorem Polylog.exponent_pos (p : Polylog) : 0 < p.exponent :=
  Nat.add_pos_right _ p.degree_pos

theorem Polylog.plain (p : Polylog) {v : ℕ} (hv : 0 < v) (he : 0 < ε) (hb : ε ≤ 2)
    (hl : 2 ≤ Real.log (v / ε)) :
    p.cost v ε ≤ Real.log (v / ε) ^ p.exponent := by
  obtain ⟨hp, hu⟩ := log_window hv he hb hl
  have hlog : 0 ≤ Real.log (v / ε) := by linarith
  let n := ⌈p.factor * (2 : ℝ) ^ p.degree⌉₊
  have hn : p.factor * (2 : ℝ) ^ p.degree ≤ Real.log (v / ε) ^ n := by
    refine (Nat.le_ceil _).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num) hl n))
    change (n : ℝ) ≤ 2 ^ n
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  unfold Polylog.cost
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu _) p.pos.le).trans ?_
  rw [mul_pow, ← mul_assoc, exponent, pow_add]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem Budget.Holds.plain {U : Alphabet T} {I : Type} {n : ℕ}
    {u : Net G J A B} {z : Net U I C D} {Y : Budget}
    (h : Y.Holds u z n ε) (he : 0 < ε) (hb : ε ≤ 2)
    (hl : 2 ≤ Real.log (u.events.length / ε)) :
    (z.space : ℝ) ≤ n * Real.log (u.events.length / ε) ^ Y.space.exponent ∧
    (z.ticks : ℝ) ≤ u.ticks * Real.log (u.events.length / ε) ^ Y.time.exponent ∧
    (z.events.length : ℝ) ≤ u.events.length *
      Real.log (u.events.length / ε) ^ Y.size.exponent :=
  ⟨h.space.trans (mul_le_mul_of_nonneg_left (Y.space.plain u.events_pos he hb hl)
      (by positivity)),
    h.time.trans (mul_le_mul_of_nonneg_left (Y.time.plain u.events_pos he hb hl)
      (by positivity)),
    h.size.trans (mul_le_mul_of_nonneg_left (Y.size.plain u.events_pos he hb hl)
      (by positivity))⟩

theorem bare_time_zero (z : Net G J A B) (t : ℕ) (hd : 0 < d) :
    ¬ (z.ticks : ℝ) ≤ t * Real.log (1 / 1) ^ d := by
  have hp : (0 : ℝ) < z.ticks := by exact_mod_cast z.ticks_pos
  simpa [zero_pow hd.ne'] using hp.ne'

end Entrance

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
## Theorems 12 and 13 from clean correction and universal letters

The code used for execution may differ from the supplied one.
The existence proof needs only the latter's clean range clause.
It derives both laboratory operations and chooses a single clock
for the two stated physical models.
-/

section

local instance rcqudit2019Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open ComputationCode

/-- Both existential conclusions for a family consisting of
Definition 19 gates, the allowed ancillary operations and possibly
additional square unital gates. The supplied recovery has no noisy
correctness premise. The output alphabet is the input family with
the one-wire waits of Definition 5. -/
theorem theorem12_13 {T : Ports} (G : Alphabet T) (W : Target.SetUp T)
    (hw : W.Valid) (hu : Letters G W) (hb : Basic W G) (c : RangeWitness G.clocked) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ), 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters b).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows G.clocked I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
          let y := Entrance.copies Sites T Q₁ r x
          let report := f ∘ readQudits g a r B
          (η ≤ 1 → ∀ d : ∀ F, z.Strategy F,
            let out := z.sampled y report η d
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) ∧
          (∀ d : PostGate G.clocked I, d.Within η →
            let out := z.net.noisy d.after (Entrance.density y) report
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε) := by
  obtain ⟨g, a, q, hq, hs⟩ := repeated_mixed G.clocked (c.available hb hw hu)
  refine ⟨g, a, q, hq, ?_⟩
  intro b
  obtain ⟨C, hall⟩ := hs (max 1 b)
  refine ⟨C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨hA, hB⟩ := Alphabet.letters_ports u
  obtain ⟨r, I, z, hn, ht', hc, hz⟩ :=
    hall _ (G.letters_bounded b) J A B u ht ε he
  rw [(Alphabet.letters_width u).1] at hc
  refine ⟨r, I, z, hn, ht', hc, ?_⟩
  intro x O _ _ f η h₀ hr
  obtain ⟨hs, hd⟩ := hz x O f
  exact ⟨fun h₁ => hs.sampled h₀ h₁ hr, hd.physical h₀ hr⟩

end

/-!
## Existence in Theorems 12 and 13 for computation codes

The statements use the elementary gate types of page 1223 and
Definition 19. The existential witness is built by the alternative
universal compilation argument. Its correctness is independent of
the proposed induction over the given code's own schedule.
-/

section

local instance rcqudit3307Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

attribute [local irreducible] SignedClock.limit

local notation "G₁" => polynomialAlphabet 17
local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)
local notation "Count" => frame.boundarySlots positive radius Thirteen.single
local notation "Period" => Entrance.cycleTime sourceLoader sourceDecoder frame.machineTime
local notation "Storage" => Entrance.workspace sourceLoader sourceDecoder synchronized.capacity

open ComputationCode

/-- The independent path experiment of Definition 8 with arbitrary
joint noise on each tick, chosen using the entire path. -/
theorem theorem12 {T S : Ports} {e ℓ : ℕ} (G : Alphabet T) (W : Target.SetUp T)
    (hb : Basic W G) (c : Definition20 G W S e ℓ) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ), 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters b).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows G.clocked I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
          let y := Entrance.copies Sites T Q₁ r x
          let report := f ∘ readQudits g a r B
          η ≤ 1 → ∀ d : ∀ F, z.Strategy F,
            let out := z.sampled y report η d
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨g, a, q, hq, hs⟩ := theorem12_13 G W c.universal c.uses hb c.clean
  refine ⟨g, a, q, hq, ?_⟩
  intro b
  obtain ⟨C, hC⟩ := hs b
  refine ⟨C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, hz, hc, hy⟩ := hC J A B u ht ε he
  refine ⟨r, I, z, hn, hz, hc, ?_⟩
  intro x O _ _ f η h₀ hr
  exact (hy x O f η h₀ hr).1

/-- The tensor-local general model of equations (2.3) and (2.4).
The regularized estimate holds for every positive tolerance. In
the large-ratio regime the bare printed powers also hold. -/
theorem theorem13 {T S : Ports} {e ℓ : ℕ} (G : Alphabet T) (W : Target.SetUp T)
    (hb : Basic W G) (c : Definition20 G W S e ℓ) :
    ∃ (g : Adapter Q₁ (words Q₁ T)) (a : Adapter T (words T Q₁))
      (q : ℝ), 0 < q ∧ ∀ b : ℕ, ∃ C : Entrance.Budget,
      ∀ (J : Type) (A B : Ports) (u : Net (G.letters b).clocked J A B), u.Timed →
      ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Rows G.clocked I (ports T r A) (ports T r B)),
        z.net.events.Nodup ∧ z.net.Timed ∧ C.Holds u z.net (Fintype.card A) ε ∧
        (ε ≤ 2 → 2 ≤ Real.log (u.events.length / ε) →
          (z.net.space : ℝ) ≤ Fintype.card A *
            Real.log (u.events.length / ε) ^ C.space.exponent ∧
          (z.net.ticks : ℝ) ≤ u.ticks * Real.log (u.events.length / ε) ^ C.time.exponent ∧
          (z.net.events.length : ℝ) ≤ u.events.length *
            Real.log (u.events.length / ε) ^ C.size.exponent) ∧
        ∀ (x : LevelReduction.Wire A T) (O : Type) [Fintype O] [DecidableEq O]
          (f : LevelReduction.Wire B T → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
          let y := Entrance.copies Sites T Q₁ r x
          let report := f ∘ readQudits g a r B
          ∀ d : PostGate G.clocked I, d.Within η →
            let out := z.net.noisy d.after (Entrance.density y) report
            IsProbDist out ∧ Entrance.variation out (Entrance.expected u x f) ≤ ε := by
  obtain ⟨g, a, q, hq, hs⟩ := theorem12_13 G W c.universal c.uses hb c.clean
  refine ⟨g, a, q, hq, ?_⟩
  intro b
  obtain ⟨C, hC⟩ := hs b
  refine ⟨C, ?_⟩
  intro J A B u ht ε he
  obtain ⟨r, I, z, hn, hz, hc, hy⟩ := hC J A B u ht ε he
  refine ⟨r, I, z, hn, hz, hc, hc.plain he, ?_⟩
  intro x O _ _ f η h₀ hr
  exact (hy x O f η h₀ hr).2

end

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
