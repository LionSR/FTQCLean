/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.RegisterPrograms
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Program
import FTQCLean.FT.AharonovBenOr.Network.Channel.DiamondNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Channel.Dilation.Stinespring

/-!
# Synthesis of unitaries and channels with timed programs

Words of generators as timed physical programs, the clock of a synthesis, and channels compiled
through a Stinespring dilation on a work register.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

namespace Program

/-!
## Exact implementation and resource bounds for generator words

Only the time and location budgets add between consecutive
programs. The space charge is uniform in the word length.
-/

section

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}

structure Within (P : Program G L M) (w t : ℕ) : Prop where
  space : P.space ≤ w
  time : P.time ≤ t
  size : P.size ≤ t

theorem Within.seq {P : Program G L M} {R : Program G M N} {w t u : ℕ}
    (hp : P.Within w t) (hr : R.Within w u) : (P.seq R).Within w (t + u) := by
  refine ⟨max_le hp.space hr.space, Nat.add_le_add hp.time hr.time, ?_⟩
  change (P.net.events ++ R.net.events).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add hp.size hr.size

variable [Fintype X] [DecidableEq X]

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

def Available (G : Alphabet Q) (L : Layout Q X) (S : Set Un) : Prop :=
  ∀ v ∈ S, ∃ P : Program G L L, P.Line (v : Mat)

variable {S : Set (Matrix.unitaryGroup X ℂ)}

theorem Available.bounded (h : Available G L S) (hf : S.Finite) :
    ∃ w : ℕ, 0 < w ∧ ∀ v ∈ S, ∃ P : Program G L L, P.Line (v : Mat) ∧ P.Within w w := by
  classical
  let := hf.fintype
  choose P hp using fun v : S => h v v.property
  let b : S → ℕ := fun v => (P v).space + (P v).time + (P v).size
  refine ⟨(∑ v, b v) + 1, Nat.succ_pos _, fun v hv => ?_⟩
  let j : S := ⟨v, hv⟩
  have hb : b j ≤ ∑ i, b i :=
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  change (P j).space + (P j).time + (P j).size ≤ _ at hb
  exact ⟨P j, hp j, by constructor <;> omega⟩

theorem Available.compile (h : Available G L (insert 1 S)) (hf : S.Finite) :
    ∃ w : ℕ, 0 < w ∧ ∀ l : List Un, (∀ v ∈ l, v ∈ S) →
      ∃ P : Program G L L, P.Line (l.prod : Mat) ∧ P.Within w (w * (l.length + 1)) := by
  obtain ⟨w, hw, hb⟩ := h.bounded (hf.insert 1)
  refine ⟨w, hw, fun l => ?_⟩
  induction l with
  | nil =>
    intro _
    simpa only [List.prod_nil, List.length_nil, zero_add, mul_one] using hb 1 (Set.mem_insert _ _)
  | cons v l ih =>
    intro hl
    obtain ⟨P, hp, hpw⟩ := ih (fun _ hv => hl _ (List.mem_cons_of_mem _ hv))
    obtain ⟨R, hr, hrw⟩ := hb v (.inr (hl v List.mem_cons_self))
    rw [List.prod_cons, Submonoid.coe_mul, List.length_cons, Nat.mul_succ]
    exact ⟨P.seq R, hp.seq hr, hpw.seq hrw⟩

end

/-!
## The clean channel of an implementation

A Kraus-line proof and trace preservation identify the total
map. In particular no branch of scratch readout is postselected.
-/

section

variable {X Y : Type} {L : Layout Q X} {M : Layout Q Y}

def channel (P : Program G L M) : KrausFamily X Y :=
  P.net.ideal.reindex L.unpack.symm M.unpack.symm

private theorem forget_program (u : Script G A B) : u.forget = u := by
  induction u <;> simp_all only [Net.forget, Net.index]

theorem channel_act (P : Program G L M) (i : P.channel.Index) :
    P.act 0 (P.channel.op i) := by
  have h := P.net.run_branch (fun _ => false) (G.intact Unit) i
  rw [forget_program, Net.fired_false] at h
  exact ⟨_, h, rfl⟩

variable [DecidableEq X] [Fintype Y]

theorem channel_tp (P : Program G L M) : P.channel.IsTP :=
  P.net.ideal_tp.reindex _ _

variable [Fintype X]

theorem Line.channel [Nonempty X] {P : Program G L M} {T : Matrix Y X ℂ}
    (hp : P.Line T) (ht : Tᴴ * T = 1) :
    P.channel.map = (KrausFamily.single T).map := by
  have hu : (KrausFamily.single T).IsTP := by
    rwa [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  exact line_agreement (Classical.arbitrary X) P.channel_tp hu T
    (fun i => hp _ (P.channel_act i)) (fun _ => ⟨1, (one_smul _ _).symm⟩)

theorem Line.unitary_channel [Nonempty X] {P : Program G L L}
    {u : Matrix.unitaryGroup X ℂ} (hp : P.Line (u : Matrix X X ℂ)) :
    P.channel.map = (KrausFamily.single (u : Matrix X X ℂ)).map :=
  hp.channel (Matrix.mem_unitaryGroup_iff'.mp u.property)

end

end Program

/-!
## An integer polylogarithmic clock for synthesis

These upper bounds apply uniformly to every requested unitary of
the given dimension. The clock reserves one step for the empty word.
-/

section

open PolynomialDensity SolovayKitaev

namespace Program

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {w t a b d : ℕ} {ε δ : ℝ}

def bits (ε : ℝ) : ℕ := ⌈Real.log (2 / ε)⌉₊ + 1

def budget (c d : ℕ) (ε : ℝ) := c * bits ε ^ d

theorem bits_pos (ε : ℝ) : 0 < bits ε := Nat.succ_pos _

theorem bits_le (hδ : 0 < δ) (h : δ ≤ ε) : bits ε ≤ bits δ := by
  have hε := hδ.trans_le h
  exact Nat.succ_le_succ (Nat.ceil_mono
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hδ h)))

theorem budget_base (a d : ℕ) (ε : ℝ) : a ≤ budget a d ε :=
  Nat.le_mul_of_pos_right _ (pow_pos (bits_pos _) _)

theorem budget_mono (ha : a ≤ b) {e : ℕ} (hd : d ≤ e) (hδ : 0 < δ) (he : δ ≤ ε) :
    budget a d ε ≤ budget b e δ :=
  Nat.mul_le_mul ha ((Nat.pow_le_pow_left (bits_le hδ he) _).trans
    (Nat.pow_le_pow_right (bits_pos _) hd))

theorem length_le_clock {K : ℝ} (n : ℕ) (hp : 0 < ε) (hb : ε ≤ 1)
    (h : (t : ℝ) ≤ K * Real.log (1 / (ε / 2)) ^ skExponentM n) :
    t + 1 ≤ budget (⌈K⌉₊ + 1) ⌈skExponentM n⌉₊ ε := by
  have he : 1 / (ε / 2) = 2 / ε := by field_simp
  rw [he] at h
  have hl := Real.log_nonneg ((le_div_iff₀ hp).mpr (show 1 * ε ≤ 2 by linarith))
  have hpw : Real.log (2 / ε) ≤ (bits ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h1 : 1 ≤ (bits ε : ℝ) := by exact_mod_cast bits_pos ε
  have hpow : Real.log (2 / ε) ^ skExponentM n ≤
      (bits ε : ℝ) ^ (⌈skExponentM n⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow hl hpw (skExponentM_nonneg n)).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _))
  have hl' : t ≤ ⌈K⌉₊ * bits ε ^ ⌈skExponentM n⌉₊ := by
    have ht := h.trans (mul_le_mul (Nat.le_ceil K) hpow (Real.rpow_nonneg hl _)
      (by positivity))
    exact_mod_cast ht
  rw [budget, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hl' (pow_pos (bits_pos ε) _)

end Program

end

end

end FTQCLean.AharonovBenOr.LevelReduction

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open PolynomialDensity FinitePrecision

variable {Q : Ports} {G : Alphabet Q} {X : Type} [Fintype X] [DecidableEq X]
  {L : Layout Q X} {S : Set (Matrix.unitaryGroup X ℂ)} {w k d : ℕ} {ε : ℝ}

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

/-!
## Choosing the synthesis precision for a channel budget
-/

def request (ε : ℝ) := 2 * Program.bits ε

theorem request_bound (hp : 0 < ε) :
    2 * FinitePrecision.radius (request ε) ≤ ε := by
  have hl : Real.log (2 / ε) ≤ Real.log (2 ^ request ε) := by
    rw [Real.log_pow, request, Program.bits, Nat.cast_mul, Nat.cast_ofNat]
    have hc := Nat.le_ceil (Real.log (2 / ε))
    push_cast
    nlinarith [Real.log_two_gt_d9,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌈Real.log (2 / ε)⌉₊)
        (sub_nonneg.mpr Real.log_two_gt_d9.le)]
  have he := (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  rw [FinitePrecision.radius, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ hp).mp he

def multiplier (r d : ℕ) := r * 3 ^ d + 1

theorem request_length (r d : ℕ) (ε : ℝ) :
    r * (request ε + 1) ^ d + 1 ≤ budget (multiplier r d) d ε := by
  have h : request ε + 1 ≤ 3 * Program.bits ε := by
    have := bits_pos ε
    unfold request
    omega
  have hh := Nat.pow_le_pow_left h d
  rw [mul_pow] at hh
  rw [budget, multiplier, Nat.succ_mul, Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hh) (pow_pos (bits_pos _) _)

/-!
## Finite gate addresses with fixed physical implementations

The only nonuniform data are a constant instruction table and
the constants in the approximation algorithm. Assembly uses
one fixed program per address and an initial identity.
-/

structure Builder (G : Alphabet Q) (L : Layout Q X) (S : Set Un) (w : ℕ) where
  m : ℕ
  d : ℕ
  e : Fin d ≃ X
  q : Data (Fin m) d
  g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ
  A : Fin m → Un
  on : Fin m → Bool
  ready : Ready q g
  book : Addresses S e g A on
  empty : Program G L L
  cell : Fin m → Program G L L
  initial : empty.Line (1 : Mat)
  realize : ∀ i, (cell i).Line (A i).val
  initial_cost : empty.Within w w
  cell_cost : ∀ i, (cell i).Within w w

theorem build_synthesizer [Nonempty X] (hs : Universal S)
    (h : ∀ V ∈ insert (1 : Un) S, ∃ P : Program G L L, P.Line V.val ∧ P.Within w w) :
    Nonempty (Builder G L S w) := by
  let e := (Fintype.equivFin X).symm
  obtain ⟨m, q, g, A, on, hq, ha⟩ := install hs e
  have hv (i) : A i ∈ insert 1 S := by
    cases h : on i with
    | true => exact .inr (ha.active _ h)
    | false => exact .inl (ha.idle _ h)
  choose P hp ht using fun i => h (A i) (hv i)
  obtain ⟨R, hr, hrw⟩ := h _ (Set.mem_insert _ _)
  exact ⟨⟨m, _, e, q, g, A, on, hq, ha, R, P, hr, hp, hrw, ht⟩⟩

namespace Builder

variable (B : Builder G L S w)

def assemble : List (Fin B.m) → Program G L L
  | [] => B.empty
  | i :: u => (assemble u).seq (B.cell i)

def compile (p : Tape B.m B.d) := B.assemble (emit B.q B.on p)

theorem assemble_line (u : List (Fin B.m)) :
    (B.assemble u).Line (u.map B.A).prod.val := by
  induction u with
  | nil => exact B.initial
  | cons i u ih => exact ih.seq (B.realize i)

theorem assemble_cost (u : List (Fin B.m)) :
    (B.assemble u).Within w (w * (u.length + 1)) := by
  induction u with
  | nil => simpa only [assemble, List.length_nil, zero_add, mul_one] using B.initial_cost
  | cons i u ih =>
    rw [List.length_cons, Nat.mul_succ]
    exact ih.seq (B.cell_cost i)

end Builder

/-!
## One synthesis program serves every target and tolerance

A valid finite input determines a list of addresses by primitive
recursion. Its assembled program has a diamond error guarantee
for every target represented by the same input.
-/

namespace Builder

variable (B : Builder G L S w)

theorem addresses : Primrec (emit B.q B.on) := emit_primrec _ _

theorem valid [Nonempty X] (V : Un) (ε : ℝ) :
    ∃ p : Tape B.m B.d, p.1 = request ε ∧ ValidFor B.q B.e B.g V p :=
  valid_for _ _ _ _ _

theorem diamond [Nonempty X] {V : Un} {p : Tape B.m B.d}
    (hp : ValidFor B.q B.e B.g V p) :
    Diamond ((B.compile p).channel.map - (KrausFamily.single V.val).map)
      (2 * FinitePrecision.radius p.1) := by
  obtain ⟨z, hz, he⟩ := B.book.correct B.ready hp
  rw [compile, (B.assemble_line _).unitary_channel]
  exact Diamond.of_phase _ _ hz he.le

def degree := 3 * B.q.fan + 1

def charge := multiplier B.q.baseline B.degree

theorem charge_pos : 0 < B.charge := Nat.succ_pos _

theorem cost {p : Tape B.m B.d} (hk : p.1 = request ε) :
    (B.compile p).Within w (budget (w * B.charge) B.degree ε) := by
  have hl := emit_length B.ready B.A B.on p
  rw [List.length_map, hk] at hl
  have ht := (Nat.succ_le_succ hl).trans (request_length B.q.baseline B.degree ε)
  have hc := B.assemble_cost (emit B.q B.on p)
  rw [budget, Nat.mul_assoc]
  exact ⟨hc.space, hc.time.trans (Nat.mul_le_mul_left _ ht),
    hc.size.trans (Nat.mul_le_mul_left _ ht)⟩

theorem correct [Nonempty X] {V : Un} {p : Tape B.m B.d} (hε : 0 < ε)
    (hk : p.1 = request ε) (hp : ValidFor B.q B.e B.g V p) :
    (B.compile p).Within w (budget (w * B.charge) B.degree ε) ∧
      Diamond ((B.compile p).channel.map - (KrausFamily.single V.val).map) ε :=
  ⟨B.cost hk, (B.diamond hp).mono (by rw [hk]; exact request_bound hε)⟩

end Builder

end

end FTQCLean.AharonovBenOr.LevelReduction.Program

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Unitary synthesis with explicit clocks and physical channels

The universal set supplies a finite menu of implemented letters.
Each compiled program is a timed net with a uniform space bound.
-/

section

open PolynomialDensity SolovayKitaev

namespace Program

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {w t a b d : ℕ} {ε δ : ℝ}

theorem Within.mono {P : Program G L M} (h : P.Within w t) (hw : w ≤ a) (ht : t ≤ b) :
    P.Within a b := ⟨h.space.trans hw, h.time.trans ht, h.size.trans ht⟩

variable [Fintype X] [DecidableEq X]

local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

def Synthesis (G : Alphabet Q) (L : Layout Q X) : Prop :=
  ∃ w d : ℕ, 0 < w ∧ ∀ U : Un, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ P : Program G L L, P.Within w (budget w d ε) ∧
      Diamond (P.channel.map - (KrausFamily.single (U : Mat)).map) ε

theorem Builder.synthesis [Nonempty X] {S : Set Un} (B : Builder G L S w)
    (hw : 0 < w) : Synthesis G L := by
  refine ⟨w * B.charge, B.degree, Nat.mul_pos hw B.charge_pos, fun U ε hp _ => ?_⟩
  obtain ⟨p, hk, hv⟩ := B.valid U ε
  obtain ⟨hc, he⟩ := B.correct hp hk hv
  exact ⟨B.compile p, hc.mono (Nat.le_mul_of_pos_right _ B.charge_pos) le_rfl, he⟩

theorem Available.builder [Nonempty X] {S : Set Un}
    (h : Available G L (insert 1 S)) (hf : S.Finite) (hs : Universal S) :
    ∃ w : ℕ, 0 < w ∧ Nonempty (Builder G L S w) := by
  obtain ⟨w, hw, hl⟩ := h.bounded (hf.insert 1)
  exact ⟨w, hw, build_synthesizer hs hl⟩

theorem Available.synthesis [Nonempty X] {S : Set Un}
    (h : Available G L (insert 1 S)) (hf : S.Finite) (hs : Universal S) :
    Synthesis G L := by
  obtain ⟨w, hw, ⟨B⟩⟩ := h.builder hf hs
  exact B.synthesis hw

end Program

end

namespace Program

section

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {w t a b d : ℕ} {ε δ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z]

/-!
## Preparing and tracing a workspace around a synthesis

The approximation is compared only once, between the fixed
preparation and trace maps. The two end operations incur their
actual time, space and location costs.
-/

section

omit [Fintype Z] in
theorem channel_seq (P : Program G L M) (R : Program G M N) :
    (P.seq R).channel.map = R.channel.map.comp P.channel.map := by
  apply LinearMap.ext
  intro T
  rw [LinearMap.comp_apply, ← KrausFamily.map_comp]
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  change (∑ i : R.net.ideal.Index × P.net.ideal.Index,
    let A := (R.net.ideal.op i.1 * P.net.ideal.op i.2).submatrix N.unpack.symm L.unpack.symm
    A * T * Aᴴ) = _
  apply Finset.sum_congr rfl
  intro i _
  have h := Matrix.submatrix_mul_equiv (R.net.ideal.op i.1) (P.net.ideal.op i.2)
    N.unpack.symm M.unpack.symm L.unpack.symm
  exact congrArg (fun A => A * T * Aᴴ) h.symm

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem frame_error (P : Program G L M) (R : Program G M N)
    {A B : Process Y Y} (h : Diamond (A - B) ε) (hp : 0 ≤ ε) :
    Diamond (R.channel.map.comp (A.comp P.channel.map) -
      R.channel.map.comp (B.comp P.channel.map)) ε := by
  rw [← LinearMap.comp_sub, ← LinearMap.sub_comp]
  have he := h.comp (Diamond.tp P.channel_tp) hp
  simpa only [one_mul, mul_one] using (Diamond.tp R.channel_tp).comp he zero_le_one

def charge (P : Program G L M) : ℕ := P.space + P.time + P.size

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem own_charge (P : Program G L M) : P.Within P.charge P.charge := by
  unfold charge
  constructor <;> omega

def cost (P : Program G L M) (R : Program G M N) (w : ℕ) : ℕ := P.charge + w + R.charge

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem Within.frame (P : Program G L M) (R : Program G M N)
    {T : Program G M M} (h : T.Within w (budget w d ε)) :
    ((P.seq T).seq R).Within (cost P R w) (budget (cost P R w) d ε) := by
  have hh := ((P.own_charge.mono (show P.charge ≤ cost P R w by unfold cost; omega)
      (budget_base _ d ε)).seq (h.mono (by unfold cost; omega) le_rfl)).seq
    (R.own_charge.mono (by unfold cost; omega) (budget_base _ d ε))
  simpa only [cost, budget, Nat.add_mul] using hh

end

/-!
## Compiling through a fixed unitary dilation

The dilation is used at zero physical error to synthesize the
source. The fault-tolerant compiler subsequently protects every
one of the resulting preparation, trace and work locations.
-/

section

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

local notation "Un" => Matrix.unitaryGroup Y ℂ
local notation "Mat" => Matrix Y Y ℂ

def Achieves (G : Alphabet Q) (L : Layout Q X) (N : Layout Q Z)
    (w d : ℕ) (T : Process X Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ P : Program G L N, P.Within w (budget w d ε) ∧
    Diamond (P.channel.map - T) ε

theorem Achieves.mono {T : Process X Z} (h : Achieves G L N w d T) (hw : w ≤ a)
    (hd : d ≤ b) : Achieves G L N a b T := by
  intro ε hp hb
  obtain ⟨P, he, hu⟩ := h ε hp hb
  exact ⟨P, he.mono hw (budget_mono hw hd hp le_rfl), hu⟩

theorem achieves_self (P : Program G L N) : Achieves G L N P.charge 0 P.channel.map :=
  fun _ hp _ => ⟨P, P.own_charge.mono le_rfl (budget_base _ _ _), (Diamond.refl _).mono hp.le⟩

def realizes (P : Program G L M) (R : Program G M N) (U : Un) : Process X Z :=
  R.channel.map.comp ((KrausFamily.single (U : Mat)).map.comp P.channel.map)

theorem Synthesis.dilate (h : Synthesis G M) (P : Program G L M) (R : Program G M N) :
    ∃ w d : ℕ, 0 < w ∧ ∀ U : Un, Achieves G L N w d (realizes P R U) := by
  obtain ⟨w, d, hw, hv⟩ := h
  refine ⟨cost P R w, d, by unfold cost; omega, fun U ε hp hb => ?_⟩
  obtain ⟨T, ht, hs⟩ := hv U ε hp hb
  refine ⟨(P.seq T).seq R, ht.frame P R, ?_⟩
  rw [channel_seq, channel_seq, realizes]
  exact frame_error P R hs hp.le

theorem Synthesis.reduce (h : Synthesis G M) (P : Program G L M) (R : Program G M L)
    (he : ∀ V : Matrix.unitaryGroup X ℂ, ∃ U : Un, realizes P R U =
      (KrausFamily.single (V : Matrix X X ℂ)).map) : Synthesis G L := by
  obtain ⟨w, d, hw, hh⟩ := h.dilate P R
  refine ⟨w, d, hw, fun V => ?_⟩
  obtain ⟨U, hu⟩ := he V
  rw [← hu]
  exact hh U

end

end

/-!
## Stinespring dilation on a prescribed work register

The physical register can be larger than the environment index.
This uses the Gram-matrix extension and trace lemmas behind
QICLean’s unitary dilation, with an arbitrary input isometry.
-/

section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

theorem realizes_environment (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, realizes P R U = T.map := by
  classical
  let B := basisInclusion j
  have hb : Bᴴ * B = 1 := basisInclusion_isIsometry j
  let W := ((1 : Matrix Y Y ℂ) ⊗ₖ B) * stinespringVGen T.op
  have hw : Wᴴ * W = Aᴴ * A := by
    rw [ha, ← KrausFamily.isTP_iff_effect_eq_one.mp ht,
      ← KrausFamily.stinespringVGen_conjTranspose_mul]
    simp only [W, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 ⊗ₖ Bᴴ), ← mul_kronecker_mul, Matrix.one_mul, hb,
      one_kronecker_one, Matrix.one_mul]
  obtain ⟨U, hu⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq W A hw
  refine ⟨U, ?_⟩
  rw [realizes, hp, hr]
  apply LinearMap.ext
  intro D
  let V : Matrix (Y × Z) (Y × Z) ℂ := U
  have he : V * (A * D * Aᴴ) * Vᴴ = W * D * Wᴴ := by
    rw [hu, conjTranspose_mul]
    simp only [V, Matrix.mul_assoc]
  have hf : W * D * Wᴴ = (1 ⊗ₖ B) *
      (stinespringVGen T.op * D * (stinespringVGen T.op)ᴴ) * (1 ⊗ₖ B)ᴴ := by
    simp only [W, conjTranspose_mul, Matrix.mul_assoc]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, KrausFamily.map_single,
    KrausFamily.map_single, KrausFamily.map_traceRight, he, hf,
    partialTraceRight_kronecker_conj_of_right_isometry _ _ hb, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, KrausFamily.map_eq_partialTraceRight]

theorem Synthesis.shrink (h' : Synthesis G M)
    (P : Program G N M) (R : Program G M N)
    {A : Matrix (Y × Z) Y ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map) (z : Z) :
    Synthesis G N := by
  apply h'.reduce P R
  intro V
  exact realizes_environment P R ha hp hr (KrausFamily.single (V : Matrix Y Y ℂ))
    (KrausFamily.isUnitary_single V.property).isTP
    ⟨fun _ => z, fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩

end

/-!
## A uniform space charge for rectangular channels

The number of supplied Kraus operators can be unbounded even at
fixed arity. Factor their entry Gram matrix to obtain at most one
operator per input and output basis pair.
-/

section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {X Y : Type}

def table (K : KrausFamily X Y) : Matrix (Y × X) K.Index ℂ :=
  Matrix.of fun y i => K.op i y.1 y.2

def moment (K : KrausFamily X Y) := table K * (table K)ᴴ

theorem entry (K : KrausFamily X Y) (x y : X) (i j : Y) :
    moment K (i, x) (j, y) = ∑ k, K.op k i x * star (K.op k j y) :=
  rfl

theorem effect_moment [Fintype Y] (K : KrausFamily X Y) (x y : X) :
    K.effect x y = ∑ i, moment K (i, y) (i, x) := by
  simp only [KrausFamily.effect, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    entry]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_comm _ _

theorem map_moment [Fintype X] [DecidableEq X] (K : KrausFamily X Y)
    (x y : X) (a : ℂ) (i j : Y) :
    K.map (Matrix.single x y a) i j = moment K (i, x) (j, y) * a := by
  rw [KrausFamily.map_apply, Matrix.sum_apply, entry, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
    ring
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne a x y i b hb, zero_mul]
  simp

variable [Fintype X] [Fintype Y] [DecidableEq X]

theorem bounded_environment (K : KrausFamily X Y) (hk : K.IsTP) :
    ∃ T : KrausFamily X Y, T.IsTP ∧ T.map = K.map ∧ Nonempty (T.Index ↪ Y × X) := by
  classical
  let B := CFC.sqrt (moment K)
  let T : KrausFamily X Y := ⟨Y × X, fun i => Matrix.of fun y x => B (y, x) i⟩
  have h : moment T = moment K := by
    have hs : B.IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint
    change B * Bᴴ = _
    rw [hs.eq]
    exact CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose (table K)).nonneg
  refine ⟨T, ?_, ?_, ⟨Function.Embedding.refl _⟩⟩
  · rw [KrausFamily.isTP_iff_effect_eq_one, ← KrausFamily.isTP_iff_effect_eq_one.mp hk]
    ext
    rw [effect_moment, effect_moment, h]
  apply LinearMap.ext
  intro M
  rw [Matrix.matrix_eq_sum_single M, map_sum, map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun y _ => ?_
  ext
  rw [map_moment, map_moment, h]

end

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
