/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.SignedNoise

/-!
# Implementation by another gate set

Timed replacement of the gates of a circuit, the effective local channels, and its accuracy and
cost, also through several stages.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

/-!
## Enumerate exactly the live locations of a substituted circuit
-/

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

namespace Net

variable [DecidableEq J]

abbrev Live (u : Net G J A B) := ↥u.events.toFinset

def enumerate (u : Net G J A B) (i : J) : u.Live :=
  if h : i ∈ u.events then ⟨i, List.mem_toFinset.mpr h⟩
  else ⟨u.has_event.choose, List.mem_toFinset.mpr u.has_event.choose_spec⟩

def packed (u : Net G J A B) : Net G u.Live A B := u.index u.enumerate

theorem enumerate_val {u : Net G J A B} {i : J} (hi : i ∈ u.events) :
    (u.enumerate i).val = i := by
  simp only [enumerate, hi, ↓reduceDIte]

theorem packed_numbered {u : Net G J A B} (hu : u.events.Nodup) : u.packed.Numbered := by
  constructor
  · rw [packed, events_index]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) hu
    rw [← enumerate_val hi, ← enumerate_val hj, h]
  intro j
  rw [packed, events_index]
  have hj := List.mem_toFinset.mp j.property
  exact List.mem_map.mpr ⟨j.val, hj, Subtype.ext (enumerate_val hj)⟩

theorem packed_length (u : Net G J A B) : u.packed.events.length = u.events.length := by
  rw [packed, events_index, List.length_map]

theorem packed_timed (u : Net G J A B) : u.packed.Timed ↔ u.Timed := timed_index _ _

theorem packed_space (u : Net G J A B) : u.packed.space = u.space := space_index _ _

theorem packed_ticks (u : Net G J A B) : u.packed.ticks = u.ticks := ticks_index _ _

theorem packed_run (u : Net G J A B) (d : Hardware G u.Live) :
    u.packed.run (fun _ => true) d = u.run (fun _ => true) (d.via u.enumerate) :=
  run_index _ _ _ _ _ fun _ _ => rfl

omit [DecidableEq J] in
theorem ideal_index {I : Type} (u : Net G J A B) (e : J → I) :
    (u.index e).ideal = u.ideal :=
  run_index _ _ _ _ _ fun _ _ => rfl

theorem packed_ideal (u : Net G J A B) : u.packed.ideal = u.ideal := ideal_index _ _

end Net

theorem Hardware.Close.via {I : Type} {a : ℝ} {d : Hardware G I} (h : d.Close a)
    (e : J → I) : (d.via e).Close a :=
  fun i g => h (e i) g

end

section

variable {Q A B C D S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w m k r : ℕ} {μ η ε q : ℝ} {P : Book G S m} {c : Coding Q S}

/-!
## Timed replacement by a different physical gate set

Each gate has a finite implementing circuit of the same type.
Expansion tags its locations with the original gate name.
-/

structure Implementation (G H : Alphabet Q) (s : ℕ) where
  body : ∀ g, Net H (Fin s) (G.input g) (G.output g)

/-- A gate is faulty when one of the gates of its circuit is. -/
def Implementation.struckGates {J : Type} {s : ℕ} (h : J × Fin s → Bool) (j : J) : Bool :=
  decide (∃ i, h (j, i) = true)

namespace Implementation

variable (L : Implementation G H s)

/-- A common clock for a gate library. The width multiplier counts work wires. -/
structure Fits (t w : ℕ) : Prop where
  once : ∀ g, (L.body g).events.Nodup
  timed : ∀ g, (L.body g).Timed
  ticks : ∀ g, (L.body g).ticks = t
  space : ∀ g, (L.body g).space ≤
    max (Fintype.card (G.input g)) (Fintype.card (G.output g)) * w

def Approximates (μ : ℝ) : Prop :=
  ∀ g, Diamond ((L.body g).ideal.map - (G.gate g).map) μ

def expand : {A B : Ports} → Net G J A B → Net H (J × Fin s) A B
  | _, _, .gate j g => (L.body g).index (Prod.mk j)
  | _, _, .thenDo u v => (expand u).thenDo (expand v)
  | _, _, .both u v => (expand u).both (expand v)
  | _, _, .wires u i o => (expand u).wires i o

theorem owner (u : Net G J A B) (i : J × Fin s) (hi : i ∈ (L.expand u).events) :
    i.1 ∈ u.events := by
  induction u with
  | gate j g =>
    rw [expand, Net.events_index] at hi
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_singleton_self _
  | thenDo u v ih jh | both u v ih jh =>
    rw [expand, Net.events, List.mem_append] at hi
    rw [Net.events, List.mem_append]
    exact hi.imp ih jh
  | wires u i o ih => exact ih hi

variable {L}

theorem Fits.count (h : L.Fits t w) (g : G.Symbol) :
    (L.body g).events.length ≤ s := by
  rw [← List.toFinset_card_of_nodup (h.once g)]
  simpa using (card_le_univ (L.body g).events.toFinset)

theorem Fits.ticks_expand (h : L.Fits t w) (u : Net G J A B) :
    (L.expand u).ticks = u.ticks * t := by
  induction u with
  | gate j g => rw [expand, Net.ticks_index, h.ticks, Net.ticks, one_mul]
  | thenDo u v ih jh => rw [expand, Net.ticks, Net.ticks, ih, jh, add_mul]
  | both u v ih jh =>
    rw [expand, Net.ticks, Net.ticks, ih, jh]
    rcases le_total u.ticks v.ticks with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right _ h)]
    rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right _ h)]
  | wires u i o ih => exact ih

theorem Fits.timed_expand (h : L.Fits t w) (u : Net G J A B) (hu : u.Timed) :
    (L.expand u).Timed := by
  induction u with
  | gate j g => exact (Net.timed_index _ _).mpr (h.timed g)
  | thenDo u v ih jh => exact ⟨ih hu.1, jh hu.2⟩
  | both u v ih jh =>
    refine ⟨ih hu.1, jh hu.2.1, ?_⟩
    rw [h.ticks_expand, h.ticks_expand, hu.2.2]
  | wires u i o ih => exact ih hu

end Implementation

namespace Implementation

/-!
## Occupied locations, workspace and time under a second compiler
-/

section

variable {L : Implementation G H s}

theorem Fits.space_expand (h : L.Fits t w) (u : Net G J A B) :
    (L.expand u).space ≤ u.space * w := by
  induction u with
  | gate j g => rw [expand, Net.space_index]; exact h.space g
  | thenDo u v hu hv =>
    exact max_le (hu.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (hv.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  | both u v hu hv =>
    rw [Net.space, add_mul]
    exact Nat.add_le_add hu hv
  | wires u i o hu => exact hu

theorem Fits.volume (h : L.Fits t w) (u : Net G J A B) :
    (L.expand u).events.length ≤ u.events.length * s := by
  induction u with
  | gate j g =>
    rw [expand, Net.events_index, List.length_map, Net.events, List.length_singleton, one_mul]
    exact h.count g
  | thenDo u v hu hv | both u v hu hv =>
    rw [expand, Net.events, Net.events, List.length_append, List.length_append, add_mul]
    exact Nat.add_le_add hu hv
  | wires u i o hu => exact hu

theorem Fits.nodup (h : L.Fits t w) (u : Net G J A B) (hu : u.events.Nodup) :
    (L.expand u).events.Nodup := by
  induction u with
  | gate j g =>
    rw [expand, Net.events_index]
    exact (h.once g).map (fun _ _ he => (Prod.mk.inj he).2)
  | thenDo u v ih jh | both u v ih jh =>
    obtain ⟨au, av, sep⟩ := List.nodup_append.mp hu
    refine List.nodup_append.mpr ⟨ih au, jh av, ?_⟩
    intro x hx y hy he
    exact sep _ (L.owner _ _ hx) _ (L.owner _ _ hy) (congrArg Prod.fst he)
  | wires u i o ih => exact ih hu

variable [DecidableEq J]

def compile (L : Implementation G H s) (u : Net G J A B) :=
  (L.expand u).packed

theorem Fits.compile (h : L.Fits t w) (u : Net G J A B)
    (hu : u.events.Nodup) (ht : u.Timed) :
    (L.compile u).Numbered ∧ (L.compile u).Timed ∧
      (L.compile u).ticks = u.ticks * t ∧ (L.compile u).space ≤ u.space * w ∧
      (L.compile u).events.length ≤ u.events.length * s :=
  ⟨Net.packed_numbered (h.nodup u hu), ((L.expand u).packed_timed).mpr (h.timed_expand u ht),
    (Net.packed_ticks _).trans (h.ticks_expand u),
    (Net.packed_space _).trans_le (h.space_expand u),
    (Net.packed_length _).trans_le (h.volume u)⟩

end

/-!
## Contract a compiled physical net into effective local channels

Every internal wait and auxiliary preparation remains a charged
location in the implementing circuit. The contracted gate can act
between different input and output spaces.
-/

section

variable (L : Implementation G H s)

def contract (d : Hardware H (J × Fin s)) : Hardware G J where
  replace j g := (L.body g).run (fun _ => true) (d.via (Prod.mk j))
  complete _ g := (L.body g).run_tp _ _

theorem run_expand (u : Net G J A B) (d : Hardware H (J × Fin s)) :
    (L.expand u).run (fun _ => true) d = u.run (fun _ => true) (L.contract d) := by
  induction u with
  | gate j g => exact Net.run_index _ _ _ (fun _ => true) _ fun _ _ => rfl
  | thenDo u v ih jh | both u v ih jh => rw [expand, Net.run, Net.run, ih, jh]
  | wires u i o ih => rw [expand, Net.run, Net.run, ih]

theorem ideal_expand (u : Net G J A B) :
    (L.expand u).ideal = u.run (fun _ => true) (L.contract (H.intact _)) := by
  rw [← run_expand]
  suffices he : ∀ {X Y : Ports} (v : Net H (J × Fin s) X Y),
      v.ideal = v.run (fun _ => true) (H.intact _) from he _
  intro X Y v
  induction v with
  | gate => rfl
  | thenDo u v ih jh | both u v ih jh =>
    unfold Net.ideal at *
    rw [Net.run, Net.run, ih, jh]
  | wires u i o ih =>
    unfold Net.ideal at *
    rw [Net.run, Net.run, ih]

variable {L} {d : Hardware H (J × Fin s)}

theorem Fits.contract_close (h : L.Fits t w) (ha : L.Approximates μ)
    (hη : 0 ≤ η) (hd : d.Close η) :
    (L.contract d).Close (s * η + μ) := by
  intro j g
  refine ((L.body g).claim_nine (G.gate g) (hd.via (Prod.mk j)) hη (ha g)).mono ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.count g)) hη) _

theorem Fits.ideal_close (h : L.Fits t w) (ha : L.Approximates μ) :
    (L.contract (H.intact (J × Fin s))).Close μ := by
  have he : (H.intact (J × Fin s)).Close 0 := fun _ g => Diamond.refl (H.gate g).map
  simpa only [mul_zero, zero_add] using h.contract_close ha le_rfl he

theorem Fits.translate (h : L.Fits t w) (ha : L.Approximates μ) (hμ : 0 ≤ μ)
    (u : Net G J A B) :
    Diamond ((L.expand u).ideal.map - u.ideal.map) (u.events.length * μ) := by
  rw [L.ideal_expand]
  exact u.full_error (h.ideal_close ha) hμ

end

end Implementation

/-!
## Constant-accuracy synthesis of the final physical library

An implementation close to an intended channel can be treated as a
single effective location. This argument uses neither an inverse of
the intended gate nor a probability for any signed perturbation.
-/

namespace Net

variable [Fintype O] [DecidableEq O]

def Reliable (u : Net G J A B) (read : Wire B Q → O) (p : O → ℝ) (q ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → η < q → ∀ d : Hardware G J, d.Close η →
    IsProbDist (u.noisy d 1 read) ∧ statDist (u.noisy d 1 read) p ≤ ε

theorem Reliable.post {u : Net G J A B} {read : Wire B Q → O} {p : O → ℝ}
    (h : u.Reliable read p q ε) (hη : 0 ≤ η) (hr : η < q)
    (d : PostGate G J) (hd : d.Within η) :
    IsProbDist (u.noisy d.after 1 read) ∧ statDist (u.noisy d.after 1 read) p ≤ ε :=
  h η hη hr d.after (hd.close hη)

theorem Reliable.transfer {u : Net G J A B} {read : Wire B Q → O} {p z : O → ℝ}
    (h : u.Reliable read p q ε) {ν b : ℝ} (hp : statDist p z ≤ ν) (he : ε + ν ≤ b) :
    u.Reliable read z q b := by
  intro η hη hr d hd
  obtain ⟨ht, hs⟩ := h η hη hr d hd
  exact ⟨ht, (statDist_triangle _ p z).trans ((add_le_add hs hp).trans he)⟩

end Net

/-- Choosing a fixed approximation tolerance avoids an optimization
over discontinuous circuit lengths in (9.2). -/
def reducedRate (q μ : ℝ) (s : ℕ) : ℝ := (q - μ) / (s + 1)

theorem reducedRate_pos (s : ℕ) (h : μ < q) : 0 < reducedRate q μ s :=
  div_pos (sub_pos.mpr h) (by positivity)

theorem effective_rate (hη : 0 ≤ η) (h : η < reducedRate q μ s) : s * η + μ < q := by
  have hv := (lt_div_iff₀ (by positivity : 0 < (s : ℝ) + 1)).mp h
  nlinarith

namespace Implementation

variable [DecidableEq J] [Fintype O] [DecidableEq O] {L : Implementation G H s}

theorem Fits.transfer (h : L.Fits t w) (ha : L.Approximates μ) (hμ : 0 ≤ μ)
    (u : Net G J A B) (read : Wire B Q → O) (p : O → ℝ) (hu : u.Reliable read p q ε) :
    (L.compile u).Reliable read p (reducedRate q μ s) ε := by
  intro η hη hr d hd
  have hh := h.contract_close ha hη (hd.via (L.expand u).enumerate)
  have hx := hu _ (by positivity : 0 ≤ (s : ℝ) * η + μ) (effective_rate hη hr) _ hh
  rw [Implementation.compile, Net.noisy, Net.packed_run, L.run_expand]
  exact hx

end Implementation

/-!
## Approximate the source and transfer its finite distribution

Allocate the error by the actual number of input events. Both
precision and resource bounds refer to the same source net.
-/

def sourceTolerance (v : ℕ) (ε : ℝ) : ℝ := ε / (v + 1)

theorem sourceTolerance_pos (v : ℕ) (hε : 0 < ε) : 0 < sourceTolerance v ε :=
  div_pos hε (by positivity)

theorem total_tolerance (v : ℕ) (hε : 0 < ε) : v * sourceTolerance v ε ≤ ε := by
  have h : 0 < (v : ℝ) + 1 := by positivity
  rw [sourceTolerance, ← mul_div_assoc, div_le_iff₀ h]
  nlinarith

namespace Implementation

variable [DecidableEq J] [Fintype O] [DecidableEq O]

theorem Fits.source {L : Implementation K G s} (h : L.Fits t w) (u : Net K J start B)
    (hε : 0 < ε) (ha : L.Approximates (sourceTolerance u.events.length ε))
    (read : Wire B Q → O) :
    statDist ((L.compile u).expected read) (u.expected read) ≤ ε / 2 := by
  have hh := measured_error (h.translate ha (sourceTolerance_pos _ hε).le u) read
  rw [Net.expected, Implementation.compile, Net.packed_ideal]
  exact hh.trans (by linarith [total_tolerance u.events.length hε])

end Implementation

/-!
## Resource accounting for two finite compilers and the recursion
-/

section

open PhysicalClock

theorem logTarget_mono {u v : ℕ} (h : u ≤ v) (hε : 0 < ε) :
    logTarget u ε ≤ logTarget v ε := by
  unfold logTarget
  apply max_le_max le_rfl
  rw [div_eq_mul_inv, div_eq_mul_inv (Real.log _)]
  apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr (Real.log_nonpos (by norm_num) (by norm_num)))
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left hε.le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))

theorem allowance_mono {u v a b n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) (hε : 0 < ε)
    (h : u ≤ v) (hab : a ≤ b) :
    allowance k u ε a n ≤ allowance k v ε b n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  have hl : 0 ≤ logTarget u ε := zero_le_one.trans (logTarget_ge _ _)
  unfold allowance
  refine mul_le_mul (Nat.cast_le.mpr hab) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl (logTarget_mono h hε) (Real.logb_nonneg hk' hn'))
      (sq_nonneg _)

theorem scaled_cost {a b v u x y n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) (hε : 0 < ε)
    (hv : u ≤ v) (hab : a ≤ b) (h : (x : ℝ) ≤ allowance k u ε a n)
    {d : ℕ} (hy : y ≤ x * d) : (y : ℝ) ≤ allowance k v ε b n * d := by
  refine (Nat.cast_le.mpr hy).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (allowance_mono hk hn hε hv hab)) (by positivity)

/-- Explicit bounds in source units, including both changes of library.
The first and last triples give the two compiler costs. -/
structure Net.TranslationCost {I : Type} [Fintype I] (z : Net H I C D)
    (u : Net K J A B) (s₀ t₀ w₀ s₁ t₁ w₁ m t w k : ℕ) (ε : ℝ) : Prop where
  once : z.Numbered
  timed : z.Timed
  volume : (z.events.length : ℝ) ≤
    allowance k (u.events.length * s₀) ε (u.events.length * s₀) m * s₁
  time : (z.ticks : ℝ) ≤ allowance k (u.events.length * s₀) ε (u.ticks * t₀) t * t₁
  space : (z.space : ℝ) ≤ allowance k (u.events.length * s₀) ε (u.space * w₀) w * w₁

end

section

open SignedClock

variable {s₀ t₀ w₀ s₁ t₁ w₁ : ℕ} [DecidableEq J]
    {L : Implementation K G s₀} {U : Implementation G H s₁}

namespace Book

/-!
## Elapsed time, space and volume through three stages

The source is approximated before recursion. The second translation
acts on the fully compiled circuit, including every physical wait.
-/

section

def translate (P : Book G S m) (L : Implementation K G s₀) (U : Implementation G H s₁)
    (r : ℕ) (u : Net K J A B) :=
  U.compile (P.physical r (L.compile u))

theorem translation_cost {u : Net K J A B} (hn : u.events.Nodup) (ht : u.Timed)
    (hl : L.Fits t₀ w₀) (hu : U.Fits t₁ w₁)
    (ho : P.Overhead t w k ε r (L.compile u)) (hk : 0 < k)
    (hm : 1 ≤ m) (hw : 1 ≤ t) (hp : 1 ≤ w) (hε : 0 < ε) :
    (P.translate L U r u).TranslationCost u s₀ t₀ w₀ s₁ t₁ w₁ m t w k ε := by
  obtain ⟨_, _, h₀, ha, hb⟩ := hl.compile u hn ht
  have ht' : (P.physical r (L.compile u)).Timed := (Net.timed_index _ _).mpr ho.timed
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hu.compile _ (P.physical_numbered ho.once).once ht'
  obtain ⟨hx, hy, hz⟩ := P.physical_resources r (L.compile u)
  rw [hx] at h₃
  rw [hy] at h₄
  rw [hz] at h₅
  exact ⟨h₁, h₂, scaled_cost hk hm hε hb hb ho.volume h₅,
    scaled_cost hk hw hε hb h₀.le ho.time h₃.le,
    scaled_cost hk hp hε hb ha ho.space h₄⟩

variable [Fintype O] [DecidableEq O]

theorem translated_accuracy {u : Net K J start B} {read : Wire B Q → O}
    (hl : L.Fits t₀ w₀) (ha : L.Approximates (sourceTolerance u.events.length ε))
    (hu : U.Fits t₁ w₁) (he : U.Approximates μ) (hμ : 0 ≤ μ) (hε : 0 < ε)
    (hc : P.CoherentAccuracy c r (L.compile u) read q (ε / 2)) :
    (P.translate L U r u).Reliable (read ∘ c.outcome r B) (u.expected read)
      (reducedRate q μ s₁) ε := by
  have h : (P.physical r (L.compile u)).Reliable (read ∘ c.outcome r B)
      ((L.compile u).expected read) q (ε / 2) := hc
  exact (hu.transfer he hμ _ _ _ h).transfer (hl.source u hε ha read) (by linarith)

end

/-!
## Threshold transfer through both changes of gate set

The sufficient hypotheses are quantitative properties of individual
gate compilations. Each is a claim about a finite noiseless circuit.
Uniformity in the hardware error rate follows from choosing the last
compilation once.
-/

section

variable [Fintype O] [DecidableEq O] {R : Companion G}

theorem LocalRule.translation (h : P.LocalRule c.cut k) (hs : P.Schedule t w)
    (ht : 1 ≤ t) (hw : 1 ≤ w) (hm : 1 ≤ m) (hk : 0 < k)
    (hu : U.Fits t₁ w₁) (he : U.Approximates μ) (hμ : 0 ≤ μ) (hq : μ < limit m)
    (u : Net K J start B) (hn : u.events.Nodup) (hc : u.Timed)
    (hl : L.Fits t₀ w₀) (ha : L.Approximates (sourceTolerance u.events.length ε))
    (hr : Completed R (L.compile u)) (read : Wire B Q → O) (hε : 0 < ε) :
    let r := depth k (L.compile u).events.length (ε / 2)
    let z := P.translate L U r u
    0 < reducedRate (limit m) μ s₁ ∧
      z.TranslationCost u s₀ t₀ w₀ s₁ t₁ w₁ m t w k (min (ε / 2 / 2) (1 / 2)) ∧
      z.Reliable (read ∘ c.outcome r B) (u.expected read) (reducedRate (limit m) μ s₁) ε := by
  intro r z
  obtain ⟨ha₁, ha₂, _⟩ := hl.compile u hn hc
  obtain ⟨ho, _, _, hh⟩ := h.coherent_threshold hs ht hw hm hk _ hr ha₁ ha₂ read
    (half_pos hε)
  exact ⟨reducedRate_pos _ hq,
    translation_cost hn hc hl hu ho hk hm ht hw (by positivity),
    translated_accuracy hl ha hu he hμ hε hh⟩

end

end Book

end

/-!
## Exact gate translations and the identity implementation

The synthesis conditions are local. A one-symbol implementation
discharges them at every nonnegative tolerance.
-/

namespace Implementation

def identical (G : Alphabet Q) : Implementation G G 1 where
  body g := .gate 0 g

theorem identical_fits (G : Alphabet Q) : (identical G).Fits 1 1 where
  once _ := List.nodup_singleton _
  timed _ := trivial
  ticks _ := rfl
  space g := by rw [mul_one]; exact le_rfl

theorem identical_exact (G : Alphabet Q) (hμ : 0 ≤ μ) :
    (identical G).Approximates μ :=
  fun g => (Diamond.refl (G.gate g).map).mono hμ

theorem Approximates.mono {L : Implementation G H s}
    (h : L.Approximates μ) (he : μ ≤ η) : L.Approximates η :=
  fun g => (h g).mono he

end Implementation

end

end

end FTQCLean.AharonovBenOr.Network
