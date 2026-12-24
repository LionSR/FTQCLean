/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Circuit

/-!
# Threshold with raw repeated inputs without a logical control

Space, time and size of the banked circuit, their polylogarithmic form, and the threshold theorem
for raw repeated inputs that assumes no transversal controlled gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

section

open Seam Target

variable {Z : Installation W S H} {h : Definition20 (alphabet W) W S q ℓ}

/-!
## Execute the original source with repeated inputs and a noisy readout
-/

section

def Simulates (z : Seam.Panel H A B) (u : Net G J A B) (μ ε : ℝ) :=
  ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.Gives b f (Entrance.expected u b f) μ ε

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J] {u : Net G J A B}
    {L : Implementation (symbols G W.blank) (alphabet W).clocked s}

theorem execute (hz : Z.Ready h) (hg : G.Bounded k) (hn : u.Numbered)
    (ht : u.Timed) (he : 0 < ε) (hs : L.Fits t w)
    (ha : L.Approximates (perGate k u.events.length ε)) (z : Seam.Panel H A B) :
    let r := depth 1 (Fintype.card (((Labels A J) × Fin s) ⊕ B)) (precision ε)
    LaidOut Z r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z →
      Z.Cost r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z
      ∧ Simulates z u Z.device.threshold ε := by
  intro r hz'
  have ho := hs.nodup _ (program_once W.blank u hn.once)
  have hc := hs.timed_expand _ (program_timed W.blank u ht)
  obtain ⟨hcost, hh⟩ := LaidOut.guarantee _ _ hz ho hc he hz'
  refine ⟨hcost, fun b O _ _ f => ?_⟩
  exact (hh b O f).transfer (translated_error hg hn hs ha he b f) (by linarith)

end

/-!
## A receipt tied to the actual compiler and calibrated implementation
-/

section

variable [Nonempty S] [Nonempty A] [Nonempty B]

/-- A receipt contains a local implementation at the allocated precision
and an equality to its chosen physical gate schedule. All global error
and resource assertions are proved separately. -/
def Receipt [Fintype J] (Z : Installation W S H) (k w d : ℕ) (u : Net G J A B)
    (ε : ℝ) (z : Seam.Panel H A B) :=
  let v := u.events.length
  let s := count k w d v ε
  let r := depth 1 (Fintype.card (((Labels A J) × Fin s) ⊕ B)) (precision ε)
  ∃ L : Implementation (symbols G W.blank) (alphabet W).clocked s,
    L.Fits (duration k w d v ε) w ∧ L.Approximates (perGate k v ε) ∧
    LaidOut Z r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z

def Built (Z : Installation W S H) (k w d : ℕ) (u : Net G J A B)
    (ε : ℝ) (z : Seam.Panel H A B) :=
  Receipt Z k w d (Entrance.canonical u) (ε / 2) z

variable {u : Net G J A B}

/-- The output of an installed circuit is read by the recursive vote. -/
theorem Built.reads {z : Seam.Panel H A B} (h : Built Z k w d u ε z) :
    ∃ (r : ℕ) (e : z.outputs ≃ region S r B),
      ∀ y, z.read y = Z.code.reader.ballot r B (y ∘ e.symm) := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact ⟨_, Equiv.refl _, fun _ => rfl⟩

theorem receipt [Fintype J] (Z : Installation W S H) (k : ℕ)
    (hl : Script.Library (symbols G W.blank) (alphabet W).clocked w d)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) :
    ∃ z, Receipt Z k w d u ε z := by
  obtain ⟨L, hs, ha⟩ := get_library hl k u.events.length he
  let s := count k w d u.events.length ε
  let r := depth 1 (Fintype.card (((Labels A J) × Fin s) ⊕ B)) (precision ε)
  have ho := hs.nodup _ (program_once W.blank u hn.once)
  have hc := hs.timed_expand _ (program_timed W.blank u ht)
  obtain ⟨z, hz⟩ := construct (L.expand (first G J W.blank A)) (L.expand (rest W.blank u))
    Z (show 0 < r from Nat.succ_pos _) ho hc
  exact ⟨z, L, hs, ha, hz⟩

theorem build (Z : Installation W S H) (k : ℕ)
    (hl : Script.Library (symbols G W.blank) (alphabet W).clocked w d)
    (ht : u.Timed) (he : 0 < ε) : ∃ z, Built Z k w d u ε z :=
  receipt Z k hl (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)
    (show 0 < ε / 2 by positivity)

end

end

/-!
## Dominate every recursion factor by a single polylogarithm
-/

section

open Target Seam

def radix (Z : Installation W S H) :=
  1 + Fintype.card S + Z.code.slots + max Z.code.width Z.code.reader.body.space +
    (Z.code.period + Z.code.reader.body.ticks)

def multiplier (Z : Installation W S H) (k w d n r : ℕ) (ε : ℝ) :=
  scale k w d n ε * radix Z ^ r

theorem radix_pos (Z : Installation W S H) : 1 ≤ radix Z := by
  unfold radix
  omega

theorem scale_pos (k w d n : ℕ) (ε : ℝ) : 1 ≤ scale k w d n ε :=
  (Entrance.price_pos w).trans_le (Entrance.price_scale _ _ _ _)

theorem multiplier_pos (Z : Installation W S H) (k w d n r : ℕ) (ε : ℝ) :
    1 ≤ multiplier Z k w d n r ε :=
  Nat.mul_pos (scale_pos _ _ _ _ _) (pow_pos (radix_pos Z) _)

theorem dominates (Z : Installation W S H) (k w d n r : ℕ) (ε : ℝ)
    {b a : ℕ} (ha : a ≤ scale k w d n ε) (hb : b ≤ radix Z) :
    a * b ^ r ≤ multiplier Z k w d n r ε :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_left hb r)

theorem multiplier_polylog (Z : Installation W S H) (hv : s ≤ volume k n * scale k w d n ε)
    (hn : 0 < n) (he : 0 < ε) :
    (multiplier Z k w d n (depth 1 s (precision ε)) ε : ℝ) ≤
      (Entrance.charge w d (radix Z) 1).cost (volume k n) ε := by
  have hp := radix_pos Z
  have ht := resource_at_depth s Nat.one_pos (precision ε) (scale k w d n ε) (radix Z) hp
  have ha : scale k w d n ε ≤ 1 * Entrance.scale w d (volume k n) (min ε 1) :=
    (Nat.one_mul _).symm.le
  have hh := Entrance.overhead_bound hv ha (lt_min he zero_lt_one) hp
  have hu := Entrance.absorb (Nat.mul_pos hn (show 0 < multiple k by unfold multiple; omega))
    he w d (radix Z) 1 1
  rw [Nat.cast_one, mul_one, one_mul] at hu
  exact ht.trans (hh.trans hu)

end

/-!
## Scale and take fifth powers of the polylogarithmic factor
-/

section

open Entrance

def enlarge (k : ℕ) (C : Polylog) : Polylog where
  factor := C.factor * (1 + 2 * multiple k : ℝ) ^ C.degree
  degree := C.degree
  pos := by have := C.pos; positivity
  degree_pos := C.degree_pos

theorem volume_log (k : ℕ) (hn : 0 < n) (he : 0 < ε) :
    logSize (volume k n) ε ≤ (1 + 2 * multiple k : ℝ) * logSize n ε := by
  let e := min ε (1 / 2)
  have he' : 0 < e := by unfold e; positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (multiple k : ℝ) := by
    exact_mod_cast (show 0 < multiple k by unfold multiple; omega)
  have hl : 1 / 2 ≤ Real.log (n / e) := by
    refine le_trans (b := Real.log 2) (by linarith [Real.log_two_gt_d9]) ?_
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ he').mpr (by
      unfold e
      linarith [min_le_right ε ((1 : ℝ) / 2)]))
  unfold logSize volume
  rw [Nat.cast_mul, mul_div_right_comm, Real.log_mul (by positivity) hp.ne']
  change Real.log (n / e) + _ ≤ _ * Real.log (n / e)
  nlinarith [Real.log_le_sub_one_of_pos hp]

theorem larger (C : Polylog) (k : ℕ) (hn : 0 < n) (he : 0 < ε) :
    C.cost (volume k n) ε ≤ (enlarge k C).cost n ε := by
  have hv : 0 < volume k n := Nat.mul_pos hn (by unfold multiple; omega)
  have h : 0 ≤ logSize (volume k n) ε := by
    have := digits_scale hv he
    linarith [digits_one (volume k n) (min ε 1)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (volume_log k hn he) C.degree)
    C.pos.le).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact le_rfl

def fifth (C : Polylog) (a : ℕ) : Polylog where
  factor := (a + 1 : ℝ) * C.factor ^ 5
  degree := C.degree * 5
  pos := by have := C.pos; positivity
  degree_pos := Nat.mul_pos C.degree_pos (by decide)

theorem fifth_bound {C : Polylog} {M : ℕ} (a : ℕ) (h : (M : ℝ) ≤ C.cost n ε) :
    ((a * M ^ 5 : ℕ) : ℝ) ≤ (fifth C a).cost n ε := by
  have h' := mul_le_mul (show (a : ℝ) ≤ a + 1 by linarith)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h 5) (by positivity) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow]
  refine h'.trans ?_
  unfold Polylog.cost fifth
  dsimp only
  rw [mul_pow, pow_mul, mul_assoc]

end

/-!
## Amortize the memory across all descendants of one input
-/

theorem power_five (n : ℕ) : n ≤ n ^ 5 :=
  Nat.le_self_pow (by decide) _

theorem one_column (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (a b : ℕ) :
    a * s * (Stored.allowance t + b) ≤ a * (5 + b) * n ^ 5 := by
  have hh : Stored.allowance t + b ≤ (5 + b) * n ^ 4 := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
      (Nat.le_mul_of_pos_right _ (pow_pos hn _))
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left a hl) hh).trans (le_of_eq (by ring))

theorem raw_bound (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (a : ℕ) :
    a * s * Stored.allowance t ≤ a * (5 * n ^ 5) := by
  simpa only [add_zero, mul_assoc] using one_column hl ht hn a 0

theorem width_bound {i a : ℕ} (hi : i ≤ a * k * n) (ha : b ≤ a)
    (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (e : ℕ) :
    (i + b * s * (Stored.allowance t + (1 + k))) * e ≤
      a * (((k + (5 + (1 + k))) * e) * n ^ 5) := by
  have hh := (one_column hl ht hn b (1 + k)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))
  have hi' := hi.trans (Nat.mul_le_mul_left _ (power_five n))
  refine (Nat.mul_le_mul_right e (Nat.add_le_add hi' hh)).trans ?_
  exact le_of_eq (by ring)

/-!
## Amortize the two extra logical layers and the timed selector
-/

theorem time_bound {i a : ℕ} (hi : i ≤ (1 + (1 + a)) * n)
    (ha : 1 ≤ a) (hn : 1 ≤ n) (e : ℕ) :
    (i + 1) * e ≤ a * ((4 * e) * n ^ 5) := by
  have hh : i ≤ (3 * a) * n ^ 5 :=
    hi.trans (Nat.mul_le_mul (by omega) (power_five n))
  have he : 1 ≤ a * n ^ 5 := Nat.mul_pos ha (pow_pos hn _)
  refine (Nat.mul_le_mul_right e (Nat.add_le_add hh he)).trans ?_
  exact le_of_eq (by ring)

theorem volume_bound {i a : ℕ} (hi : i ≤ volume k a * n) (ha : b ≤ k * a)
    (hl : s ≤ n) (ht : t ≤ n) (hn : 1 ≤ n) (e : ℕ) :
    (i + b * s * (Stored.allowance t + 1)) * e ≤ a * (((multiple k + k * 6) * e) * n ^ 5) := by
  have hh := (one_column hl ht hn b 1).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha))
  have hi' := hi.trans (Nat.mul_le_mul_left _ (power_five n))
  refine (Nat.mul_le_mul_right e (Nat.add_le_add hi' hh)).trans ?_
  unfold volume
  exact le_of_eq (by ring)

section

open Seam Target

variable (Z : Installation W S H) {u : Net G J A B}

/-!
## Control the time for which the raw words must be stored
-/

section

theorem columns_bound (k w d n r : ℕ) (ε : ℝ) :
    Fintype.card S ^ r ≤ multiplier Z k w d n r ε := by
  simpa only [one_mul] using dominates Z k w d n r ε (scale_pos _ _ _ _ _)
    (b := Fintype.card S) (by unfold radix; omega)

theorem compiled_volume (hs : s ≤ volume k n * scale k w d n ε) (r : ℕ) :
    s * Z.code.slots ^ r ≤ volume k n * multiplier Z k w d n r ε := by
  have hh := Nat.mul_le_mul_right (Z.code.slots ^ r) hs
  rw [Nat.mul_assoc] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (dominates Z _ _ _ _ _ _ le_rfl (by unfold radix; omega)))

variable [Nonempty A] {L : Implementation (symbols G W.blank) (alphabet W).clocked s}

theorem compiled_bank (hs : L.Fits (duration k w d n ε) w)
    (A : Ports) [Nonempty A] (J : Type) (r : ℕ) :
    (L.expand (first G J W.blank A)).ticks * Z.code.period ^ r ≤
      multiplier Z k w d n r ε := by
  rw [hs.ticks_expand, first_tick, Nat.one_mul]
  exact dominates Z _ _ _ _ _ _ (Entrance.period_scale _ _ _ _) (by unfold radix; omega)

theorem compiled_ticks (hs : L.Fits (duration k w d n ε) w) (r : ℕ) (u : Net G J A B) :
    (L.expand (program W.blank u)).ticks * (Z.code.period + Z.code.reader.body.ticks) ^ r ≤
      (1 + (1 + u.ticks)) * multiplier Z k w d n r ε := by
  rw [hs.ticks_expand, program_ticks, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (dominates Z _ _ _ _ _ _
    (Entrance.period_scale _ _ _ _) (by unfold radix; omega))

theorem compiled_space (hs : L.Fits (duration k w d n ε) w) (r : ℕ) (u : Net G J A B) :
    (L.expand (program W.blank u)).space * max Z.code.width Z.code.reader.body.space ^ r ≤
      u.space * Fintype.card Q * multiplier Z k w d n r ε := by
  have hh := (hs.space_expand _).trans (Nat.mul_le_mul_right _ (program_space W.blank u))
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (dominates Z _ _ _ _ _ _
    (Entrance.width_scale _ _ _ _) (by unfold radix; omega))

end

/-!
## All five resource bounds for an arbitrary timed source
-/

section

def widthPrice := (Fintype.card Q + (5 + (1 + Fintype.card Q))) * Z.device.width

def timePrice := 4 * Z.device.ticks

def sizePrice (k : ℕ) := (multiple k + k * 6) * Z.device.slots

def Priced (k M : ℕ) (u : Net G J A B) (z : Seam.Panel H A B) :=
  z.Fits (Fintype.card A * (5 * M ^ 5)) (Fintype.card B * (1 * M ^ 5))
    (u.space * (widthPrice Z * M ^ 5)) (u.ticks * (timePrice Z * M ^ 5))
    (u.events.length * (sizePrice Z k * M ^ 5))

variable [Nonempty A] [Fintype J] {L : Implementation (symbols G W.blank) (alphabet W).clocked
    (count k w d u.events.length ε)} {z : Seam.Panel H A B}

theorem priced (hg : G.Bounded k) (hn : u.Numbered)
    (hs : L.Fits (duration k w d u.events.length ε) w)
    (hz : Z.Cost r (L.expand (first G J W.blank A)) (L.expand (rest W.blank u)) z) :
    Priced Z k (multiplier Z k w d u.events.length r ε) u z := by
  have hi := columns_bound Z k w d u.events.length r ε
  have hl := compiled_bank Z hs A J r
  have hm := multiplier_pos Z k w d u.events.length r ε
  refine ⟨hz.once, hz.timed, hz.input.trans (raw_bound hi hl hm _),
    hz.output.trans ?_, hz.width.trans ?_, hz.ticks.trans ?_, hz.volume.trans ?_⟩
  · rw [one_mul]
    exact Nat.mul_le_mul_left _ (hi.trans (power_five _))
  · exact width_bound (compiled_space Z hs r u) (Entrance.input_space u) hi hl hm _
  · exact time_bound (compiled_ticks Z hs r u) u.ticks_pos hm _
  exact volume_bound (compiled_volume Z (translated_size hg hn w d ε) r)
    ((Entrance.input_space u).trans (bounded_space hg u)) hi hl hm _

end

end

/-!
## Convert the complete physical bill to a polylogarithmic overhead
-/

section

open Seam Entrance

structure Cost where
  program : Budget
  input : Polylog
  output : Polylog

structure Cost.Holds (C : Cost) (u : Net G J A B) (z : Seam.Panel H A B) (ε : ℝ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  work : C.program.Holds u z.rows.net u.space ε
  pins : (Fintype.card z.pins : ℝ) ≤ Fintype.card A * C.input.cost u.events.length ε
  endPins : (Fintype.card z.outputs : ℝ) ≤ Fintype.card B * C.output.cost u.events.length ε

variable (Z : Installation W S H) {u : Net G J A B} {z : Seam.Panel H A B}

def base (k w d : ℕ) := enlarge k (charge w d (radix Z) 1)

def bill (k w d : ℕ) : Cost :=
  let C := base Z k w d
  ⟨⟨fifth C (widthPrice Z), fifth C (timePrice Z), fifth C (sizePrice Z k)⟩,
    fifth C 5, fifth C 1⟩

theorem times_fifth (a : ℕ) {C : Polylog} {M t : ℕ}
    (h : (M : ℝ) ≤ C.cost n ε) (hs : s ≤ t * (a * M ^ 5)) :
    (s : ℝ) ≤ (t : ℝ) * (fifth C a).cost n ε := by
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (fifth_bound a h) (by positivity)

theorem invoice (he : 0 < ε)
    (hv : s ≤ Launch.volume k u.events.length * Launch.scale k w d u.events.length ε)
    (hp : Priced Z k (multiplier Z k w d u.events.length (depth 1 s (precision ε)) ε) u z) :
    (bill Z k w d).Holds u z ε := by
  have hh := (multiplier_polylog Z hv u.events_pos he).trans (larger _ k u.events_pos he)
  exact ⟨hp.once, hp.timed, ⟨times_fifth _ hh hp.width, times_fifth _ hh hp.ticks,
    times_fifth _ hh hp.volume⟩, times_fifth _ hh hp.input, times_fifth _ hh hp.output⟩

end

/-!
## Compile without a transversal action hypothesis or an ideal encoding step
-/

section

open Seam Target

variable {Z : Installation W S H} {h : Definition20 (alphabet W) W S q ℓ}

variable [Nonempty S] [Nonempty A] [Nonempty B] {u : Net G J A B}

theorem Receipt.checked [Fintype J] (hz : Z.Ready h) (hg : G.Bounded k)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel H A B}
    (hr : Receipt Z k w d u ε z) :
    (bill Z k w d).Holds u z ε ∧ Simulates z u Z.device.threshold ε := by
  obtain ⟨L, hs, ha, hr⟩ := hr
  obtain ⟨hc, hh⟩ := execute hz hg hn ht he hs ha z hr
  exact ⟨invoice Z he (translated_size hg hn w d ε) (priced Z hg hn hs hc), hh⟩

open Entrance

omit [Nonempty S] [Nonempty A] [Nonempty B] in
theorem unnumber {z : Seam.Panel H A B} {C : Cost}
    (hc : C.Holds (canonical u) z ε) (hh : Simulates z (canonical u) μ ε) :
    C.Holds u z ε ∧ Simulates z u μ ε := by
  obtain ⟨ho, ht, ⟨hS, hT, hV⟩, hi, he⟩ := hc
  rw [canonical_space, canonical_length] at hS
  rw [canonical_ticks, canonical_length] at hT
  rw [canonical_length] at hV hi he
  refine ⟨⟨ho, ht, ⟨hS, hT, hV⟩, hi, he⟩, fun b O _ _ f => ?_⟩
  have hr := hh b O f
  rwa [expected, canonical_ideal] at hr

theorem Built.checked (hz : Z.Ready h) (hg : G.Bounded k)
    (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel H A B} (hr : Built Z k w d u ε z) :
    (bill Z k w d).Holds u z (ε / 2) ∧ Simulates z u Z.device.threshold (ε / 2) := by
  obtain ⟨hc, hh⟩ := Receipt.checked hz hg (canonical_numbered u)
    ((canonical_timed u).mpr ht) (show 0 < ε / 2 by positivity) hr
  exact unnumber hc hh

end

/-!
## Half the tolerance gives the sum of absolute differences
-/

section

open Seam Entrance

def Cost.increase (C : Cost) : Cost := ⟨C.program.increase, C.input.increase, C.output.increase⟩

theorem Cost.Holds.half {u : Net G J A B} {z : Seam.Panel H A B} {C : Cost}
    (h : C.Holds u z (ε / 2)) (he : 0 < ε) : C.increase.Holds u z ε :=
  ⟨h.once, h.timed, h.work.half he,
    h.pins.trans (mul_le_mul_of_nonneg_left (C.input.half u.events_pos he) (by positivity)),
    h.endPins.trans (mul_le_mul_of_nonneg_left (C.output.half u.events_pos he) (by positivity))⟩

def Physical (z : Seam.Panel H A B) (u : Net G J A B) (μ ε : ℝ) :=
  ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.rows.net.Live Ω),
      (∀ i, p.rates i ≤ μ) → ∀ d : ∀ F, Ω → z.rows.Strategy F,
      let out := z.rows.law (x ∘ z.source) (f ∘ z.read) p d
      IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
    (∀ η : ℝ, 0 ≤ η → η < μ →
      ∀ d : PostGate H z.names, d.Within η →
      let out := z.rows.net.noisy d.after (density (x ∘ z.source)) (f ∘ z.read)
      IsProbDist out ∧ variation out (expected u x f) ≤ ε)

theorem Simulates.physical {u : Net G J A B} {z : Seam.Panel H A B}
    (h : Simulates z u μ (ε / 2)) : Physical z u μ ε := by
  intro b O _ _ f
  obtain ⟨hs, hc⟩ := h b O f
  exact ⟨fun _ _ p => hs.recorded p, fun _ => hc.physical⟩

end

/-!
## A single physical threshold for all bounded source families
-/

section

open Seam Target

theorem installed (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (H : Alphabet Q) (hw : Script.Complete H) :
    let _ := h.sites
    ∃ Z : Installation W S H, Z.Ready h := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := strong_compiler h hf hq
  obtain ⟨n, hn⟩ := small_limit
    (tolerance_pos Q (maxPorts W) (strength_pos Y.slots w))
  obtain ⟨B⟩ := JointBackend.exists_of_complete ⟨W.blank⟩ hw
    (menu_bound W.blank (clocked_arity h.universal)) n
  exact ⟨⟨Y, w, n, B⟩, hy, hn⟩

theorem family (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (H : Alphabet Q) (hw : Script.Complete H) :
    let _ := h.sites
    ∃ Z : Installation W S H, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ k : ℕ, ∃ w d : ℕ, ∃ C : Cost, ∀ G : Alphabet Q, G.Bounded k →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net G J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Built Z k w d u ε z) ∧ ∀ z, Built Z k w d u ε z →
          C.Holds u z ε ∧ Physical z u Z.device.threshold ε := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ := installed h hf hq H hw
  refine ⟨Z, hz, Z.device.positive, fun k => ?_⟩
  obtain ⟨w, d, _, hl⟩ := (clocked_complete h.universal).libraries (max k (Fintype.card Q))
  refine ⟨w, d, (bill Z k w d).increase, ?_⟩
  intro G hg J A B _ _ u ht ε he
  refine ⟨build Z k (hl _ (bounded W.blank hg)) ht he, ?_⟩
  intro z hr
  obtain ⟨hc, hh⟩ := hr.checked hz hg ht he
  exact ⟨hc.half he, hh.physical⟩

end

end Launch

/-!
## Raw repeated inputs for the supplied code without a controlled-label equation
-/

section

open PhysicalClock Target Entrance

variable {W : SetUp Q}

/-- Direct compilation with a supplied finite self-recursive code and a
universal physical alphabet of the same dimension. The installation
and tolerance are fixed before the source family. For every timed source
there is an actual installation receipt. Every circuit with that receipt
satisfies the bill and the two physical output estimates. -/
theorem Definition20.theorem14_selected
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (H : Alphabet Q) (hw : H.UniversalFamily) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S H, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ k : ℕ, ∃ w d : ℕ, ∃ C : Launch.Cost, ∀ G : Alphabet Q, G.Bounded k →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net G J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Launch.Built Z k w d u ε z) ∧ ∀ z, Launch.Built Z k w d u ε z →
          C.Holds u z ε ∧
          ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
            (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.rows.net.Live Ω),
              (∀ i, p.rates i ≤ Z.device.threshold) → ∀ d : ∀ F, Ω → z.rows.Strategy F,
              let out := z.rows.law (x ∘ z.source) (f ∘ z.read) p d
              IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
            (∀ η : ℝ, 0 ≤ η → η < Z.device.threshold →
              ∀ d : PostGate H z.names, d.Within η →
              let out := z.rows.net.noisy d.after (density (x ∘ z.source)) (f ∘ z.read)
              IsProbDist out ∧ variation out (expected u x f) ≤ ε) :=
  Launch.family h hf hq H hw.complete

/-- Specializing the installation to the supplied native alphabet
itself. The selector and memory have been physically compiled. -/
theorem Definition20.theorem12_13_selected
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∃ w d : ℕ, ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
        (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Launch.Built Z (maxPorts W) w d u ε z) ∧
        ∀ z, Launch.Built Z (maxPorts W) w d u ε z →
          C.Holds u z ε ∧ Launch.Physical z u Z.device.threshold ε := by
  let _ := h.sites
  obtain ⟨Z, hz, hp, hall⟩ :=
    Launch.family h hf hq (alphabet W).clocked (clocked_complete h.universal)
  obtain ⟨w, d, C, hc⟩ := hall (maxPorts W)
  exact ⟨Z, hz, hp, w, d, C, hc _ (clocked_arity h.universal)⟩

end

/-!
## The input-width resource statement for two Definition 19 families
-/

section

open Target

variable {W : SetUp Q}

/-- Both gate alphabets may be different from the one supplied with
the code. The source and target have the same local dimension. The
positive threshold is chosen before the source family. The output is
read by the recursive vote of the installed reader. -/
theorem Definition20.theorem14_selected_universal
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) {T : SetUp Q} (hw : T.Valid) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet T), Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ L : SetUp Q, L.Valid → ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ z : Seam.Panel (alphabet T) A B,
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v ε ∧
          (∃ (r : ℕ) (e : z.outputs ≃ region S r B),
            ∀ y, z.read y = Z.code.reader.ballot r B (y ∘ e.symm)) ∧
          Launch.Physical z u Z.device.threshold ε := by
  let _ := h.sites
  obtain ⟨Z, hz, hp, hall⟩ :=
    Launch.family h hf hq (alphabet T) (Alphabet.universal_target hw).complete
  refine ⟨Z, hz, hp, fun L hl => ?_⟩
  obtain ⟨w, d, C, ha⟩ := hall (Fintype.card L.arity)
  refine ⟨C, fun J A B u ht ε he => ?_⟩
  obtain ⟨hA, hB⟩ := source_ports hl u
  obtain ⟨⟨z, hb⟩, hh⟩ := ha _ (source_bounded hl) J A B u ht ε he
  obtain ⟨hc, hm⟩ := hh z hb
  obtain ⟨hs, ho⟩ := source_width u
  refine ⟨z, hc.once, hc.timed, ?_, hc.work.time, hc.work.size, hc.pins, ?_, hb.reads, hm⟩
  · simpa only [hs] using hc.work.space
  simpa only [ho] using hc.endPins

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
