/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.TargetClock
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Threshold
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Accuracy and overhead of the target translation

The noisy translation at fixed accuracy, constants for space, time and size, and the polylogarithmic
form of Theorem 14.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open GateDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

/-!
## Solovay–Kitaev on the actual target net

Neither the cost per layer nor the word bound needs a finite alphabet.
A requested unitary can use every wire including the spectator ports of
any particular layer.
-/

section

variable (L : Layout Q X) (C : Ports) [Nonempty C] [Nonempty L.ports]
    [Fintype X] [DecidableEq X]

local notation "UX" => Matrix.unitaryGroup X ℂ

open Program SolovayKitaev

theorem builder (h : T.Valid) (e : L.ports ≃ T.arity ⊕ C) :
    Nonempty (Program.Builder T₁ L (letters T L C) (layerCost T L C)) := by
  let : Nonempty X := ⟨origin T L⟩
  apply build_synthesizer (letters_universal T L C h e)
  intro V hv
  rcases hv with rfl | hv
  · obtain ⟨P, hl, _, hc⟩ := word T L C [] (by simp)
    exact ⟨P, hl, by simpa using hc⟩
  obtain ⟨P, hl, _, hc⟩ := letter T L C V hv
  exact ⟨P, hl, hc⟩

theorem synthesize (h : T.Valid) (e : L.ports ≃ T.arity ⊕ C) :
    Program.Synthesis T₁ L := by
  let : Nonempty X := ⟨origin T L⟩
  obtain ⟨B⟩ := builder T L C h e
  exact B.synthesis (layerCost_pos _ _ _)

end

/-!
## A fixed dilation register for all source channels on these ports

There is room for every Kraus index after Gram reduction. One active
bus and a nonempty complement remain available for gate placement.
-/

section

def slide (A B C : Type) : (A ⊕ (B ⊕ C)) ≃ B ⊕ (A ⊕ C) :=
  (Equiv.sumAssoc A B C).symm.trans
    (((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans (Equiv.sumAssoc B A C))

def expose (A B C D : Type) : (A ⊕ (B ⊕ (C ⊕ D))) ≃ C ⊕ (A ⊕ (B ⊕ D)) :=
  ((Equiv.refl A).sumCongr (slide B C D)).trans (slide A C (B ⊕ D))

def environment (I : Type) [Fintype I] [DecidableEq I] :=
  (Script.bus Q T.arity).pair (Layout.word Q (Option I))

theorem environment_code (h : T.Valid) (L : Layout Q X) (I : Type) :
    Nonempty (I ↪ X × (Wire T.arity Q × (Option I → Q))) := by
  classical
  let := h.alphabet_size
  obtain ⟨a, ha⟩ := exists_ne T.blank
  refine ⟨⟨fun i => (origin T L, (fun _ => T.blank), fun j =>
    if j = some i then a else T.blank), ?_⟩⟩
  intro x y he
  have hv := congrFun (Prod.mk.inj (Prod.mk.inj he).2).2 (some x)
  by_contra hn
  simp [hn, ha] at hv

variable (L : Layout Q X) (M : Layout Q Y) (W : Layout Q Z) [Nonempty W.ports]

abbrev occupied : Nonempty (L.pair W).ports.Carrier :=
  (inferInstance : Nonempty W.ports).map Sum.inr

def interchange : Wiring (M.pair (L.pair W)) (L.pair (M.pair W)) :=
  (Wiring.assoc M L W).symm.trans
    (((Wiring.flip M L).pair (Wiring.refl W)).trans (Wiring.assoc L M W))

def enter : Program T₁ L (M.pair (L.pair W)) :=
  letI := occupied M W
  (reserve T L (M.pair W)).route (Wiring.refl L) (interchange L M W)

def inset : X ↪ Y × (X × Z) :=
  (Function.Embedding.sectL X (origin T (M.pair W))).trans
    (interchange L M W).basis.symm.toEmbedding

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem enter_exact : (enter T L M W).Exact (basisInclusion (inset T L M W)) := by
  let := occupied M W
  intro A ha
  unfold enter at ha
  rw [(reserve_exact T L (M.pair W)).route _ _ _ ha]
  ext x y
  rw [Matrix.submatrix_apply, PolynomialMachine.columnsOf, Matrix.of_apply, basisInclusion,
    Matrix.submatrix_apply, Matrix.one_apply]
  change (if (interchange L M W).basis x = (y, origin T (M.pair W)) then (1 : ℂ) else 0) =
    if x = (interchange L M W).basis.symm (y, origin T (M.pair W)) then 1 else 0
  simp only [Equiv.eq_symm_apply]

end

/-!
## Every finite channel admits a timed target implementation

These constants are chosen before the channel, its Kraus presentation
and the accuracy. Empty input and output registers are included.
-/

section

variable (L : Layout Q X) (M : Layout Q Y) [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

theorem compile_channel (h : T.Valid) :
    ∃ w d : ℕ, 0 < w ∧ ∀ K : KrausFamily X Y, K.IsTP →
      Program.Achieves T₁ L M w d K.map := by
  let : DecidableEq (Wire T.arity Q × (Option (Y × X) → Q)) := inferInstance
  let : Fintype (Wire T.arity Q × (Option (Y × X) → Q)) := inferInstance
  let W := environment T (Y × X)
  let : Nonempty X := ⟨origin T L⟩
  let : Nonempty W.ports.Carrier := ⟨Sum.inr (none : Option (Y × X))⟩
  let := occupied L W
  let := occupied M (L.pair W)
  let C := side M.ports (side L.ports (Ports.of (Option (Y × X))))
  let : Nonempty C.Carrier := ⟨Sum.inr (Sum.inr (none : Option (Y × X)))⟩
  have hs := synthesize T (M.pair (L.pair W)) C h
    (expose M.ports L.ports T.arity (Option (Y × X)))
  let P := enter T L M W
  let R := returnWork T M (L.pair W)
  obtain ⟨w, d, hw, hh⟩ := hs.dilate P R
  refine ⟨w, d, hw, fun K hk => ?_⟩
  obtain ⟨D, ht, he, ⟨i⟩⟩ := Program.bounded_environment K hk
  obtain ⟨j⟩ := environment_code T h L (Y × X)
  have ha : (basisInclusion (inset T L M W))ᴴ * basisInclusion (inset T L M W) = 1 :=
    basisInclusion_isIsometry _
  obtain ⟨U, hu⟩ := Program.realizes_environment P R ha
    ((enter_exact T L M W).line.channel ha)
    (return_channel T M (L.pair W)) D ht (i.trans j)
  rw [← he, ← hu]
  exact hh U

theorem complete (h : T.Valid) : Script.Complete T₁ := by
  refine Script.complete_of_programs ?_ ?_
  · intro A ha
    let B := Script.bus Q A
    let : Nonempty B.ports.Carrier := ha
    let : Nonempty Q.Carrier := ⟨T.blank⟩
    exact ⟨_, Script.pulse_of_line (hold T B) (hold_time T B) (hold_exact T B).line⟩
  intro A B
  exact compile_channel T (Script.bus Q A) (Script.bus Q B) h

end

end Target

end

section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

/-!
## Compiling a bounded mixed source onto arbitrary universal hardware

This gives the approximation and overhead conclusions of Theorem 7
at fixed local dimension. The proof constructs circuits of bounded
length and does not assert a search runtime for arbitrary complex data.
-/

namespace Target

variable {T : SetUp Q}

theorem approximation (h : T.Valid) (b : ℕ) :
    ∃ w d : ℕ, 0 < w ∧
      ∀ K : Alphabet Q, K.Bounded b →
      ∀ (J : Type) (A B : Ports) (u : Net K J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (I : Ports) (v : Net (alphabet T) I A B),
        Entrance.Translation u v w d (min ε 1) ∧
        ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (g : Wire B Q → O),
          totalVariationDistance (Entrance.expected v x g) (Entrance.expected u x g) ≤ ε / 2 := by
  obtain ⟨w, d, hw, hall⟩ := (complete T h).libraries b
  refine ⟨w, d, hw, ?_⟩
  intro K hk J A B u ht ε hε
  have hp := lt_min hε zero_lt_one
  obtain ⟨I, v, hv⟩ := Entrance.translate (hall K hk) u ht hp
  refine ⟨I, v, hv, ?_⟩
  intro x O _ _ g
  exact (Entrance.source_error u v hv.close hp.le x g).trans (by linarith [min_le_left ε 1])

end Target

/-- A fixed physical substitution is chosen once, independently of the
computation and its error budget. -/
structure Backend (G H : Alphabet Q) (q : ℝ) where
  slots : ℕ
  ticks : ℕ
  width : ℕ
  compiler : Implementation G H slots
  schedule : compiler.Fits ticks width
  close : compiler.Approximates (min (q / 2) 1)

namespace Backend

theorem exists_of_complete (h : Script.Complete H) (hk : G.Bounded b) (hq : 0 < q) :
    Nonempty (Backend G H q) := by
  obtain ⟨w, d, _, hl⟩ := h.library hk
  obtain ⟨L, hc, ha⟩ := hl (min (q / 2) 1) (by positivity) (min_le_right _ _)
  exact ⟨⟨_, _, _, L, hc, ha⟩⟩

theorem exists_of_valid {T : Target.SetUp Q} (h : T.Valid) (hk : G.Bounded b) (hq : 0 < q) :
    Nonempty (Backend G (Target.alphabet T) q) :=
  exists_of_complete (Target.complete T h) hk hq

end Backend

/-!
## The noisy target translation at fixed accuracy

Each synthesized block is contracted to a single CPTP replacement of
the intended gate. This includes blank, trace and idle locations. It
requires no inverse channel or factorization of a leakage operation.
-/

namespace Backend

variable (L : Backend G H q)

def threshold : ℝ := reducedRate q (min (q / 2) 1) L.slots

theorem positive (hq : 0 < q) : 0 < L.threshold :=
  reducedRate_pos _ (lt_of_le_of_lt (min_le_left _ _) (by linarith))

variable [DecidableEq J]

def execute (z : Net G J A B) := L.compiler.compile z

theorem costs (z : Net G J A B) (hn : z.events.Nodup) (ht : z.Timed) :
    (L.execute z).Numbered ∧ (L.execute z).Timed ∧
    (L.execute z).ticks = z.ticks * L.ticks ∧ (L.execute z).space ≤ z.space * L.width ∧
    (L.execute z).events.length ≤ z.events.length * L.slots :=
  L.schedule.compile z hn ht

theorem transfer [Fintype O] [DecidableEq O] (hq : 0 < q)
    {z : Net G J A B} {x : Wire A Q} {f : Wire B Q → O} {p : O → ℝ}
    (h : z.LocalOutput x f p q ε) :
    (L.execute z).LocalOutput x f p L.threshold ε := by
  intro η hη hr d hd
  have hh := L.schedule.contract_close L.close hη (hd.via (L.compiler.expand z).enumerate)
  have hx := h _ (by positivity : 0 ≤ (L.slots : ℝ) * η + min (q / 2) 1)
    (effective_rate hη hr) _ hh
  rw [execute, Implementation.compile, Net.noisy, Net.packed_run, L.compiler.run_expand]
  exact hx

end Backend

namespace Entrance

/-!
## Final resource accounting in source units

A dimension change can multiply the number of sites at either end.
Internal locations and elapsed time are charged at their actual
multipliers. Source workspace and input width remain separate.
-/

section

variable {X Y Z T : Ports} {U W : Alphabet X} {V : Alphabet T} {I I' J' : Type}
    {a c p l i j : ℕ}

structure Estimate (u : Net K J A B) (z : Net V I C D)
    (w d s m t p a k r b : ℕ) (ε : ℝ) : Prop where
  input : (Fintype.card C : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card A) * a
  output : (Fintype.card D : ℝ) ≤ overhead w d s u.events.length ε (Fintype.card B) * a
  size : (z.events.length : ℝ) ≤ overhead w d m u.events.length ε u.events.length * k
  time : (z.ticks : ℝ) ≤ overhead w d t u.events.length ε u.ticks * r
  space : (z.space : ℝ) ≤ overhead w d p u.events.length ε u.space * b

theorem scale_bill (h : (i : ℝ) ≤ overhead w d s l ε (a * b)) (hj : j ≤ i * c) :
    (j : ℝ) ≤ overhead w d s l ε a * (↑(b * c) : ℝ) := by
  refine (Nat.cast_le.mpr hj).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  unfold overhead
  push_cast
  exact le_of_eq (by ring)

theorem scale_one (h : (i : ℝ) ≤ overhead w d s l ε a) (hj : j ≤ i * c) :
    (j : ℝ) ≤ overhead w d s l ε a * c := by
  refine (Nat.cast_le.mpr hj).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem change_bill {u : Net K J A B} {x : Net U J' E F}
    {z : Net W I' Y Z} {v : Net V I C D}
    (h : Resources x z w d s m t p ε)
    (hi : Fintype.card E = Fintype.card A * a)
    (ho : Fintype.card F = Fintype.card B * a)
    (he : x.events.length = u.events.length) (ht : x.ticks = u.ticks)
    (hs : x.space = u.space * a)
    (hi' : Fintype.card C ≤ Fintype.card Y * c)
    (ho' : Fintype.card D ≤ Fintype.card Z * c)
    (he' : v.events.length ≤ z.events.length * k) (ht' : v.ticks ≤ z.ticks * r)
    (hs' : v.space ≤ z.space * b) :
    Estimate u v w d s m t p (a * c) k r (a * b) ε := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  rw [he, hi] at h₁
  rw [he, ho] at h₂
  rw [he] at h₃
  rw [he, ht] at h₄
  rw [he, hs] at h₅
  exact ⟨scale_bill h₁ hi', scale_bill h₂ ho', scale_one h₃ he', scale_one h₄ ht',
    scale_bill h₅ hs'⟩

end

/-!
## The physical net and its total variation guarantee

The interfaces are explicit arguments. The field implementation uses
exactly repetition at input and the installed vote at output.
-/

section

variable {I : Type} {p : ℕ}

structure Compiled {T : Ports} {V : Alphabet T} [Fintype I]
    (u : Net K J A B) (z : Net V I C D)
    (load : Wire A Q → Wire C T) (read : Wire D T → Wire B Q)
    (w d s m t p a k r b : ℕ) (q ε : ℝ) : Prop where
  numbered : z.Numbered
  timed : z.Timed
  cost : Estimate u z w d s m t p a k r b (min ε 1)
  robust : ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.LocalOutput (load x) (f ∘ read) (expected u x f) q ε

variable {P : Book G S m} {L R : Reader G S m} [Nonempty S] [Nonempty A] [Nonempty B]
    [Fintype I] [DecidableEq I]

theorem Simulation.deploy {u : Net K J A B} {v : Net G I A B}
    (h : Simulation P L R u v w d t p r q η ε) (Y : Backend G H η) (hp : 0 < η) :
    Compiled u (Y.execute (physical P L R r v))
      (repetition S r) (R.ballot r B)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      1 Y.slots Y.ticks Y.width Y.threshold ε := by
  obtain ⟨hn, ht, he, hs, hv⟩ := Y.costs _ h.packed.once h.clock
  have hc := h.cost
  exact ⟨hn, ht,
    ⟨by simpa only [Nat.cast_one, mul_one] using hc.input,
      by simpa only [Nat.cast_one, mul_one] using hc.output,
      scale_one hc.size hv, scale_one hc.time he.le, scale_one hc.space hs⟩,
    fun x O _ _ f => Y.transfer hp (h.coherent x O f)⟩

end

end Entrance

/-!
## Putting the three overheads in the form of Theorem 14

For all accuracies up to one half the logarithm is exactly log(v/ε).
For coarser accuracy we cap the denominator to keep the bound valid
even with a single source location.
-/

theorem Net.events_pos (u : Net G J A B) : 0 < u.events.length := by
  induction u with
  | gate => exact Nat.zero_lt_succ _
  | thenDo _ _ hu _ => rw [events, List.length_append]; exact Nat.add_pos_left hu _
  | both _ _ hu _ => rw [events, List.length_append]; exact Nat.add_pos_left hu _
  | wires _ _ _ hu => exact hu

namespace Entrance

def logSize (v : ℕ) (ε : ℝ) : ℝ := Real.log (v / min ε (1 / 2))

theorem digits_scale {v : ℕ} (hv : 0 < v) (hp : 0 < ε) :
    (digits v (min ε 1) : ℝ) ≤ 7 * logSize v ε := by
  have hv' : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  let e := min ε (1 / 2)
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ min ε 1 :=
    min_le_min le_rfl (by norm_num)
  have h₂ : Real.log 2 ≤ Real.log (v / e) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by
      unfold e
      linarith [min_le_right ε ((1 : ℝ) / 2)]))
  have hl : 2 * ((v : ℝ) + 1) / min ε 1 ≤ 2 * 2 * (v / e) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by linarith) he he'
  refine (digits_upper v (lt_min hp zero_lt_one) (min_le_right _ _)).trans ?_
  have hx := Real.log_le_log (by positivity) hl
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num)
    (by norm_num)] at hx
  change _ ≤ 7 * Real.log (v / e)
  linarith [Real.log_two_gt_d9]

structure Polylog where
  factor : ℝ
  degree : ℕ
  pos : 0 < factor
  degree_pos : 0 < degree

def Polylog.cost (C : Polylog) (v : ℕ) (ε : ℝ) : ℝ :=
  C.factor * logSize v ε ^ C.degree

def power (d b : ℕ) := ⌈(d : ℝ) + Real.logb 2 b⌉₊ + 1

def priceFactor (w d b : ℕ) : ℝ :=
  price w * ((b : ℝ) ^ 2 * coefficient w d ^ Real.logb 2 b)

theorem priceFactor_nonneg (w d b : ℕ) : 0 ≤ priceFactor w d b := by
  have hc := zero_le_one.trans (coefficient_one w d)
  unfold priceFactor
  positivity

def charge (w d b a : ℕ) : Polylog where
  factor := (priceFactor w d b * a + 1) * 7 ^ power d b
  degree := power d b
  pos := by
    have hp := priceFactor_nonneg w d b
    positivity
  degree_pos := Nat.succ_pos _

end Entrance

namespace Entrance

/-!
## Uniform constants for space, time and the number of locations
-/

theorem absorb {v : ℕ} (hv : 0 < v) (hp : 0 < ε) (w d b a n : ℕ) :
    overhead w d b v (min ε 1) n * a ≤ n * (charge w d b a).cost v ε := by
  let D := (digits v (min ε 1) : ℝ)
  let C := priceFactor w d b
  have hC : 0 ≤ C := priceFactor_nonneg _ _ _
  have hD : 1 ≤ D := digits_one _ _
  have h₁ : (d : ℝ) + Real.logb 2 b ≤ power d b :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have h₂ : D ^ ((d : ℝ) + Real.logb 2 b) ≤ (7 * logSize v ε) ^ power d b := by
    refine (Real.rpow_le_rpow_of_exponent_le hD h₁).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans hD) (digits_scale hv hp) _
  have h₃ : (n : ℝ) * (C * a) ≤ n * (C * a + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  change (n : ℝ) * C * D ^ ((d : ℝ) + Real.logb 2 b) * a ≤
    n * ((C * a + 1) * 7 ^ power d b * logSize v ε ^ power d b)
  calc
    _ = (n : ℝ) * (C * a) * D ^ ((d : ℝ) + Real.logb 2 b) := by ring
    _ ≤ (n : ℝ) * (C * a + 1) * (7 * logSize v ε) ^ power d b :=
      mul_le_mul h₃ h₂ (Real.rpow_nonneg (zero_le_one.trans hD) _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

structure Budget where
  space : Polylog
  time : Polylog
  size : Polylog

def charges (w d p t m b r k : ℕ) : Budget :=
  ⟨charge w d p b, charge w d t r, charge w d m k⟩

structure Budget.Holds {T : Ports} {V : Alphabet T} {I : Type} (Y : Budget)
    (u : Net G J A B) (z : Net V I C D) (n : ℕ) (ε : ℝ) : Prop where
  space : (z.space : ℝ) ≤ n * Y.space.cost u.events.length ε
  time : (z.ticks : ℝ) ≤ u.ticks * Y.time.cost u.events.length ε
  size : (z.events.length : ℝ) ≤ u.events.length * Y.size.cost u.events.length ε

theorem Estimate.budget {T : Ports} {V : Alphabet T} {I : Type} {a p : ℕ}
    {u : Net G J A B} {z : Net V I C D}
    (h : Estimate u z w d s m t p a k r b (min ε 1)) (he : 0 < ε) :
    (charges w d p t m b r k).Holds u z u.space ε :=
  ⟨h.space.trans (absorb u.events_pos he _ _ _ _ _),
    h.time.trans (absorb u.events_pos he _ _ _ _ _),
    h.size.trans (absorb u.events_pos he _ _ _ _ _)⟩

/-!
## The unhalved output error in the SIAM edition

Section 2.6, footnote 3 uses the sum of absolute differences. The
library's statistical distance is half that sum. Halving the requested
accuracy changes the constants of the three resource bounds.
-/

def variation [Fintype O] (f g : O → ℝ) : ℝ := ∑ i, |f i - g i|

theorem variation_le [Fintype O] {f g : O → ℝ} (h : totalVariationDistance f g ≤ ε / 2) :
    variation f g ≤ ε := by
  unfold totalVariationDistance at h
  unfold variation
  linarith

theorem logSize_half {v : ℕ} (hv : 0 < v) (hp : 0 < ε) :
    logSize v (ε / 2) ≤ 2 * logSize v ε := by
  have hv' : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  let e := min ε (1 / 2)
  have he : 0 < e := by unfold e; positivity
  have he' : e / 2 ≤ min (ε / 2) (1 / 2) := by
    unfold e
    exact le_min (by linarith [min_le_left ε ((1 : ℝ) / 2)])
      (by linarith [min_le_right ε ((1 : ℝ) / 2)])
  have h₂ : Real.log 2 ≤ Real.log (v / e) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by
      unfold e
      linarith [min_le_right ε ((1 : ℝ) / 2)]))
  have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) v)
    (by positivity : 0 < e / 2) he'
  rw [div_div_eq_mul_div, mul_div_right_comm] at h₁
  have hh := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (by norm_num)] at hh
  change _ ≤ 2 * Real.log (v / e)
  unfold logSize
  linarith

def Polylog.increase (C : Polylog) : Polylog :=
  ⟨C.factor * 2 ^ C.degree, C.degree, mul_pos C.pos (by positivity), C.degree_pos⟩

theorem Polylog.half (C : Polylog) {v : ℕ} (hv : 0 < v) (hp : 0 < ε) :
    C.cost v (ε / 2) ≤ C.increase.cost v ε := by
  have hh : 0 ≤ logSize v (ε / 2) := by
    have h := digits_scale hv (show 0 < ε / 2 by positivity)
    linarith [digits_one v (min (ε / 2) 1)]
  change C.factor * logSize v (ε / 2) ^ C.degree ≤
    C.factor * 2 ^ C.degree * logSize v ε ^ C.degree
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (logSize_half hv hp) _) C.pos.le

def Budget.increase (C : Budget) : Budget :=
  ⟨C.space.increase, C.time.increase, C.size.increase⟩

theorem Budget.Holds.half {T : Ports} {V : Alphabet T} {I : Type} {n : ℕ}
    {u : Net G J A B} {z : Net V I C D} {Y : Budget}
    (h : Y.Holds u z n (ε / 2)) (hp : 0 < ε) : Y.increase.Holds u z n ε :=
  ⟨h.space.trans (mul_le_mul_of_nonneg_left (Y.space.half u.events_pos hp) (by positivity)),
    h.time.trans (mul_le_mul_of_nonneg_left (Y.time.half u.events_pos hp) (by positivity)),
    h.size.trans (mul_le_mul_of_nonneg_left (Y.size.half u.events_pos hp) (by positivity))⟩

end Entrance

section

variable {T X : Ports}

namespace Entrance

/-!
## The cost of two fixed changes of local dimension

An input symbol takes one source register. A protected physical site
takes one hardware register. The hardware schedule pays separately
for its work, duration and auxiliary capacity.
-/

section

variable {U : Alphabet X} {V : Alphabet T} {I : Type} [DecidableEq I]
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {u : Net U J A B} {z : Net G I C D}

theorem digit_bill (Y : Backend (g.gates G) V q)
    (hn : z.events.Nodup) (ht : z.Timed)
    (h : Resources (a.expand u) z w d s m t p ε) :
    (Y.execute (g.expand z)).Numbered ∧ (Y.execute (g.expand z)).Timed ∧
      Estimate u (Y.execute (g.expand z)) w d s m t p
        (Fintype.card E * Fintype.card F) Y.slots Y.ticks
        (Fintype.card E * (Fintype.card F * Y.width)) ε := by
  obtain ⟨hn', ht', he, hs, hv⟩ := Y.costs (g.expand z) (by rw [g.events]; exact hn)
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

/-!
## End-to-end deployment across three local dimensions

The hardware compiler is fixed independently of the source circuit.
The proof starts with basis data on the actual physical ports and
ends with a deterministic function of their basis measurement.
-/

section

variable {U : Alphabet X} {V : Alphabet T} {I : Type} [Fintype I] [DecidableEq I]
    {p : ℕ} {a : Adapter X (words E Q)} {g : Adapter Q (words F T)}

variable {P : Book G S m} {L R : Reader G S m} {c : Coding Q S} {Z : Companion G}
    [Nonempty S] [Nonempty E] [Nonempty A] [Nonempty B]

theorem Simulation.deploy_digits {u : Net U J A B} {v : Net G I (grid A E) (grid B E)}
    (h : Simulation P L R (a.expand u) v w d t p r q η ε)
    (l : P.LocalRule c.cut 1) (hc : c.Margin) (hl : L.Writes c 1) (hr : R.Correct c 1)
    (ha : P.Aligned Z) (hv : Completed Z (front v)) (he : 0 < ε)
    (Y : Backend (g.gates G) V (SignedClock.limit m)) :
    Compiled u (Y.execute (g.expand (physical P L R r v)))
      (g.load ∘ repetition S r ∘ a.load)
      (a.read ∘ R.ballot r (grid B E) ∘ g.read)
      w d (Fintype.card S) m (cycleTime L R t) (workspace L R p)
      (Fintype.card E * Fintype.card F) Y.slots Y.ticks
      (Fintype.card E * (Fintype.card F * Y.width)) Y.threshold ε := by
  obtain ⟨hn, ht, hs⟩ := digit_bill Y h.packed.once h.clock h.cost
  refine ⟨hn, ht, hs, ?_⟩
  intro x O _ _ f
  have hx := h.guarded g l hc hl hr ha hv (a.load x) (f ∘ a.read) he
  rw [a.expected] at hx
  exact Y.transfer (SignedClock.limit_pos _)
    (Net.LocalOutput.unroll (L := G.guard g) hx)

end

end Entrance

end

end

end

end FTQCLean.AharonovBenOr.Network
