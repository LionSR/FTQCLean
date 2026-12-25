/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.NoiseExpansion

/-!
# Thresholds with repeated classical inputs

One physical run for every input and observable, synthesis into the gate set of the code, resource
bounds in terms of the source, and the threshold with repeated inputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target PhysicalClock Entrance

section

variable {W : SetUp Q} {ε δ μ η : ℝ}

section

variable {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

/-!
## The translated volume includes the input and output labels
-/

structure PriceBound (u : Net K J A B) (y : Net (alphabet W).clocked I A B)
    (w d : ℕ) (ε : ℝ) : Prop where
  space : y.space ≤ u.space * scale w d u.events.length (min ε 1)
  time : y.ticks ≤ u.ticks * scale w d u.events.length (min ε 1)
  size : y.events.length ≤ u.events.length * scale w d u.events.length (min ε 1)

theorem price_own (u : Net (alphabet W).clocked J A B) (ε : ℝ) :
    PriceBound u (canonical u) 0 0 ε := by
  refine ⟨?_, ?_, ?_⟩
  · rw [canonical_space]
    exact flat_bound _ _ _ _ _
  · rw [canonical_ticks]
    exact flat_bound _ _ _ _ _
  rw [canonical_length]
  exact flat_bound _ _ _ _ _

theorem price_translation [Fintype I] (h : Translation u y w d (min ε 1)) :
    PriceBound u y w d ε := by
  refine ⟨h.space.trans (Nat.mul_le_mul_left _ (width_scale _ _ _ _)),
    h.time.le.trans (Nat.mul_le_mul_left _ (period_scale _ _ _ _)), ?_⟩
  exact (Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans (scale_bound h.size)

def registerPrice (W : SetUp Q) (w : ℕ) := (1 + 2 * maxPorts W) * price w

theorem register_scale (W : SetUp Q) (w d n : ℕ) (ε : ℝ) :
    (1 + 2 * maxPorts W) * scale w d n ε ≤ scale (registerPrice W w) d n ε := by
  unfold scale
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  change registerPrice W w ≤ price (registerPrice W w)
  unfold price
  omega

theorem PriceBound.volume_bound (h : PriceBound u y w d ε) :
    volume y ≤ u.events.length * scale (registerPrice W w) d u.events.length (min ε 1) := by
  have hs := (input_space y).trans (native_space y)
  have ho := y.output_space.trans (native_space y)
  let a := 1 + 2 * maxPorts W
  calc
    _ ≤ a * y.events.length := by
      rw [volume, show a = 1 + 2 * maxPorts W from rfl, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    _ ≤ a * (u.events.length * scale w d u.events.length (min ε 1)) :=
      Nat.mul_le_mul_left a h.size
    _ ≤ _ := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (register_scale _ _ _ _ _)

/-!
## Resource factors in terms of the original source volume and tolerance
-/

theorem register_mono (W : SetUp Q) (w d n : ℕ) (ε : ℝ) :
    scale w d n ε ≤ scale (registerPrice W w) d n ε :=
  (Nat.le_mul_of_pos_left _ (show 0 < 1 + 2 * maxPorts W by omega)).trans
    (register_scale _ _ _ _ _)

theorem PriceBound.price_bound (h : PriceBound u y w d ε)
    (hk : 0 < k) (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale (registerPrice W w) d u.events.length (min ε 1)) :
    allowance k (volume y) (precision ε) a b ≤
      n * (charge (registerPrice W w) d b 1).cost u.events.length ε := by
  refine (allowance_one hk hb _ _ _).trans ?_
  have hs := overhead_bound h.volume_bound ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε (registerPrice W w) d b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

theorem PriceBound.register (h : PriceBound u y w d ε)
    (hk : 0 < k) (hε : 0 < ε) (S X : Ports) [Nonempty S]
    (he : r = depth k (volume y) (precision ε)) :
    (Fintype.card (region S r X) : ℝ) ≤ Fintype.card X *
      (charge (registerPrice W w) d (Fintype.card S) 1).cost u.events.length ε := by
  rw [region_count, he]
  exact (resource_at_depth _ hk _ _ _ Fintype.card_pos).trans
    (h.price_bound hk hε Fintype.card_pos (flat_bound _ _ _ _ _))

/-!
## Input and output overhead in the same three resource bounds
-/

namespace InputCompiler

variable (Y : InputCompiler W S k)

def budget (w d : ℕ) : Budget :=
  charges (registerPrice W w) d (max Y.loader.body.space (max Y.width Y.reader.body.space))
    (Y.loader.body.ticks + (Y.period + Y.reader.body.ticks)) Y.slots 1 1 1

def copies (W : SetUp Q) (S : Ports) (w d : ℕ) : Polylog :=
  charge (registerPrice W w) d (Fintype.card S) 1

variable [Nonempty S] [Nonempty A] [Nonempty B]

theorem costs (hk : 0 < k) (hε : 0 < ε) (h : PriceBound u y w d ε)
    (ho : Cost Y.book Y.loader Y.reader Y.period Y.width k (precision ε) r y) :
    (Y.budget w d).Holds u (fullTimeline Y.book Y.loader Y.reader r y ho.timed).net u.space ε := by
  have he := fullTimeline_spec Y.book Y.loader Y.reader r y ho.timed
  have hl := register_mono W w d u.events.length (min ε 1)
  constructor
  · exact (Nat.cast_le.mpr he.space).trans (ho.space.trans
      (h.price_bound hk hε (Y.goodWidth.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (h.space.trans (Nat.mul_le_mul_left _ hl))))
  · rw [← he.ticks]
    exact ho.time.trans (h.price_bound hk hε
      (Y.goodPeriod.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)))
      (h.time.trans (Nat.mul_le_mul_left _ hl)))
  rw [← he.events.length_eq]
  exact ho.size.trans (h.price_bound hk hε Y.goodSlots h.volume_bound)

end InputCompiler

end

/-!
## Physical timeline with repeated input wires and a fixed vote
-/

structure LoadedRun (W : SetUp Q) (S A B : Ports) where
  level : ℕ
  names : Ports
  rows : Rows (alphabet W).clocked names (region S level A) (region S level B)
  vote : Wire (region S level B) Q → Wire B Q

namespace LoadedRun

variable (z : LoadedRun W S A B)

structure Costed (u : Net K J A B) (C : Budget) (E : Polylog) (ε : ℝ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  cost : C.Holds u z.rows.net u.space ε
  registers : ∀ X : Ports, (Fintype.card (region S z.level X) : ℝ) ≤
    Fintype.card X * E.cost u.events.length ε

def Output (u : Net K J A B) (μ ε : ℝ) : Prop :=
  ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
    z.rows.Accurate (repetition S z.level x) (f ∘ z.vote) (expected u x f) μ (ε / 2) ∧
    z.rows.net.LocalOutput (repetition S z.level x) (f ∘ z.vote) (expected u x f) μ (ε / 2)

structure Simulates (u : Net K J A B) (C : Budget) (E : Polylog) (μ ε : ℝ) : Prop
    extends z.Costed u C E ε where
  output : z.Output u μ ε

end LoadedRun

/-!
## Build one physical run before the input or observable is known
-/

namespace InputCompiler

variable (Y : InputCompiler W S k)
    [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I]
    (hk : 0 < k) (y : Net (alphabet W).clocked I A B) (hn : y.Numbered) (ht : y.Timed)

include hk hn ht in
theorem expense (ε : ℝ) :
    Cost Y.book Y.loader Y.reader Y.period Y.width k (precision ε)
      (depth k (volume y) (precision ε)) y :=
  cost Y.book Y.loader Y.reader Y.schedule Y.goodPeriod Y.goodWidth Y.goodSlots hk _ y hn ht

def issue (ε : ℝ) : LoadedRun W S A B :=
  let r := depth k (volume y) (precision ε)
  let ho := Y.expense hk y hn ht ε
  ⟨r, labelsAt Y.slots r ((I ⊕ A) ⊕ B), fullTimeline Y.book Y.loader Y.reader r y ho.timed,
    Y.reader.ballot r B⟩

theorem issue_costed (hε : 0 < ε) {u : Net K J A B} (h : PriceBound u y w d ε) :
    (Y.issue hk y hn ht ε).Costed u (Y.budget w d) (copies W S w d) ε := by
  let ho := Y.expense hk y hn ht ε
  have he := fullTimeline_spec Y.book Y.loader Y.reader _ y ho.timed
  exact ⟨he.events.nodup_iff.mp ho.once, he.timed ho.timed, Y.costs hk hε h ho,
    fun X => h.register hk hε S X rfl⟩

end InputCompiler

end

/-!
## Volume accounting for the packed circuit before hardware substitution
-/

section

variable {W : SetUp Q} {ε δ μ η : ℝ} {p : ℕ}

namespace InputCompiler

variable (Y : InputCompiler W S 1) [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq I] {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

theorem footprint (hε : 0 < ε) (h : PriceBound u y w d ε)
    (he : r = depth 1 (volume y) (precision ε))
    (ho : Cost Y.book Y.loader Y.reader Y.period Y.width 1 (precision ε) r y) :
    Resources u (physical Y.book Y.loader Y.reader r y) (registerPrice W w) d
      (Fintype.card S) Y.slots (cycleTime Y.loader Y.reader Y.period)
      (workspace Y.loader Y.reader Y.width) (min ε 1) := by
  have hp := lt_min hε zero_lt_one
  have hv := h.volume_bound
  have hl := register_mono W w d u.events.length (min ε 1)
  have ht : 1 ≤ cycleTime Y.loader Y.reader Y.period :=
    Y.goodPeriod.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have hs : 1 ≤ workspace Y.loader Y.reader Y.width :=
    Y.goodWidth.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨et, es, en, _⟩ := physical_resources Y.book Y.loader Y.reader r y
  have count (X : Ports) : (Fintype.card (region S r X) : ℝ) ≤
      overhead (registerPrice W w) d (Fintype.card S) u.events.length (min ε 1)
        (Fintype.card X) := by
    rw [region_count, he]
    exact (resource_at_depth _ (by decide : 0 < 1) _ _ _ Fintype.card_pos).trans
      (overhead_bound hv (flat_bound _ _ _ _ _) hp Fintype.card_pos)
  refine ⟨count A, count B, ?_, ?_, ?_⟩
  · rw [en]
    exact ho.size.trans (overhead_bound hv hv hp Y.goodSlots)
  · rw [et]
    exact ho.time.trans (overhead_bound hv (h.time.trans (Nat.mul_le_mul_left _ hl)) hp ht)
  rw [es]
  exact ho.space.trans (overhead_bound hv (h.space.trans (Nat.mul_le_mul_left _ hl)) hp hs)

end InputCompiler

end

end

/-!
## Both noise bounds for the same repeated-input execution
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder
open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

namespace InputCompiler

variable (Y : InputCompiler W S k)
    [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I]
    (hk : 0 < k) (y : Net (alphabet W).clocked I A B) (hn : y.Numbered) (ht : y.Timed)
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Y.Verified h radius)
    (hq : radius + 1 ≤ q)

include h hc hq in
theorem issued_output (hε : 0 < ε) :
    (Y.issue hk y hn ht ε).Output y Y.rate ε := by
  classical
  let _ := h.universal.alphabet_size
  let ho := Y.expense hk y hn ht ε
  intro x O _ _ f
  constructor
  · have hw := h.corrects.input_law h.range hq
      hc.localRule hc.loads hc.readerRule hc.alignment hk y (source_completed _)
      hn ho.timed x f (precision_pos hε) rfl
    intro Ω _ law hl d
    obtain ⟨hp, he⟩ := hw Ω law (fun i => (hl i).trans (min_le_left _ _)) d
    exact ⟨hp, he.trans (by unfold precision; linarith [min_le_left ε (1 : ℝ)])⟩
  have hs := h.corrects.input_coherent h.range hq
    hc.localRule hc.loads hc.readerRule hc.alignment Y.schedule Y.goodPeriod Y.goodWidth
    Y.goodSlots hk y (source_completed _) hn ht x f (by positivity : 0 < min ε 1 / 2)
  dsimp only at hs
  rw [signed_level] at hs
  have hw := input_on_rows ho.timed x hs.2.2.2
  intro η hη hr d hd
  obtain ⟨hp, he⟩ := hw η hη (lt_of_lt_of_le hr (min_le_right _ _)) d hd
  exact ⟨hp, he.trans (by linarith [min_le_left ε (1 : ℝ)])⟩

end InputCompiler

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

/-!
## Transport the output experiment through actual circuit translation
-/

section

variable {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

namespace LoadedRun

variable {z : LoadedRun W S A B} {C : Budget} {E : Polylog}

theorem Costed.half (h : z.Costed u C E (ε / 2)) (hε : 0 < ε) :
    z.Costed u C.increase E.increase ε :=
  ⟨h.once, h.timed, h.cost.half hε, fun X => (h.registers X).trans
    (mul_le_mul_of_nonneg_left (E.half u.events_pos hε) (by positivity))⟩

theorem Output.canonical (h : z.Output (canonical u) μ ε) : z.Output u μ ε := by
  intro x O _ _ f
  have he := h x O f
  rwa [canonical_expected] at he

theorem Output.transfer [Fintype I] (h : z.Output y μ (ε / 2))
    (he : Translation u y w d (min (ε / 2) 1)) (hε : 0 < ε) :
    z.Output u μ ε := by
  intro x O _ _ f
  obtain ⟨hl, hr⟩ := h x O f
  have hx := source_error u y he.close (by positivity) x f
  have hb : ε / 2 / 2 + min (ε / 2) 1 / 2 ≤ ε / 2 := by
    linarith [min_le_left (ε / 2) (1 : ℝ)]
  refine ⟨?_, hr.transfer hx hb⟩
  intro Ω _ law hp e
  obtain ⟨hd, hs⟩ := hl Ω law hp e
  exact ⟨hd, (totalVariationDistance_triangle _ (expected y x f) _).trans ((add_le_add hs hx).trans
      hb)⟩

end LoadedRun

end

/-!
## Variation bounds for every external basis input
-/

section

variable {z : LoadedRun W S A B} {u : Net K J A B}
    {C : Budget} {E : Polylog} [Fintype O] [DecidableEq O]

theorem LoadedRun.Simulates.recorded (h : z.Simulates u C E μ ε)
    (x : Wire A Q) (f : Wire B Q → O)
    {Ω : Type} [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω)
    (hp : ∀ i, law.rates i ≤ μ) (d : ∀ F, Ω → z.rows.Strategy F) :
    let out := z.rows.law (repetition S z.level x) (f ∘ z.vote) law d
    IsProbDist out ∧ variation out (expected u x f) ≤ ε :=
  (h.output x O f).1.recorded law hp d

theorem LoadedRun.Simulates.experiments (h : z.Simulates u C E μ ε)
    (x : Wire A Q) (f : Wire B Q → O)
    (hμ : μ ≤ 1) (h₀ : 0 ≤ η) (hη : η < μ) :
    (∀ d : ∀ F, z.rows.Strategy F,
      let out := z.rows.sampled (repetition S z.level x) (f ∘ z.vote) η d
      IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
    (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
      let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
      IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  obtain ⟨hs, hd⟩ := h.output x O f
  exact ⟨hs.sampled h₀ (hη.le.trans hμ) hη, hd.physical h₀ hη⟩

end

/-!
## Direct protected computation with a separately verified logical input shift
-/

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hk : 0 < k) (hq : 2 * k ≤ q)
    [Nonempty A] [Nonempty B] (u : Net (alphabet W).clocked J A B) (ht : u.Timed)

def encodeRun (ε : ℝ) : LoadedRun W S A B :=
  let _ := h.sites
  (h.library D hf hq).issue hk (canonical u) (canonical_numbered u) ((canonical_timed u).mpr ht) ε

theorem encodeRun_level (ε : ℝ) :
    (h.encodeRun D hf hk hq u ht ε).level = depth k (volume u) (precision ε) := by
  change depth k (volume (canonical u)) (precision ε) = _
  rw [canonical_volume]

theorem encodeRun_spec (hd : D.Acts h.code W.blank) (hε : 0 < ε) :
    let Y := h.library D hf hq
    (h.encodeRun D hf hk hq u ht ε).Simulates u (Y.budget 0 0)
      (InputCompiler.copies W S 0 0) Y.rate ε := by
  let _ := h.sites
  intro Y
  have hn := canonical_numbered u
  have ht' := (canonical_timed u).mpr ht
  have hv := h.library_verified D hf hq hd
  exact ⟨Y.issue_costed hk _ hn ht' hε (price_own u ε),
    (Y.issued_output hk _ hn ht' h hv (by omega) hε).canonical⟩

end Definition20

end

/-!
## Synthesize a bounded-arity circuit and protect the translation with the supplied code
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder
open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

variable {u : Net K J A B} {y : Net (alphabet W).clocked I A B}

theorem clocked_complete (hw : W.Valid) : Script.Complete (alphabet W).clocked :=
  Alphabet.UniversalFamily.complete ⟨W, hw, fun g => (Alphabet.contains_self _ g).clocked⟩

theorem InputCompiler.after_translation
    [Nonempty S] [Nonempty A] [Nonempty B] [Fintype I] (Y : InputCompiler W S k)
    (h : Definition20 (alphabet W) W S q ℓ) (hc : Y.Verified h radius)
    (hk : 0 < k) (hq : radius + 1 ≤ q)
    (he : Translation u y w d (min (ε / 2) 1)) (hε : 0 < ε) :
    (Y.issue hk y he.numbered he.timed (ε / 2)).Simulates u (Y.budget w d).increase
      (InputCompiler.copies W S w d).increase Y.rate ε := by
  have hp : 0 < ε / 2 := by positivity
  exact ⟨(Y.issue_costed hk y he.numbered he.timed hp (price_translation he)).half hε,
    (Y.issued_output hk y he.numbered he.timed h hc hq hp).transfer he hε⟩

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hk : 0 < k) (hq : 2 * k ≤ q)

theorem synthesized_threshold (hd : D.Acts h.code W.blank) (b : ℕ) :
    let _ := h.sites
    let Y := h.library D hf hq
    0 < Y.rate ∧ Y.rate ≤ 1 ∧ ∃ w d : ℕ, 0 < w ∧
      ∀ (K : Alphabet Q), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        ∃ (I : Ports) (y : Net (alphabet W).clocked I A B)
          (he : Translation u y w d (min (ε / 2) 1)),
          (Y.issue hk y he.numbered he.timed (ε / 2)).Simulates u (Y.budget w d).increase
            (InputCompiler.copies W S w d).increase Y.rate ε := by
  let _ := h.sites
  let Y := h.library D hf hq
  obtain ⟨w, d, hw, all⟩ := (clocked_complete h.universal).libraries b
  refine ⟨Y.rate_pos, Y.rate_le, w, d, hw, ?_⟩
  intro K hK J A B _ _ u ht ε hε
  obtain ⟨I, y, he⟩ := translate (all K hK) u ht (by positivity : 0 < min (ε / 2) 1)
  exact ⟨I, y, he, Y.after_translation h (h.library_verified D hf hq hd) hk (by omega) he hε⟩

end Definition20

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target PhysicalClock Entrance

variable {W : SetUp Q} {ε δ μ η : ℝ}

/-!
## Direct repeated-input thresholds for all native timed circuits
-/

/-- The declared control is a fixed two-wire operation with a local
action on the encoded blank. The same schedule handles every basis input.
Copies supply the external input, without any quantum cloning step. -/
theorem Definition20.theorem12_13_repeated
    (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite) (hq : 2 ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ (μ : ℝ) (C : Budget) (E : Polylog), 0 < μ ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net (alphabet W).clocked J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.level = depth 1 (volume u) (precision ε) ∧
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
        (η : ℝ), 0 ≤ η → η < μ →
      (∀ d : ∀ F, z.rows.Strategy F,
        let out := z.rows.sampled (repetition S z.level x) (f ∘ z.vote) η d
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
      (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
        let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  have hk : 0 < 1 := Nat.zero_lt_one
  have ha : 2 * 1 ≤ q := hq
  let Y := h.library D hf ha
  refine ⟨Y.rate, Y.budget 0 0, InputCompiler.copies W S 0 0, Y.rate_pos, ?_⟩
  intro J A B _ _ u ht ε hε
  have hs := h.encodeRun_spec D hf hk ha u ht hd hε
  exact ⟨_, h.encodeRun_level D hf hk ha u ht ε, hs.once, hs.timed, hs.cost,
    hs.registers A, hs.registers B, fun x _ _ _ f _ => hs.experiments x f Y.rate_le⟩

/-!
## Universal bounded-arity synthesis into the supplied self-recursive code
-/

/-- Finite native library, unit spread, at least two correctable sites
and a fixed controlled shift for the input labels. The rate is independent
of the source arity bound. For each such bound the resource constants
are uniform over all circuits and all their gate matrices. -/
theorem Definition20.theorem14_repeated
    (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite) (hq : 2 ≤ q)
    (D : Control (alphabet W).clocked) (hd : D.Acts h.code W.blank) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ b : ℕ, ∃ (C : Budget) (E : Polylog),
    ∀ (K : Alphabet Q), K.Bounded b →
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B]
      (u : Net K J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
    ∃ z : LoadedRun W S A B,
      z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧ C.Holds u z.rows.net u.space ε ∧
      (Fintype.card (region S z.level A) : ℝ) ≤ Fintype.card A * E.cost u.events.length ε ∧
      (Fintype.card (region S z.level B) : ℝ) ≤ Fintype.card B * E.cost u.events.length ε ∧
      ∀ (x : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
        (η : ℝ), 0 ≤ η → η < μ →
      (∀ d : ∀ F, z.rows.Strategy F,
        let out := z.rows.sampled (repetition S z.level x) (f ∘ z.vote) η d
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
      (∀ d : PostGate (alphabet W).clocked z.names, d.Within η →
        let out := z.rows.net.noisy d.after (density (repetition S z.level x)) (f ∘ z.vote)
        IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  have hk : 0 < 1 := Nat.zero_lt_one
  have ha : 2 * 1 ≤ q := hq
  let Y := h.library D hf ha
  refine ⟨Y.rate, Y.rate_pos, ?_⟩
  intro b
  obtain ⟨_, _, w, d, _, hp⟩ := h.synthesized_threshold D hf hk ha hd b
  refine ⟨(Y.budget w d).increase, (InputCompiler.copies W S w d).increase, ?_⟩
  intro K hK J A B _ _ u ht ε hε
  obtain ⟨I, y, he, hs⟩ := hp K hK J A B u ht ε hε
  exact ⟨_, hs.once, hs.timed, hs.cost, hs.registers A, hs.registers B,
    fun x _ _ _ f _ => hs.experiments x f Y.rate_le⟩

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
