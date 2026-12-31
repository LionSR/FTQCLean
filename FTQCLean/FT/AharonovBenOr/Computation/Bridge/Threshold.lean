/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Schedule

/-!
# Threshold on arbitrary universal hardware

Overhead of the bridged program relative to the source, receipts for installed layouts, and one
threshold for all bounded sources over a universal target alphabet.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel
open Seam

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

open Target

variable {W : SetUp Q} {Y : Alphabet T} {ε μ : ℝ} {g : Adapter Q (words E T)}
    {a : Adapter T (words X Q)} {Z : Installation W S H}
    {h : Definition20 (alphabet W) W S q ℓ}

section

open Launch

variable {D : Backend Z g Y} {V : Alphabet T} {u : Net V J A B}

/-!
## Local approximations transfer the bound to the original source
-/

section

theorem numbered [Fintype J] (a : Adapter T (words X Q)) (hu : u.Numbered) :
    (a.expand u).Numbered := by
  constructor
  · rw [a.events]
    exact hu.once
  rw [a.events]
  exact hu.covered

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Fintype J]
    {L : Implementation (symbols (a.gates V) W.blank) (alphabet W).clocked s}

theorem execute (hz : Z.Ready h) (hg : V.Bounded k) (hn : u.Numbered)
    (ht : u.Timed) (he : 0 < ε) (hs : L.Fits t w)
    (ha : L.Approximates (perGate (k * Fintype.card X) (a.expand u).events.length ε))
    (z : Seam.Panel Y A B) :
    let r := depth 1 (Fintype.card (((Launch.Labels (grid A X) J) × Fin s) ⊕ grid B X))
      (precision ε)
    let i := L.expand (first (a.gates V) J W.blank (grid A X))
    let j := L.expand (rest W.blank (a.expand u))
    OnHardware D a r i j z → Costed D r i j z ∧ Simulates z u D.threshold ε := by
  intro r i j hz'
  have hu := numbered a hn
  have ho := hs.nodup _ (program_once W.blank (a.expand u) hu.once)
  have hc := hs.timed_expand _ (program_timed W.blank _ ((a.timed u).mpr ht))
  obtain ⟨hcost, hh⟩ := OnHardware.guarantee i j hz ho hc he hz'
  refine ⟨hcost, fun b O _ _ f => ?_⟩
  have hh' := translated_error (a.bounded hg) hu hs ha he (a.load b) (f ∘ a.read)
  rw [a.expected] at hh'
  exact (hh b O f).transfer hh' (by linarith)

end

/-!
## Counting the protected program against the unexpanded source
-/

section

def inputPrice (X E : Ports) := Fintype.card X * 5 * Fintype.card E

def outputPrice (X E : Ports) := Fintype.card X * Fintype.card E

def spacePrice (D : Backend Z g Y) (X : Ports) :=
  Fintype.card X * ((Fintype.card Q + (5 + (1 + Fintype.card Q))) * (Fintype.card E * D.width))

def eventPrice (D : Backend Z g Y) (k : ℕ) := (multiple k + k * 6) * D.slots

def Priced (D : Backend Z g Y) (X : Ports) (k M : ℕ) (u : Net V J A B) (z : Seam.Panel Y A B) :=
  z.Fits (Fintype.card A * (inputPrice X E * M ^ 5))
    (Fintype.card B * (outputPrice X E * M ^ 5))
    (u.space * (spacePrice D X * M ^ 5)) (u.ticks * ((4 * D.ticks) * M ^ 5))
    (u.events.length * (eventPrice D k * M ^ 5))

variable [Nonempty A] [Nonempty X] [Fintype J] {z : Seam.Panel Y A B}
    {L : Implementation (symbols (a.gates V) W.blank) (alphabet W).clocked
      (count k w d (a.expand u).events.length ε)}

theorem priced (hg : (a.gates V).Bounded k) (hn : u.Numbered)
    (hs : L.Fits (duration k w d (a.expand u).events.length ε) w)
    (hz : Costed D r (L.expand (first (a.gates V) J W.blank (grid A X)))
      (L.expand (rest W.blank (a.expand u))) z) :
    Priced D X k (multiplier Z k w d (a.expand u).events.length r ε) u z := by
  let v := a.expand u
  have hi := columns_bound Z k w d v.events.length r ε
  have hl := compiled_bank Z hs (grid A X) J r
  have hm := multiplier_pos Z k w d v.events.length r ε
  refine ⟨hz.once, hz.timed, hz.input.trans ?_, hz.output.trans ?_,
    hz.width.trans ?_, hz.ticks.trans ?_, hz.volume.trans ?_⟩
  · have hh := Nat.mul_le_mul_right (Fintype.card E) (raw_bound hi hl hm (Fintype.card (grid A X)))
    refine hh.trans ?_
    unfold inputPrice
    rw [grid_card]
    exact le_of_eq (by ring)
  · have hh := Nat.mul_le_mul_left (Fintype.card (grid B X)) (hi.trans (power_five _))
    refine (Nat.mul_le_mul_right (Fintype.card E) hh).trans ?_
    unfold outputPrice
    rw [grid_card]
    exact le_of_eq (by ring)
  · refine (width_bound (compiled_space Z hs r v) (Entrance.input_space v) hi hl hm _).trans ?_
    unfold spacePrice
    rw [show v.space = _ from a.space u]
    exact le_of_eq (by ring)
  · have hh := time_bound (compiled_ticks Z hs r v) v.ticks_pos hm D.ticks
    rw [show v.ticks = _ from a.ticks u] at hh
    exact hh
  have hh := volume_bound (compiled_volume Z (translated_size hg (numbered a hn) w d ε) r)
    ((Entrance.input_space v).trans (Net.space_le_mul_length hg v)) hi hl hm D.slots
  rw [← show v.events = _ from a.events u]
  exact hh

end

/-!
## Polylogarithmic overhead in the original event volume
-/

def bill (D : Backend Z g Y) (X : Ports) (k w d : ℕ) : Launch.Cost :=
  let C := Launch.base Z k w d
  ⟨⟨fifth C (spacePrice D X), fifth C (4 * D.ticks), fifth C (eventPrice D k)⟩,
    fifth C (inputPrice X E), fifth C (outputPrice X E)⟩

theorem invoice {z : Seam.Panel Y A B} (a : Adapter T (words X Q)) (he : 0 < ε)
    (hv : s ≤ volume k (a.expand u).events.length * scale k w d (a.expand u).events.length ε)
    (hp : Priced D X k (multiplier Z k w d (a.expand u).events.length
      (depth 1 s (precision ε)) ε) u z) : (bill D X k w d).Holds u z ε := by
  rw [a.events] at hv hp
  have hh := (multiplier_polylog Z hv u.events_pos he).trans (larger _ k u.events_pos he)
  exact ⟨hp.once, hp.timed, ⟨times_fifth _ hh hp.width, times_fifth _ hh hp.ticks,
    times_fifth _ hh hp.volume⟩, times_fifth _ hh hp.input, times_fifth _ hh hp.output⟩

section

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]

/-!
## Only local synthesis choices and a schedule are recorded
-/

/-- The source symbols are expanded into code registers, then locally
approximated. The final equality in OnHardware identifies a schedule of
the expanded computation, including its initial and terminal hardware. -/
def Receipt [Fintype J] (D : Backend Z g Y) (a : Adapter T (words X Q))
    (b w d : ℕ) (u : Net V J A B) (ε : ℝ) (z : Seam.Panel Y A B) :=
  let v := a.expand u
  let k := b * Fintype.card X
  let s := count k w d v.events.length ε
  let r := depth 1 (Fintype.card (((Launch.Labels (grid A X) J) × Fin s) ⊕ grid B X))
    (precision ε)
  ∃ L : Implementation (symbols (a.gates V) W.blank) (alphabet W).clocked s,
    L.Fits (duration k w d v.events.length ε) w ∧ L.Approximates (perGate k v.events.length ε) ∧
    OnHardware D a r (L.expand (first (a.gates V) J W.blank (grid A X)))
      (L.expand (rest W.blank v)) z

def Built (D : Backend Z g Y) (a : Adapter T (words X Q)) (b w d : ℕ) (u : Net V J A B)
    (ε : ℝ) (z : Seam.Panel Y A B) :=
  Receipt D a b w d (Entrance.canonical u) (ε / 2) z

theorem Built.reads {D : Backend Z g Y} {a : Adapter T (words X Q)} {b w d : ℕ} {u : Net V J A B}
    {ε : ℝ} {z : Seam.Panel Y A B} (h : Built D a b w d u ε z) :
    ∃ r, (rule Z g a).Reads r z.read := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, h.reads⟩

theorem receipt [Fintype J] (D : Backend Z g Y) (a : Adapter T (words X Q)) (b : ℕ)
    (hl : Script.Library (symbols (a.gates V) W.blank) (alphabet W).clocked w d)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) : ∃ z, Receipt D a b w d u ε z := by
  let v := a.expand u
  let k := b * Fintype.card X
  obtain ⟨L, hs, ha⟩ := get_library hl k v.events.length he
  let s := count k w d v.events.length ε
  let r := depth 1 (Fintype.card (((Launch.Labels (grid A X) J) × Fin s) ⊕ grid B X))
    (precision ε)
  have ho := hs.nodup _ (program_once W.blank v (numbered a hn).once)
  have hc := hs.timed_expand _ (program_timed W.blank v ((a.timed u).mpr ht))
  obtain ⟨z, hz⟩ := construct (L.expand (first (a.gates V) J W.blank (grid A X)))
    (L.expand (rest W.blank v)) D a (show 0 < r from Nat.succ_pos _) ho hc
  exact ⟨z, L, hs, ha, hz⟩

theorem build (D : Backend Z g Y) (a : Adapter T (words X Q)) (b : ℕ)
    (hl : Script.Library (symbols (a.gates V) W.blank) (alphabet W).clocked w d)
    (ht : u.Timed) (he : 0 < ε) : ∃ z, Built D a b w d u ε z :=
  receipt D a b hl (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)
    (show 0 < ε / 2 by positivity)

/-!
## Error and resource bounds hold for every receipt
-/

theorem Receipt.checked [Fintype J] (hz : Z.Ready h) (hg : V.Bounded b)
    (hn : u.Numbered) (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel Y A B}
    (hr : Receipt D a b w d u ε z) :
    (bill D X (b * Fintype.card X) w d).Holds u z ε ∧ Simulates z u D.threshold ε := by
  obtain ⟨L, hs, ha, hr⟩ := hr
  obtain ⟨hc, hh⟩ := execute hz hg hn ht he hs ha z hr
  exact ⟨invoice a he (translated_size (a.bounded hg) (numbered a hn) w d ε)
    (priced (a.bounded hg) hn hs hc), hh⟩

theorem Built.checked (hz : Z.Ready h) (hg : V.Bounded b)
    (ht : u.Timed) (he : 0 < ε) {z : Seam.Panel Y A B} (hr : Built D a b w d u ε z) :
    (bill D X (b * Fintype.card X) w d).Holds u z (ε / 2) ∧ Simulates z u D.threshold (ε / 2) := by
  obtain ⟨hc, hh⟩ := Receipt.checked hz hg (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) (show 0 < ε / 2 by positivity) hr
  exact unnumber hc hh

end

end

/-!
## One threshold for all bounded sources on a second hardware alphabet
-/

theorem backend [Nonempty E] (Z : Installation W S H)
    (h : Definition20 (alphabet W) W S q ℓ) (g : Adapter Q (words E T))
    (ht : Nonempty T) (hw : Script.Complete Y) :
    Nonempty (Backend Z g Y) :=
  JointBackend.exists_of_complete ht hw
    (InputMap.bounded (g.bounded (menu_bound W.blank (clocked_arity h.universal)))) Z.accuracy

theorem family [Nonempty S] [Nonempty X] (hz : Z.Ready h)
    (D : Backend Z g Y) (a : Adapter T (words X Q)) (b : ℕ) :
    ∃ (w d : ℕ) (C : Launch.Cost), ∀ V : Alphabet T, V.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B),
        u.Timed → ∀ ε : ℝ, 0 < ε →
        (∃ z, Built D a b w d u ε z) ∧ ∀ z, Built D a b w d u ε z →
          C.Holds u z ε ∧ Launch.Physical z u D.threshold ε := by
  let k := b * Fintype.card X
  obtain ⟨w, d, _, hl⟩ := (clocked_complete h.universal).libraries (max k (Fintype.card Q))
  refine ⟨w, d, (bill D X k w d).increase, ?_⟩
  intro V hv J A B _ _ u ht ε he
  refine ⟨build D a b (hl _ (Launch.bounded W.blank (a.bounded hv))) ht he, ?_⟩
  intro z hr
  obtain ⟨hc, hh⟩ := hr.checked hz hv ht he
  exact ⟨hc.half he, hh.physical⟩

theorem adapters [Nonempty S] (hz : Z.Ready h) (hw : Y.UniversalFamily) :
    let _ := @Nontrivial.to_nonempty T hw.dimension
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
      (D : Backend Z g Y), 0 < D.threshold ∧
        ∀ b : ℕ, ∃ (w d : ℕ) (C : Launch.Cost), ∀ V : Alphabet T, V.Bounded b →
          ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B),
            u.Timed → ∀ ε : ℝ, 0 < ε →
            (∃ z, Built D a b w d u ε z) ∧ ∀ z, Built D a b w d u ε z →
              C.Holds u z ε ∧ Launch.Physical z u D.threshold ε := by
  let _ := h.universal.alphabet_size
  let _ : Nonempty T := @Nontrivial.to_nonempty T hw.dimension
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T hw.dimension
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  obtain ⟨D⟩ := backend Z h g inferInstance hw.complete
  exact ⟨g, a, D, D.positive, family hz D a⟩

end Transit

/-!
## A supplied-code threshold with an arbitrary hardware dimension
-/

section

open PhysicalClock Target Entrance

variable {W : SetUp Q}

/-- Choose the code implementation first. For every universal target
the threshold is uniform over bounded source alphabets of the target
dimension. No gate for transversal control of the supplied code is
assumed. Each input pin receives an unencoded target letter. -/
theorem Definition20.theorem14_selected_hardware
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧
    ∀ (T : Ports) (Y : Alphabet T) (hw : Y.UniversalFamily),
      let _ := @Nontrivial.to_nonempty T hw.dimension
      ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
        (D : Transit.Backend Z g Y), 0 < D.threshold ∧
      ∀ b : ℕ, ∃ (w d : ℕ) (C : Launch.Cost), ∀ V : Alphabet T, V.Bounded b →
        ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B),
          u.Timed → ∀ ε : ℝ, 0 < ε →
          (∃ z, Transit.Built D a b w d u ε z) ∧ ∀ z, Transit.Built D a b w d u ε z →
            C.Holds u z ε ∧
            ∀ (x : Wire A T) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B T → O),
              (∀ (Ω : Type) [Fintype Ω] (p : FaultRecordLaw z.rows.net.Live Ω),
                (∀ i, p.rates i ≤ D.threshold) → ∀ d : ∀ F, Ω → z.rows.Strategy F,
                let out := z.rows.law (x ∘ z.source) (f ∘ z.read) p d
                IsProbDist out ∧ variation out (expected u x f) ≤ ε) ∧
              (∀ η : ℝ, 0 ≤ η → η < D.threshold →
                ∀ d : PostGate Y z.names, d.Within η →
                let out := z.rows.net.noisy d.after (density (x ∘ z.source)) (f ∘ z.read)
                IsProbDist out ∧ variation out (expected u x f) ≤ ε) := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ :=
    Launch.installed h hf hq (alphabet W).clocked (clocked_complete h.universal)
  exact ⟨Z, hz, fun _ _ hw => Transit.adapters hz hw⟩

end

/-!
## The input-width resource statement for two universal alphabets
-/

section

open Target

variable {W : SetUp Q}

/-- The source and target use the same local letters T and may have
different universal gate sets. The supplied computation code uses
arbitrary local letters Q. The resource factors measure space from
input width, depth from original depth and size from original volume.
The rule `V` that reads the output is fixed before the source family; it
votes separately for every output letter (`VotingRule.read_dependsOn`). -/
theorem Definition20.theorem14_selected_dimensions
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : VotingRule T T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → ∃ C : Launch.Cost,
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed → ∀ ε : ℝ, 0 < ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ z : Seam.Panel (alphabet Y) A B,
          z.rows.net.events.Nodup ∧ z.rows.net.Timed ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (z.rows.net.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (z.rows.net.events.length : ℝ) ≤ v * C.program.size.cost v ε ∧
          (Fintype.card z.pins : ℝ) ≤ n * C.input.cost v ε ∧
          (Fintype.card z.outputs : ℝ) ≤ n * C.output.cost v ε ∧
          (∃ r, V.Reads r z.read) ∧
          Launch.Physical z u μ ε := by
  let _ := h.sites
  let _ := hw.alphabet_size
  obtain ⟨Z, _, hz⟩ := h.theorem14_selected_hardware hf hq
  obtain ⟨g, a, D, hp, hall⟩ := hz T _ (Alphabet.universal_target hw)
  refine ⟨D.threshold, Transit.rule Z g a, hp, fun L hl => ?_⟩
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

end FTQCLean.AharonovBenOr.Network.ComputationCode
