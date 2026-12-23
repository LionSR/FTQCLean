/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Reservation
import FTQCLean.FT.AharonovBenOr.Computation.Book.Schedule

/-!
# Signals that fix the damage at the output

A signal determined by the occurrences of the faults bounds the output damage of every Kraus branch,
with waits, discards and final recoveries.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

/-!
## The affected output lane is fixed by the occurrence labels before the noise choices
-/

section

def Fixed (u : Script G S S) (v : Script G (grid A S) (grid A S)) :=
  ∀ {m : ℕ} (e : (Script.tag v).keys → Fin m) (a : Fin m → Bool),
    let z := Script.name v e
    ∃ w : A → ℕ, (∑ i, w i) = z.fired a ∧
      ∀ (d : Hardware G (Fin m)) (j : (z.run a d).Index),
        ∃ H : A → Act Q S S, (∀ i, Branch u (w i) (H i)) ∧
          blocks ((z.run a d).op j) = bank H

variable {u : Net G (Fin m) S S}

theorem fixed_one (u : Net G (Fin m) S S) :
    Fixed u.forget (Panel.single u (fun _ _ => ())).net := by
  intro r e a z
  refine ⟨fun _ => z.fired a, ?_, ?_⟩
  · change (∑ _ : Unit, z.fired a) = _
    rw [Fintype.sum_unique]
  intro d j
  have hh := z.run_branch a d j
  rw [show z.forget = _ from Script.name_forget _ _] at hh
  obtain ⟨M, hm, he⟩ := hh
  refine ⟨fun _ => M, fun _ => hm, ?_⟩
  rw [he]
  exact (one_bank (Q := words S Q) (X := words S Q) M).symm

theorem Fixed.pair
    {v : Panel u (B := A) (J := Unit) (fun _ _ => ())}
    {z : Panel u (B := B) (J := Unit) (fun _ _ => ())}
    (hv : Fixed u.forget v.net) (hz : Fixed u.forget z.net) :
    Fixed u.forget (Panel.pair (B := A) (C := B) (fun _ _ => ()) v z).net := by
  intro r e a
  let a₁ := Script.name v.net (fun i => e (.inl i))
  let a₂ := Script.name z.net (fun i => e (.inr i))
  have he : Script.name (Panel.pair (B := A) (C := B) (fun _ _ => ()) v z).net e =
      (a₁.both a₂).wires (splitGrid A B S) (splitGrid A B S) :=
    congrArg (fun t => Net.wires t (splitGrid A B S) (splitGrid A B S))
      (Script.name_pair v.net z.net e)
  rw [he]
  obtain ⟨w, hw, hL⟩ := hv (fun i => e (.inl i)) a
  obtain ⟨t, ht, hR⟩ := hz (fun i => e (.inr i)) a
  refine ⟨Sum.elim w t, ?_, ?_⟩
  · change (∑ i : A ⊕ B, Sum.elim w t i) = _
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) hw ht).trans (by
      simp only [a₁, a₂, Net.fired, Net.events, List.filter_append, List.length_append])
  intro d j
  obtain ⟨L, hl, h₁⟩ := hL d j.1
  obtain ⟨R, hr, h₂⟩ := hR d j.2
  refine ⟨Sum.elim L R, ?_, ?_⟩
  · rintro (i | i)
    · exact hl i
    exact hr i
  exact (congrArg₂ beside h₁ h₂).trans (beside_bank (Q := words S Q) (X := words S Q) L R)

end

/-!
## The same lane bounds hold for every Kraus operator of every replacement
-/

theorem fixed_stripes (u : Net G (Fin m) S S) (n : ℕ) :
    Fixed u.forget (Panel.stripes u n (fun _ _ => ())).net := by
  induction n with
  | zero => exact fixed_one u
  | succ n ih => exact ih.pair (fixed_one u)

theorem fixed_all (u : Net G (Fin m) S S) (A : Ports) [Nonempty A] :
    Fixed u.forget (Panel.assemble u (B := A) (fun _ _ => ())).net := by
  intro r e a
  let f := stripeOrder A
  simp only [Panel.assemble, Panel.changeOrder]
  obtain ⟨w, hw, hL⟩ := fixed_stripes u (Fintype.card A - 1) e a
  refine ⟨w ∘ f, (Equiv.sum_comp f w).trans hw, ?_⟩
  intro d j
  obtain ⟨L, hl, he⟩ := hL d j
  refine ⟨L ∘ f, fun i => hl (f i), ?_⟩
  exact (congrArg (rename f f) he).trans (rename_bank (Q := words S Q) (X := words S Q) f L)

theorem fixed_parallel (u : Script G S S) (A : Ports) [Nonempty A] :
    Fixed u (parallelRecovery u A) := by
  have h : Fixed (Script.place u le_rfl).forget (parallelRecovery u A) :=
    fixed_all (Script.place u le_rfl) A
  rw [Script.place_forget] at h
  exact @h

/-!
## A common incoming radius and separate outgoing radii across one gate
-/

section

def lanes (c : Code Q S) (k : ℕ) (w : B → ℕ) (Y : Space Q B A) :
    Space (words S Q) B A :=
  Submodule.span ℂ {M | ∃ (L : A → Act Q one S) (T : B → Act Q S one) (D : Act Q B A),
    (∀ i, Reads c k (L i)) ∧ (∀ i, T i ∈ sector c (w i)) ∧ D ∈ Y ∧
    M = bank (fun i => outputBlock (T i)) * D * bank (fun i => inputBlock (L i))}

variable {v w : B → ℕ} {Y : Space Q B A} {M : Act (words S Q) B A}

theorem lane_map {H : B → Act Q S S} (hm : M ∈ lanes c k v Y)
    (hh : ∀ i T, T ∈ sector c (v i) → H i * T ∈ sector c (w i)) :
    bank (Q := words S Q) (X := words S Q) H * M ∈ lanes c k w Y := by
  let V := lanes c k w Y
  refine Submodule.span_induction (p := fun N _ => bank (Q := words S Q)
    (X := words S Q) H * N ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stacked_apply]
    exact Submodule.subset_span
      ⟨L, fun i => H i * T i, F, hL, fun i => hh i _ (hT i), hF, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

theorem lane_le (hm : M ∈ lanes c k v Y) (h : ∀ i, v i ≤ w i) :
    M ∈ lanes c k w Y := by
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
  exact ⟨L, T, F, hL, fun i => sector_mono c (h i) (hT i), hF, rfl⟩

end

/-!
## Only an occupied final recovery can leave more than one damaged site
-/

section

open Target

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

theorem post_slot (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) (hn : n + b ≤ 1) {H : Act Q S S}
    (hh : Branch h.reserved b H) {T : Act Q S one} (ht : T ∈ sector h.code (n * ℓ)) :
    H * T ∈ sector h.code (b * ℓ) := by
  have hk : n * ℓ ≤ ℓ := (Nat.mul_le_mul_right ℓ (show n ≤ 1 by omega)).trans (one_mul _).le
  have hv : b = 0 ∨ (n * ℓ + 1) * ℓ ≤ q := by
    by_cases hz : b = 0
    · exact .inl hz
    rw [show n = 0 by omega, zero_mul, zero_add, one_mul]
    exact .inr (by omega)
  obtain ⟨L, U, hL, hU, rfl⟩ := h.reserve_at hl (by omega) hk hv (by omega) hh
  obtain ⟨z, he⟩ := hL T ht
  rw [Matrix.mul_assoc, he, Matrix.mul_smul, Matrix.mul_one]
  exact Submodule.smul_mem _ z hU

theorem post_bank (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q) {w : B → ℕ}
    (hn : n + ∑ i, w i ≤ 1) {H : B → Act Q S S} (hh : ∀ i, Branch h.reserved (w i) (H i))
    {Y : Space Q B A} {M : Act (words S Q) B A} (hm : M ∈ rectangleSpace h.code k (n * ℓ) Y) :
    bank (Q := words S Q) (X := words S Q) H * M ∈
      lanes h.code k (fun i => w i * ℓ) Y := by
  refine lane_map (v := fun _ => n * ℓ) hm (fun i T hT => ?_)
  have hx := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact post_slot h hl hq (by omega) (hh i) hT

end

/-!
## Separating early and late costs before composing adjacent rectangles
-/

inductive Signal (A : Ports)
  | quiet
  | early
  | late (i : A)
  | failed
deriving DecidableEq

namespace Signal

def cost : Signal A → ℕ
  | .quiet => 0
  | .early | .late _ => 1
  | .failed => 2

def demand (ℓ : ℕ) : Signal A → ℕ
  | .early => 1
  | _ => ℓ

def sends : Signal A → A → Bool
  | .late i, j => decide (i = j)
  | _, _ => false

def radius (ℓ : ℕ) (s : Signal A) (i : A) := if s.sends i then ℓ else 1

theorem single {s : Signal A} {i j : A} (hi : s.sends i) (hj : s.sends j) : i = j := by
  cases s with
  | late p => exact (of_decide_eq_true hi).symm.trans (of_decide_eq_true hj)
  | _ => cases hi

theorem classify (hl : 1 < ℓ) (n b : ℕ) (w : A → ℕ) :
    ∃ s : Signal A, s.cost ≤ n + ∑ i, w i + b ∧
      (s.cost < 2 → n + ∑ i, w i + b ≤ 1 ∧ s.demand ℓ ≤ ℓ ∧
        (n = 0 ∨ s.demand ℓ = 1) ∧ ∀ i, w i * ℓ + b ≤ s.radius ℓ i) := by
  by_cases hn : n + ∑ i, w i + b ≤ 1
  · have hx (i : A) := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    by_cases hw : ∃ i, 0 < w i
    · obtain ⟨i, hi⟩ := hw
      have h := hx i
      refine ⟨.late i, show 1 ≤ _ by omega, fun _ => ⟨hn, le_rfl, .inl (by omega), ?_⟩⟩
      intro j
      by_cases he : i = j
      · subst j
        simp [radius, sends, show w i = 1 by omega, show b = 0 by omega]
      have h₂ : w i + w j ≤ ∑ t, w t := by
        have hle := sum_le_sum_of_subset_of_nonneg (f := w)
          (subset_univ ({i, j} : Finset A)) (fun _ _ _ => Nat.zero_le _)
        simpa [he] using hle
      simp [radius, sends, he, show w j = 0 by omega, show b = 0 by omega]
    have h0 (i : A) : w i = 0 := Nat.eq_zero_of_not_pos fun hi => hw ⟨i, hi⟩
    by_cases hz : n = 0
    · refine ⟨.quiet, Nat.zero_le _, fun _ => ⟨hn, le_rfl, .inl hz, fun i => ?_⟩⟩
      simpa [radius, sends, h0] using (show b ≤ 1 by omega)
    refine ⟨.early, show 1 ≤ _ by omega, fun _ => ⟨hn, hl.le, .inr rfl, fun i => ?_⟩⟩
    simpa [radius, sends, h0] using (show b ≤ 1 by omega)
  exact ⟨.failed, show 2 ≤ _ by omega, fun h => False.elim ((lt_irrefl 2) h)⟩

end Signal

/-!
## One fixed signal and one physical path through an active core and its final recoveries
-/

section

def Core (c : Code Q S) (ℓ : ℕ) (u : Script G (grid A S) (grid B S)) (Y : Space Q B A) :=
  ∀ {n k}, n ≤ 1 → k ≤ ℓ → (n = 0 ∨ k = 1) →
    ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c k (n * ℓ) Y

def Profile (c : Code Q S) (ℓ : ℕ) (u : Script G (grid A S) (grid B S))
    (Y : Space Q B A) :=
  ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m) (a : Fin m → Bool),
    let z := Script.name u e
    ∃ (n : ℕ) (w : B → ℕ), n + ∑ i, w i = z.fired a ∧
      (n + ∑ i, w i ≤ 1 → ∀ {k}, k ≤ ℓ → (n = 0 ∨ k = 1) →
        ∀ (d : Hardware G (Fin m)) (j : (z.run a d).Index),
          blocks ((z.run a d).op j) ∈ lanes c k (fun i => w i * ℓ) Y)

open Target

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S] [Nonempty B]

theorem final_profile (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    {u : Script (alphabet W).clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (hu : Core h.code ℓ u Y) :
    Profile h.code ℓ (u.thenDo (parallelRecovery h.reserved B)) Y := by
  intro r e a
  rw [Script.name_seq]
  let g := Script.name u (fun i => e (.inl i))
  obtain ⟨w, hw, he⟩ := fixed_parallel h.reserved B (fun i => e (.inr i)) a
  refine ⟨g.fired a, w, ?_, ?_⟩
  · rw [hw]
    simp only [Net.fired, Net.events, List.filter_append, List.length_append, g]
  intro hn k hk hkn d j
  obtain ⟨H, hh, hH⟩ := he d j.1
  have hc := g.run_branch a d j.2
  rw [show g.forget = u from Script.name_forget _ _] at hc
  change blocks (_ * _) ∈ _
  rw [blocks_mul, hH]
  exact post_bank h hl hq hn hh (hu (by omega) hk hkn hc)

end

/-!
## Timing waits share the same allowance and only contribute their actual sites
-/

section

def State (c : Code Q S) (ℓ : ℕ) (u : Script G (grid A S) (grid B S)) (Y : Space Q B A) :=
  ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m) (a : Fin m → Bool),
    let z := Script.name u e
    ∃ s : Signal B, s.cost ≤ z.fired a ∧
      (s.cost < 2 → ∀ (d : Hardware G (Fin m)) (j : (z.run a d).Index),
        blocks ((z.run a d).op j) ∈ lanes c (s.demand ℓ) (s.radius ℓ) Y)

variable {u : Script G.clocked (grid A S) (grid B S)} {Y : Space Q B A}

theorem Profile.state (h : Profile c ℓ u Y) (hl : 1 < ℓ) : State c ℓ u Y := by
  intro r e a z
  obtain ⟨n, w, hw, he⟩ := h e a
  obtain ⟨s, hs, hh⟩ := Signal.classify hl n 0 w
  rw [Nat.add_zero, hw] at hs
  refine ⟨s, hs, ?_⟩
  intro h₂ d j
  obtain ⟨hn, hk, hc, hR⟩ := hh h₂
  exact lane_le (he hn hk hc d j) hR

variable [Nonempty B] [Nonempty S]

theorem Profile.padded (h : Profile c ℓ u Y) (hl : 1 < ℓ) (t : ℕ) :
    State c ℓ (padOutput u t) Y := by
  cases t with
  | zero => exact h.state hl
  | succ t =>
    intro r e a
    simp only [padOutput] at e ⊢
    rw [Script.name_seq]
    let g := Script.name (parallelRecovery (passes (delayBlock G S) t) B)
      (fun i => e (.inr i))
    obtain ⟨n, w, hw, he⟩ := h (fun i => e (.inl i)) a
    obtain ⟨s, hs, hh⟩ := Signal.classify hl n (g.fired a) w
    refine ⟨s, ?_, ?_⟩
    · rw [hw] at hs
      simpa only [Net.fired, Net.events, List.filter_append, List.length_append, g] using hs
    intro h₂ d j
    obtain ⟨hn, hk, hc, hR⟩ := hh h₂
    have hg := g.run_branch a d j.1
    rw [show g.forget = _ from Script.name_forget _ _] at hg
    obtain ⟨b, H, hb, hH, he'⟩ := (parallel_runs _ B).split hg
    change blocks (_ * _) ∈ _
    rw [blocks_mul, he']
    refine lane_map (he (by omega) hk hc d j.2) (fun i T hT => ?_)
    apply (waits_limited t (hH i)).act hT
    have := (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hb.le
    have := hR i
    omega

end

/-!
## The same signal controls the full span on a placed clocked path
-/

def Legal (c : Code Q S) (ℓ : ℕ) (Y : Space Q B A) (z : Net G (Fin m) (grid A S) (grid B S))
    (a : Fin m → Bool) (s : Signal B) : Prop :=
  s.cost ≤ tally a ∧ (s.cost < 2 →
    grouping (z.path a) ≤ lanes c (s.demand ℓ) (s.radius ℓ) Y)

theorem State.place {u : Script G (grid A S) (grid B S)} {Y : Space Q B A}
    (h : State c ℓ u Y) (hm : u.events.length ≤ m) (a : Fin m → Bool) :
    ∃ s : Signal B, Legal c ℓ Y (Script.place u hm) a s := by
  let z := Script.place u hm
  obtain ⟨s, hs, he⟩ := h (Script.slot u hm) a
  refine ⟨s, hs.trans ?_, ?_⟩
  · exact z.fired_le a (Script.place_once u hm)
  intro h₂
  rintro _ ⟨M, hM, rfl⟩
  rw [Net.path_eq_span_histories _ _ (Script.place_once _ _)] at hM
  let V := lanes c (s.demand ℓ) (s.radius ℓ) Y
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun t _ _ => V.smul_mem t) hM
  rintro _ ⟨d, i, rfl⟩
  exact he h₂ d i

/-!
## Scheduled replacements keep a fixed path profile through common padding
-/

section

theorem quiet_of_zero {s : Signal B} (h : s.cost ≤ 0) : s = .quiet := by
  cases s <;> simp_all [Signal.cost]

theorem State.clear {u : Script G (grid A S) (grid B S)} {Y : Space Q B A}
    (h : State c ℓ u Y) (hl : 1 ≤ ℓ) : Protects c 0 Y u ℓ := by
  intro n hn M hm
  obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  let z := Script.place u le_rfl
  obtain ⟨s, hs, he⟩ := h.place le_rfl (fun _ => false)
  rw [tally_eq_filter_card] at hs
  obtain rfl := quiet_of_zero (by simpa using hs : s.cost ≤ 0)
  have hc : M ∈ z.path (fun _ => false) := by
    obtain ⟨i, rfl⟩ := clean_branch hm
    have hh := z.ideal_mem
    rw [show z.ideal = _ from Script.place_ideal _ _] at hh
    exact hh i
  exact rectangleSpace.remove hl (he (by change 0 < 2; decide) (blocks_mem hc))

structure Station (G : Alphabet Q) (c : Code Q S) (ℓ : ℕ) (Y : Space Q B A)
    extends Tile G c 0 Y ℓ where
  valid : ∀ t, State c ℓ (make t) Y

variable (h : Definition20 (Target.alphabet W) W S q ℓ) [Nonempty S] [Nonempty B]

def station (hl : 1 < ℓ) (hq : 2 * ℓ ≤ q)
    {u : Script (Target.alphabet W).clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (ht : u.Timed) (hu : Core h.code ℓ u Y) :
    Station (Target.alphabet W).clocked h.code ℓ Y := by
  let v := u.thenDo (parallelRecovery h.reserved B)
  have hv : v.Timed := ⟨ht, parallel_timed h.reserved_timed B⟩
  have hp (t : ℕ) : State h.code ℓ (padOutput v t) Y :=
    Profile.padded (final_profile h hl hq hu) hl t
  exact ⟨⟨v.ticks, padOutput v, pad_output_timed hv, trailing_ticks v,
    fun t => State.clear (hp t) hl.le⟩, hp⟩

def Station.lastTick {Y : Space Q B A} (v : Station G c ℓ Y) : Station G c ℓ Y :=
  ⟨⟨v.duration + 1, fun t => v.make (t + 1), fun _ => v.timed _,
    fun _ => by rw [v.ticks]; omega, fun _ => v.protects _⟩, fun _ => v.valid _⟩

end

/-!
## A discard accepts arbitrary damage on the physical path while exposing no output
-/

section

open Target

variable (h : Definition20 (alphabet W) W S q ℓ)

theorem dispose [Nonempty Q] (hk : ℓ ≤ q) (M : Act (words S Q) start A) :
    M ∈ lanes h.code ℓ (Signal.radius ℓ (.quiet : Signal start))
      (Submodule.span ℂ (Set.range (traceWord Q A).op)) := by
  refine Submodule.span_mono ?_ (through_discard h.corrects h.range hk M)
  rintro _ ⟨L, T, D, hl, ht, hd, rfl⟩
  choose L' hr he using fun i => hl i rfl
  choose T' _ he' using fun i => ht i rfl
  exact ⟨L', T', D, hr, fun i => Empty.elim i, hd, by rw [funext he, funext he']⟩

local instance solo : Nonempty one.Carrier := ⟨()⟩

def disposal (hk : ℓ ≤ q) :
    Station (alphabet W).clocked h.code ℓ
      (Submodule.span ℂ (Set.range (traceWord Q one).op)) := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  let u := discardLine W S
  refine ⟨⟨u.ticks, padInput u, leading_timed (discard_timed W S), leading_ticks u, ?_⟩, ?_⟩
  · intro t n _ M _
    exact through_discard h.corrects h.range hk (blocks M)
  intro t r e a
  exact ⟨.quiet, Nat.zero_le _, fun _ _ _ => dispose h hk _⟩

theorem limit_read {Y : Space Q B A} (hk : k ≤ ℓ) :
    rectangleSpace c ℓ n Y ≤ rectangleSpace c k n Y := by
  refine Submodule.span_mono ?_
  rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
  exact ⟨L, T, F, fun i U hU => hL i U (sector_mono c hk hU), hT, hF, rfl⟩

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
