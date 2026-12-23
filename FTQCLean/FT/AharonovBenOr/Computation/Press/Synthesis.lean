/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.SelectorFile
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.TheoremFourteen
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Threshold

/-!
# One machine for synthesis and printing

Effective gate sets with waits, the source and sampling circuits, and a polynomial-time machine that
prints the complete physical file within the resource bounds.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

section

open Selector

/-!
## A complete physical file from two ordered segments of one synthesis library
-/

section

variable (x : Q) (D : Bank (Launch.symbols G x) K w d)
    (P : Book K S m) (R : Reader K S m)
    (Y : Implementation (menu K x) H s)

def size (k : ℕ) (u : Request G.Symbol) := Launch.volume k (count u.2)

def paper (k period c : ℕ) (u : Request G.Symbol) :=
  let v := size (G := G) k u
  let j := localPrecision c u.1.1 v
  let r := rounds c u.1.1 v
  let t := clock w d j * period ^ r
  let l := expandFile (D.impl j) (inputFile G x u.1.2.1)
  let a := expandFile (D.impl j) (useFile G x u.1.2.1 (normalize u.2))
  body P R x r t u.1.2.1 u.1.2.2 l a

def printed (k period c : ℕ) (u : Request G.Symbol) :=
  expandFile Y (paper x D P R k period c u)

def repetitions (S : Ports) (w d k period c : ℕ) (u : Request G.Symbol) :=
  let v := size (G := G) k u
  let j := localPrecision c u.1.1 v
  let r := rounds c u.1.1 v
  copiesPer S r (clock w d j * period ^ r)

theorem finite_symbols (G : Alphabet Q) [Finite G.Symbol] (x : Q) :
    Finite (Launch.symbols G x).Symbol :=
  inferInstanceAs (Finite (G.Symbol ⊕ Bool))

theorem size_fast_at (k : ℕ) (a : G.Symbol → Bits) :
    Fast (input a) unary (size (G := G) k) :=
  Fast₂.mul.comp ((count_fast a).comp Fast.snd) (Fast.const (Launch.multiple k))

end

/-!
## A single polynomial-time stack machine including both synthesis boundaries
-/

section

variable [Nonempty S] (x : Q) (D : Bank (Launch.symbols G x) K w d)
    (P : Book K S m) (R : Reader K S m)
    (Y : Implementation (menu K x) H s)
    (k c : ℕ) {period : ℕ} (ht : 0 < period)

include ht in
theorem repetitions_fast (a : G.Symbol → Bits) :
    Fast (input a) unary (repetitions (G := G) S w d k period c) := by
  have ha : Fast (input a) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hv := size_fast_at (G := G) k a
  have hr := rounds_fast c ha hv
  have hb := rounds_bound c ha hv
  exact copies_fast_at hr hb (Fast₂.mul.comp ((clock_fast w d).comp (local_fast c ha hv))
    (power_fast period ht hr hb))

include ht in
theorem paper_fast (e : G.Symbol ≃ Fin n) (f : K.Symbol ≃ Fin r)
    (b : (menu K x).Symbol → Bits) :
    Fast (input (symbol e)) (file b) (paper x D P R k period c) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let _ := finite_symbols G x
  let _ := Fintype.ofFinite (Launch.symbols G x).Symbol
  let a := Fintype.equivFin (Launch.symbols G x).Symbol
  have ha : Fast (input (symbol e)) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun u => u.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun u => u.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv := size_fast_at (G := G) k (symbol e)
  have hr := rounds_fast c ha hv
  have hb := rounds_bound c ha hv
  have hj := local_fast c ha hv
  have hd := Fast₂.mul.comp ((clock_fast w d).comp hj) (power_fast period ht hr hb)
  have hn := D.expand_fast a (symbol f)
  have hl := hn.comp hj ((input_fast G x (symbol a)).comp hx)
  have hu := hn.comp hj ((use_fast G x e (symbol a)).comp hx
    ((normalize_fast _).comp Fast.snd))
  exact body_fast P R x f b hr hb hd hx hy hl hu

include ht in
theorem machine [Finite G.Symbol] [Finite K.Symbol] :
    ∃ M : Printer G H, ∀ u, M.Halts u (printed x D P R Y k period c u) := by
  let _ := Fintype.ofFinite G.Symbol
  let _ := Fintype.ofFinite K.Symbol
  let _ := menu_finite K x
  let _ := Fintype.ofFinite (menu K x).Symbol
  let e := Fintype.equivFin G.Symbol
  let f := Fintype.equivFin K.Symbol
  let g := Fintype.equivFin (menu K x).Symbol
  obtain ⟨U, hs, hv⟩ := finite_menu (bodyFile Y)
  obtain ⟨b, hb⟩ := dictionary hs
  have h := (expand_fast Y g b).comp (paper_fast x D P R k c ht e f _)
  obtain ⟨M, q, hq⟩ := h.budget (Bound.same _)
  exact ⟨⟨symbol e, b, U, M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun u => ⟨hv 1 _, hq u⟩⟩

end

/-!
## Retaining an effective alphabet when explicit one-site waits are added
-/

def onClock : {A B : Ports} → Net G J A B → Net G.clocked J A B
  | _, _, .gate j g => Net.gate (G := G.clocked) j (some g)
  | _, _, .thenDo u v => .thenDo (onClock u) (onClock v)
  | _, _, .both u v => .both (onClock u) (onClock v)
  | _, _, .wires u i o => .wires (onClock u) i o

theorem onClock_clock (u : Net G J A B) : SameClock u (onClock u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [onClock, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

theorem onClock_ideal (u : Net G J A B) : (onClock u).ideal = u.ideal := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    change (onClock v).ideal.comp (onClock u).ideal = v.ideal.comp u.ideal
    rw [hu, hv]
  | both u v hu hv =>
    change tensorDevice (onClock u).ideal (onClock v).ideal =
      tensorDevice u.ideal v.ideal
    rw [hu, hv]
  | wires u i o hu =>
    change (onClock u).ideal.reindex (move Q i) (move Q o) =
      u.ideal.reindex (move Q i) (move Q o)
    rw [hu]

def tick (H : Alphabet Q) : Token H.Symbol → Token H.clocked.Symbol
  | .inl g => .inl (some g)
  | .inr p => .inr p

theorem onClock_encode (u : Net H J A B) :
    encode (onClock u) = (encode u).map (tick H) := by
  induction u <;> simp_all only [onClock, encode, List.map_append] <;> rfl

theorem onClock_bits (b : H.clocked.Symbol → Bits) (u : Net H J A B) :
    file (fun g : H.Symbol => b (some g)) (encode u) = file b (encode (onClock u)) := by
  rw [onClock_encode]
  generalize encode u = l
  unfold file
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, lists, lists, ih]
    cases g <;> rfl

end

/-!
## Effective synthesis into the installed clocked alphabet
-/

section

theorem printed_clock {u : ℕ → Script H A B} (h : Printed u) :
    Printed (fun j => onClock (u j)) := by
  constructor
  · exact h.ticks.of_eq fun j => (onClock_clock (u j)).ticks.symm
  intro b
  exact (h.code (fun g => b (some g))).change_output fun j => onClock_bits b (u j)

def upgrade (D : Bank G H w d) : Bank G H.clocked w d where
  impl k := ⟨fun g => onClock ((D.impl k).body g)⟩
  fits k := by
    have hh := D.fits k
    refine ⟨fun g => ?_, fun g => (onClock_clock _).timed (hh.timed g),
      fun g => (onClock_clock _).ticks.trans (hh.ticks g),
      fun g => (onClock_clock _).space.trans_le (hh.space g)⟩
    change (onClock _).events.Nodup
    rw [(onClock_clock _).events]
    exact hh.once g
  close k g := by
    change Diamond ((onClock _).ideal.map - _) _
    rw [onClock_ideal]
    exact D.close k g
  printed g := by
    have h := printed_clock (D.printed g)
    have he (k : ℕ) :
        (onClock ((D.impl k).body g)).forget = onClock ((D.impl k).body g).forget := by
      generalize (D.impl k).body g = u
      suffices hh : ∀ {A B : Ports} (v : Net H (Fin (Script.slots w (clock w d k))) A B),
          (onClock v).forget = onClock v.forget from hh u
      intro A B v
      induction v <;> simp_all only [Net.forget, Net.index, onClock]
      rfl
    exact (funext he).symm ▸ h

open FinitePrecision Target Program Script

theorem library [Finite G.Symbol] (hg : PolySource G)
    (hw : W.Valid) (hp : PolySet W.letters) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G (Target.alphabet W).clocked w d) := by
  let _ := poly_alphabet hp
  have gen {A B : Ports} (K : Device Q A B) (hk : K.IsTP) (ha : PolyKraus K) :
      Generates (Target.alphabet W) (bus Q A) (bus Q B) K.map :=
    print_poly_channel W _ _ hw hp K hk ha
  obtain ⟨w, d, h, ⟨D⟩⟩ := bank_poly hg (Target.complete W hw) gen
  exact ⟨w, d, h, ⟨upgrade D⟩⟩

end

/-!
## Polynomial descriptions for the actual preparation and sampling channels
-/

section

open Program FinitePrecision

theorem readable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (g : X → Y) : PolyKraus (SupportedChannel.compute g).channel := by
  intro i x y
  change X at i
  change PolyNumber (Matrix.single (g i) i (1 : ℂ) x y)
  rw [Matrix.single_apply]
  split
  · exact PolyNumber.one
  exact PolyNumber.zero

theorem writable (x : Q) (hg : PolySource G) : PolySource (Launch.symbols G x) := by
  let _ : Nonempty Q := ⟨x⟩
  have hq : 0 < Fintype.card Q := Fintype.card_pos
  rintro (g | (_ | _))
  · exact hg g
  · exact ⟨lt_max_of_lt_right hq, readable (Launch.initial Q)⟩
  exact ⟨lt_max_of_lt_left hq, readable (Launch.sample x)⟩

theorem synthesis [Finite G.Symbol] (hg : PolySource G)
    (hw : W.Valid) (hp : PolySet W.letters) :
    ∃ w d, 0 < w ∧ Nonempty (Bank (Launch.symbols G W.blank)
      (Target.alphabet W).clocked w d) := by
  let _ := finite_symbols G W.blank
  exact library (writable W.blank hg) hw hp

end

/-!
## Padding a finite occurrence index leaves every printed token unchanged
-/

def padIndex (L : Implementation G H s) (h : s ≤ n) : Implementation G H n :=
  ⟨fun g => (L.body g).index (Fin.castLE h)⟩

theorem pad_script (L : Implementation G H s) (h : s ≤ n) :
    expandFile (padIndex L h) = expandFile L := by
  have he : bodyFile (padIndex L h) = bodyFile L := by
    funext g
    unfold bodyFile
    change normalize (encode ((L.body g).index _)) = _
    rw [encode_index]
  rw [expandFile, he, expandFile]

theorem pad_clock {L : Implementation G H s} (h : s ≤ n)
    (ht : L.Fits t w) (hw : w ≤ k) :
    (padIndex L h).Fits t k := by
  refine ⟨fun g => ?_, fun g => (Net.timed_index _ _).mpr (ht.timed g),
    fun g => (Net.ticks_index _ _).trans (ht.ticks g), fun g => ?_⟩
  · change ((L.body g).index _).events.Nodup
    rw [Net.events_index]
    exact (ht.once g).map (fun i j e => Fin.ext (congrArg (@Fin.val n) e))
  exact (Net.space_index _ _).trans_le ((ht.space g).trans (Nat.mul_le_mul_left _ hw))

theorem pad_close {L : Implementation G H s} (h : s ≤ n)
    (ha : L.Approximates ε) (he : ε ≤ μ) :
    (padIndex L h).Approximates μ := by
  intro g
  change Diamond (((L.body g).index _).ideal.map - _) _
  rw [Net.ideal_index]
  exact (ha g).mono he

theorem bits_enough (v : ℕ) {e : ℝ} (he : 0 < e) :
    FinitePrecision.radius (localBits v e) ≤ Entrance.tolerance v e := by
  have h := Program.request_bound (Entrance.tolerance_pos v he)
  change 2 * FinitePrecision.radius (2 * Entrance.digits v e) ≤ _ at h
  rw [← bits_eq, FinitePrecision.radius_step] at h
  linarith

/-!
## Compatibility with the error and size budgets of the direct reduction
-/

section

variable (D : Bank G H w d)

def factor (w d : ℕ) := CircuitCode.installation (work w d) d

def accuracy (w d k j n : ℕ) :=
  reserve (factor w d) j (Launch.volume k n)

def bits (w d k j n : ℕ) :=
  localPrecision (factor w d) j (Launch.volume k n)

def height (w d k j n : ℕ) :=
  rounds (factor w d) j (Launch.volume k n)

theorem truncate (w d k j n : ℕ) : min (accuracy w d k j n) 1 = accuracy w d k j n :=
  min_eq_left ((reserve_half _ _ _).trans (by norm_num))

theorem allotted (w d k j n : ℕ) :
    Script.slots w (clock w d (bits w d k j n)) ≤
      Launch.count k (work w d) d n (accuracy w d k j n) := by
  rw [Launch.count, truncate, bits, ← reserve_bits]
  exact local_size _ _ _ _

def implementation (k j n : ℕ) := padIndex (D.impl (bits w d k j n)) (allotted w d k j n)

theorem implementation_fits (k j n : ℕ) :
    (implementation D k j n).Fits
      (Launch.duration k (work w d) d n (accuracy w d k j n)) (work w d) := by
  have hh := pad_clock (allotted w d k j n) (D.fits (bits w d k j n)) (work_le w d)
  have ht : clock w d (bits w d k j n) =
      Launch.duration k (work w d) d n (accuracy w d k j n) := by
    rw [Launch.duration, truncate, bits, ← reserve_bits, local_clock]
    rfl
  rw [← ht]
  exact hh

theorem implementation_close (k j n : ℕ) :
    (implementation D k j n).Approximates (Launch.perGate k n (accuracy w d k j n)) := by
  apply pad_close _ (D.close _)
  rw [Launch.perGate, truncate, bits, ← reserve_bits]
  exact bits_enough _ (reserve_pos _ _ _)

theorem allocation (k j n : ℕ)
    (ha : b ≤ Launch.volume k n * Launch.scale k (work w d) d n (accuracy w d k j n)) :
    height w d k j n = PhysicalClock.depth 1 b (precision (accuracy w d k j n)) := by
  rw [Launch.scale, truncate, Entrance.scale, accuracy, reserve_digits] at ha
  rw [precision, truncate]
  exact depth_exact (w := work w d) (d := d) rfl ha

end

/-!
## Converting all five resource bounds back to the original input size and tolerance
-/

section

open Entrance

def charge (c k : ℕ) (P : Polylog) := Launch.enlarge k (raiseCharge c P)

theorem charge_le (c k : ℕ) (P : Polylog) (hn : 0 < n) (hp : Precision s ε) :
    P.cost n (reserve c s (Launch.volume k n)) ≤ (charge c k P).cost n ε := by
  let v := Launch.volume k n
  let e := reserve c s v
  have he : 0 < e := reserve_pos _ _ _
  have hv : n ≤ v := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp' : 0 ≤ logSize n e := by
    linarith [digits_scale hn he, digits_one n (min e 1)]
  have hh : logSize n e ≤ logSize v e :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hv) (by positivity))
  have hl : P.cost n e ≤ P.cost v e :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' hh _) P.pos.le
  exact hl.trans ((charge_bound c P (hn.trans_le hv) hp.positive hp.efficient).trans
    (Launch.larger _ k hn hp.positive))

def prices (c k : ℕ) (C : Launch.Cost) : Launch.Cost :=
  ⟨⟨charge c k C.program.space, charge c k C.program.time, charge c k C.program.size⟩,
    charge c k C.input, charge c k C.output⟩

theorem charge_total {c k : ℕ} {u : Net G J A B} {z : Seam.Panel H A B}
    {C : Launch.Cost} (hp : Precision s ε)
    (h : C.Holds u z (reserve c s (Launch.volume k u.events.length))) :
    (prices c k C).Holds u z ε := by
  have hh := fun P => charge_le c k P u.events_pos hp
  obtain ⟨ho, ht, ⟨hS, hT, hV⟩, hi, he⟩ := h
  exact ⟨ho, ht, ⟨hS.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity)),
    hT.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity)),
    hV.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity))⟩,
    hi.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity)),
    he.trans (mul_le_mul_of_nonneg_left (hh _) (by positivity))⟩

end

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
