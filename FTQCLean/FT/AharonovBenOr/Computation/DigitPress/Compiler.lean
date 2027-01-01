/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Threshold
import FTQCLean.FT.AharonovBenOr.Computation.Press.Compiler
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Files

/-!
# Polynomial-time compilation with digit conversion

The three polynomial-time programs for a circuit on hardware of another local dimension, and the
threshold with overhead in the input width.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

section

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    {L : Synthesis W (a.gates V) w d} {z : Seam.Panel Y A B}
    {h : Definition20 (Target.alphabet W) W S q ℓ} {u : Net V J A B} {j : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]

/-!
## Realizing the approximation library on the actual digit-converting hardware
-/

def Issued [Fintype J] (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (u : Net V J A B) (z : Seam.Panel Y A B) :=
  let v := a.expand u
  let b := k * Fintype.card X
  let P := implementation L b j v.events.length
  Transit.OnHardware D a (height w d b j v.events.length)
    (P.expand (Launch.first (a.gates V) J W.blank (grid A X))) (P.expand (Launch.rest W.blank v)) z

def Installed (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (u : Net V J A B) (z : Seam.Panel Y A B) :=
  Issued D a L k j (Entrance.canonical u) z

theorem Installed.reads (h : Installed D a L k j u z) : ∃ r, (Transit.rule Z g a).Reads r z.read :=
  ⟨_, Transit.OnHardware.reads _ _ h⟩

theorem issue [Fintype J] (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (hn : u.Numbered) (ht : u.Timed) :
    ∃ z, Issued D a L k j u z := by
  let v := a.expand u
  let b := k * Fintype.card X
  let P := implementation L b j v.events.length
  have hs := implementation_fits L b j v.events.length
  have ho := hs.nodup _ (Launch.program_once W.blank v (Transit.numbered a hn).once)
  have hc := hs.timed_expand _ (Launch.program_timed W.blank v ((a.timed u).mpr ht))
  exact Transit.construct (P.expand (Launch.first (a.gates V) J W.blank (grid A X)))
    (P.expand (Launch.rest W.blank v)) D a
    (show 0 < height w d b j v.events.length from Nat.succ_pos _) ho hc

theorem install (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k j : ℕ) (ht : u.Timed) :
    ∃ z, Installed D a L k j u z :=
  issue D a L k j (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)

/-!
## Two-dimensional error and cost budgets for every such installation
-/

theorem Issued.receipt [Fintype J] (hi : Issued D a L k j u z)
    (hg : V.Bounded k) (hn : u.Numbered) :
    Transit.Receipt D a k (work w d) d u
      (accuracy w d (k * Fintype.card X) j u.events.length) z := by
  let b := k * Fintype.card X
  let v := a.expand u
  have hv : u.events.length = v.events.length := (congrArg List.length (a.events u)).symm
  rw [hv]
  refine ⟨implementation L b j _, implementation_fits _ _ _ _, implementation_close _ _ _ _, ?_⟩
  have he := allocation b j v.events.length
    (Launch.translated_size (a.bounded hg) (Transit.numbered a hn) (work w d) d
      (accuracy w d b j v.events.length))
  rw [← he]
  exact hi

def bill (D : Transit.Backend Z g Y) (X : Ports) (k w d : ℕ) :=
  prices (CircuitCode.workInstallation w d) (k * Fintype.card X)
    (Transit.bill D X (k * Fintype.card X) (work w d) d)

theorem Installed.certified (hi : Installed D a L k j u z)
    (hz : Z.Ready h) (hg : V.Bounded k) (ht : u.Timed) (hp : Precision j ε) :
    (bill D X k w d).Holds u z ε ∧ Launch.Physical z u D.threshold ε := by
  have hr := Issued.receipt hi hg (Entrance.canonical_numbered u)
  have he : 0 < accuracy w d (k * Fintype.card X) j (Entrance.canonical u).events.length :=
    reserve_pos _ _ _
  obtain ⟨hc, hs⟩ := Transit.Receipt.checked hz hg (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) he hr
  obtain ⟨hb, hy⟩ := Launch.unnumber hc hs
  rw [Entrance.canonical_length] at hb hy
  refine ⟨charge_total hp hb, Launch.Simulates.physical ?_⟩
  intro b O _ _ f
  apply (hy b O f).transfer (δ := 0)
  · simp [statDist]
  rw [add_zero]
  exact hp.local _ _

end

/-!
## A polynomial-time circuit printer for the digit-converting hardware
-/

section

open Selector Press

variable [Nonempty S] (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V Y : Alphabet T} (D : Bank (Launch.symbols (a.gates V) x) G w d)
    (P : Book G S m) (R : Reader G S m)
    (Z : Implementation (InputMap.alphabet (g.gates (menu G x))) Y s)
    (k c : ℕ) {period : ℕ} (ht : 0 < period)

include ht in
theorem machine [Finite V.Symbol] [Finite G.Symbol] :
    ∃ M : Printer V Y, ∀ u, M.Halts u (printed x g a D P R Z k period c u) := by
  let _ := Fintype.ofFinite V.Symbol
  let _ := Fintype.ofFinite G.Symbol
  let _ : Finite (g.gates (menu G x)).Symbol := menu_finite G x
  let _ : Finite (InputMap.alphabet (g.gates (menu G x))).Symbol := input_symbols
  let _ := Fintype.ofFinite (InputMap.alphabet (g.gates (menu G x))).Symbol
  let e := Fintype.equivFin V.Symbol
  let f := Fintype.equivFin G.Symbol
  let h := Fintype.equivFin (InputMap.alphabet (g.gates (menu G x))).Symbol
  obtain ⟨U, hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have hc := (expand_fast Z h b).comp (paper_fast x g a D P R k c ht e f _)
  obtain ⟨M, q, hq⟩ := hc.budget (Bound.same _)
  exact ⟨⟨symbol e, b, U, M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun u => ⟨hv 1 _, hq u⟩⟩

end

section

open Seam Press

section

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    {L : Synthesis W (a.gates V) w d} {z : Seam.Panel Y A B}
    {h : Definition20 (Target.alphabet W) W S q ℓ} {u : Net V J A B} {j : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty E]

/-!
## The printed incidence graph of every digit-converting layout
-/

def decodePins (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (r : ℕ) (B : Ports) :=
  a.read (B := B) ∘ Z.code.reader.ballot r (grid B X) ∘ g.read

def Matches (_D : Transit.Backend Z g Y) (a : Adapter T (words X Q)) (r n : ℕ)
    (z : Seam.Panel Y A B) (l : List (Token Y.Symbol)) :=
  ∃ (i : z.pins → ℕ) (e : z.outputs ≃ grid (region S r (grid B X)) E)
    (p : CircuitCode.Wiring Y),
    Press.Raw A z.pins (position A) z.source i n ∧ Numbering (A := z.pins) i ∧
    (∀ y : Wire z.outputs T, z.read y = decodePins g a Z r B (y ∘ e.symm)) ∧
    p.Parses l ∧ Indexed z.rows.net i (hardwareOrder X S E r B ∘ e) p

theorem laid_out {U : Net (Target.alphabet W).clocked I start (grid Q (grid A X))}
    {V : Net (Target.alphabet W).clocked I (grid Q (grid A X)) (grid B X)}
    {l b} (hu : Spells U (position start)
      (entries (A := grid A X) Q (CircuitCode.blocksOf X (position A))) l)
    (hv : Spells V (entries (A := grid A X) Q (CircuitCode.blocksOf X (position A)))
      (CircuitCode.blocksOf X (position B)) b)
    (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup)
    (hz : Transit.OnHardware D a r U V z) :
    let t := U.ticks * Z.code.period ^ r
    Matches D a r (Fintype.card E * copiesPer S r t * Fintype.card X) z
      (expandFile D.compiler (body W.blank g a Z.code.book Z.code.reader r t
        (Fintype.card A) (Fintype.card B) l b)) := by
  classical
  intro t
  obtain ⟨d, hy, q, rfl⟩ := hz
  obtain ⟨i, hi, hn, p, hp, hh⟩ := protected_script W.blank g a Z.code.book Z.code.reader
    (natural_order A) D.schedule hd hu hv hy
  have he : (bankOut Z.code.book r U (grid B X)).ticks = t :=
    bank_ticks Z.code.book r U Z.code.schedule
  rw [← he]
  exact ⟨i, .refl _, p, hi, hn, fun _ => rfl, hp,
    (hh.indexed (q.orders.events.nodup_iff.mpr ho)).reorder q.orders⟩

/-!
## Checking both digit translations and the precise library clock
-/

def emit (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k : ℕ) (u : Request V.Symbol) :=
  printed W.blank g a L Z.code.book Z.code.reader D.compiler k Z.code.period
    (CircuitCode.workInstallation w d) u

def pins (Z : Installation W S H) (X E : Ports) (w d k : ℕ) (u : Request V.Symbol) :=
  Fintype.card E * repetitions (G := V) S w d (k * Fintype.card X) Z.code.period
    (CircuitCode.workInstallation w d) u * Fintype.card X

theorem deployed {P : Implementation (Launch.symbols (a.gates V) W.blank)
      (Target.alphabet W).clocked s}
    (ht : P.Fits t w) (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup)
    (hi : Transit.OnHardware D a r (P.expand (Launch.first (a.gates V) J W.blank (grid A X)))
      (P.expand (Launch.rest W.blank (a.expand u))) z) :
    let b := t * Z.code.period ^ r
    Matches D a r (Fintype.card E * copiesPer S r b * Fintype.card X) z
      (expandFile D.compiler (body W.blank g a Z.code.book Z.code.reader r b
        (Fintype.card A) (Fintype.card B)
        (expandFile P (inputFile (a.gates V) W.blank (Fintype.card A * Fintype.card X)))
        (expandFile P (useFile (a.gates V) W.blank (Fintype.card A * Fintype.card X)
          (digitFile a V (normalize (encode u))))))) := by
  have hf := expand_file P
    (input_script W.blank (a.gates V) J ((natural_order A).blocks X))
  have hr := expand_file P (use_script W.blank (digit_file a (ordered_file u)))
  have hm := laid_out hf hr hd ho hi
  dsimp only at hm
  rwa [ht.ticks_expand, Launch.first_tick, Nat.one_mul, grid_card] at hm

/-!
## Exact translation of the original request up to the canonical labels
-/

theorem Issued.matches [Fintype J] (hi : Issued D a L k j u z)
    (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup) :
    Matches D a (height w d (k * Fintype.card X) j u.events.length)
      (pins Z X E w d k (query u j)) z (emit D a L k (query u j)) := by
  let b := k * Fintype.card X
  have hm := deployed (D := D) (u := u) (r := height w d b j (a.expand u).events.length)
    (implementation_period L b j (a.expand u).events.length) hd ho hi
  unfold implementation at hm
  rw [pad_script, a.events] at hm
  have he : size (G := V) b (query u j) = Launch.volume b u.events.length :=
    congrArg (Launch.volume b) (count_encode u)
  unfold emit pins printed repetitions paper
  rw [he]
  exact hm

theorem Installed.matches (hi : Installed D a L k j u z)
    (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup) :
    Matches D a (height w d (k * Fintype.card X) j u.events.length)
      (pins Z X E w d k (query u j)) z (emit D a L k (query u j)) := by
  have hm := Issued.matches hi hd ho
  have he : query (Entrance.canonical u) j = query u j := by
    rw [query, ← encode_forget, Entrance.canonical_forget, encode_forget, query]
  rwa [he, Entrance.canonical_length] at hm

end

section

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    [Nonempty S] [Nonempty X] [Nonempty E]

/-!
## Decoding the actual word read on the target hardware
-/

def decode (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (zero : T) (r : ℕ) (u : List T) : List T :=
  groups X a.report W.blank ((groups S Z.code.reader.vote W.blank)^[r]
    (groups E g.report zero u))

theorem decode_word (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (zero : T) (r : ℕ)
    (u : Wire (grid (region S r (grid B X)) E) T) :
    decode g a Z zero r (symbols (hardware_order X S E r B) u) =
      letters (decodePins g a Z r B u) := by
  let h := (natural_order B).blocks X
  have hh := digit_word g zero (h.region S r) u
  have hf := ballot_word Z.code.reader W.blank r h (g.read u)
  have he := digit_word a W.blank (natural_order B)
    (Z.code.reader.ballot r (grid B X) (g.read u))
  change groups X a.report W.blank ((groups S Z.code.reader.vote W.blank)^[r]
    (groups E g.report zero (symbols ((h.region S r).blocks E) u))) = _
  rw [hh, hf]
  exact he

theorem decode_fast {I : Type} {b : I → Bits} {j : I → ℕ} {u : I → List T}
    (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (zero : T)
    (hu : Fast b (lists (letterCode T)) u) (hj : Fast b unary j) :
    Fast b (lists (letterCode T)) (fun d => decode g a Z zero (j d) (u d)) := by
  let e := Fintype.equivFin Q
  have hf := (groups_fast E (symbol_tests (Fintype.equivFin T)) (symbol e)
    g.report zero).comp hu
  have hr := ballot_fast Z.code.reader W.blank e hf hj
  exact (groups_fast X (symbol_tests e) (letterCode T) a.report W.blank).comp hr

/-!
## Polynomial-time input and output programs for the two register conversions
-/

def Ends (_D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (M : Printer V Y) (L R : Processor) (w d k : ℕ) :=
  ∀ {J : Type} {A B : Ports} (u : Net V J A B) (j : ℕ),
    let r := height w d (k * Fintype.card X) j u.events.length
    (∀ x : Wire A T, L.applies (T := T) M.read (query u j) (letters x)
      (broadcast (pins Z X E w d k (query u j)) (letters x))) ∧
    (∀ y : Wire (grid (region S r (grid B X)) E) T, R.applies (T := T) M.read (query u j)
      (symbols (hardware_order X S E r B) y) (letters (decodePins g a Z r B y)))

theorem terminals (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (M : Printer V Y) (w d k : ℕ) :
    ∃ L R : Processor, Ends D a M L R w d k := by
  let c := M.read
  let b := letterCode T
  let m := k * Fintype.card X
  have hp : Fast (wordInput T c) (input c) Prod.fst := Fast.fst
  have hw : Fast (wordInput T c) (lists b) Prod.snd := Fast.snd
  have hn : Fast (input c) unary (pins Z X E w d k) :=
    Fast₂.mul.comp (Fast₂.mul.comp (Fast.const (Fintype.card E))
      (repetitions_fast _ _ Z.code.goodPeriod c)) (Fast.const (Fintype.card X))
  obtain ⟨hl, hb⟩ := levels_fast (G := V) c w d m
  have ht := (duplicate_fast b).comp (hn.comp hp) hw
  have hy := decode_fast g a Z D.blank hw (hl.comp hp)
  obtain ⟨L, hL⟩ := processor T c (Bound.same _) ht
  have hh := (((Bound.same (length (input c))).mul (Bound.const _ (Fintype.card X))).mul
    (fixed_exp (Fintype.card S) hb)).mul (Bound.const _ (Fintype.card E))
  obtain ⟨R, hR⟩ := processor T c hh hy
  refine ⟨L, R, ?_⟩
  intro J A B u j r
  constructor
  · intro x
    apply hL (query u j) (letters x)
    rw [letters, symbols_length, length, query_length]
    omega
  intro y
  have hs : (symbols (hardware_order X S E r B) y).length ≤
      length (input c) (query u j) * Fintype.card X *
        Fintype.card S ^ levels (G := V) w d m (query u j) * Fintype.card E := by
    rw [symbols_length, grid_card, Entrance.region_count, grid_card, Press.levels_query, length,
      query_length]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    omega
  have hv := hR _ _ hs
  dsimp only at hv
  rw [Press.levels_query, decode_word] at hv
  exact hv

end

/-!
## The reported physical file and the two terminal programs fit together
-/

section

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    {M : Printer V Y} {P R : Processor} {j : ℕ} {u : Net V J A B}
    {z : Seam.Panel Y A B} {l : List (Token Y.Symbol)}

theorem Matches.parse
    (hm : Matches D a (height w d (k * Fintype.card X) j u.events.length)
      (pins Z X E w d k (query u j)) z l)
    (he : Ends D a M P R w d k) :
    let r := height w d (k * Fintype.card X) j u.events.length
    ∃ p i b, p.Parses l ∧ Linked M P R u j z p i b ∧
      p.inputs = Fintype.card A * pins Z X E w d k (query u j) ∧
      p.outputs = Fintype.card B * Fintype.card X * Fintype.card S ^ r * Fintype.card E := by
  intro r
  obtain ⟨i, e, p, ha, hi, hy, hp, hn⟩ := hm
  let hb := (hardware_order X S E r B).along e
  obtain ⟨hl, hr⟩ := he u j
  refine ⟨p, _, _, hp, ⟨hn, hi, hb, ?_, ?_⟩, hn.inputs.trans ha.width,
    hn.outputs.trans ((Fintype.card_congr e).trans ?_)⟩
  · intro x
    have hh := hl x
    rw [letters, ha.word (natural_order A) hi] at hh
    exact hh
  · intro y
    have hh := hr (y ∘ e.symm)
    have h' := symbols_move hb (hardware_order X S E r B) e (fun _ => rfl) y
    rw [hy, h']
    exact hh
  rw [grid_card, Entrance.region_count, grid_card]

end

/-!
## Execution of the serialized two-dimensional computation
-/

section

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    [Nonempty S] [Nonempty X] [Nonempty E]
    {M : Printer V Y} {P R : Processor} {j : ℕ} {u : Net V J A B}
    {z : Seam.Panel Y A B} {l : List (Token Y.Symbol)}

open CircuitCode.Concise

variable [Nonempty A] [Nonempty B] {h : Definition20 (Target.alphabet W) W S q ℓ}
    {L : Synthesis W (a.gates V) w d}

theorem Installed.delivered (hz : Z.Ready h) (hd : Vacant D.compiler)
    (hg : V.Bounded k) (ht : u.Timed) (hp : Precision j ε)
    (hh : M.Halts (query (compact u) j) (emit D a L k (query (compact u) j)))
    (hs : spent M P R (query (compact u) j) (emit D a L k (query (compact u) j)) ≤ n)
    (he : Ends D a M P R w d k)
    (hi : Installed D a L k j (compact u) z) :
    let r := height w d (k * Fintype.card X) j u.events.length
    ∃ p, Delivery M P R (bill D X k w d) u j n
      (emit D a L k (query (compact u) j)) p z D.threshold ε ∧
      p.inputs = Fintype.card A * pins Z X E w d k (query (compact u) j) ∧
      p.outputs = Fintype.card B * Fintype.card X * Fintype.card S ^ r * Fintype.card E := by
  intro r
  obtain ⟨hb, hy⟩ := hi.certified hz hg ((compact_cost u).2.2.2.mpr ht) hp
  obtain ⟨p, i, b, hr, hl, hf, ho⟩ := (hi.matches hd hb.once).parse he
  rw [(compact_cost u).1] at ho
  exact ⟨p, ⟨hh, hs, hr, ⟨i, b, hl⟩, hb, hy⟩, hf, ho⟩

end

/-!
## Uniform compilation on the chosen digit-converting hardware with an actual code
-/

section

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    [Nonempty S] [Nonempty X] [Nonempty E]

open CircuitCode.Concise

/-- All three programs, their common time bound, and the approximation
library precede the request. The number of input copies includes both
digit conversions, the relay pins and all recursive levels. -/
def Compiles (D : Transit.Backend Z g Y) (a : Adapter T (words X Q)) (V : Alphabet T) :=
  ∃ (k w d : ℕ) (L : Synthesis W (a.gates V) w d) (M : Printer V Y) (P R : Processor)
      (b : Polynomial ℕ), V.Bounded k ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net V J A B), u.Timed →
    ∀ (j : ℕ) (ε : ℝ), Precision j ε →
    let q := query (compact u) j
    let l := emit D a L k q
    let r := height w d (k * Fintype.card X) j u.events.length
    (∃ z, Installed D a L k j (compact u) z) ∧
    ∃ p : CircuitCode.Wiring Y,
      p.inputs = Fintype.card A * pins Z X E w d k q ∧
      p.outputs = Fintype.card B * Fintype.card X * Fintype.card S ^ r * Fintype.card E ∧
      ∀ z, Installed D a L k j (compact u) z →
        Delivery M P R (bill D X k w d) u j (b.eval (u.events.length + j))
          l p z D.threshold ε

theorem compilation [Finite V.Symbol] {h : Definition20 (Target.alphabet W) W S q ℓ}
    (hz : Z.Ready h) (hf : W.letters.Finite) (hp : FinitePrecision.PolySet W.letters)
    (hd : Vacant D.compiler) (a : Adapter T (words X Q)) (hv : PolySource V) :
    Compiles D a V := by
  let _ := Target.finite_symbol hf
  let _ : Finite (a.gates V).Symbol := inferInstanceAs (Finite V.Symbol)
  obtain ⟨k, hk⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.finite_ports hv
  obtain ⟨w, d, _, ⟨L⟩⟩ := synthesis (hv.gates a) h.universal hp
  obtain ⟨M, hm⟩ := machine W.blank g a L Z.code.book Z.code.reader D.compiler k
    (CircuitCode.workInstallation w d) Z.code.goodPeriod
  obtain ⟨P, R, he⟩ := terminals D a M w d k
  obtain ⟨b, hb⟩ := running_time M P R hk
  refine ⟨k, w, d, L, M, P, R, b, hk, ?_⟩
  intro J A B _ _ u ht j ε hε q l r
  obtain ⟨z, hi⟩ := install D a L k j ((compact_cost u).2.2.2.mpr ht)
  have hl : M.Halts q l := hm q
  have hs := hb J A B u j l hl
  obtain ⟨p, hx, hu, hy⟩ := hi.delivered hz hd hk ht hε hl hs he
  refine ⟨⟨z, hi⟩, p, hu, hy, fun z' hz' => ?_⟩
  obtain ⟨p', hd', _, _⟩ := hz'.delivered hz hd hk ht hε hl hs he
  rwa [hd'.table.unique hx.table] at hd'

end

end

/-!
## A single calibration before all effective source alphabets
-/

section

open Seam

theorem backend [Nonempty S] [Nonempty Q] {h : Definition20 (Target.alphabet W) W S q ℓ}
    {Z : Installation W S H} (hz : Z.Ready h) (hf : W.letters.Finite)
    (hp : FinitePrecision.PolySet W.letters)
    {Y : Alphabet T} (hw : Y.UniversalFamily) :
    let _ := @Nontrivial.to_nonempty T hw.dimension
    ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
      (D : Transit.Backend Z g Y), 0 < D.threshold ∧ Vacant D.compiler ∧
      ∀ (V : Alphabet T) [Finite V.Symbol], PolySource V → Compiles D a V := by
  let _ : Nonempty T := @Nontrivial.to_nonempty T hw.dimension
  obtain ⟨g⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter Q T hw.dimension
  obtain ⟨a⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.indicator_adapter T Q
    h.universal.alphabet_size
  obtain ⟨D⟩ := Transit.backend Z h g inferInstance hw.complete
  exact ⟨g, a, canonical D, (canonical D).positive, vacant D,
    fun _ _ hv => compilation hz hf hp (vacant D) a hv⟩

end

end DigitPress

section

open CircuitCode Target

variable {W : SetUp Q}

/-!
## Running the supplied computation code with a different alphabet and dimension
-/

/-- Install the finite recursive code once. The classical programs for
each source compute the entire physical circuit, its repeated raw data
and the decoded output, including both register conversions. -/
theorem Definition20.theorem14_selected_hardware_executable
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧
    ∀ (T : Ports) (Y : Alphabet T) (hw : Y.UniversalFamily),
      let _ := @Nontrivial.to_nonempty T hw.dimension
      ∃ (g : Adapter Q (words Q T)) (a : Adapter T (words T Q))
        (D : Transit.Backend Z g Y), 0 < D.threshold ∧ DigitPress.Vacant D.compiler ∧
      ∀ (V : Alphabet T) [Finite V.Symbol], PolySource V → DigitPress.Compiles D a V := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  obtain ⟨Z, hz⟩ :=
    Launch.installed h hf hq (alphabet W).clocked (clocked_complete h.universal)
  exact ⟨Z, hz, fun _ _ hw => DigitPress.backend hz hf hp hw⟩

/-!
## The input-width and polynomial-time form for two Definition 19 families
-/

/-- A polynomial-time triple of machines produces the actual table
and both word maps on every valid precision request. All five physical
costs are for that very table. `Press.Delivery.install` allows any
realization of it with the prescribed ownership, incidence and times.
The rule `V` that reads the output is fixed before the source family. -/
theorem Definition20.theorem14_selected_programs
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters)
    {Y : SetUp T} (hw : Y.Valid) :
    ∃ (μ : ℝ) (V : VotingRule T T), 0 < μ ∧ ∀ L : SetUp T, L.Valid → L.letters.Finite →
      FinitePrecision.PolySet L.letters →
      ∃ (M : Printer (Target.source L) (alphabet Y)) (P R : Processor)
        (b : Polynomial ℕ) (C : Launch.Cost),
      ∀ (J : Type) (A B : Ports) (u : Net (Target.source L) J A B), u.Timed →
      ∀ (j : ℕ) (ε : ℝ), Precision j ε →
        let n := Fintype.card A
        let v := u.events.length
        ∃ (l : List (Token (alphabet Y).Symbol)) (p : CircuitCode.Wiring (alphabet Y))
          (z : Seam.Panel (alphabet Y) A B),
          Press.Delivery M P R C u j (b.eval (v + j)) l p z μ ε ∧ (∃ r, V.Reads r z.read) ∧
          (z.rows.net.space : ℝ) ≤ n * C.program.space.cost v ε ∧
          (p.ticks : ℝ) ≤ u.ticks * C.program.time.cost v ε ∧
          (p.size : ℝ) ≤ v * C.program.size.cost v ε ∧
          (p.inputs : ℝ) ≤ n * C.input.cost v ε ∧
          (p.outputs : ℝ) ≤ n * C.output.cost v ε := by
  let _ := h.sites
  let _ := hw.alphabet_size
  obtain ⟨Z, _, hz⟩ := h.theorem14_selected_hardware_executable hf hq hp
  obtain ⟨g, a, D, hm, _, hall⟩ := hz T _ (Alphabet.universal_target hw)
  refine ⟨D.threshold, Transit.rule Z g a, hm, fun L hl ht he => ?_⟩
  let _ := source_finite ht
  obtain ⟨k, w, d, F, M, P, R, b, _, hc⟩ := hall _ (source_poly hl he)
  refine ⟨M, P, R, b, DigitPress.bill D T k w d, fun J A B u hu j ε hj => ?_⟩
  obtain ⟨hA, hB⟩ := source_ports hl u
  obtain ⟨⟨z, hi⟩, p, _, _, hr⟩ := hc J A B u hu j ε hj
  have hd := hr z hi
  obtain ⟨hx, hy, hv, hs, hk⟩ := hd.resources
  obtain ⟨ha, ho⟩ := source_width u
  refine ⟨_, p, z, hd, hi.reads, ?_, hk, hs, hx, ?_⟩
  · simpa only [ha] using hv
  simpa only [ho] using hy

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
