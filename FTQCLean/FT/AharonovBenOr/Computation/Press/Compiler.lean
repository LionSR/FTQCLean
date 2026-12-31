/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Synthesis
import FTQCLean.FT.AharonovBenOr.Computation.Printer.OpenCompiler

/-!
# Polynomial-time compilation for a supplied computation code

Every installation of the printed file has the physical guarantees, and three polynomial-time
programs print the circuit, load its input and decode its output.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

/-!
## Every admissible layout uses the printed implementation and actual recursion height
-/

section

abbrev Synthesis (W : Target.SetUp Q) (G : Alphabet Q) (w d : ℕ) :=
  Bank (Launch.symbols G W.blank) (Target.alphabet W).clocked w d

open Seam

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

def Issued [Fintype J] (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (u : Net G J A B) (z : Seam.Panel H A B) :=
  let v := u.events.length
  let L := implementation D k j v
  Launch.LaidOut Z (height w d k j v)
    (L.expand (Launch.first G J W.blank A)) (L.expand (Launch.rest W.blank u)) z

def Installed (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (u : Net G J A B) (z : Seam.Panel H A B) :=
  Issued Z D k j (Entrance.canonical u) z

theorem issue [Fintype J] (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (hn : u.Numbered) (ht : u.Timed) :
    ∃ z, Issued Z D k j u z := by
  let L := implementation D k j u.events.length
  have hs := implementation_fits D k j u.events.length
  have ho := hs.nodup _ (Launch.program_once W.blank u hn.once)
  have hc := hs.timed_expand _ (Launch.program_timed W.blank u ht)
  exact Launch.construct (L.expand (Launch.first G J W.blank A))
    (L.expand (Launch.rest W.blank u)) Z (show 0 < height w d k j u.events.length from
      Nat.succ_pos _) ho hc

theorem install (Z : Installation W S H) (D : Synthesis W G w d) (k j : ℕ)
    (ht : u.Timed) : ∃ z, Installed Z D k j u z :=
  issue Z D k j (Entrance.canonical_numbered u) ((Entrance.canonical_timed u).mpr ht)

theorem Issued.receipt [Fintype J] (hi : Issued Z D k j u z)
    (hg : G.Bounded k) (hn : u.Numbered) :
    Launch.Receipt Z k (work w d) d u (accuracy w d k j u.events.length) z := by
  refine ⟨implementation D k j _, implementation_fits _ _ _ _, implementation_close _ _ _ _, ?_⟩
  have he := allocation k j u.events.length
    (Launch.translated_size hg hn (work w d) d (accuracy w d k j u.events.length))
  rw [← he]
  exact hi

end

section

open Seam

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

/-!
## The printed installation has both physical guarantees at the requested precision
-/

def bill (Z : Installation W S H) (k w d : ℕ) :=
  prices (CircuitCode.workInstallation w d) k (Launch.bill Z k (work w d) d)

theorem Installed.certified (hi : Installed Z D k j u z)
    (hz : Z.Ready h) (hg : G.Bounded k) (ht : u.Timed) (hp : Precision j ε) :
    (bill Z k w d).Holds u z ε ∧ Launch.Physical z u Z.device.threshold ε := by
  have hr := Issued.receipt hi hg (Entrance.canonical_numbered u)
  have he : 0 < accuracy w d k j (Entrance.canonical u).events.length := reserve_pos _ _ _
  obtain ⟨hc, hs⟩ := Launch.Receipt.checked hz hg (Entrance.canonical_numbered u)
    ((Entrance.canonical_timed u).mpr ht) he hr
  obtain ⟨hb, hy⟩ := Launch.unnumber hc hs
  rw [Entrance.canonical_length] at hb hy
  refine ⟨charge_total hp hb, Launch.Simulates.physical ?_⟩
  intro b O _ _ f
  apply (hy b O f).transfer (δ := 0)
  · simp [statDist]
  rw [add_zero]
  exact hp.local _ _

/-!
## The script presents the graph run by the calibrated hardware
-/

/-- A script determines the wiring, the ordered input copies, and the
reader on ordered output pins. The scheduling witness can regroup gates
only when tick numbers and the incidence graph are preserved. -/
def Matches (Z : Installation W S H) (r n : ℕ) (z : Seam.Panel H A B)
    (l : List (Token H.Symbol)) :=
  ∃ (a : z.pins → ℕ) (e : z.outputs ≃ region S r B),
    Raw A z.pins (position A) z.source a n ∧
    (∀ y : Wire z.outputs Q, z.read y = Z.code.reader.ballot r B (y ∘ e.symm)) ∧
    Scheduled z.rows a (regionOrder S r (position B) ∘ e) l

theorem laid_out {U : Net (Target.alphabet W).clocked I start (grid Q A)}
    {V : Net (Target.alphabet W).clocked I (grid Q A) B}
    {l a} (hu : Spells U (position start) (entries (A := A) Q (position A)) l)
    (hv : Spells V (entries (A := A) Q (position A)) (position B) a)
    (hz : Launch.LaidOut Z r U V z) :
    let t := U.ticks * Z.code.period ^ r
    Matches Z r (copiesPer S r t) z
      (expandFile Z.device.compiler (body Z.code.book Z.code.reader W.blank r t
        (Fintype.card A) (Fintype.card B) l a)) := by
  classical
  intro t
  obtain ⟨d, hd, Y, rfl⟩ := hz
  obtain ⟨i, hi, hh⟩ := protected_script Z.code.book Z.code.reader W.blank
    (natural_order A) hu hv hd
  have he : (bankOut Z.code.book r U B).ticks = t :=
    bank_ticks Z.code.book r U Z.code.schedule
  rw [← he]
  exact ⟨i, .refl _, hi, fun _ => rfl, _, expand_file Z.device.compiler hh, Y.orders⟩

/-!
## One polynomial machine describes every admissible scheduling of its file
-/

def emit (Z : Installation W S H) (D : Synthesis W G w d) (k : ℕ)
    (u : Request G.Symbol) :=
  printed W.blank D Z.code.book Z.code.reader Z.device.compiler k Z.code.period
    (CircuitCode.workInstallation w d) u

def pins (Z : Installation W S H) (w d k : ℕ) (u : Request G.Symbol) :=
  repetitions (G := G) S w d k Z.code.period (CircuitCode.workInstallation w d) u

theorem implementation_period (D : Synthesis W G w d) (k j n : ℕ) :
    (implementation D k j n).Fits (clock w d (bits w d k j n)) w :=
  pad_clock _ (D.fits _) le_rfl

theorem deployed {L : Implementation (Launch.symbols G W.blank)
      (Target.alphabet W).clocked s}
    (ht : L.Fits t w)
    (hi : Launch.LaidOut Z r (L.expand (Launch.first G J W.blank A))
      (L.expand (Launch.rest W.blank u)) z) :
    let a := t * Z.code.period ^ r
    Matches Z r (copiesPer S r a) z
      (expandFile Z.device.compiler (body Z.code.book Z.code.reader W.blank r a
        (Fintype.card A) (Fintype.card B)
        (expandFile L (inputFile G W.blank (Fintype.card A)))
        (expandFile L (useFile G W.blank (Fintype.card A) (normalize (encode u)))))) := by
  have hf := expand_file L (input_script W.blank G J (natural_order A))
  have hr := expand_file L (use_script W.blank (ordered_file u))
  have hm := laid_out hf hr hi
  dsimp only at hm
  rwa [ht.ticks_expand, Launch.first_tick, Nat.one_mul] at hm

theorem Issued.matches [Fintype J] (hi : Issued Z D k j u z) :
    Matches Z (height w d k j u.events.length) (pins Z w d k (query u j)) z
      (emit Z D k (query u j)) := by
  have hm := deployed (Z := Z) (u := u) (r := height w d k j u.events.length)
    (implementation_period D k j u.events.length) hi
  unfold implementation at hm
  rw [pad_script] at hm
  have he : size (G := G) k (query u j) = Launch.volume k u.events.length :=
    congrArg (Launch.volume k) (count_encode u)
  unfold emit pins printed repetitions paper
  rw [he]
  exact hm

theorem Installed.matches (hi : Installed Z D k j u z) :
    Matches Z (height w d k j u.events.length) (pins Z w d k (query u j)) z
      (emit Z D k (query u j)) := by
  have hm := Issued.matches hi
  have he : query (Entrance.canonical u) j = query u j := by
    rw [query, ← encode_forget, Entrance.canonical_forget, encode_forget, query]
  rwa [he, Entrance.canonical_length] at hm

end

/-!
## Handling ordered copies and decoding the physical ballot
-/

def letters (b : Wire A Q) := symbols (natural_order A) b

theorem Raw.word {p : A → ℕ} {a : X → ℕ} {f : X → A}
    (h : Raw A X p f a n) (hp : Numbering (A := A) p) (ha : Numbering (A := X) a)
    (b : Wire A Q) :
    broadcast n (symbols hp b) = symbols ha (b ∘ f) := by
  refine symbols_eq ha _ ?_ (fun i => ?_)
  · rw [broadcast_length, symbols_length, h.width]
  have hv := broadcast_at (symbols_at hp b (f i)) (Nat.mod_lt (a i) h.positive)
  rw [← h.rank, Nat.div_add_mod' _ _] at hv
  exact hv

theorem ballot (R : Reader G S m) [Nonempty S] (x : Q) (r : ℕ)
    (e : Y ≃ region S r B) {p : Y → ℕ} (h : Numbering (A := Y) p)
    (he : ∀ i, p i = regionOrder S r (position B) (e i)) (y : Wire Y Q) :
    (groups S R.vote x)^[r] (symbols h y) =
      letters (A := B) (R.ballot r B (y ∘ e.symm)) := by
  rw [symbols_move h ((natural_order B).region S r) e he y, ballot_word]
  rfl

theorem repeat_symbols_fast {E : Type} (a : E → Bits) :
    Fast₂ unary a (lists a) (fun n x => List.replicate n x) := by
  have hn : Fast (both unary a) unary Prod.fst := Fast.fst
  have hh : Fast₂ (both unary a) unary a (fun p _ => p.2) := Fast.snd.comp Fast.fst
  apply Fast₂.mk
  apply ((indices_fast.comp hn).map hh).of_eq
  intro p
  exact List.map_const'.trans (by rw [List.length_range])

theorem duplicate_fast {E : Type} (a : E → Bits) :
    Fast₂ unary (lists a) (lists a) broadcast :=
  (Fast.snd (a := unary) (b := lists a)).flatMap
    ((repeat_symbols_fast a).comp (Fast.fst.comp Fast.fst) Fast.snd)

/-!
## Polynomial terminal running time relative to the circuit request alone
-/

section

open Turing

/-- This capacity is computed from the actual installed block size and
reader depth. The bound is relative to the circuit request even when
the terminal program receives the whole physical readout. -/
theorem processor (T : Ports) {E : Type} (a : E → Bits)
    {cap : Request E → ℕ} (hc : Bound (length (input a)) cap)
    {f : Request E × List T → List T} (h : Fast (wordInput T a) (lists (letterCode T)) f) :
    ∃ P : Processor, ∀ p (s : List T), s.length ≤ cap p →
      P.applies (T := T) a p s (f (p, s)) := by
  have hd := (Bound.affine (length (input a)) 2 1).add
    ((hc.mul (Bound.const _ (stride (letterCode T)))).succ)
  obtain ⟨q, hq⟩ := hd
  obtain ⟨_, M, _, ⟨r, hr⟩, hf⟩ := h
  refine ⟨⟨M, r.comp q + 1⟩, ?_⟩
  intro p s hs
  have hk : (wordInput T a (p, s)).length ≤ q.eval (input a p).length := by
    rw [wordInput, both, pair_length]
    apply le_trans _ (hq p)
    exact Nat.add_le_add_left ((list_bound _ _).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ hs))) _
  unfold Processor.applies
  dsimp only
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
  exact ((hf (p, s) []).mono ((hr _).trans (monotone_eval r hk))).finish

def levels (w d k : ℕ) (u : Request G.Symbol) :=
  height w d k u.1.1 (count u.2)

theorem levels_fast (a : G.Symbol → Bits) (w d k : ℕ) :
    Fast (input a) unary (levels (G := G) w d k) ∧
    Bound (length (input a)) (fun p => 2 ^ levels (G := G) w d k p) := by
  have ha : Fast (input a) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hv := size_fast_at (G := G) k a
  exact ⟨rounds_fast _ ha hv, rounds_bound _ ha hv⟩

theorem levels_query (w d k j : ℕ) (u : Net G J A B) :
    levels (G := G) w d k (query u j) = height w d k j u.events.length := by
  rw [levels, query, count_encode]

end

section

open Seam

/-!
## Two uniform terminal programs for the exact installed clock and reader
-/

section

variable [Nonempty S]

def Ends (Z : Installation W S H) (M : Printer G H) (L R : Processor) (w d k : ℕ) :=
  ∀ {J : Type} {A B : Ports} (u : Net G J A B) (j : ℕ),
    let r := height w d k j u.events.length
    (∀ x : Wire A Q, L.applies (T := Q) M.read (query u j) (letters x)
      (broadcast (pins Z w d k (query u j)) (letters x))) ∧
    (∀ y : Wire (region S r B) Q, R.applies (T := Q) M.read (query u j)
      (symbols ((natural_order B).region S r) y) (letters (Z.code.reader.ballot r B y)))

theorem terminals (Z : Installation W S H) (M : Printer G H) (w d k : ℕ) :
    ∃ L R : Processor, Ends Z M L R w d k := by
  let a := M.read
  let b := letterCode Q
  have hp : Fast (wordInput Q a) (input a) Prod.fst := Fast.fst
  have hw : Fast (wordInput Q a) (lists b) Prod.snd := Fast.snd
  have hn : Fast (input a) unary (pins Z w d k) :=
    repetitions_fast _ _ Z.code.goodPeriod a
  obtain ⟨hl, hb⟩ := levels_fast (G := G) a w d k
  have ht := (duplicate_fast b).comp (hn.comp hp) hw
  have hy := ballot_fast Z.code.reader W.blank (Fintype.equivFin Q) hw (hl.comp hp)
  obtain ⟨L, hL⟩ := processor Q a (Bound.same _) ht
  obtain ⟨R, hR⟩ := processor Q a ((Bound.same _).mul (fixed_exp (Fintype.card S) hb)) hy
  refine ⟨L, R, ?_⟩
  intro J A B u j r
  constructor
  · intro x
    apply hL (query u j) (letters x)
    rw [letters, symbols_length, length, query_length]
    omega
  intro y
  have hs : (symbols ((natural_order B).region S r) y).length ≤
      length (input a) (query u j) * Fintype.card S ^ levels (G := G) w d k (query u j) := by
    rw [symbols_length, Entrance.region_count, levels_query, length, query_length]
    apply Nat.mul_le_mul_right
    omega
  have hv := hR _ _ hs
  dsimp only at hv
  rw [levels_query, ballot_word] at hv
  exact hv

end

/-!
## Realizing a single parsed pin table with both actual terminal machines
-/

section

variable {M : Printer G H} {L R : Processor} {j : ℕ}
    {z : Seam.Panel H A B} {u : Net G J A B} {l : List (Token H.Symbol)}
    {p : CircuitCode.Wiring H}

structure Linked (M : Printer G H) (L R : Processor) (u : Net G J A B)
    (j : ℕ) (z : Seam.Panel H A B) (p : CircuitCode.Wiring H)
    (a : z.pins → ℕ) (b : z.outputs → ℕ) : Prop where
  graph : Indexed z.rows.net a b p
  input : Numbering (A := z.pins) a
  output : Numbering (A := z.outputs) b
  first : ∀ x : Wire A Q,
    L.applies (T := Q) M.read (query u j) (letters x) (symbols input (x ∘ z.source))
  last : ∀ y : Wire z.outputs Q,
    R.applies (T := Q) M.read (query u j) (symbols output y) (letters (z.read y))

theorem Matches.parse [Nonempty S] {Z : Installation W S H}
    (hm : Matches Z (height w d k j u.events.length) (pins Z w d k (query u j)) z l)
    (he : Ends Z M L R w d k) (ho : z.rows.net.events.Nodup) :
    ∃ p a b, p.Parses l ∧ Linked M L R u j z p a b ∧
      p.inputs = Fintype.card A * pins Z w d k (query u j) ∧
      p.outputs = Fintype.card B * Fintype.card S ^ height w d k j u.events.length := by
  let r := height w d k j u.events.length
  obtain ⟨a, e, ha, hy, hv⟩ := hm
  obtain ⟨p, hp, hn⟩ := hv.parse ho
  obtain ⟨hi, hx⟩ := hv.numbered
  obtain ⟨hl, hr⟩ := he u j
  refine ⟨p, _, _, hp, ⟨hn, hi, hx, ?_, ?_⟩, hn.inputs.trans ha.width,
    hn.outputs.trans ((Fintype.card_congr e).trans (Entrance.region_count S B r))⟩
  · intro x
    have hh := hl x
    rw [letters, ha.word (natural_order A) hi] at hh
    exact hh
  intro y
  have hh := hr (y ∘ e.symm)
  have he := symbols_move hx ((natural_order B).region S r) e (fun _ => rfl) y
  rw [hy, he]
  exact hh

end

end

section

open Seam CircuitCode.Concise
open TwoBlockSumBoundary.PolynomialFrame.Thirteen (physicalAccuracy physicalAccuracy_transport)

variable {M : Printer G H} {L R : Processor} {j : ℕ} {C : Launch.Cost}
    {z : Seam.Panel H A B} {u : Net G J A B} {l : List (Token H.Symbol)}
    {p : CircuitCode.Wiring H} {a : z.pins → ℕ} {b : z.outputs → ℕ}

/-!
## A parsed file, three machines, and the original source's complete cost
-/

/-- The chosen layout is a witness for existence. Any physical layout
satisfying the same table can be used, by `Delivery.install` below. -/
structure Delivery (M : Printer G H) (L R : Processor) (C : Launch.Cost)
    (u : Net G J A B) (j n : ℕ) (l : List (Token H.Symbol))
    (p : CircuitCode.Wiring H) (z : Seam.Panel H A B) (μ ε : ℝ) : Prop where
  machine : M.Halts (query (compact u) j) l
  total : spent M L R (query (compact u) j) l ≤ n
  table : p.Parses l
  link : ∃ a b, Linked M L R (compact u) j z p a b
  cost : C.Holds (compact u) z ε
  noise : Launch.Physical z (compact u) μ ε

theorem Delivery.printed (h : Delivery M L R C u j n l p z μ ε) :
    let q := query (compact u) j
    (input M.read q).length + (file M.write l).length ≤ n ∧
    Nonempty (Turing.TM2OutputsInTime M.program.bundle (input M.read q)
      (some (file M.write l)) n) ∧
    OnMenu M.menu l ∧ l.foldl CircuitCode.Wiring.next [] = [p] ∧
    CircuitCode.count l = p.size ∧
    ∃ a b, FitsTable p.table z.rows a b := by
  obtain ⟨_, _, hh⟩ := h.link
  have hc := h.total
  dsimp only [spent] at hc
  refine ⟨?_, Concise.raise (M := M.program) ?_ h.machine.2, h.machine.1,
    h.table [], h.table.count_eq, _, _, hh.graph.layout hh.input hh.output⟩ <;> omega

theorem Delivery.resources (h : Delivery M L R C u j n l p z μ ε) :
    (p.inputs : ℝ) ≤ Fintype.card A * C.input.cost u.events.length ε ∧
    (p.outputs : ℝ) ≤ Fintype.card B * C.output.cost u.events.length ε ∧
    (z.rows.net.space : ℝ) ≤ u.space * C.program.space.cost u.events.length ε ∧
    (p.size : ℝ) ≤ u.events.length * C.program.size.cost u.events.length ε ∧
    (p.ticks : ℝ) ≤ u.ticks * C.program.time.cost u.events.length ε := by
  obtain ⟨_, _, hh⟩ := h.link
  have he := hh.graph.realize
  obtain ⟨f, hf, _⟩ := he
  have hv : z.rows.net.events.length = p.size := by
    simpa only [List.length_map, List.length_range] using hf.length_eq
  rw [hh.graph.inputs, hh.graph.outputs, ← hv, hh.graph.ticks]
  obtain ⟨_, _, ⟨hS, hT, hV⟩, hi, ho⟩ := h.cost
  simp only [(compact_cost u).1, (compact_cost u).2.1, (compact_cost u).2.2.1] at hS hT hV hi ho
  exact ⟨hi, ho, hS, hV, hT⟩

/-!
## Transferring the printed programs to every matching installation
-/

section

variable [DecidableEq I] {f : X → ℕ} {g : Y → ℕ} {v : Rows H I X Y}

omit [DecidableEq I] in
theorem Linked.transfer (h : Linked M L R u j z p a b)
    (ht : FitsTable p.table v f g)
    (i : z.pins ≃ X) (o : z.outputs ≃ Y) (hi : ∀ t, a t = f (i t))
    (ho : ∀ t, b t = g (o t)) :
    (∀ x : Wire A Q, L.applies (T := Q) M.read (query u j) (letters x)
      (symbols ht.first (move Q i (x ∘ z.source)))) ∧
    (∀ y : Wire Y Q, R.applies (T := Q) M.read (query u j) (symbols ht.last y)
      (letters (z.read ((move Q o).symm y)))) := by
  constructor
  · intro x
    rw [← symbols_move h.input ht.first i hi]
    exact h.first x
  intro y
  have hr := h.last ((move Q o).symm y)
  rwa [symbols_move h.output ht.last o ho, Equiv.apply_symm_apply] at hr

theorem transported {i : z.pins ≃ X} {o : z.outputs ≃ Y}
    {b : z.names → ℕ} {c : I → ℕ} (h : Exchange z.rows v i o b c n)
    (hp : Launch.Physical z u μ ε) (x : Wire A Q)
    {O : Type} [Fintype O] [DecidableEq O] (a : Wire B Q → O) :
    physicalAccuracy v (move Q i (x ∘ z.source)) (a ∘ z.read ∘ (move Q o).symm)
      (Entrance.expected u x a) μ ε := by
  apply physicalAccuracy_transport h _ (hp x O a)
  intro y
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end

/-!
## Every realization of a printed table meets the physical threshold
-/

section

variable [Nonempty Q] [DecidableEq I] {f : X → ℕ} {g : Y → ℕ} {v : Rows H I X Y}

/-- The two processors have a unique result for each possible input
word and each physical measurement. Every pair of such computed maps
works on the supplied hardware table. -/
theorem Delivery.install (h : Delivery M L R C u j n l p z μ ε)
    (ht : FitsTable p.table v f g) :
    let q := query (compact u) j
    v.net.events.Nodup ∧ v.net.Timed ∧ C.program.Holds u v.net u.space ε ∧
    v.net.ticks = p.ticks ∧ v.net.events.length = p.size ∧
    (∀ x : Wire A Q, ∃! y : Wire X Q,
      RunsIn (T := Q) L M.read q (letters x) (symbols ht.first y) n) ∧
    (∀ y : Wire Y Q, ∃! b : Wire B Q,
      RunsIn (T := Q) R M.read q (symbols ht.last y) (letters b) n) ∧
    ∀ (x : Wire A Q) (y : Wire X Q),
    RunsIn (T := Q) L M.read q (letters x) (symbols ht.first y) n →
    ∀ b : Wire Y Q → Wire B Q,
    (∀ v, RunsIn (T := Q) R M.read q (symbols ht.last v) (letters (b v)) n) →
    ∀ (O : Type) [Fintype O] [DecidableEq O] (a : Wire B Q → O),
      physicalAccuracy v y (a ∘ b) (Entrance.expected u x a) μ ε := by
  intro q
  obtain ⟨_, _, hh⟩ := h.link
  obtain ⟨i, o, _, _, hi, ho, he⟩ := hh.graph.exchange hh.input hh.output ht
  obtain ⟨hn, hu, hc⟩ := he.billing h.cost.work
  have hb : C.program.Holds u v.net u.space ε := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [(compact_cost u).1, (compact_cost u).2.2.1] using hc.space
    · simpa only [(compact_cost u).1, (compact_cost u).2.1] using hc.time
    simpa only [(compact_cost u).1] using hc.size
  obtain ⟨hl, hr⟩ := hh.transfer ht i o hi ho
  have hs := h.total
  dsimp only [spent] at hs
  have hL : L.cost.eval (input M.read (query (compact u) j)).length ≤ n := by omega
  have hR : R.cost.eval (input M.read (query (compact u) j)).length ≤ n := by omega
  have li (x) := enlarge (hl x) hL
  have ro (b) := enlarge (hr b) hR
  refine ⟨hn, hu, hb, he.clock.symm.trans hh.graph.ticks.symm, he.size.2, ?_, ?_, ?_⟩
  · exact fun x => ⟨_, li x, fun _ hw => symbols_inj ht.first (runs_unique hw (li x))⟩
  · exact fun b =>
      ⟨_, ro b, fun _ hw => symbols_inj (natural_order B) (runs_unique hw (ro b))⟩
  intro x y hy b h' O _ _ a
  have ei : y = move Q i (x ∘ z.source) := symbols_inj ht.first (runs_unique hy (li x))
  have eo : b = z.read ∘ (move Q o).symm := funext fun v =>
    symbols_inj (natural_order B) (runs_unique (h' v) (ro v))
  rw [ei, eo]
  simpa only [Entrance.expected, compact_ideal] using transported he h.noise x a

end

end

/-!
## The one printed file and parsed table work for every chosen layout
-/

section

open Seam

variable [Nonempty S] [Nonempty A] [Nonempty B]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    {D : Synthesis W G w d} {z : Seam.Panel H A B} {u : Net G J A B} {j : ℕ}

open CircuitCode.Concise

variable {M : Printer G H} {L R : Processor}

theorem Installed.delivered (hz : Z.Ready h) (hg : G.Bounded k) (ht : u.Timed)
    (hp : Precision j ε)
    (hh : M.Halts (query (compact u) j) (emit Z D k (query (compact u) j)))
    (hs : spent M L R (query (compact u) j) (emit Z D k (query (compact u) j)) ≤ n)
    (he : Ends Z M L R w d k)
    (hi : Installed Z D k j (compact u) z) :
    ∃ p, Delivery M L R (bill Z k w d) u j n
      (emit Z D k (query (compact u) j)) p z Z.device.threshold ε ∧
      p.inputs = Fintype.card A * pins Z w d k (query (compact u) j) ∧
      p.outputs = Fintype.card B * Fintype.card S ^ height w d k j u.events.length := by
  obtain ⟨hb, hy⟩ := hi.certified hz hg ((compact_cost u).2.2.2.mpr ht) hp
  obtain ⟨p, a, b, hr, hl, hf, ho⟩ := hi.matches.parse he hb.once
  rw [(compact_cost u).1] at ho
  exact ⟨p, ⟨hh, hs, hr, ⟨a, b, hl⟩, hb, hy⟩, hf, ho⟩

omit [Nonempty S] [Nonempty A] [Nonempty B] in
theorem Delivery.unique {l l' : List (Token H.Symbol)} {p p' : CircuitCode.Wiring H}
    {C : Launch.Cost} (hd : Delivery M L R C u j n l p z μ ε)
    (hh : M.Halts (query (compact u) j) l')
    (ht : l'.foldl CircuitCode.Wiring.next [] = [p']) : l' = l ∧ p' = p := by
  have he := hh.canonical hd.machine
  rw [he, hd.table []] at ht
  exact ⟨he, (List.cons.inj ht).1.symm⟩

end

/-!
## Polynomial bit compilation on the actual supplied computation code
-/

section

open CircuitCode.Concise Seam

/-- All three programs, the synthesis library and a joint polynomial
time bound are fixed before the input circuit and error budget. The
printer emits the same file for all legal scheduling choices. -/
def Compiles [Nonempty S] (Z : Installation W S H) (G : Alphabet Q) :=
  ∃ (k w d : ℕ) (D : Synthesis W G w d) (M : Printer G H) (L R : Processor)
      (b : Polynomial ℕ), G.Bounded k ∧
    ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net G J A B), u.Timed →
    ∀ (j : ℕ) (ε : ℝ), Precision j ε →
    let q := query (compact u) j
    let l := emit Z D k q
    (∃ z, Installed Z D k j (compact u) z) ∧
    ∃ p : CircuitCode.Wiring H,
      p.inputs = Fintype.card A * pins Z w d k q ∧
      p.outputs = Fintype.card B * Fintype.card S ^ height w d k j u.events.length ∧
      ∀ z, Installed Z D k j (compact u) z →
        Delivery M L R (bill Z k w d) u j (b.eval (u.events.length + j))
          l p z Z.device.threshold ε

theorem compilation [Nonempty S] [Finite G.Symbol]
    {h : Definition20 (Target.alphabet W) W S q ℓ} {Z : Installation W S H}
    (hz : Z.Ready h) (hf : W.letters.Finite) (hp : FinitePrecision.PolySet W.letters)
    (hg : PolySource G) : Compiles Z G := by
  let _ := Target.finite_symbol hf
  obtain ⟨k, hk⟩ := TwoBlockSumBoundary.PolynomialFrame.Thirteen.finite_ports hg
  obtain ⟨w, d, _, ⟨D⟩⟩ := synthesis hg h.universal hp
  obtain ⟨M, hm⟩ := machine W.blank D Z.code.book Z.code.reader Z.device.compiler k
    (CircuitCode.workInstallation w d) Z.code.goodPeriod
  obtain ⟨L, R, he⟩ := terminals Z M w d k
  obtain ⟨b, hb⟩ := running_time M L R hk
  refine ⟨k, w, d, D, M, L, R, b, hk, ?_⟩
  intro J A B _ _ u ht j ε hε q l
  obtain ⟨z, hi⟩ := install Z D k j ((compact_cost u).2.2.2.mpr ht)
  have hl : M.Halts q l := hm q
  have hs := hb J A B u j l hl
  obtain ⟨p, hd, hx, hy⟩ := hi.delivered hz hk ht hε hl hs he
  refine ⟨⟨z, hi⟩, p, hx, hy, fun z' hz' => ?_⟩
  obtain ⟨p', hd', _, _⟩ := hz'.delivered hz hk ht hε hl hs he
  rwa [hd'.table.unique hd.table] at hd'

end

/-!
## The supplied alphabet also admits polynomial-time source descriptions
-/

section

open Target Program FinitePrecision

theorem poly_clocked (hw : W.Valid) (hp : PolySet W.letters) :
    PolySource (Target.alphabet W).clocked := by
  apply PolySource.clocked
  intro g
  refine ⟨(clocked_arity hw (some g)).1, ?_⟩
  change PolyKraus (Instruction.operation g)
  cases g with
  | apply u => exact fun _ => hp _ u.property
  | wait => exact fun _ => (Algebraic.one _).polynomial
  | fresh => exact fun _ => (load_algebraic (A := one) (Q := Q) (fun _ => W.blank)).polynomial
  | discard => exact (trace_algebraic Q one).poly

end

end Press

/-!
## Three polynomial-time programs for the supplied code and hardware
-/

section

open Target CircuitCode

variable {W : SetUp Q}

/-- A single calibration, before the source family is chosen. Each finite
source of polynomial-time channels has a circuit printer and two classical
programs with a common polynomial time bound. Their physical guarantee
applies to any realization of the printed table. -/
theorem Definition20.theorem14_selected_executable
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters)
    (H : Alphabet Q) (hw : H.UniversalFamily) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S H, Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ (G : Alphabet Q) [Finite G.Symbol], PolySource G → Press.Compiles Z G := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ := Launch.installed h hf hq H hw.complete
  exact ⟨Z, hz, Z.device.positive, fun _ _ hg => Press.compilation hz hf hp hg⟩

/-- The native machine on the supplied clocked gate family itself. -/
theorem Definition20.theorem12_13_selected_executable
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet W).clocked, Z.Ready h ∧
      0 < Z.device.threshold ∧ Press.Compiles Z (alphabet W).clocked := by
  let _ := h.sites
  let _ := Target.finite_symbol hf
  obtain ⟨Z, hz⟩ := Launch.installed h hf hq _ (clocked_complete h.universal)
  exact ⟨Z, hz, Z.device.positive,
    Press.compilation hz hf hp (Press.poly_clocked h.universal hp)⟩

/-- The source and hardware may both be Definition 19 families different
from the one used by the code. Their local dimension is shared. -/
theorem Definition20.theorem14_selected_effective
    (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) (hp : FinitePrecision.PolySet W.letters)
    {T : SetUp Q} (hw : T.Valid) :
    let _ := h.sites
    ∃ Z : Seam.Installation W S (alphabet T), Z.Ready h ∧ 0 < Z.device.threshold ∧
      ∀ L : SetUp Q, L.Valid → L.letters.Finite → FinitePrecision.PolySet L.letters →
        Press.Compiles Z (Target.source L) := by
  let _ := h.sites
  obtain ⟨Z, hz, hn, hall⟩ :=
    h.theorem14_selected_executable hf hq hp _ (Alphabet.universal_target hw)
  refine ⟨Z, hz, hn, fun L hl ht he => ?_⟩
  let _ := source_finite ht
  exact hall _ (source_poly hl he)

end

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
