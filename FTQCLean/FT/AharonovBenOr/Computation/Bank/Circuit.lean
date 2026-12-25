/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Threshold

/-!
# A bank of prepared inputs followed by the selected source

The candidate bank with one register per input symbol, its approximation in the source gate set, and
the layout and exact output of the combined circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

/-!
## Unique support of a closed circuit fixes its output density
-/

section

open Entrance

local instance emptyStart : IsEmpty start.Carrier := ⟨fun i => Empty.elim i⟩

theorem pure_output (u : Net G J start A) (b : Wire A Q)
    (hs : ∀ M ∈ u.path (fun _ => false), ∀ i j, M i j ≠ 0 → i = b) :
    u.ideal.map 1 = density b := by
  let D := u.ideal.map 1
  have he (i j) (h : i ≠ b ∨ j ≠ b) : D i j = 0 := by
    unfold D
    rw [KrausFamily.map_apply, Matrix.sum_apply]
    apply sum_eq_zero
    intro k _
    rw [Matrix.mul_one, Matrix.mul_apply]
    apply sum_eq_zero
    intro l _
    rw [Matrix.conjTranspose_apply]
    rcases h with h | h
    · exact mul_eq_zero_of_left
        (Classical.byContradiction fun hh => h (hs _ (u.ideal_mem k) _ l hh)) _
    exact mul_eq_zero_of_right _ (by
      have hh : u.ideal.op k j l = 0 :=
        Classical.byContradiction fun hz => h (hs _ (u.ideal_mem k) _ l hz)
      rw [hh, star_zero])
  have ht : D b b = 1 := by
    have hh : D.trace = 1 := (KrausFamily.trace_map u.ideal_tp 1).trans (closed_identity _)
    change (∑ i, D i i) = 1 at hh
    rw [sum_eq_single_of_mem b (mem_univ b)
      (fun i _ h => he i i (.inl h))] at hh
    exact hh
  rw [density_formula]
  ext i j
  change D i j = _
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
  by_cases hi : i = b
  · subst i
    by_cases hj : j = b
    · subst j
      simp [ht, loadWord]
    simp [he _ _ (.inr hj), loadWord, hj]
  simp [he _ _ (.inl hi), loadWord, hi]

end

/-!
## Two constant-arity source symbols for the candidate bank
-/

def initial (Q : Ports) (_ : Wire start Q) : Wire Q Q := id

def sample (x : Q) (w : Wire Q Q) : Wire one Q := fun _ => w x

def symbols (G : Alphabet Q) (x : Q) : Alphabet Q where
  Symbol := G.Symbol ⊕ Bool
  input
    | .inl g => G.input g
    | .inr false => start
    | .inr true => Q
  output
    | .inl g => G.output g
    | .inr false => Q
    | .inr true => one
  gate
    | .inl g => G.gate g
    | .inr false => (compute (initial Q)).channel
    | .inr true => (compute (sample x)).channel
  complete
    | .inl g => G.complete g
    | .inr false => (compute (initial Q)).tp
    | .inr true => (compute (sample x)).tp

theorem bounded (x : Q) (hg : G.Bounded k) :
    (symbols G x).Bounded (max k (Fintype.card Q)) := by
  let _ : Nonempty Q := ⟨x⟩
  have ha : 1 ≤ Fintype.card Q := Fintype.card_pos
  rintro (g | (_ | _))
  · exact ⟨(hg g).1, (hg g).2.trans (le_max_left _ _)⟩
  · have hs : Fintype.card start = 0 := by decide
    change 0 < max (Fintype.card start) (Fintype.card Q) ∧
      max (Fintype.card start) (Fintype.card Q) ≤ _
    omega
  have ho : Fintype.card one = 1 := by decide
  change 0 < max (Fintype.card Q) (Fintype.card one) ∧
    max (Fintype.card Q) (Fintype.card one) ≤ _
  omega

def initGate (G : Alphabet Q) (x : Q) : Net (symbols G x) Unit start Q :=
  Net.gate (G := symbols G x) () (Sum.inr false)

def readGate (G : Alphabet Q) (x : Q) : Net (symbols G x) Unit Q one :=
  Net.gate (G := symbols G x) () (Sum.inr true)

section

open Stored

/-!
## Build one candidate register per input symbol
-/

section

def emptyGrid (A : Ports) : start ≃ grid start A where
  toFun i := Empty.elim i
  invFun i := i.1
  left_inv i := Empty.elim i
  right_inv i := Empty.elim i.1

def readOrder (A : Ports) : A ≃ grid one A :=
  ⟨fun i => ((), i), Prod.snd, fun _ => rfl, fun _ => rfl⟩

variable (G : Alphabet Q) (x : Q) (A : Ports) [Nonempty A]

def prepare : Net (symbols G x) (A × Unit) start (grid Q A) :=
  (spread (initGate G x) A).net.wires (emptyGrid A) (.refl _)

def measure : Net (symbols G x) (A × Unit) (grid Q A) A :=
  (spread (readGate G x) A).net.wires (.refl _) (readOrder A)

theorem prepare_path {M : Act Q (grid Q A) start}
    (hm : M ∈ (prepare G x A).path (fun _ => false))
    {c : Wire (grid Q A) Q} {y : Wire start Q} (he : M c y ≠ 0) (i : A) (a : Q) :
    c (a, i) = a := by
  obtain ⟨N, hn, rfl⟩ := hm
  have hh : N c (move Q (emptyGrid A) y) ≠ 0 := he
  obtain ⟨L, hl, hL⟩ := bunch_entry
    ((spread (initGate G x) A).paths (fun _ => false) hn) hh i
  change L ∈ alphabetSpace (symbols G x) (.inr false) at hl
  obtain ⟨_, ⟨e, rfl⟩, h⟩ := entry_span hl hL
  exact congrFun ((compute (initial Q)).support e _ _ h) a

theorem measure_path {M : Act Q A (grid Q A)}
    (hm : M ∈ (measure G x A).path (fun _ => false))
    {c : Wire A Q} {y : Wire (grid Q A) Q} (he : M c y ≠ 0) (i : A) :
    c i = y (x, i) := by
  obtain ⟨N, hn, rfl⟩ := hm
  have hh : N (move Q (readOrder A) c) y ≠ 0 := he
  obtain ⟨L, hl, hL⟩ := bunch_entry
    ((spread (readGate G x) A).paths (fun _ => false) hn) hh i
  change L ∈ alphabetSpace (symbols G x) (.inr true) at hl
  obtain ⟨_, ⟨e, rfl⟩, h⟩ := entry_span hl hL
  exact congrFun ((compute (sample x)).support e _ _ h) ()

end

/-!
## Reading the default candidate gives the exact input state
-/

section

variable (G : Alphabet Q) (x : Q) [Nonempty A] (b : Wire A Q)

theorem selected_entry {M : Act Q (grid Q A) start}
    (hm : M ∈ (Selector.selected x b (prepare G x A)).path (fun _ => false))
    {c : Wire (grid Q A) Q} {y : Wire start Q} (he : M c y ≠ 0) (i : A) :
    c (x, i) = b i := by
  obtain ⟨N, hn, rfl⟩ := hm
  have hh : N (move Q (choice x b) c) y ≠ 0 := he
  have ha := prepare_path G x A hn hh i (b i)
  have hc : (choice x b).symm (b i, i) = (x, i) :=
    (choice x b).symm_apply_eq.mpr (choice_default x b i).symm
  change c ((choice x b).symm (b i, i)) = b i at ha
  rwa [hc] at ha

theorem read_state :
    (chosenRun (prepare G x A) x b (measure G x A)).ideal.map 1 = Entrance.density b := by
  apply pure_output
  intro M hm c y he
  obtain ⟨_, ⟨N, hn, L, hl, rfl⟩, hh⟩ := entry_span hm he
  rw [Matrix.mul_apply] at hh
  obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero hh
  funext i
  exact (measure_path G x A hn (left_ne_zero_of_mul hw) i).trans
    (selected_entry G x b hl (right_ne_zero_of_mul hw) i)

end

end

/-!
## Move the source computation into the extended gate set
-/

def includeNet (x : Q) : {A B : Ports} → Net G J A B → Net (symbols G x) J A B
  | _, _, .gate j g => Net.gate (G := symbols G x) j (Sum.inl g)
  | _, _, .thenDo u v => .thenDo (includeNet x u) (includeNet x v)
  | _, _, .both u v => .both (includeNet x u) (includeNet x v)
  | _, _, .wires u i o => .wires (includeNet x u) i o

theorem includeNet_clock (x : Q) (u : Net G J A B) : SameClock u (includeNet x u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [includeNet, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

theorem includeNet_ideal (x : Q) (u : Net G J A B) : (includeNet x u).ideal = u.ideal := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    change (includeNet x v).ideal.comp (includeNet x u).ideal = v.ideal.comp u.ideal
    rw [hu, hv]
  | both u v hu hv =>
    change tensorDevice (includeNet x u).ideal (includeNet x v).ideal =
      tensorDevice u.ideal v.ideal
    rw [hu, hv]
  | wires u i o hu =>
    change (includeNet x u).ideal.reindex (move Q i) (move Q o) =
      u.ideal.reindex (move Q i) (move Q o)
    rw [hu]

/-!
## Source names on the two sides of the physical selector
-/

section

abbrev Labels (A : Ports) (J : Type) := (A × Unit) ⊕ ((A × Unit) ⊕ J)

variable (x : Q) [Nonempty A] (u : Net G J A B)

def first (G : Alphabet Q) (J : Type) (x : Q) (A : Ports) [Nonempty A] :
    Net (symbols G x) (Labels A J) start (grid Q A) :=
  (prepare G x A).index Sum.inl

def rest : Net (symbols G x) (Labels A J) (grid Q A) B :=
  ((measure G x A).index (Sum.inr ∘ Sum.inl)).thenDo
    ((includeNet x u).index (Sum.inr ∘ Sum.inr))

def program := (first G J x A).thenDo (rest x u)

theorem diagram [DecidableEq O] (b : Wire A Q) (f : Wire B Q → O) :
    (chosenRun (first G J x A) x b (rest x u)).expected f = Entrance.expected u b f := by
  let j := move Q (Equiv.refl start)
  let e := move Q (choice x b)
  change born f (((((includeNet x u).index (Sum.inr ∘ Sum.inr :
    J → Labels A J)).ideal.comp ((measure G x A).index
      (Sum.inr ∘ Sum.inl : A × Unit → Labels A J)).ideal).comp
        ((first G J x A).ideal.reindex j e)).map 1) = _
  rw [first, Net.ideal_index, Net.ideal_index, Net.ideal_index, includeNet_ideal,
    KrausFamily.map_comp, KrausFamily.map_comp]
  have hh := read_state G x b
  change ((measure G x A).ideal.comp ((prepare G x A).ideal.reindex j e)).map 1 = _ at hh
  rw [KrausFamily.map_comp] at hh
  rw [hh]
  rfl

end

section

open Stored

/-!
## Source positions and the two bank layers are disjoint
-/

section

variable (x : Q) [Nonempty A] (u : Net G J A B)

theorem program_once (hn : u.events.Nodup) : (program x u).events.Nodup := by
  have ha : (prepare G x A).events.Nodup := spread_once (initGate G x) A
    (List.nodup_singleton ())
  have hb : (measure G x A).events.Nodup := spread_once (readGate G x) A
    (List.nodup_singleton ())
  rw [program, first, rest, Net.events, Net.events, Net.events_index, Net.events_index,
    Net.events_index, (includeNet_clock _ _).events]
  refine List.nodup_append'.mpr ⟨ha.map Sum.inl_injective, ?_, ?_⟩
  · refine List.nodup_append'.mpr ⟨hb.map (Sum.inr_injective.comp Sum.inl_injective),
      hn.map (Sum.inr_injective.comp Sum.inr_injective), ?_⟩
    intro i hi hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, _, h⟩ := List.mem_map.mp hj
    cases Sum.inr.inj h
  intro i hi hj
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  rcases List.mem_append.mp hj with hh | hh
  · obtain ⟨b, _, h⟩ := List.mem_map.mp hh
    cases h
  obtain ⟨b, _, h⟩ := List.mem_map.mp hh
  cases h

theorem program_timed (ht : u.Timed) : (program x u).Timed :=
  ⟨(Net.timed_index _ _).mpr ((spread (initGate G x) A).timed True.intro),
    (Net.timed_index _ _).mpr ((spread (readGate G x) A).timed True.intro),
    (Net.timed_index _ _).mpr ((includeNet_clock x u).timed ht)⟩

theorem first_tick (x : Q) (G : Alphabet Q) (J : Type) (A : Ports) [Nonempty A] :
    (first G J x A).ticks = 1 :=
  (Net.ticks_index _ _).trans (spread (initGate G x) A).time

theorem program_ticks : (program x u).ticks = 1 + (1 + u.ticks) := by
  have h : (measure G x A).ticks = 1 := (spread (readGate G x) A).time
  rw [program, rest, Net.ticks, Net.ticks, first_tick, Net.ticks_index, Net.ticks_index,
    h, (includeNet_clock _ _).ticks]

end

/-!
## Source volume and peak space of the preparation and extraction layers
-/

section

theorem bounded_space (hg : G.Bounded k) (u : Net G J A B) :
    u.space ≤ k * u.events.length := by
  induction u with
  | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact (hg g).2
  | thenDo _ _ h l =>
    rw [Net.space, Net.events, List.length_append, Nat.mul_add]
    exact max_le (h.trans (Nat.le_add_right _ _)) (l.trans (Nat.le_add_left _ _))
  | both _ _ h l =>
    rw [Net.space, Net.events, List.length_append, Nat.mul_add]
    exact Nat.add_le_add h l
  | wires _ _ _ h => exact h

variable (x : Q) [Nonempty A] (u : Net G J A B)

theorem program_space : (program x u).space ≤ u.space * Fintype.card Q := by
  let _ : Nonempty Q := ⟨x⟩
  have hp : 1 ≤ Fintype.card Q := Fintype.card_pos
  have ha : (prepare G x A).space = Fintype.card A * Fintype.card Q := by
    refine ((spread (initGate G x) A).width).trans ?_
    have he : Fintype.card start = 0 := by decide
    change Fintype.card A * max (Fintype.card start) (Fintype.card Q) = _
    rw [he, max_eq_right (Nat.zero_le _)]
  have hb : (measure G x A).space = Fintype.card A * Fintype.card Q := by
    refine ((spread (readGate G x) A).width).trans ?_
    have he : Fintype.card one = 1 := by decide
    change Fintype.card A * max (Fintype.card Q) (Fintype.card one) = _
    rw [he, max_eq_left hp]
  rw [program, first, rest, Net.space, Net.space, Net.space_index, Net.space_index,
    Net.space_index, (includeNet_clock _ _).space, ha, hb]
  have h := Nat.mul_le_mul_right (Fintype.card Q) (Entrance.input_space u)
  exact max_le h (max_le h (Nat.le_mul_of_pos_right _ hp))

omit [Nonempty A] in
theorem labels_volume [Fintype J] (hg : G.Bounded k) (hn : u.Numbered) :
    Fintype.card (Labels A J) + Fintype.card B ≤ u.events.length * (3 * k + 1) := by
  have ha := (Entrance.input_space u).trans (bounded_space hg u)
  have hb := (Net.output_space u).trans (bounded_space hg u)
  change Fintype.card ((A × Unit) ⊕ ((A × Unit) ⊕ J)) + Fintype.card B ≤ _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Nat.mul_one, ← hn.count]
  calc
    _ ≤ k * u.events.length + (k * u.events.length + u.events.length) +
        k * u.events.length := by omega
    _ = _ := by ring

end

end

/-!
## One approximation per source symbol before the input is chosen
-/

section

def multiple (k : ℕ) := 3 * k + 1

def volume (k n : ℕ) := n * multiple k

def perGate (k n : ℕ) (ε : ℝ) := Entrance.tolerance (volume k n) (min ε 1)

def duration (k w d n : ℕ) (ε : ℝ) := Entrance.period w d (volume k n) (min ε 1)

def count (k w d n : ℕ) (ε : ℝ) := Entrance.factor w d (volume k n) (min ε 1)

def scale (k w d n : ℕ) (ε : ℝ) := Entrance.scale w d (volume k n) (min ε 1)

theorem perGate_pos (k n : ℕ) (he : 0 < ε) : 0 < perGate k n ε :=
  Entrance.tolerance_pos _ (lt_min he zero_lt_one)

theorem perGate_error (hv : s ≤ volume k n) (he : 0 < ε) :
    (↑s : ℝ) * perGate k n ε ≤ ε :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (perGate_pos _ _ he).le).trans
    ((Entrance.tolerance_error _ (lt_min he zero_lt_one)).trans (min_le_left _ _))

theorem get_library (h : Script.Library G H w d) (k n : ℕ) (he : 0 < ε) :
    ∃ L : Implementation G H (count k w d n ε),
      L.Fits (duration k w d n ε) w ∧ L.Approximates (perGate k n ε) :=
  h _ (perGate_pos _ _ he) (Entrance.tolerance_one _ _)

variable [Fintype J] [Nonempty A] {u : Net G J A B}

theorem selected_size (hg : G.Bounded k) (hn : u.Numbered) (x : Q) (b : Wire A Q) :
    (chosenRun (first G J x A) x b (rest x u)).events.length ≤ volume k u.events.length :=
  (program_once x u hn.once).length_le_card.trans
    ((Nat.le_add_right _ _).trans (labels_volume u hg hn))

end

/-!
## Transfer the approximation through every choice of the source permutation
-/

section

variable [Fintype J] [Nonempty A] {u : Net G J A B}
    {L : Implementation (symbols G x) H s}

theorem translated_error [Fintype O] [DecidableEq O] (hg : G.Bounded k) (hn : u.Numbered)
    (ht : L.Fits t w) (ha : L.Approximates (perGate k u.events.length ε)) (he : 0 < ε)
    (b : Wire A Q) (f : Wire B Q → O) :
    totalVariationDistance ((chosenRun (L.expand (first G J x A)) x b (L.expand (rest x
        u))).expected f)
      (Entrance.expected u b f) ≤ ε / 2 := by
  let v := chosenRun (first G J x A) x b (rest x u)
  have hc : Diamond ((L.expand v).ideal.map - v.ideal.map) ε :=
    (ht.translate ha (perGate_pos _ _ he).le v).mono
      (perGate_error (selected_size hg hn x b) he)
  rw [← diagram x u b f, div_eq_mul_one_div, mul_comm]
  exact measured_error hc f

omit [Nonempty A] in
theorem translated_size (hg : G.Bounded k) (hn : u.Numbered) (w d : ℕ) (ε : ℝ) :
    Fintype.card (((Labels A J) × Fin (count k w d u.events.length ε)) ⊕ B) ≤
      volume k u.events.length * scale k w d u.events.length ε := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  let a := scale k w d u.events.length ε
  have hc : count k w d u.events.length ε ≤ a := by
    have hh := Entrance.factor_scale w d (volume k u.events.length) (min ε 1)
    unfold count
    exact (Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans hh
  refine le_trans ?_ (Nat.mul_le_mul_right a (labels_volume u hg hn))
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Entrance.flat_bound _ _ _ _ _)

end

/-!
## Record the exact physical circuit built from the two compiled segments
-/

section

open Seam Target

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J]
    {h : Definition20 (alphabet W) W S q ℓ} {Z : Installation W S H}
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B)

open scoped _root_.Classical in
def LaidOut (Z : Installation W S H) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B) (z : Seam.Panel H A B) :=
  ∃ a, (Release.tail Z.code.book Z.code.reader r (u.thenDo p)).body = some a ∧
    ∃ b : Z.device.compiler.Schedule (beforeGates Z.code.book u p W.blank r a),
      z = Seam.layout Z.code.book Z.code.reader u p W.blank Z.device b

omit [Fintype J] in
theorem construct [Finite J] (Z : Installation W S H) (hr : 0 < r)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) :
    ∃ z, LaidOut Z r u p z := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨a, ha⟩ := terminal_body Z.code.book Z.code.reader
    (Terminal.root (alphabet W).clocked (Release.leaf J B)) hr
  obtain ⟨ho, hz, _⟩ := prepare_cost Z.code.book Z.code.reader r u p Z.code.schedule hn ht ha
  obtain ⟨h₁, h₂⟩ := before_timed Z.code.book u p W.blank ho hz
  let b := Z.device.clock _ h₂ h₁.once
  exact ⟨_, a, ha, b, rfl⟩

theorem LaidOut.guarantee (hz : Z.Ready h)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) (he : 0 < ε)
    {z : Seam.Panel H A B}
    (ha : LaidOut Z (depth 1 (Fintype.card (J ⊕ B)) (precision ε)) u p z) :
    Z.Cost (depth 1 (Fintype.card (J ⊕ B)) (precision ε)) u p z ∧
      ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold (ε / 2) := by
  classical
  let r := depth 1 (Fintype.card (J ⊕ B)) (precision ε)
  let P := Z.code.book
  let R := Z.code.reader
  obtain ⟨a, ha, b, rfl⟩ := ha
  obtain ⟨ho, ht', _⟩ := prepare_cost P R r u p Z.code.schedule hn ht ha
  refine ⟨layout_cost P R u p W.blank Z.code.schedule hn ht ha Z.device b, ?_⟩
  intro y O _ _ f
  have hc := hz.1 _ _ _ (chosenRun u W.blank y p) hn ht r
  have hh := layout_report P R u p W.blank h.range (clocked_arity h.universal) hz.2 ho ht'
    ha Z.device b y f hc
  refine hh.transfer (δ := 0) ?_ ?_
  · simp [totalVariationDistance]
  rw [add_zero]
  exact amount_at_depth _ _ _ he

end

end Launch

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
