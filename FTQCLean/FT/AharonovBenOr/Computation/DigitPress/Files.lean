/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Schedule
import FTQCLean.FT.AharonovBenOr.Computation.Press.Synthesis

/-!
# Printing the circuit with digit conversion

The memory bank, relays and selector with their digit conversions, printed in polynomial time, with
the physical addresses of the inputs and the outputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

section

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

/-!
## Rectangular input panels with different files for each digit
-/

section

open InputMap

theorem collect [Nonempty X] {u : Net G I B F} {v : Net G J C U} {x : B → ℕ} {y : F → ℕ}
    (Z : Implementation (alphabet G) H m) (π : X → B → Q → Q)
    {z : A → ℕ} {f : A → X} {a k : ℕ} {i : C → A × B} {o : U → A × F}
    (g : Tiling u A univ v i o) (hy : Numbering (A := F) y) (ht : Z.Fits t w)
    (hz : Numbering (A := A) z) (hf : Tags X z f a k)
    {l : X → List (Token H.Symbol)}
    (hh : ∀ j, ∃ p : CircuitCode.Wiring H, p.Parses (l j) ∧
      Describes (Z.expand (u.primeInputs (some (π j)))) x y p) :
    let P := addressedInput (fun j => π (f j)) i
    ∃ p : CircuitCode.Wiring H, p.Parses (registerFile l a k) ∧
      Describes (Z.expand (v.primeInputs P))
        (productOrder (A := A) (B := B) z x ∘ i)
        (productOrder (A := A) (B := F) z y ∘ o) p := by
  intro P
  choose R hp hd using hh
  have htick (j : X) : (R j).ticks = u.ticks * t := by
    rw [(hd j).ticks, ht.ticks_expand, Net.prime_ticks]
  obtain ⟨p, hp, hb⟩ := register_parses hp (fun j => (hd j).inputs)
    (fun j => (hd j).outputs) htick hf.columns hf.copies
  rw [← hf.width] at hb
  refine ⟨p, hp, g.addressed Z _ ?_ hy hz ht hb⟩
  intro j
  rw [hf.digit]
  exact hd _

end

/-!
## Computing first-layer flags through arbitrary recursive growth
-/

/-- The extra bit is purely syntactic. A true flag marks a gate
incident to the external boundary, even under parallel growth. -/
def stamped (G : Alphabet Q) : Alphabet Q where
  Symbol := G.Symbol × Bool
  input g := G.input g.1
  output g := G.output g.1
  gate g := G.gate g.1
  complete g := G.complete g.1

def flag : {A B : Ports} → Net G J A B → Bool → Net (stamped G) J A B
  | _, _, .gate j g, b => .gate (G := stamped G) j (g, b)
  | _, _, .thenDo u v, b => (flag u b).thenDo (flag v false)
  | _, _, .both u v, b => (flag u b).both (flag v b)
  | _, _, .wires u i o, b => (flag u b).wires i o

theorem flag_index (u : Net G J A B) (f : J → I) (b : Bool) :
    flag (u.index f) b = (flag u b).index f := by
  induction u generalizing b <;> simp_all only [Net.index, flag]
  rfl

def marked (P : Book G S m) : Book (stamped G) S m where
  recipe g := flag (P.recipe g.1) g.2

theorem flag_grow (P : Book G S m) (u : Net G J A B) (b : Bool) :
    flag (P.grow u) b = (marked P).grow (flag u b) := by
  induction u generalizing b with
  | gate j g =>
    rw [Book.grow, flag_index]
    rfl
  | thenDo u v hu hv | both u v hu hv =>
    simp only [Book.grow, flag, hu, hv]
  | wires u i o hu => simp only [Book.grow, flag, hu]

section

open Stored Press

/-!
## Printing the marked relay in polynomial time
-/

section

variable (x : Q)

def small (k : Fin 3) : List (Token (stamped (alphabet x)).Symbol) :=
  specify (flag (pad (idle x) k) true) (natural_order one) (natural_order one)

def cap (k : Fin 3) : List (Token (stamped (alphabet x)).Symbol) :=
  specify (flag (pad (shrink x) k) false) ((natural_order one).blocks Cell)
    (natural_order one)

def update (t : ℕ) (l : List (Token (stamped (alphabet x)).Symbol)) :=
  if decide (prior t = 0) then small x (digit t)
  else growFile (marked (book x)) l ++ cap x (digit t) ++ [CircuitCode.serial]

def tape := unfoldPlan [] (update x)

variable (e : (stamped (alphabet x)).Symbol ≃ Fin n)

theorem update_fast : Fast₂ unary (file (symbol e)) (file (symbol e)) (update x) :=
  (Fast.isZero.comp (prior_fast.comp Fast.fst)).cond
    ((fixed_digit _ (small x)).comp Fast.fst)
    ((serial_fast _).comp ((grow_fast (marked (book x)) e).comp Fast.snd)
      ((fixed_digit _ (cap x)).comp Fast.fst))

theorem tape_fast : Fast unary (file (symbol e)) (tape x) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let a := symbol e
  let m := multiplier (marked (book x)) a
  let b := univ.sup fun i => (file a (small x i)).length
  let c := univ.sup fun i => (file a (cap x i)).length
  let s := (file a [CircuitCode.serial]).length
  let k := m + b + c + s
  apply unfold_fast (k := k) _ (update_fast x e)
  intro t y
  have hb : (file a (small x (digit t))).length ≤ b :=
    le_sup (f := fun i => (file a (small x i)).length) (mem_univ _)
  have hc : (file a (cap x (digit t))).length ≤ c :=
    le_sup (f := fun i => (file a (cap x i)).length) (mem_univ _)
  have hk : m ≤ k := by unfold k; omega
  unfold update
  split
  · exact hb.trans ((show b ≤ k by unfold k; omega).trans (Nat.le_add_left _ _))
  apply (serial_size a _ _).trans
  rw [Nat.add_assoc]
  exact Nat.add_le_add ((grow_size (marked (book x)) a _).trans (Nat.mul_le_mul_right _ hk))
    ((Nat.add_le_add_right hc s).trans (show c + s ≤ k by unfold k; omega))

end

/-!
## The marked script describes every relay in the bank
-/

theorem relay_script (x : Q) (p : Plan t) :
    Fintype.card (p.relay x).pins = copies t ∧
    ∃ a : (p.relay x).pins → ℕ,
      Spells (flag (p.relay x).circuit true) a (position one) (tape x t) := by
  induction p with
  | start i =>
    have hp : prior (i.val + 1) = 0 := by unfold prior; omega
    have hd : digit (i.val + 1) = i := by apply Fin.ext; simp only [digit]; omega
    have hc : copies (i.val + 1) = 1 := by
      rw [copies, show i.val + 1 = 0 * 3 + (i.val + 1) by omega, frame_eq]
      simp only [pinch, Nat.zero_mul, Nat.zero_add, hp, decide_true, ite_true]
    have ht : tape x (i.val + 1) = small x i := by
      rw [tape, show i.val + 1 = 0 * 3 + (i.val + 1) by omega, frame_eq]
      simp only [update, Nat.zero_mul, Nat.zero_add, hp, hd, decide_true, ite_true]
    rw [hc, ht]
    exact ⟨Fintype.card_unit, position one, specified _ (natural_order one) (natural_order one)⟩
  | @more t p i ih =>
    obtain ⟨hc, a, ha⟩ := ih
    have hp : prior (t * 3 + (i.val + 1)) = t := by unfold prior; omega
    have hd : digit (t * 3 + (i.val + 1)) = i := by
      apply Fin.ext
      simp only [digit]
      omega
    have ht := (plan_positive p).ne'
    constructor
    · change Fintype.card ((p.relay x).pins × Fin 5) = _
      rw [Fintype.card_prod, Fintype.card_fin, hc, copies, frame_eq]
      simp only [pinch, hp, ht, decide_false, Bool.false_eq_true, ite_false]
    rw [tape, frame_eq]
    simp only [update, hp, ht, hd, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨CircuitCode.blocksOf Cell a, ?_⟩
    change Spells (flag (((book x).grow (p.relay x).circuit).index Sum.inl |>.thenDo
      ((pad (shrink x) i).index Sum.inr)) true) _ _ _
    rw [flag, flag_index, flag_index, flag_grow]
    exact ((grow_file (marked (book x)) ha).index _).seq
      ((specified (flag (pad (shrink x) i) false) ((natural_order one).blocks Cell)
        (natural_order one)).index _)

theorem memory_script (x : Q) (ht : 0 < t) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = copies t ∧
    ∃ a : z.pins → ℕ, Spells (flag z.circuit true) a (position one) (tape x t) :=
  relay_script x (plan_at t ht).some

end

section

open Selector Stored

variable (G : Alphabet Q) (x : Q) (g : Adapter Q (words E T)) (f : E → T → T)

/-!
## Applying a digit conversion only at flagged relay inputs
-/

def plan (A : Ports) (b : Bool) : InputMap.Plan T (grid A E) :=
  if b then some (fun i => f i.2) else none

def letter (j : (stamped (alphabet x)).Symbol) :
    (InputMap.alphabet (g.gates (menu G x))).Symbol :=
  ⟨Sum.inr (some j.1), plan f ((alphabet x).input j.1) j.2⟩

def replaceFlag : {A B : Ports} → Net (stamped (alphabet x)) J A B →
    Net (InputMap.alphabet (g.gates (menu G x))) J (grid A E) (grid B E)
  | _, _, .gate j a => .gate (G := InputMap.alphabet (g.gates (menu G x))) j (letter G x g f a)
  | _, _, .thenDo u v => .thenDo (replaceFlag u) (replaceFlag v)
  | _, _, .both u v =>
    .wires (.both (replaceFlag u) (replaceFlag v)) (splitGrid _ _ E) (splitGrid _ _ E)
  | _, _, .wires u i o => .wires (replaceFlag u) (gridMove E i) (gridMove E o)

def enlarge : Widen (stamped (alphabet x)) (InputMap.alphabet (g.gates (menu G x))) E id where
  net := replaceFlag G x g f
  label i := i
  index u i := by
    induction u <;> simp_all only [Net.index, replaceFlag]
    rfl
  serial _ _ := rfl
  parallel _ _ := rfl
  wires _ _ _ := rfl

def gateFile (j : (stamped (alphabet x)).Symbol) :=
  specify (Net.gate (G := InputMap.alphabet (g.gates (menu G x))) () (letter G x g f j))
    ((natural_order ((stamped (alphabet x)).input j)).blocks E)
    ((natural_order ((stamped (alphabet x)).output j)).blocks E)

def relayFile (t : ℕ) := replace (gateFile G x g f) (Fintype.card E) (tape x t)

/-!
## The digit transformation applies at every external pin exactly once
-/

theorem realize (u : Circuit x J A B) (b : Bool) :
    (enlarge G x g f).net (flag u b) =
      (g.expand (storeOn G u)).primeInputs (plan f A b) := by
  induction u generalizing b with
  | gate j a => rfl
  | thenDo u v hu hv =>
    rw [flag, Widen.serial, storeOn, hu, hv]
    rfl
  | @both A B C D u v hu hv =>
    rw [flag, Widen.parallel, storeOn, hu, hv]
    cases b <;> rfl
  | wires u i o hu =>
    rw [flag, Widen.wires, storeOn, hu]
    cases b <;> rfl

theorem relay_fast (a : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits) :
    Fast unary (file a) (relayFile G x g f) := by
  let _ : Finite (stamped (alphabet x)).Symbol :=
    inferInstanceAs (Finite (Op × Bool))
  let _ := Fintype.ofFinite (stamped (alphabet x)).Symbol
  let e := Fintype.equivFin (stamped (alphabet x)).Symbol
  exact (replace_fast (fixed_gate e a (gateFile G x g f)) _).comp (tape_fast x e)

theorem realize_script (ht : 0 < t) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = Press.copies t ∧
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧ ∀ f : E → T → T,
      Spells ((g.expand (storeOn G z.circuit)).primeInputs (plan f z.pins true))
        (CircuitCode.blocksOf E a) (CircuitCode.blocksOf E (position one))
        (relayFile G x g f t) := by
  intro z
  obtain ⟨hc, a, ha⟩ := memory_script x ht
  refine ⟨hc, a, ha.numbered.1, fun f => ?_⟩
  rw [← realize]
  apply (enlarge G x g f).spells (gateFile G x g f) _ ha
  intro J j i
  exact specified (Net.gate (G := InputMap.alphabet (g.gates (menu G x))) j
    (letter G x g f i)) ((natural_order _).blocks E) ((natural_order _).blocks E)

end

end

/-!
## Canonical hardware substitution for clean preparations with no input pins
-/

section

open InputMap

theorem unused (u : Device Q A B) (p : Plan Q A) (ha : IsEmpty A) :
    (first u p).map = u.map := by
  apply map_of_pull
  refine LinearMap.ext fun M => Matrix.ext fun i j => ?_
  have h : ∀ i j : Wire A Q, i = j := fun i j => funext fun a => (ha.false a).elim
  rw [h j i, first_pull, h (value p i) i]

open scoped _root_.Classical in
def omitEmpty (G : Alphabet Q) (i : (alphabet G).Symbol) : (alphabet G).Symbol :=
  ⟨i.1, if IsEmpty (G.input i.1) then none else i.2⟩

theorem omitEmpty_map (G : Alphabet Q) (i : (alphabet G).Symbol) :
    ((alphabet G).gate (omitEmpty G i)).map = ((alphabet G).gate i).map := by
  classical
  change (first (G.gate i.1) (if IsEmpty (G.input i.1) then none else i.2)).map =
    (first (G.gate i.1) i.2).map
  split
  · exact (unused _ _ (by assumption)).symm
  rfl

def canonical (Z : JointBackend (alphabet G) H n) : JointBackend (alphabet G) H n where
  blank := Z.blank
  slots := Z.slots
  ticks := Z.ticks
  width := Z.width
  compiler := ⟨fun i => Z.compiler.body (omitEmpty G i)⟩
  schedule := ⟨fun i => Z.schedule.once (omitEmpty G i),
    fun i => Z.schedule.timed (omitEmpty G i), fun i => Z.schedule.ticks (omitEmpty G i),
    fun i => Z.schedule.space (omitEmpty G i)⟩
  calibration := ⟨fun i => Z.calibration.residual (omitEmpty G i),
    fun i => Z.calibration.complete (omitEmpty G i), fun i => by
      have hh := Z.calibration.identity (omitEmpty G i)
      rw [omitEmpty_map] at hh
      exact hh⟩

def Vacant (Z : Implementation (alphabet G) H n) :=
  ∀ (i : G.Symbol) (p : Plan Q (G.input i)), IsEmpty (G.input i) →
    Z.body ⟨i, p⟩ = Z.body ⟨i, none⟩

theorem vacant (Z : JointBackend (alphabet G) H n) : Vacant (canonical Z).compiler := by
  classical
  intro i p h
  exact congrArg (fun t : Plan Q (G.input i) =>
    show Net H (Fin Z.slots) (G.input i) (G.output i) from Z.compiler.body ⟨i, t⟩)
    (show (if IsEmpty (G.input i) then none else p) =
      (if IsEmpty (G.input i) then none else none) from
        (ite_eq_left h).trans (ite_eq_left h).symm)

end

section

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

section

open InputMap

/-!
## Canonical substitution at an arbitrary closed input boundary
-/

theorem unprimed {Z : Implementation (alphabet G) H n} (hz : Vacant Z)
    (u : Net G J A B) (p : Plan Q A) (ha : IsEmpty A) :
    Z.expand (u.primeInputs p) = Z.expand (u.primeInputs none) := by
  induction u with
  | gate j i =>
    exact congrArg (fun v => v.index (Prod.mk j)) (hz i p ha)
  | thenDo u v hu hv =>
    rw [Net.primeInputs, Net.primeInputs, Implementation.expand, Implementation.expand, hu _ ha]
  | both u v hu hv =>
    have hl := hu (along p Sum.inl) ⟨fun i => ha.false (.inl i)⟩
    have hr := hv (along p Sum.inr) ⟨fun i => ha.false (.inr i)⟩
    rw [Net.primeInputs, Net.primeInputs, Implementation.expand, Implementation.expand, hl, hr]
    rfl
  | wires u i o hu =>
    have hh := hu (along p i.symm) ⟨fun j => ha.false (i.symm j)⟩
    rw [Net.primeInputs, Net.primeInputs, Implementation.expand, Implementation.expand, hh]
    rfl

theorem prepared (g : Adapter Q (words E T)) {V : Alphabet T}
    {Z : Implementation (alphabet (g.gates G)) V n} (hz : Vacant Z)
    {u : Net G J A B} {a b l} (hu : Spells u a b l)
    (p : Plan T (grid A E)) (ha : IsEmpty A) :
    RawRead g Z u p a b (laterFile g G l) := by
  unfold RawRead
  rw [unprimed hz (g.expand u) p ⟨fun i => ha.false i.1⟩]
  exact (expand_file Z (digit_file g hu).ordinary).parses

/-!
## Joining the digit-specific memory array and the preparation bank
-/

theorem parallel {g : Adapter Q (words E T)} {V : Alphabet T}
    {Z : Implementation (alphabet (g.gates G)) V n}
    {u : Net G J A B} {v : Net G J C F} {a b c d l r}
    (p : Plan T (grid (side A C) E)) (hb : Numbering (A := B) b)
    (hu : RawRead g Z u (along p (fun i => (Sum.inl i.1, i.2))) a b l)
    (hv : RawRead g Z v (along p (fun i => (Sum.inr i.1, i.2))) c d r) :
    RawRead g Z (u.both v) p (concatenate a c) (concatenate b d) (l ++ r ++ [adjacent]) := by
  obtain ⟨i, hi, hx⟩ := hu
  obtain ⟨o, ho, hy⟩ := hv
  refine ⟨i.par o, ?_, ?_⟩
  · rw [expandFile, replace_adjacent]
    exact hi.par ho
  have he := (hx.par hy (hb.blocks E)).wires (splitGrid A C E) (splitGrid B F E)
  rw [concatenate_blocks, concatenate_blocks] at he
  cases p <;> exact he

theorem moving {D : Type} {a : D → Bits} {U : Type} (b : U → Bits)
    {l : ℕ → D → List (Token U)} (h : ∀ i, Fast a (file b) (l i))
    {k : D → ℕ} (hk : Fast a unary k) (n : ℕ) :
    Fast a (file b) (fun d => segments (fun i => l i d) (k d) n) := by
  induction n generalizing l with
  | zero => exact (flexible_repeat b).comp hk (h 0)
  | succ n ih =>
    exact Fast₂.append.comp (Fast₂.append.comp ((flexible_repeat b).comp hk (h 0))
      (ih (l := fun i => l (1 + i)) fun i => h _)) (Fast.const _)

theorem register [Nonempty X] {D : Type} {a : D → Bits} {U : Type} (b : U → Bits)
    {l : X → D → List (Token U)} (h : ∀ i, Fast a (file b) (l i))
    {k j : D → ℕ} (hk : Fast a unary k) (hj : Fast a unary j) :
    Fast a (file b) (fun d => registerFile (fun i => l i d) (k d) (j d)) :=
  (flexible_repeat b).comp hk
    (moving b (l := fun i => l (portAt X i)) (fun _ => h _) hj _)

end

/-!
## Addressed raw inputs for the full bank of variable-length relays
-/

section

open Selector Stored Press

variable (G : Alphabet Q) (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V : Alphabet T}

def array (t n k : ℕ) :=
  registerFile (fun j => relayFile G x g (fun i y => g.embed (a.embed y j) i) t) n k

theorem array_fast {D : Type} {c : D → Bits} {j n k : D → ℕ}
    (b : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits)
    (hj : Fast c unary j) (hn : Fast c unary n) (hk : Fast c unary k) :
    Fast c (file b) (fun d => array G x g a (j d) (n d) (k d)) :=
  register b (l := fun i d =>
    relayFile G x g (fun v y => g.embed (a.embed y i) v) (j d))
    (fun _ => (relay_fast _ _ _ _ b).comp hj) hn hk

theorem array_script {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V m}
    (hc : Z.Fits d w) (ht : 0 < t) (S : Ports) [Nonempty S] {p : S → ℕ} {f : S → X}
    (hp : Numbering (A := S) p) (hf : Tags X p f n k) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = copies t ∧
    ∃ b : z.pins → ℕ, Numbering (A := z.pins) b ∧
      RawRead g Z (storeOn G (z.net S))
        (some (fun i y => g.embed (a.embed y (f i.1.2)) i.2))
        (Press.byColumn (S := S) (A := z.pins) p b) p (array G x g a t n k) := by
  intro z
  obtain ⟨he, b, hb, hh⟩ := realize_script G x g ht
  have hr := rack_columns z.circuit (S := S) (fun i => label S z.names i)
  have hl := (controls G x).tile (hr.wires (Equiv.refl _) (Launch.readOrder S))
  have hg := (digits g (menu G x)).tiles hl
  let l := fun j : X => relayFile G x g (fun i y => g.embed (a.embed y j) i) t
  have hs := collect Z (fetchDigit (S := z.pins) g a) hg
    ((natural_order one).blocks E) hc hp hf
    (x := CircuitCode.blocksOf E b) (l := fun i => expandFile Z (l i))
    (fun i => (expand_file Z (hh (fun e y => g.embed (a.embed y i) e))).parses)
  obtain ⟨p', hp', hd⟩ := hs
  erw [product_blocks (C := grid z.pins S) (X := S) (A := z.pins) E p b Prod.swap,
    product_blocks (C := S) (X := S) (A := one) E p (position one)
      (Prod.swap ∘ Launch.readOrder S)] at hd
  have ho : productOrder (A := S) (B := one) p (position one) ∘
      (Prod.swap ∘ Launch.readOrder S) = p := column_one (S := S) p
  erw [ho] at hd
  refine ⟨he, b, hb, p', ?_, hd⟩
  rw [array, expand_register]
  exact hp'

end

/-!
## Identifying each digit by its place in a decoded source register
-/

section

open Press Seam

def order (S X : Ports) (r : ℕ) (p : A → ℕ) :=
  regionOrder S r (CircuitCode.blocksOf X p)

theorem index (r : ℕ) (p : A → ℕ) (i : region S r (grid A X)) :
    order S X r p i / Fintype.card S ^ r =
      CircuitCode.blocksOf X p (origin S r i) := by
  rw [order, region_rank]
  exact (split_digit (slot_lt S r i)).1

theorem tags [Nonempty S] [Nonempty X] [Nonempty A] (r : ℕ) (p : A → ℕ) :
    Tags X (order S X r p) (fun i => (origin S r i).2)
      (Fintype.card A) (Fintype.card S ^ r) := by
  refine ⟨Fintype.card_pos, pow_pos Fintype.card_pos _, ?_, ?_⟩
  · rw [Entrance.region_count, grid_card, Nat.mul_assoc]
  intro i
  rw [index]
  exact portAt_pos _ _

end

section

open Selector Press Seam

variable (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V : Alphabet T}

/-!
## One selector tick after the recorded digit conversion
-/

section

def ordinary (l : List (Token G.Symbol)) :=
  laterFile g (menu G x) ((candidates G x).translate l)

def stage (t n h : ℕ) (l : List (Token G.Symbol)) :=
  ((array G x g a t n h ++ ordinary (G := G) x g l ++ [adjacent]) ++
    laterFile g (menu G x) (switchFile G x (n * (Fintype.card X * h)) h) ++
    [CircuitCode.serial])

variable (S : Ports) (r : ℕ) [Nonempty S] [Nonempty A] [Nonempty (region S r (grid A X))]
    {p : A → ℕ} (hp : Numbering (A := A) p)
    {u : Net G J (region S r start) (grid Q (region S r (grid A X)))}
    {l : List (Token G.Symbol)} {c : region S r start → ℕ}
    {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V m}

include hp in
theorem stage_script (hc : Z.Fits d w) (hz : Vacant Z)
    (hu : Spells u c (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p)) l) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ b : z.pins → ℕ, Numbering (A := z.pins) b ∧
      RawRead g Z (board z _ J u)
        (Transit.recode g a (fromPin S _ r z))
        (concatenate (Press.byColumn (S := region S r (grid A X)) (A := z.pins)
          (order S X r p) b) c)
        (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p))
        (stage (G := G) x g a u.ticks (Fintype.card A) (Fintype.card S ^ r) l) := by
  intro z
  have ht := tags (S := S) (X := X) r p
  obtain ⟨_, b, hb, hh⟩ := array_script G x g a hc u.ticks_pos _
    ((hp.blocks X).region S r) ht
  have he := parallel (Transit.recode g a (fromPin S (grid A X) r z))
    ((hp.blocks X).region S r) (hh.index (cell z _ J))
    (prepared g hz (((candidates G x).script hu).index (left z _ J)) _
      (region_empty S start r ⟨fun i => Empty.elim i⟩))
  have hs := (switch_script G x S r (hp.blocks X)).index (tip z _ J)
  refine ⟨b, hb, ?_⟩
  have hj := he.seq hs
  rw [Net.index, ht.width] at hj
  exact hj

end

/-!
## Attaching the protected computation and measured terminal after the selectors
-/

section

def connectFile (t n h : ℕ) (l k d : List (Token G.Symbol)) :=
  (stage (G := G) x g a t n h l ++ ordinary (G := G) x g k ++ [CircuitCode.serial]) ++
    ordinary (G := G) x g d ++ [CircuitCode.serial]

variable (S : Ports) (r : ℕ) [Nonempty S] [Nonempty A] [Nonempty (region S r (grid A X))]
    {p : A → ℕ} (hp : Numbering (A := A) p)
    {u : Net G J (region S r start) (grid Q (region S r (grid A X)))}
    {l : List (Token G.Symbol)} {c : region S r start → ℕ}
    {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V m}

include hp in
theorem connect_script (hc : Z.Fits d w) (hz : Vacant Z)
    {v : Net G J (grid Q (region S r (grid A X))) B}
    {d : Net G J B B} {y k f}
    (hu : Spells u c (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p)) l)
    (hv : Spells v (bankOrder (A := grid A X) Q S r (CircuitCode.blocksOf X p)) y k)
    (hd : Spells d y y f) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ b : z.pins → ℕ, Numbering (A := z.pins) b ∧
      RawRead g Z (finished z u v d) (Transit.recode g a (fromPin S _ r z))
        (concatenate (Press.byColumn (S := region S r (grid A X)) (A := z.pins)
          (order S X r p) b) c) y
        (connectFile (G := G) x g a u.ticks (Fintype.card A) (Fintype.card S ^ r)
          l k f) := by
  intro z
  obtain ⟨b, hb, h⟩ := stage_script x g a S r hp hc hz hu
  exact ⟨b, hb, (h.seq (((candidates G x).script hv).index (left z _ J))).seq
    (((candidates G x).script hd).index (left z _ J))⟩

def body {S : Ports} (P : Book G S m) (R : Reader G S m) (r t n b : ℕ)
    (l k : List (Token G.Symbol)) :=
  connectFile (G := G) x g a t n (Fintype.card S ^ r)
    ((growFile P)^[r] l) ((growFile P)^[r] k) (tailTape P R r (b * Fintype.card X))

end

end

/-!
## Original source addresses at the packed physical boundary
-/

section

open Press

/-- All input digits of every relay come from one raw hardware
letter. Their first gates select the digit needed by the relay. -/
theorem raw_digits [Nonempty X] [Nonempty E]
    {p : A → ℕ} {a : C → ℕ} {j : C → grid A X}
    (h : Raw (grid A X) C (CircuitCode.blocksOf X p) j a n) :
    Raw A (grid C E) p (Transit.pins E j) (CircuitCode.blocksOf E a)
      (Fintype.card E * n * Fintype.card X) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos Fintype.card_pos h.positive) Fintype.card_pos, ?_, ?_⟩
  · rw [grid_card, h.width, grid_card]
    ring
  intro i
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  change ((a i.1 * Fintype.card E + position E i.2) / _ / _) / _ = _
  rw [(split_digit (hj := (natural_order E).lt i.2)).1, h.rank]
  exact (split_digit (hj := (natural_order X).lt (j i.1).2)).1

end

section

open Selector Press Seam

variable (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V : Alphabet T}

/-!
## Printing the packed circuit and tracking its physical input and output orders
-/

section

variable (P : Book G S m) (R : Reader G S m)
    [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty E]
    [DecidableEq (sites m r (J ⊕ grid B X))]
    {u : Net G J start (grid Q (grid A X))}
    {v : Net G J (grid Q (grid A X)) (grid B X)}
    {d' : Net G (sites m r (J ⊕ grid B X)) (region S r (grid B X)) (region S r (grid B X))}
    {p : A → ℕ} {y : B → ℕ} {l k : List (Token G.Symbol)}
    {Z : Implementation (InputMap.alphabet (g.gates (menu G x))) V s}

theorem protected_script (hp : Numbering (A := A) p)
    (hc : Z.Fits d w) (hz : Vacant Z)
    (hu : Spells u (position start) (entries (A := grid A X) Q (CircuitCode.blocksOf X p)) l)
    (hv : Spells v (entries (A := grid A X) Q (CircuitCode.blocksOf X p))
      (CircuitCode.blocksOf X y) k)
    (hd : (Release.tail P R r (u.thenDo v)).body = some d') :
    let z := cold P r u (grid B X) x
    let t := (bankOut P r u (grid B X)).ticks
    ∃ i, Raw A (grid (side (grid z.pins (region S r (grid A X))) (region S r start)) E)
      p (Transit.pins E (fromPin S (grid A X) r z)) i
        (Fintype.card E * copiesPer S r t * Fintype.card X) ∧
    Numbering (A := grid (side (grid z.pins (region S r (grid A X))) (region S r start)) E) i ∧
    ∃ b : CircuitCode.Wiring V,
      b.Parses (expandFile Z (body x g a P R r t (Fintype.card A) (Fintype.card B) l k)) ∧
      Describes (Z.expand (Transit.schedule g a P u v x r d')) i
        (CircuitCode.blocksOf E (order S X r y)) b := by
  intro z t
  let _ := occupied (A := grid A X) (S := S) r
  have ha := internal_file P (hu.index (Sum.inl : J → J ⊕ grid B X)) r
  have hb := internal_file P (hv.index (Sum.inl : J → J ⊕ grid B X)) r
  have he := last_script P R hv.numbered.2 hd
  have h₁ := ha.wires (.refl _) (Seam.columns Q S r (grid A X))
  have h₂ := hb.wires (Seam.columns Q S r (grid A X)) (.refl _)
  obtain ⟨b, h, hh⟩ := connect_script x g a S r hp hc hz h₁ h₂ he
  rw [grid_card] at hh
  have hw : Fintype.card z.pins = copies t := (memory_script x _).1
  have hi := ((column_order ((hp.blocks X).region S r) h).side
    ((natural_order start).region S r)).blocks E
  refine ⟨_, raw_digits (raw_pins r z hw (CircuitCode.blocksOf X p) h), hi, ?_⟩
  obtain ⟨c, hy, hx⟩ := hh
  refine ⟨c, hy, ?_⟩
  rw [Transit.schedule, Transit.install, Net.packed, index_expand]
  exact hx.renamed _

end

/-!
## Time bounds for staged copying, digit selection and measured output
-/

section

variable [Nonempty S] (P : Book G S m) (R : Reader G S m)

theorem body_fast {D : Type} {q : D → Bits} {j s n' b' : D → ℕ}
    (e : G.Symbol ≃ Fin n) (b : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits)
    {l k : D → List (Token G.Symbol)} (hj : Fast q unary j)
    (hb : Bound (length q) (fun d => 2 ^ j d))
    (hs : Fast q unary s) (hn : Fast q unary n') (hv : Fast q unary b')
    (hl : Fast q (file (symbol e)) l) (hk : Fast q (file (symbol e)) k) :
    Fast q (file b) (fun d => body x g a P R (j d) (s d) (n' d) (b' d) (l d) (k d)) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let _ := menu_finite G x
  let _ := Fintype.ofFinite (menu G x).Symbol
  let f := Fintype.equivFin (menu G x).Symbol
  have hh := power_fast (Fintype.card S) Fintype.card_pos hj hb
  have hc := array_fast G x g a b hs hn hh
  have hu := later_fast g f b
  have he := hu.comp ((candidates G x).fast e (symbol f))
  have hp := Fast₂.append.comp (Fast₂.append.comp hc (he.comp (internal_fast P e hl hj hb)))
    (Fast.const (b := file b) [adjacent])
  have hw := Fast₂.mul.comp hn (Fast₂.mul.comp (Fast.const (Fintype.card X)) hh)
  have hz := hu.comp ((switch_fast G x (symbol f)).comp hw hh)
  have ha := (serial_fast b).comp hp hz
  have ht := tail_fast P R e hj hb (Fast₂.mul.comp hv (Fast.const (Fintype.card X)))
  exact (serial_fast b).comp ((serial_fast b).comp ha (he.comp (internal_fast P e hk hj hb)))
    (he.comp ht)

end

end

/-!
## The complete file in the hardware and source alphabet dimension
-/

section

open Selector Press

variable [Nonempty S] (x : Q) (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    [Nonempty X] {V Y : Alphabet T} (D : Bank (Launch.symbols (a.gates V) x) G w d)
    (P : Book G S m) (R : Reader G S m)
    (Z : Implementation (InputMap.alphabet (g.gates (menu G x))) Y s)
    (k c : ℕ) {period : ℕ} (ht : 0 < period)

def paper (k period c : ℕ) (u : Request V.Symbol) :=
  let v := size (G := V) (k * Fintype.card X) u
  let j := localPrecision c u.1.1 v
  let r := rounds c u.1.1 v
  let t := clock w d j * period ^ r
  let n := u.1.2.1 * Fintype.card X
  let l := expandFile (D.impl j) (inputFile (a.gates V) x n)
  let h := expandFile (D.impl j)
    (useFile (a.gates V) x n (digitFile a V (normalize u.2)))
  body x g a P R r t u.1.2.1 u.1.2.2 l h

def printed (k period c : ℕ) (u : Request V.Symbol) :=
  expandFile Z (paper x g a D P R k period c u)

include ht in
theorem paper_fast (e : V.Symbol ≃ Fin n) (f : G.Symbol ≃ Fin r)
    (b : (InputMap.alphabet (g.gates (menu G x))).Symbol → Bits) :
    Fast (input (symbol e)) (file b) (paper x g a D P R k period c) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let _ : Finite (a.gates V).Symbol := inferInstanceAs (Finite V.Symbol)
  let _ := finite_symbols (a.gates V) x
  let _ := Fintype.ofFinite (Launch.symbols (a.gates V) x).Symbol
  let h := Fintype.equivFin (Launch.symbols (a.gates V) x).Symbol
  have ha : Fast (input (symbol e)) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun u => u.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun u => u.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv := size_fast_at (G := V) (k * Fintype.card X) (symbol e)
  have hr := rounds_fast c ha hv
  have hb := rounds_bound c ha hv
  have hj := local_fast c ha hv
  have hd := Fast₂.mul.comp ((clock_fast w d).comp hj) (power_fast period ht hr hb)
  have hn := D.expand_fast h (symbol f)
  have hm := Fast₂.mul.comp hx (Fast.const (Fintype.card X))
  have hl := hn.comp hj ((input_fast (a.gates V) x (symbol h)).comp hm)
  have hu := hn.comp hj ((use_fast (a.gates V) x e (symbol h)).comp hm
    ((digits_fast a V e).comp ((normalize_fast _).comp Fast.snd)))
  exact body_fast x g a P R f b hr hb hd hx hy hl hu

end

end

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
