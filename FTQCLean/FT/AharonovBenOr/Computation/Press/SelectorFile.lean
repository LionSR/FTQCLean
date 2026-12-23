/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.MemoryFile
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Realizations

/-!
# Printing the selector and its wiring

Addresses, permutations and input pins of the selector, and the polynomial-time file of the selected
circuit.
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

/-!
## Ordered files on either side of the raw classical switch
-/

section

open Launch

variable (x : Q) [Nonempty A] {p : A → ℕ}

def entries (Q : Ports) (p : A → ℕ) :=
  byColumn (S := A) (A := Q) p (position Q)

theorem input_script (G : Alphabet Q) (J : Type) (hp : Numbering (A := A) p) :
    Spells (first G J x A) (position start) (entries (A := A) Q p)
      (inputFile G x (Fintype.card A)) := by
  have h := spread_file A (Spells.gate (G := symbols G x) () (Sum.inr false)) hp
  have hs := (h.wires (emptyGrid A) (Equiv.refl _)).index (Sum.inl : _ → Launch.Labels A J)
  have he : byColumn (S := A) (A := start) p (position start) ∘ emptyGrid A =
      position start := by funext i; exact Empty.elim i
  change Spells (first G J x A) (byColumn (S := A) (A := start) p (position start) ∘
    emptyGrid A) (entries (A := A) Q p) (inputFile G x (Fintype.card A)) at hs
  rwa [he] at hs

theorem use_script {u : Net G J A B} {b l} (h : Spells u p b l) :
    Spells (rest x u) (entries (A := A) Q p) b (useFile G x (Fintype.card A) l) := by
  have hr := spread_file A (Spells.gate (G := symbols G x) () (Sum.inr true)) h.numbered.1
  have hs := hr.wires (Equiv.refl _) (readOrder A)
  have he : byColumn (S := A) (A := one) p (position one) ∘ readOrder A = p :=
    column_one (S := A) p
  change Spells (measure G x A) (entries (A := A) Q p)
    (byColumn (S := A) (A := one) p (position one) ∘ readOrder A) _ at hs
  rw [he] at hs
  exact (hs.index (Sum.inr ∘ Sum.inl)).seq
    (((source G x).script h).index (Sum.inr ∘ Sum.inr))

end

/-!
## Variable radix addresses and port permutations on four Boolean stacks
-/

theorem divide_fast : Fast₂ unary unary unary (fun x d => x / d) := by
  let f (z : ℕ × ℕ) (p : ℕ × ℕ) := if decide (z.2 = 0) then 0
    else if decide ((p.2 + 1) * z.2 ≤ p.1 + 1) then p.2 + 1 else p.2
  have h : Fast₂ (both unary unary) (both unary unary) unary f :=
    (Fast.isZero.comp (Fast.snd.comp Fast.fst)).cond (Fast.const 0)
      ((Fast₂.le.comp (Fast₂.mul.comp (Fast.succ.comp (Fast.snd.comp Fast.snd))
        (Fast.snd.comp Fast.fst)) (Fast.succ.comp (Fast.fst.comp Fast.snd))).cond
          (Fast.succ.comp (Fast.snd.comp Fast.snd)) (Fast.snd.comp Fast.snd))
  have hi : Fast (both unary unary) unary Prod.fst := Fast.fst
  have hz : Fast (both unary unary) unary fun z => 0 / z.2 := by
    simpa using (Fast.const (a := both unary unary) (b := unary) 0)
  refine Fast.recurse (s := fun z i => i / z.2) hi hz h ?_ hi.size ?_
  · intro p i _
    by_cases he : p.2 = 0
    · simp [f, he]
    simpa only [f, decide_eq_true_eq, he, ite_false] using
      quotient_step (Nat.pos_of_ne_zero he) i
  intro p i hi
  simp only [unary_length]
  exact (Nat.div_le_self _ _).trans hi

theorem remain_fast : Fast₂ unary unary unary (fun x d => x % d) := by
  apply (Fast₂.sub.comp Fast.fst (Fast₂.mul.comp divide_fast Fast.snd)).of_eq
  intro p
  exact Nat.mod_eq_sub_div_mul.symm

theorem positions_route {a b : A → ℕ} (h : Numbering (A := A) a) (f : ℕ → ℕ)
    (n : ℕ) (hn : Fintype.card A = n) (he : ∀ i, f (a i) = b i) :
    RouteFor (A := A) a b ((List.range n).map f) := by
  refine ⟨h, by rw [List.length_map, List.length_range, hn], fun i => ?_⟩
  have hi := (h.lt i).trans_eq hn
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, he]

theorem permutation_fast {D E : Type} {a : D → Bits} (b : E → Bits)
    {p q : D → List ℕ} (hp : Fast a (lists unary) p) (hq : Fast a (lists unary) q) :
    Fast a (file b) (fun d => [permute (p d) (q d)]) :=
  single_fast ((Fast.inr routeCode).comp ((Fast.const 2).pair (hp.pair hq)))

section

open Seam

/-!
## The physical site digit after recursive growth and a change of columns
-/

def slot (S : Ports) : (r : ℕ) → {A : Ports} → region S r A → ℕ
  | 0, _, _ => 0
  | r + 1, A, i =>
    position S (origin S r (A := grid A S) i).2 * Fintype.card S ^ r +
      slot S r (A := grid A S) i

theorem slot_lt (S : Ports) (r : ℕ) (i : region S r A) : slot S r i < Fintype.card S ^ r := by
  induction r generalizing A with
  | zero => rw [pow_zero]; exact Nat.zero_lt_one
  | succ r ih =>
    let j := origin S r (A := grid A S) i
    have hh := Nat.mul_le_mul_right (Fintype.card S ^ r) ((natural_order S).lt j.2)
    rw [Nat.succ_mul, ← pow_succ'] at hh
    exact (Nat.add_lt_add_left (ih (A := grid A S) i) _).trans_le hh

theorem region_rank (S : Ports) (r : ℕ) (p : A → ℕ) (i : region S r A) :
    regionOrder S r p i = p (origin S r i) * Fintype.card S ^ r + slot S r i := by
  induction r generalizing A with
  | zero => rw [pow_zero, Nat.mul_one, slot, Nat.add_zero]; rfl
  | succ r ih =>
    rw [regionOrder, origin, slot, pow_succ']
    erw [ih (A := grid A S) (CircuitCode.blocksOf S p) i]
    unfold CircuitCode.blocksOf productOrder
    ring

theorem raised_slot (S : Ports) (r : ℕ) (e : A ≃ B) (i : region S r A) :
    origin S r (raised S r e i) = e (origin S r i) ∧ slot S r (raised S r e i) = slot S r i := by
  induction r generalizing A B with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    obtain ⟨ho, hh⟩ := ih (gridMove S e) i
    rw [origin, origin, slot, slot, raised]
    erw [ho, hh]
    exact ⟨rfl, rfl⟩

theorem column_slot (Q S : Ports) (r : ℕ) (a : Q) (i : region S r A) :
    origin S r (Seam.columns Q S r A (a, i)) = (a, origin S r i) ∧
    slot S r (Seam.columns Q S r A (a, i)) = slot S r i := by
  induction r generalizing A with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    obtain ⟨ho, hh⟩ := ih (A := grid A S) i
    let j : grid Q (grid A S) ≃ grid (grid Q A) S := (Equiv.prodAssoc Q A S).symm
    obtain ⟨hx, hy⟩ := raised_slot S r j (Seam.columns Q S r (grid A S) (a, i))
    rw [origin, origin, slot, slot, Seam.columns]
    erw [Equiv.trans_apply, hx, hy, ho, hh]
    exact ⟨rfl, rfl⟩

/-!
## Computing both selector addresses from a single encoded bank offset
-/

def bankOrder (Q S : Ports) (r : ℕ) (p : A → ℕ) :=
  regionOrder S r (entries (A := A) Q p) ∘ Seam.columns Q S r A

theorem bank_order (Q S : Ports) (r : ℕ) {p : A → ℕ} (hp : Numbering (A := A) p) :
    Numbering (A := grid Q (region S r A)) (bankOrder (A := A) Q S r p) :=
  ((column_order hp (natural_order Q)).region S r).along (Seam.columns Q S r A)

def swapDigit (q h c j : ℕ) :=
  (j / h / q * h + j % h) * (c + q) + (c + j / h % q)

theorem split_digit {i j : ℕ} (hj : j < n) :
    (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  exact ⟨rfl, rfl⟩

theorem bank_slot (Q S : Ports) (r : ℕ) (p : A → ℕ) (c : ℕ)
    (i : grid Q (region S r A)) :
    swapDigit (Fintype.card Q) (Fintype.card S ^ r) c (bankOrder (A := A) Q S r p i) =
      regionOrder S r p i.2 * (c + Fintype.card Q) + (c + position Q i.1) := by
  rcases i with ⟨a, y⟩
  obtain ⟨ho, hs⟩ := column_slot Q S r a y
  change swapDigit _ _ c (regionOrder S r (entries (A := A) Q p)
    (Seam.columns Q S r A (a, y))) = regionOrder S r p y * _ + _
  rw [region_rank, ho, hs, region_rank S r p]
  let j := p (origin S r y)
  obtain ⟨hv, hw⟩ := split_digit (i := j * Fintype.card Q + position Q a) (slot_lt S r y)
  obtain ⟨he, hf⟩ := split_digit (i := j) ((natural_order Q).lt a)
  change swapDigit _ _ c ((j * Fintype.card Q + position Q a) * Fintype.card S ^ r +
    slot S r y) = _
  rw [swapDigit, hv, hw, he, hf]

theorem swap_fast (q c : ℕ) :
    Fast₂ unary unary unary (fun h j => swapDigit q h c j) := by
  have a := divide_fast.comp Fast.snd Fast.fst
  have b := Fast₂.mul.comp (divide_fast.comp a (Fast.const q)) Fast.fst
  have d := Fast₂.add.comp b (remain_fast.comp Fast.snd Fast.fst)
  exact Fast₂.add.comp (Fast₂.mul.comp d (Fast.const (c + q)))
    (Fast₂.add.comp (Fast.const c) (remain_fast.comp a (Fast.const q)))

end

/-!
## Both explicit selector permutations in polynomial bit time
-/

def reorder (q n h i : ℕ) :=
  if decide (i < n) then i * (1 + q) else swapDigit q h 1 (i - n)

def layoutIn (q n h : ℕ) := (List.range (n + q * n)).map (reorder q n h)

def layoutOut (q n h : ℕ) := (List.range (q * n)).map (swapDigit q h 0)

theorem layout_in_fast (q : ℕ) : Fast₂ unary unary (lists unary) (layoutIn q) := by
  have hn : Fast (both unary unary) unary Prod.fst := Fast.fst
  have ht := indices_fast.comp (Fast₂.add.comp hn (Fast₂.mul.comp (Fast.const q) hn))
  apply Fast₂.mk
  exact ht.map ((Fast₂.lt.comp Fast.snd (hn.comp Fast.fst)).cond
    (Fast₂.mul.comp Fast.snd (Fast.const (1 + q)))
    ((swap_fast q 1).comp (Fast.snd.comp Fast.fst)
      (Fast₂.sub.comp Fast.snd (hn.comp Fast.fst))))

theorem layout_out_fast (q : ℕ) : Fast₂ unary unary (lists unary) (layoutOut q) := by
  have hn : Fast (both unary unary) unary Prod.fst := Fast.fst
  apply Fast₂.mk
  exact (indices_fast.comp (Fast₂.mul.comp (Fast.const q) hn)).map
    ((swap_fast q 0).comp (Fast.snd.comp Fast.fst) Fast.snd)

def inputOrder (Q : Ports) := concatenate (position one) (position Q)

def switchIn (Q : Ports) (p : S → ℕ) :=
  byColumn (S := S) (A := side one Q) p (inputOrder Q) ∘ Selector.connect Q S

theorem route_out (Q S : Ports) (r : ℕ) {p : A → ℕ} (hp : Numbering (A := A) p) :
    RouteFor (A := grid Q (region S r A)) (bankOrder (A := A) Q S r p)
      (entries (A := region S r A) Q (regionOrder S r p))
      (layoutOut (Fintype.card Q) (Fintype.card (region S r A)) (Fintype.card S ^ r)) := by
  refine positions_route (bank_order Q S r hp) _ _ (grid_card _ _) (fun i => ?_)
  rw [bank_slot]
  simp only [Nat.zero_add]
  rfl

theorem route_in (Q S : Ports) (r : ℕ) {p : A → ℕ} (hp : Numbering (A := A) p) :
    RouteFor (A := side (region S r A) (grid Q (region S r A)))
      (concatenate (regionOrder S r p) (bankOrder (A := A) Q S r p))
      (switchIn (S := region S r A) Q (regionOrder S r p))
      (layoutIn (Fintype.card Q) (Fintype.card (region S r A)) (Fintype.card S ^ r)) := by
  have hs : Fintype.card (side one Q) = 1 + Fintype.card Q := by
    change Fintype.card (Unit ⊕ Q) = _
    rw [Fintype.card_sum, Fintype.card_unit]
  refine positions_route ((hp.region S r).side (bank_order Q S r hp)) _ _ ?_ ?_
  · exact Fintype.card_sum.trans (congrArg (_ + ·) (grid_card _ _))
  rintro (i | i)
  · change reorder _ _ _ (regionOrder S r p i) =
      regionOrder S r p i * Fintype.card (side one Q) + position one ()
    have he : position one () < 1 := (natural_order one).lt _
    simp only [reorder, (hp.region S r).lt i, decide_true, ite_true, hs]
    omega
  change reorder _ _ _ (Fintype.card (region S r A) + bankOrder (A := A) Q S r p i) =
    regionOrder S r p i.2 * Fintype.card (side one Q) + (1 + position Q i.1)
  simp only [reorder, Nat.not_lt_of_ge (Nat.le_add_right _ _), decide_false,
    Bool.false_eq_true, ite_false, Nat.add_sub_cancel_left, hs, bank_slot]

section

open Selector

/-!
## The timed selector layer with both wire permutations
-/

section

variable (G : Alphabet Q) (x : Q)

def switchToken :=
  specify (picker G x) ((natural_order one).side (natural_order Q)) (natural_order Q)

def switchFile (n h : ℕ) :=
  repeatFile n (switchToken G x) ++
    [permute (layoutIn (Fintype.card Q) n h) (layoutOut (Fintype.card Q) n h)]

theorem switch_fast (b : (menu G x).Symbol → Bits) :
    Fast₂ unary unary (file b) (switchFile G x) :=
  Fast₂.append.comp ((repeat_fast b (switchToken G x)).comp Fast.fst)
    (permutation_fast b (layout_in_fast _) (layout_out_fast _))

theorem switch_script (S : Ports) (r : ℕ) [Nonempty (region S r A)]
    {p : A → ℕ} (hp : Numbering (A := A) p) :
    Spells ((spread (picker G x) (region S r A)).net.wires
      (connect Q (region S r A)) (.refl _))
      (concatenate (regionOrder S r p) (bankOrder (A := A) Q S r p))
      (bankOrder (A := A) Q S r p)
      (switchFile G x (Fintype.card (region S r A)) (Fintype.card S ^ r)) := by
  have ht := spread_file (region S r A)
    (specified (picker G x) ((natural_order one).side (natural_order Q))
      (natural_order Q)) (hp.region S r)
  exact (ht.wires (connect Q (region S r A)) (.refl _)).numbers
    (route_in Q S r hp) (route_out Q S r hp)

def stage (t n h : ℕ) (l : List (Token G.Symbol)) :=
  ((controls G x).translate (arrayFile x t n) ++
    (candidates G x).translate l ++ [adjacent]) ++
      switchFile G x n h ++ [CircuitCode.serial]

theorem stage_fast {D : Type} {a : D → Bits} (e : G.Symbol ≃ Fin m)
    (b : (menu G x).Symbol → Bits) {t n h : D → ℕ} {l : D → List (Token G.Symbol)}
    (ht : Fast a unary t) (hn : Fast a unary n) (hh : Fast a unary h)
    (hl : Fast a (file (symbol e)) l) :
    Fast a (file b) (fun d => stage G x (t d) (n d) (h d) (l d)) := by
  let f : (alphabet x).Symbol ≃ Fin (Fintype.card Op) := Fintype.equivFin Op
  have hc := ((controls G x).fast f b).comp ((array_fast x f).comp ht hn)
  have hu := ((candidates G x).fast e b).comp hl
  have hp := Fast₂.append.comp (Fast₂.append.comp hc hu)
    (Fast.const (b := file b) [adjacent])
  exact (serial_fast b).comp hp ((switch_fast G x b).comp hn hh)

end

/-!
## A script for every input preparation bank of the prescribed duration
-/

section

variable (x : Q) (S : Ports) (r : ℕ) [Nonempty (region S r A)]
    {p : A → ℕ} (hp : Numbering (A := A) p)
    {u : Net G J C (grid Q (region S r A))} {l : List (Token G.Symbol)} {c : C → ℕ}

include hp in
theorem stage_script (h : Spells u c (bankOrder (A := A) Q S r p) l) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧
      Spells (board z (region S r A) J u)
        (concatenate (byColumn (S := region S r A) (A := z.pins) (regionOrder S r p) a) c)
        (bankOrder (A := A) Q S r p)
        (stage G x u.ticks (Fintype.card (region S r A)) (Fintype.card S ^ r) l) := by
  intro z
  obtain ⟨_, a, ha, hx⟩ :=
    array_script x u.ticks_pos (region S r A) (hp.region S r)
  have hc := (((controls G x).script hx).index (cell z _ J)).par
    (((candidates G x).script h).index (left z _ J))
  have hs := (switch_script G x S r hp).index (tip z _ J)
  refine ⟨a, ha, ?_⟩
  have he := hc.seq hs
  rw [Net.index] at he
  exact he

def connectFile (t n h : ℕ) (l k d : List (Token G.Symbol)) :=
  (stage G x t n h l ++ (candidates G x).translate k ++ [CircuitCode.serial]) ++
    (candidates G x).translate d ++ [CircuitCode.serial]

include hp in
theorem connect_script {v : Net G J (grid Q (region S r A)) B}
    {d : Net G J B B} {y k f}
    (hu : Spells u c (bankOrder (A := A) Q S r p) l)
    (hv : Spells v (bankOrder (A := A) Q S r p) y k) (hd : Spells d y y f) :
    let z := Selector.memory x u.ticks u.ticks_pos
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧
      Spells (finished z u v d)
        (concatenate (byColumn (S := region S r A) (A := z.pins) (regionOrder S r p) a) c) y
        (connectFile (G := G) x u.ticks (Fintype.card (region S r A)) (Fintype.card S ^ r)
          l k f) := by
  intro z
  obtain ⟨a, ha, h⟩ := stage_script x S r hp hu
  exact ⟨a, ha, (h.seq (((candidates G x).script hv).index (left z _ J))).seq
    (((candidates G x).script hd).index (left z _ J))⟩

end

end

/-!
## The terminal ballot file extracted independently of protected input panels
-/

section

variable (P : Book G S m) (R : Reader G S m)

def tailTape (r n : ℕ) :=
  ((CircuitCode.pass P R R)^[r] ((0, n), [], [])).2.2

theorem tail_fast {m' : ℕ} {D : Type} {a : D → Bits} (e : G.Symbol ≃ Fin m')
    {r n : D → ℕ} (hr : Fast a unary r)
    (hb : Bound (length a) (fun d => 2 ^ r d)) (hn : Fast a unary n) :
    Fast a (file (symbol e)) (fun d => tailTape P R (r d) (n d)) :=
  Fast.snd.comp (Fast.snd.comp (levels_fast P R R e
    (((Fast.const 0).pair hn).pair ((Fast.const []).pair (Fast.const []))) hr hb))

variable [Nonempty S] [Nonempty B]

theorem tail_script {v : Terminal G J B} {y : B → ℕ} {l : List (Token G.Symbol)}
    (hy : Numbering (A := B) y) (hv : tailFile v y l) (r i : ℕ) (u : List (Token G.Symbol)) :
    tailFile (v.compile P R r) (regionOrder S r y)
      ((CircuitCode.pass P R R)^[r] ((i, Fintype.card B), u, l)).2.2 := by
  induction r generalizing J B i u l with
  | zero => exact hv
  | succ r ih =>
    have hh := ih (hy.blocks S) (hv.more P R hy) (i * Fintype.card S)
      (panelFile R i ++ growFile P u ++ [CircuitCode.serial])
    rw [grid_card] at hh
    rw [Function.iterate_succ_apply]
    exact hh

theorem last_script {u : Net G J A B} {y : B → ℕ}
    (hy : Numbering (A := B) y)
    {d : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (hd : (Release.tail P R r u).body = some d) :
    Spells d (regionOrder S r y) (regionOrder S r y) (tailTape P R r (Fintype.card B)) := by
  have hh : tailFile (Terminal.root G (Release.leaf J B)) y [] := rfl
  have hv : tailFile (Release.tail P R r u) (regionOrder S r y)
      (tailTape P R r (Fintype.card B)) := tail_script P R hy hh r 0 []
  rwa [tailFile, hd] at hv

end

/-!
## Contiguous repeated inputs and a numerical source map for every memory pin
-/

section

open Seam

structure Raw (A Y : Ports) (p : A → ℕ) (f : Y → A) (a : Y → ℕ) (k : ℕ) : Prop where
  positive : 0 < k
  width : Fintype.card Y = Fintype.card A * k
  rank : ∀ i, a i / k = p (f i)

def copiesPer (S : Ports) (r t : ℕ) := copies t * Fintype.card S ^ r

theorem raw_pins [Nonempty S] (r : ℕ) (z : Relay x t)
    (hz : Fintype.card z.pins = copies t) (p : A → ℕ)
    {a : z.pins → ℕ} (ha : Numbering (A := z.pins) a) :
    Raw A (side (grid z.pins (region S r A)) (region S r start))
      p (fromPin S A r z)
      (concatenate (byColumn (S := region S r A) (A := z.pins) (regionOrder S r p) a)
        (regionOrder S r (position start))) (copiesPer S r t) := by
  let _ := z.used
  unfold copiesPer
  rw [← hz]
  refine ⟨by positivity, ?_, ?_⟩
  · change Fintype.card ((grid z.pins (region S r A)) ⊕ (region S r start)) = _
    rw [Fintype.card_sum, grid_card, Entrance.region_count, no_pins, Nat.add_zero]
    ring
  rintro (i | i)
  · change (regionOrder S r p i.2 * Fintype.card z.pins + a i.1) / _ =
      p (origin S r i.2)
    rw [← Nat.div_div_eq_div_mul, (split_digit (hj := ha.lt i.1)).1,
      region_rank, (split_digit (hj := slot_lt S r i.2)).1]
  exact ((region_empty S start r ⟨fun i => Empty.elim i⟩).false i).elim

end

/-!
## A polynomial program for the full selected circuit before deployment
-/

section

variable (P : Book G S m) (R : Reader G S m) (x : Q)

def body (r t n b : ℕ) (l k : List (Token G.Symbol)) :=
  connectFile (G := G) x t (n * Fintype.card S ^ r) (Fintype.card S ^ r)
    ((growFile P)^[r] l) ((growFile P)^[r] k) (tailTape P R r b)

variable {D : Type} {a : D → Bits} {j s n' b' : D → ℕ}

theorem body_fast [Nonempty S] (e : G.Symbol ≃ Fin n)
    (b : (Selector.menu G x).Symbol → Bits)
    {l k : D → List (Token G.Symbol)} (hj : Fast a unary j)
    (hb : Bound (length a) (fun d => 2 ^ j d))
    (hs : Fast a unary s) (hn : Fast a unary n') (hv : Fast a unary b')
    (hl : Fast a (file (symbol e)) l) (hk : Fast a (file (symbol e)) k) :
    Fast a (file b) (fun d => body P R x (j d) (s d) (n' d) (b' d) (l d) (k d)) := by
  have hh := power_fast (Fintype.card S) Fintype.card_pos hj hb
  have hp := stage_fast G x e b hs (Fast₂.mul.comp hn hh) hh (internal_fast P e hl hj hb)
  have he := (candidates G x).fast e b
  exact (serial_fast b).comp
    ((serial_fast b).comp hp (he.comp (internal_fast P e hk hj hb)))
    (he.comp (tail_fast P R e hj hb hv))

theorem copies_fast_at [Nonempty S] (hj : Fast a unary j)
    (hb : Bound (length a) (fun d => 2 ^ j d)) (hs : Fast a unary s) :
    Fast a unary (fun d => copiesPer S (j d) (s d)) :=
  Fast₂.mul.comp (copies_fast.comp hs) (power_fast _ Fintype.card_pos hj hb)

end

/-!
## Agreement with the packed compiler and arbitrary decoded terminal body
-/

section

open Seam

variable (P : Book G S m) (R : Reader G S m) (x : Q)
    [Nonempty S] [Nonempty A] [Nonempty B]
    [DecidableEq (sites m r (J ⊕ B))]
    {u : Net G J start (grid Q A)} {v : Net G J (grid Q A) B}
    {d : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    {p : A → ℕ} {y : B → ℕ} {l k : List (Token G.Symbol)}

theorem protected_script (hp : Numbering (A := A) p)
    (hu : Spells u (position start) (entries (A := A) Q p) l)
    (hv : Spells v (entries (A := A) Q p) y k)
    (hd : (Release.tail P R r (u.thenDo v)).body = some d) :
    let z := cold P r u B x
    ∃ a, Raw A (side (grid z.pins (region S r A)) (region S r start))
      p (fromPin S A r z) a (copiesPer S r (bankOut P r u B).ticks) ∧
      Spells (beforeGates P u v x r d) a (regionOrder S r y)
        (body P R x r (bankOut P r u B).ticks (Fintype.card A) (Fintype.card B) l k) := by
  intro z
  let _ := occupied (A := A) (S := S) r
  have ha := internal_file P (hu.index (Sum.inl : J → J ⊕ B)) r
  have hb := internal_file P (hv.index (Sum.inl : J → J ⊕ B)) r
  have hc := last_script P R hv.numbered.2 hd
  have h₁ := ha.wires (.refl _) (Seam.columns Q S r A)
  have h₂ := hb.wires (Seam.columns Q S r A) (.refl _)
  obtain ⟨a, h, hh⟩ := connect_script x S r hp h₁ h₂ hc
  rw [Entrance.region_count] at hh
  have hz : Fintype.card z.pins = copies (bankOut P r u B).ticks :=
    (memory_script x _).1
  exact ⟨_, raw_pins r z hz p h, hh.index _⟩

end

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
