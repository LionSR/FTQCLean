/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Rows
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Circuit

/-!
# Printing the memory circuit in polynomial time

Polynomial-time recursion over ternary plans and the files of the relay, of its parallel copies and
of the inclusions between alphabets.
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
## Polynomial stack computation of a bijective ternary predecessor
-/

theorem thirds_fast : Fast unary (both unary unary) fun j => (j / 3, j % 3) := by
  let c (_ : ℕ) (i : ℕ) := (i / 3, i % 3)
  let f (p : ℕ × ℕ) :=
    if decide (p.2 = 2) then (p.1 + 1, 0) else (p.1, p.2 + 1)
  let e := both unary unary
  have hf : Fast e e f := (Fast₂.eq.comp Fast.snd (Fast.const 2)).cond
    ((Fast.succ.comp Fast.fst).pair (Fast.const 0)) (Fast.fst.pair (Fast.succ.comp Fast.snd))
  have he (x i : ℕ) (_ : i < x) : f (c x i) = c x (i + 1) := by
    simp only [c, f, decide_eq_true_eq]
    split <;> apply Prod.ext <;> dsimp only <;> omega
  have hz : Fast unary e fun x => c x 0 := Fast.const (0, 0)
  have hh (x i : ℕ) (hi : i ≤ x) : (e (c x i)).length ≤ 3 * length unary x + 1 := by
    simp only [e, c, both, pair_length, unary_length, length]
    omega
  exact Fast.iterate (s := c) (Fast.identity unary) hz hf he (Bound.affine _ _ _) hh

def prior (n : ℕ) := (n - 1) / 3

def digit (n : ℕ) : Fin 3 := ⟨(n - 1) % 3, by omega⟩

theorem prior_fast : Fast unary unary prior :=
  Fast.fst.comp (thirds_fast.comp Fast.pred)

theorem prior_small (n i : ℕ) : prior^[i] n ≤ n - i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', prior]
    omega

theorem prior_many : Fast₂ unary unary unary fun n i => prior^[i] n := by
  have h : Fast (both unary unary) unary Prod.fst := Fast.fst
  refine Fast.iterate (s := fun p i => prior^[i] p.1) Fast.snd h prior_fast
    (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) h.size ?_
  intro p i _
  simp only [unary_length]
  exact (prior_small p.1 i).trans (Nat.sub_le _ _)

/-!
## Polynomial-time recursion over ternary plans with a file-size invariant
-/

/-- Recompute each previous duration by a bounded counter. The program
is uniform in the duration even when each step expands the circuit. -/
theorem by_prior {D : Type} {a : D → Bits} {z : ℕ → D} {f : ℕ → D → D}
    {v : ℕ → ℕ} (hf : Fast₂ unary a a f) (he : ∀ t, f t (z (prior t)) = z t)
    (hv : Bound (length unary) v) (hs : ∀ t j, j ≤ t → (a (z j)).length ≤ v t) :
    Fast unary a z := by
  let c (t i : ℕ) := z (prior^[t - i] t)
  let g (t : ℕ) (p : ℕ × D) := f (prior^[t - (p.1 + 1)] t) p.2
  have hg : Fast₂ unary (both unary a) a g :=
    hf.comp (prior_many.comp Fast.fst
      (Fast₂.sub.comp Fast.fst (Fast.succ.comp (Fast.fst.comp Fast.snd))))
      (Fast.snd.comp Fast.snd)
  have hz : Fast unary a fun t => c t 0 := by
    apply (Fast.const (z 0)).of_eq
    intro t
    have := prior_small t t
    unfold c
    rw [Nat.sub_zero, show prior^[t] t = 0 by omega]
  have hi (t i : ℕ) (h : i < t) : g t (i, c t i) = c t (i + 1) := by
    simp only [g, c]
    rw [show t - i = t - (i + 1) + 1 by omega, Function.iterate_succ_apply', he]
  have hl (t i : ℕ) (_ : i ≤ t) := hs t _
    ((prior_small t (t - i)).trans (Nat.sub_le _ _))
  apply (Fast.recurse (s := c) (Fast.identity unary) hz hg hi hv hl).of_eq
  intro t
  simp [c]

theorem fixed_digit {D : Type} (a : D → Bits) (u : Fin 3 → D) :
    Fast unary a fun t => u (digit t) := by
  have h : Fast unary unary (fun t => (t - 1) % 3) :=
    Fast.snd.comp (thirds_fast.comp Fast.pred)
  apply ((Fast.isZero.comp h).cond (Fast.const (u 0))
    ((Fast₂.eq.comp h (Fast.const 1)).cond (Fast.const (u 1)) (Fast.const (u 2)))).of_eq
  intro t
  simp only [decide_eq_true_eq]
  split <;> [skip; split] <;> apply congrArg u <;> apply Fin.ext <;>
    simp only [digit] <;> omega

/-!
## A uniform bit bound on intermediate files over every ternary duration
-/

section

variable {D : Type}

/-- Zero duration denotes an empty buffer internal to the printer. The
circuit is used only at positive durations. -/
def unfoldPlan (initial : D) (f : ℕ → D → D) (t : ℕ) : D :=
  if _h : t = 0 then initial else f t (unfoldPlan initial f (prior t))
termination_by t
decreasing_by unfold prior; omega

theorem prior_depth (ht : 0 < t) : (prior t).size < t.size := by
  apply Nat.lt_size.mpr
  have hh : 2 ^ (prior t).size ≤ 2 * prior t + 1 := pow_two_size _
  unfold prior at *
  omega

variable {a : D → Bits} {z : D} {f : ℕ → D → D}

def frameFactor (a : D → Bits) (z : D) (k : ℕ) := (a z).length + 2 * k + 1

theorem frame_size (h : ∀ t y, (a (f t y)).length ≤ k * (a y).length + k)
    (z : D) (t : ℕ) :
    (a (unfoldPlan z f t)).length ≤ frameFactor a z k ^ (t.size + 1) := by
  let c := frameFactor a z k
  have hc : 0 < c := Nat.succ_pos _
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [unfoldPlan]
    split
    · exact le_trans (Nat.le_add_right _ _ |>.trans (Nat.le_succ _))
        (Nat.le_self_pow (by omega) c)
    rename_i ht
    have hi := ih (prior t) (by unfold prior; omega)
    have hh := Nat.pow_le_pow_right hc (prior_depth (Nat.pos_of_ne_zero ht))
    rw [pow_succ']
    apply (h t _).trans
    have he : k ≤ k * c ^ t.size := Nat.le_mul_of_pos_right _ (by positivity)
    have hk : k + k ≤ c := by unfold c frameFactor; omega
    apply (Nat.add_le_add (Nat.mul_le_mul_left k (hi.trans hh)) he).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hk

theorem unfold_fast (z : D) (hf : Fast₂ unary a a f)
    (h : ∀ t y, (a (f t y)).length ≤ k * (a y).length + k) :
    Fast unary a (unfoldPlan z f) := by
  let c := frameFactor a z k
  have hc : 0 < c := Nat.succ_pos _
  have hb := (fixed_exp c (exp_size_bound (Fast.identity unary))).mul (Bound.const _ c)
  apply by_prior (f := fun t y => if decide (t = 0) then z else f t y)
    ((Fast.isZero.comp Fast.fst).cond (Fast.const z) hf) _ hb
  · intro t j hj
    rw [← pow_succ]
    exact (frame_size h z j).trans (Nat.pow_le_pow_right hc
      (Nat.succ_le_succ (Nat.size_le_size hj)))
  intro t
  rw [show unfoldPlan z f t = _ from unfoldPlan.eq_1 z f t]
  simp only [decide_eq_true_eq, dite_eq_ite]

end

/-!
## Printing a recursively grown circuit with a different cap for each digit
-/

section

variable {M : Alphabet Q} (P : Book M S m) (small cap : Fin 3 → List (Token M.Symbol))

/-- One step of the printer: the file `small i` at the start of a plan, and otherwise the file
grown by the book `P`, followed by `cap i`. -/
def growStep (t : ℕ) (l : List (Token M.Symbol)) :=
  if decide (prior t = 0) then small (digit t)
  else growFile P l ++ cap (digit t) ++ [CircuitCode.serial]

variable (e : M.Symbol ≃ Fin n)

theorem growStep_fast :
    Fast₂ unary (file (symbol e)) (file (symbol e)) (growStep P small cap) :=
  (Fast.isZero.comp (prior_fast.comp Fast.fst)).cond
    ((fixed_digit _ small).comp Fast.fst)
    ((serial_fast _).comp ((grow_fast P e).comp Fast.snd)
      ((fixed_digit _ cap).comp Fast.fst))

theorem growTape_fast :
    Fast unary (file (symbol e)) (unfoldPlan [] (growStep P small cap)) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let a := symbol e
  let m := multiplier P a
  let b := univ.sup fun i => (file a (small i)).length
  let c := univ.sup fun i => (file a (cap i)).length
  let s := (file a [CircuitCode.serial]).length
  let k := m + b + c + s
  apply unfold_fast (k := k) _ (growStep_fast P small cap e)
  intro t y
  have hb : (file a (small (digit t))).length ≤ b :=
    le_sup (f := fun i => (file a (small i)).length) (mem_univ _)
  have hc : (file a (cap (digit t))).length ≤ c :=
    le_sup (f := fun i => (file a (cap i)).length) (mem_univ _)
  have hk : m ≤ k := by unfold k; omega
  unfold growStep
  split
  · exact hb.trans ((show b ≤ k by unfold k; omega).trans (Nat.le_add_left _ _))
  apply (serial_size a _ _).trans
  rw [Nat.add_assoc]
  exact Nat.add_le_add ((grow_size P a _).trans (Nat.mul_le_mul_right _ hk))
    ((Nat.add_le_add_right hc s).trans (show c + s ≤ k by unfold k; omega))

end

/-!
## Printing voter caps and every physical occurrence of the relay book
-/

section

variable (x : Q)

def small (k : Fin 3) : List (Token (alphabet x).Symbol) :=
  specify (pad (idle x) k) (natural_order one) (natural_order one)

def cap (k : Fin 3) : List (Token (alphabet x).Symbol) :=
  specify (pad (shrink x) k) ((natural_order one).blocks Cell) (natural_order one)

def tape := unfoldPlan [] (growStep (book x) (small x) (cap x))

theorem tape_fast (e : (alphabet x).Symbol ≃ Fin n) :
    Fast unary (file (symbol e)) (tape x) :=
  growTape_fast _ _ _ e

def pinch (t p : ℕ) := if decide (prior t = 0) then 1 else p * 5

def copies := unfoldPlan 0 pinch

theorem copies_fast : Fast unary unary copies := by
  have hh : Fast₂ unary unary unary pinch :=
    (Fast.isZero.comp (prior_fast.comp Fast.fst)).cond (Fast.const 1)
      (Fast₂.mul.comp Fast.snd (Fast.const 5))
  apply unfold_fast (k := 5) _ hh
  intro t y
  simp only [unary_length, pinch]
  split <;> omega

end

/-!
## Exact agreement of the printed relay with its physical occurrences and pins
-/

theorem plan_positive (p : Plan t) : 0 < t := by
  cases p <;> omega

theorem frame_eq {D : Type} (z : D) (f : ℕ → D → D) (t : ℕ) (i : Fin 3) :
    unfoldPlan z f (t * 3 + (i.val + 1)) =
      f (t * 3 + (i.val + 1)) (unfoldPlan z f t) := by
  rw [unfoldPlan, dite_eq_right (by omega), show prior (t * 3 + (i.val + 1)) = t by
    unfold prior; omega]

theorem relay_script (x : Q) (p : Plan t) :
    Fintype.card (p.relay x).pins = copies t ∧
    ∃ a : (p.relay x).pins → ℕ, Spells (p.relay x).circuit a (position one) (tape x t) := by
  induction p with
  | start i =>
    have hp : prior (i.val + 1) = 0 := by unfold prior; omega
    have hd : digit (i.val + 1) = i := by apply Fin.ext; simp only [digit]; omega
    have hc : copies (i.val + 1) = 1 := by
      rw [copies, show i.val + 1 = 0 * 3 + (i.val + 1) by omega, frame_eq]
      simp only [pinch, Nat.zero_mul, Nat.zero_add, hp, decide_true, ite_true]
    have ht : tape x (i.val + 1) = small x i := by
      rw [tape, show i.val + 1 = 0 * 3 + (i.val + 1) by omega, frame_eq]
      simp only [growStep, Nat.zero_mul, Nat.zero_add, hp, hd, decide_true, ite_true]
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
    simp only [growStep, hp, ht, hd, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨CircuitCode.blocksOf Cell a,
      ((grow_file (book x) ha).index Sum.inl).seq
        ((specified (pad (shrink x) i) ((natural_order one).blocks Cell)
          (natural_order one)).index Sum.inr)⟩

theorem memory_script (x : Q) (ht : 0 < t) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = copies t ∧
    ∃ a : z.pins → ℕ, Spells z.circuit a (position one) (tape x t) :=
  relay_script x (plan_at t ht).some

/-!
## Parallel physical racks are disjoint copies of a rectangular circuit
-/

section

def tilePorts (A : Ports) (f : S → X) (p : grid A S) : X × A := (f p.2, p.1)

variable (u : Net G J A B)

theorem one_column (tag : one → J → I) (f : one → X) :
    Tiling u X {f ()} (Rack.single u tag).net
      (tilePorts A (S := one) (X := X) f) (tilePorts B (S := one) (X := X) f) :=
  (Tiling.leaf (X := X) (u := u) (f ()) (tag ())).wires (loneColumn A) (loneColumn B)

theorem stripe_columns (n : ℕ) (tag : stripe n → J → I)
    (f : stripe n → X) (hf : Function.Injective f) :
    Tiling u X (univ.image f) (Rack.stripes u n tag).net
      (tilePorts A (S := stripe n) (X := X) f)
      (tilePorts B (S := stripe n) (X := X) f) := by
  induction n with
  | zero =>
    have he : univ.image f = {f ()} := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨⟩, rfl⟩
        rfl
      exact fun h => ⟨(), h.symm⟩
    rw [he]
    exact one_column _ _ _
  | succ n ih =>
    let l := fun i : stripe n => f (.inl i)
    let r := fun i : one => f (.inr i)
    have hd : Disjoint (univ.image l) {r ()} := by
      rw [disjoint_singleton_right]
      rintro hj
      obtain ⟨i, _, h⟩ := mem_image.mp hj
      cases hf h
    have he : univ.image f = univ.image l ∪ {r ()} := by
      ext i
      simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨j | ⟨⟩, rfl⟩
        · exact Or.inl ⟨j, rfl⟩
        exact Or.inr rfl
      rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨.inl j, rfl⟩
      exact ⟨.inr (), rfl⟩
    have hp := ih (fun i => tag (.inl i)) l (fun _ _ h => Sum.inl.inj (hf h))
    have hq := one_column u (fun i => tag (.inr i)) (X := X) r
    have hu := (hp.side hq hd).wires (across A (stripe n) one) (across B (stripe n) one)
    have hz (C : Ports) :
        Sum.elim (tilePorts C (S := stripe n) (X := X) l) (tilePorts C (S := one) (X := X) r) ∘
          across C (stripe n) one = tilePorts C (S := stripe (n + 1)) (X := X) f := by
      funext y
      rcases y with ⟨i, j | j⟩ <;> rfl
    rw [he, ← hz, ← hz]
    exact hu

theorem rack_columns [Nonempty S] (tag : S → J → I) :
    Tiling u S univ (Rack.make u (S := S) tag).net Prod.swap Prod.swap := by
  let e := stripeOrder S
  have h := stripe_columns u _ (tag ∘ e.symm) (X := S) e.symm e.symm.injective
  have hu := h.wires (orderColumns A e) (orderColumns B e)
  have he : univ.image e.symm = univ := by
    ext i
    exact iff_of_true (mem_image.mpr ⟨e i, mem_univ _, e.symm_apply_apply i⟩) (mem_univ _)
  have ho (C : Ports) :
      tilePorts C (S := stripe _) (X := S) e.symm ∘ orderColumns C e = Prod.swap := by
    funext y
    exact Prod.ext (e.symm_apply_apply y.2) rfl
  rw [he, ho, ho] at hu
  exact hu

end

/-!
## Producing the entire timed memory bank with explicit pin order
-/

def byColumn (x : S → ℕ) (y : A → ℕ) (i : grid A S) := x i.2 * Fintype.card A + y i.1

theorem column_order {p : S → ℕ} {a : A → ℕ}
    (hp : Numbering (A := S) p) (ha : Numbering (A := A) a) :
    Numbering (A := grid A S) (byColumn (S := S) (A := A) p a) :=
  (hp.product ha).along (C := grid A S) (Equiv.prodComm A S)

theorem spread_file (S : Ports) [Nonempty S] {u : Net G J A B} {a b l}
    (h : Spells u a b l) {p : S → ℕ} (hp : Numbering (A := S) p) :
    Spells (spread u S).net (byColumn (S := S) (A := A) p a)
      (byColumn (S := S) (A := B) p b) (repeatFile (Fintype.card S) l) :=
  h.tiles (rack_columns u (S := S) (fun i => label S J i)) hp
    (column_order hp h.numbered.1) (column_order hp h.numbered.2)

theorem column_one (p : S → ℕ) :
    (byColumn (S := S) (A := one) p (position one)) ∘ (fun i : S => ((), i)) = p := by
  funext i
  have hh : position one () < 1 := (natural_order one).lt ()
  change p i * Fintype.card Unit + position one () = _
  rw [Fintype.card_unit, Nat.mul_one]
  omega

def arrayFile (x : Q) (t n : ℕ) := repeatFile n (tape x t)

theorem array_fast (x : Q) (e : (alphabet x).Symbol ≃ Fin n) :
    Fast₂ unary unary (file (symbol e)) (arrayFile x) :=
  (flexible_repeat _).comp Fast.snd ((tape_fast x e).comp Fast.fst)

theorem array_script (x : Q) (ht : 0 < t) (S : Ports) [Nonempty S]
    {p : S → ℕ} (hp : Numbering (A := S) p) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = copies t ∧
    ∃ a : z.pins → ℕ, Numbering (A := z.pins) a ∧
      Spells (z.net S) (byColumn (S := S) (A := z.pins) p a) p
        (arrayFile x t (Fintype.card S)) := by
  intro z
  obtain ⟨hc, a, ha⟩ := memory_script x ht
  have hr := spread_file S ha hp
  have h := hr.wires (Equiv.refl _) (Launch.readOrder S)
  have he : byColumn (S := S) (A := one) p (position one) ∘ Launch.readOrder S = p :=
    column_one (S := S) p
  rw [he] at h
  exact ⟨hc, a, ha.numbered.1, h⟩

/-!
## Printing an alphabet inclusion without changing port order
-/

structure Inclusion (G H : Alphabet Q) where
  inj : G.Symbol → H.Symbol
  run : {J : Type} → {A B : Ports} → Net G J A B → Net H J A B
  leaf : ∀ {J : Type} (j : J) (g : G.Symbol),
    Spells (run (Net.gate j g)) (position _) (position _) [.inl (inj g)]
  index : ∀ {I J : Type} {A B : Ports} (u : Net G I A B) (a : I → J),
    run (u.index a) = (run u).index a
  seq : ∀ {J : Type} {A B C : Ports} (u : Net G J A B) (v : Net G J B C),
    run (u.thenDo v) = (run u).thenDo (run v)
  par : ∀ {J : Type} {A B C F : Ports} (u : Net G J A B) (v : Net G J C F),
    run (u.both v) = (run u).both (run v)
  wires : ∀ {J : Type} {A B C F : Ports} (u : Net G J A B) (i : C ≃ A) (o : F ≃ B),
    run (u.wires i o) = (run u).wires i o

namespace Inclusion

variable (P : Inclusion G H)

def translate := replace (fun g => [.inl (P.inj g)]) 1

theorem fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast (file (symbol e)) (file b) P.translate :=
  replace_fast (fixed_gate e _ _) _

theorem tile {u : Net G I A B} {v : Net G J C F} {s : Finset X}
    {a : C → X × A} {b : F → X × B} (h : Tiling u X s v a b) :
    Tiling (P.run u) X s (P.run v) a b := by
  induction h with
  | leaf i t => rw [P.index]; exact .leaf _ _
  | side _ _ e h k => rw [P.par]; exact h.side k e
  | wires _ i o h => rw [P.wires]; exact h.wires i o

theorem script {u : Net G J A B} {a b l} (h : Spells u a b l) :
    Spells (P.run u) a b (P.translate l) := by
  unfold translate
  induction h with
  | gate j g => rw [replace_gate]; exact P.leaf j g
  | seq _ _ h k => rw [P.seq, replace_serial]; exact h.seq k
  | par _ _ h k => rw [P.par, replace_adjacent]; exact h.par k
  | wires _ i o h => rw [P.wires]; exact h.wires i o
  | numbers _ i o h =>
    rw [replace_route, stretch_one, stretch_one]
    exact h.numbers i o
  | tiles _ p z i o h =>
    rw [replace_tiles]
    exact h.tiles (P.tile p) z i o

end Inclusion

/-!
## Alphabet inclusions for the source, bank and control lanes
-/

section

open Selector

variable (G : Alphabet Q) (x : Q)

def source : Inclusion G (Launch.symbols G x) where
  inj := Sum.inl
  run := Launch.includeNet x
  leaf j g := Spells.gate (G := Launch.symbols G x) j (Sum.inl g)
  index u a := by
    induction u <;> simp_all only [Net.index, Launch.includeNet]
    rfl
  seq _ _ := rfl
  par _ _ := rfl
  wires _ _ _ := rfl

def controls : Inclusion (alphabet x) (menu G x) where
  inj := (fun g => Sum.inr (some g))
  run := storeOn G
  leaf j g := Spells.gate (G := menu G x) j ((fun g => Sum.inr (some g)) g)
  index u a := by
    induction u <;> simp_all only [Net.index, storeOn]
    rfl
  seq _ _ := rfl
  par _ _ := rfl
  wires _ _ _ := rfl

def candidates : Inclusion G (menu G x) where
  inj := Sum.inl
  run := embed x
  leaf j g := Spells.gate (G := menu G x) j (Sum.inl g)
  index u a := by
    induction u <;> simp_all only [Net.index, embed]
    rfl
  seq _ _ := rfl
  par _ _ := rfl
  wires _ _ _ := rfl

def inputFile (n : ℕ) : List (Token (Launch.symbols G x).Symbol) :=
  repeatFile n [.inl (Sum.inr false)]

def useFile (n : ℕ) (l : List (Token G.Symbol)) :=
  repeatFile (E := (Launch.symbols G x).Symbol) n [.inl (Sum.inr true)] ++
    (source G x).translate l ++ [CircuitCode.serial]

theorem input_fast (b : (Launch.symbols G x).Symbol → Bits) :
    Fast unary (file b) (inputFile G x) :=
  repeat_fast _ _

theorem use_fast (e : G.Symbol ≃ Fin n) (b : (Launch.symbols G x).Symbol → Bits) :
    Fast₂ unary (file (symbol e)) (file b) (useFile G x) :=
  (serial_fast b).comp ((repeat_fast b _).comp Fast.fst)
    (((source G x).fast e b).comp Fast.snd)

end

end Press

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
