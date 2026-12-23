/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Recursion
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayedNoise

/-!
# Printing the protected circuit

Integer choice of the bit precision and of the depth, growth of the file at each level, and the
program that prints the protected circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Linear bit growth for one grid permutation

The numerical labels use unary, so it is essential to control the
sum of their lengths across all new wires.
-/

def stretchFactor (s : ℕ) := s * (s + 1) + 1

theorem stretchFactor_pos (s : ℕ) : 0 < stretchFactor s := Nat.succ_pos _

theorem digit_size (s i : ℕ) :
    (lists unary (digitRow s i)).length ≤ stretchFactor s * (2 * i + 2) := by
  have hb : ∀ j ∈ digitRow s i, (unary j).length ≤ i * s + s := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    rw [unary_length]
    exact Nat.add_le_add_left (List.mem_range.mp hk).le _
  apply (lists_bound hb).trans
  rw [digit_length, stretchFactor]
  nlinarith

theorem stretch_size (s : ℕ) (l : List ℕ) :
    (lists unary (stretch s l)).length ≤ stretchFactor s * (lists unary l).length := by
  induction l with
  | nil =>
    change 1 ≤ stretchFactor s * 1
    rw [mul_one]
    exact stretchFactor_pos s
  | cons i t ih =>
    rw [stretch, List.flatMap_cons, ← stretch, lists_cons, unary_length, Nat.mul_add]
    exact (append_size _ _ _).trans (Nat.add_le_add (digit_size s i) ih)

def expandedRoute (s : ℕ) (a : Route) : Route := (a.1, stretch s a.2.1, stretch s a.2.2)

theorem route_size (s : ℕ) (r : Route) :
    (routeCode (expandedRoute s r)).length ≤ stretchFactor s * (routeCode r).length := by
  rcases r with ⟨i, p, q⟩
  have hp := stretch_size s p
  have hq := stretch_size s q
  have hh := Nat.le_mul_of_pos_left (2 * i + 1) (stretchFactor_pos s)
  have hc := stretchFactor_pos s
  simp only [routeCode, expandedRoute, both, pair_length, unary_length]
  linarith

/-!
## Linear growth in a single gate substitution
-/

section

variable (a : E → Bits) (b : F → Bits) (c : E → List (Token F)) (s : ℕ)

def limitSize [Fintype E] :=
  max (stretchFactor s + 1) (univ.sup fun g => (file b (c g)).length)

variable [Fintype E]

theorem limitSize_pos : 0 < limitSize b c s :=
  (Nat.succ_pos _).trans_le (le_max_left _ _)

theorem change_size (x : Token E) :
    (file b (change c s x)).length ≤ limitSize b c s * (2 * (tokenCode a x).length + 2) := by
  rcases x with g | ⟨i, p, q⟩
  · have h : (file b (c g)).length ≤ limitSize b c s :=
      le_trans (le_sup (f := fun g => (file b (c g)).length) (mem_univ g))
        (le_max_right _ _)
    exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h : stretchFactor s + 1 ≤ limitSize b c s := le_max_left _ _
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  have hh := route_size s (i, p, q)
  have hp := stretchFactor_pos s
  change (lists (tokenCode b) [.inr (expandedRoute s (i, p, q))]).length ≤ _
  rw [lists_cons, lists_nil]
  simp only [tokenCode, FinitePrecision.BitTime.union, List.length_cons]
  nlinarith

theorem replace_size (l : List (Token E)) :
    (file b (replace c s l)).length ≤ limitSize b c s * (file a l).length := by
  induction l with
  | nil =>
    change 1 ≤ limitSize b c s * 1
    rw [mul_one]
    exact limitSize_pos _ _ _
  | cons x l ih =>
    change _ ≤ limitSize b c s * (lists (tokenCode a) (x :: l)).length
    rw [replace, List.flatMap_cons, ← replace, lists_cons, Nat.mul_add]
    exact (append_size _ _ _).trans (Nat.add_le_add (change_size a b c s x) ih)

end

/-!
## Panel and suffix contributions to the bit cost
-/

section

variable (a : E → Bits)

theorem serial_size (x y : List (Token E)) :
    (file a (x ++ y ++ [serial])).length ≤
      (file a x).length + (file a y).length + (file a [serial]).length :=
  (append_size _ _ _).trans (Nat.add_le_add_right (append_size _ _ _) _)

theorem repeated_size (l : List (Token E)) (n : ℕ) :
    (file a (repeatFile n l)).length ≤
      n * ((file a l).length + (file a [adjacent]).length) + 2 := by
  have h : (file a (List.replicate (n - 1) adjacent)).length ≤
      n * (file a [adjacent]).length + 1 := by
    have he (k : ℕ) : (List.replicate k [adjacent (E := E)]).flatten =
        List.replicate k adjacent := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]
        rfl
    rw [← he]
    exact (concat_size _ _ _).trans (Nat.succ_le_succ
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  refine (append_size (tokenCode a) (List.replicate n l).flatten
    (List.replicate (n - 1) adjacent)).trans ?_
  apply (Nat.add_le_add (concat_size _ _ _) h).trans
  simp only [Nat.mul_add, file]
  omega

variable (P : Book G S m) (R : Reader G S m) (b : G.Symbol → Bits)

def panelCharge := (file b (normalize (encode R.body))).length + (file b [adjacent]).length

theorem panel_size (i : ℕ) :
    (file b (panelFile R i)).length ≤ i * panelCharge R b + 2 :=
  repeated_size _ _ _

def multiplier [Fintype G.Symbol] := limitSize b (recipe P) (Fintype.card S)

variable [Fintype G.Symbol]

theorem grow_size (l : List (Token G.Symbol)) :
    (file b (growFile P l)).length ≤ multiplier P b * (file b l).length :=
  replace_size _ _ _ _ _

theorem end_size (i : ℕ) (l : List (Token G.Symbol)) :
    (file b (endFile P R i l)).length ≤ multiplier P b * (file b l).length +
      (i * panelCharge R b + 2) + (file b [serial]).length := by
  unfold endFile
  split
  · exact (panel_size R b i).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  exact (serial_size _ _ _).trans
    (Nat.add_le_add_right (Nat.add_le_add (grow_size _ _ _) (panel_size _ _ _)) _)

end

/-!
## A constant expansion factor for each complete level
-/

section

def footprint (a : E → Bits) (b : Buffer E) :=
  b.1.1 + b.1.2 + (file a b.2.1).length + (file a b.2.2).length + 1

theorem footprint_bound (a : E → Bits) (b : Buffer E) :
    footprint a b ≤ (memory a b).length ∧ (memory a b).length ≤ 4 * footprint a b := by
  simp only [footprint, memory, both, pair_length, unary_length]
  omega

variable (P : Book G S m) (F R : Reader G S m) (a : G.Symbol → Bits) [Fintype G.Symbol]

def growth := Fintype.card S + multiplier P a + panelCharge F a + panelCharge R a +
  2 * (file a [serial]).length + 5

theorem growth_pos : 0 < growth P F R a := Nat.succ_pos _

theorem pass_growth (b : Buffer G.Symbol) :
    footprint a (pass P F R b) ≤ growth P F R a * footprint a b := by
  rcases b with ⟨⟨i, j⟩, l, t⟩
  have h₁ := (serial_size a (panelFile F i) (growFile P l)).trans
    (Nat.add_le_add_right (Nat.add_le_add (panel_size F a i) (grow_size P a l)) _)
  have h₂ := end_size P R a j t
  simp only [footprint, pass]
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂) 1).trans
  unfold growth
  ring_nf
  omega

theorem iterated_growth (b : Buffer G.Symbol) (i : ℕ) :
    footprint a ((pass P F R)^[i] b) ≤ growth P F R a ^ i * footprint a b := by
  induction i with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ', Nat.mul_assoc]
    exact (pass_growth _ _ _ _ _).trans (Nat.mul_le_mul_left _ ih)

end

/-!
## Polynomial bit time through a logarithmic number of levels

It suffices that two to the chosen depth be polynomial in the
input length. The calculation bounds every intermediate file,
including on prefixes before the last iteration.
-/

section

theorem pow_two_size (i : ℕ) : 2 ^ i.size ≤ 2 * i + 1 := by
  cases h : i.size with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have hh : 2 ^ k ≤ i := Nat.lt_size.mp (by omega)
    rw [pow_succ']
    omega

variable {a : E → Bits} {j : E → ℕ}

theorem size_fast : Fast unary unary Nat.size :=
  Fast.binary_size.comp binary_fast

theorem exp_size_bound (h : Fast a unary j) :
    Bound (FinitePrecision.BitTime.length a) (fun x => 2 ^ (j x).size) :=
  ((Bound.const _ 2).mul h.unary_bound).succ.mono fun _ => pow_two_size _

theorem fixed_exp (b : ℕ) (h : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Bound (FinitePrecision.BitTime.length a) (fun x => b ^ j x) := by
  apply (h.pow b).mono
  intro x
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (show b < 2 ^ b from Nat.lt_two_pow_self).le _

variable (P : Book G S m) (F R : Reader G S m) (e : G.Symbol ≃ Fin n)

theorem levels_fast {u : E → Buffer G.Symbol} (hu : Fast a (memory (symbol e)) u)
    (hj : Fast a unary j) (hp : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Fast a (memory (symbol e)) fun x => (pass P F R)^[j x] (u x) := by
  let := Fintype.ofEquiv (Fin n) e.symm
  let b := growth P F R (symbol e)
  have hr := (Bound.const _ 4).mul ((fixed_exp b hp).mul hu.size)
  refine Fast.iterate (s := fun x i => (pass P F R)^[i] (u x))
    hj hu (pass_fast P F R e) (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) hr ?_
  intro x i hi
  refine (footprint_bound _ _).2.trans (Nat.mul_le_mul_left _ ?_)
  apply (iterated_growth _ _ _ _ _ _).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (growth_pos _ _ _ _) hi)
    (footprint_bound _ _).1

theorem protect_fast {l : E → List (Token G.Symbol)} {i k : E → ℕ}
    (hl : Fast a (file (symbol e)) l) (hi : Fast a unary i) (hk : Fast a unary k)
    (hj : Fast a unary j) (hp : Bound (FinitePrecision.BitTime.length a) fun x => 2 ^ j x) :
    Fast a (file (symbol e)) fun x => protect P F R (j x) (i x) (k x) (l x) :=
  (complete_fast _).comp
    (levels_fast P F R e ((hi.pair hk).pair (hl.pair (Fast.const []))) hj hp)

end

/-!
## Computing the depth and local bit precision in integers

A power of two slightly above the bit budget lets both logarithmic
ceilings in the physical theorem be met without real operations.
-/

section

def targetBits (c k v : ℕ) := 4 * (k + v.size + c + 1)

def exponent (c k v : ℕ) := (targetBits c k v).size

def scale (c k v : ℕ) := 2 ^ exponent c k v

def localPrecision (c k v : ℕ) := 2 * (scale c k v + 1) - 1

def rounds (c k v : ℕ) := exponent c k v + 2

theorem nextPower_fast : Fast unary unary (fun i => 2 ^ i.size) := by
  have hh := exp_size_bound (Fast.identity unary)
  have hd : Fast unary unary (fun i => 2 * i) :=
    Fast₂.mul.comp (Fast.const 2) (Fast.identity _)
  refine Fast.iterate (s := fun _ i => 2 ^ i) size_fast
    (Fast.const 1) hd (fun _ _ _ => (pow_succ' _ _).symm) hh ?_
  intro x i hi
  rw [unary_length]
  exact Nat.pow_le_pow_right (by decide) hi

variable {a : E → Bits} {k v : E → ℕ} (c : ℕ)

theorem target_fast (hk : Fast a unary k) (hv : Fast a unary v) :
    Fast a unary (fun x => targetBits c (k x) (v x)) :=
  Fast₂.mul.comp (Fast.const 4) (Fast.succ.comp
    (Fast₂.add.comp (Fast₂.add.comp hk (size_fast.comp hv)) (Fast.const c)))

theorem local_fast (hk : Fast a unary k) (hv : Fast a unary v) :
    Fast a unary (fun x => localPrecision c (k x) (v x)) :=
  Fast.pred.comp (Fast₂.mul.comp (Fast.const 2)
    (Fast.succ.comp (nextPower_fast.comp (target_fast c hk hv))))

theorem rounds_fast (hk : Fast a unary k) (hv : Fast a unary v) :
    Fast a unary (fun x => rounds c (k x) (v x)) :=
  Fast.succ.comp (Fast.succ.comp (size_fast.comp (target_fast c hk hv)))

theorem rounds_bound (hk : Fast a unary k) (hv : Fast a unary v) :
    Bound (FinitePrecision.BitTime.length a) (fun x => 2 ^ rounds c (k x) (v x)) := by
  apply ((exp_size_bound (target_fast c hk hv)).mul (Bound.const _ 4)).mono
  intro x
  rw [rounds, pow_add]
  exact le_rfl

end

/-!
## One program from an ordered source description to hardware

The only numerical inputs are the requested accuracy in bits and
the two register sizes. The program counts the operations itself
and emits every location, including both panels and padding.
-/

section

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)

def enter (c : ℕ) (p : Request G.Symbol) :=
  let j := localPrecision c p.1.1 (count p.2)
  expandFile (R.impl j) (digitFile a G (normalize p.2))

def shield (c : ℕ) (p : Request G.Symbol) :=
  let r := rounds c p.1.1 (count p.2)
  protect P D L' r (p.1.2.1 * Fintype.card X) (p.1.2.2 * Fintype.card X)
    (enter a R c p)

def printHardware (c : ℕ) (p : Request G.Symbol) :=
  expandFile Z (digitFile g K (shield a R P D L' c p))

variable (e : G.Symbol ≃ Fin n) (c : ℕ)

theorem enter_fast (b : K.Symbol → Bits) :
    Fast (input (symbol e)) (file b) (enter a R c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hl : Fast (input (symbol e)) (file (symbol e)) Prod.snd := Fast.snd
  exact (R.expand_fast e b).comp (local_fast c hk ((count_fast _).comp hl))
    ((digits_fast a G e).comp ((normalize_fast _).comp hl))

theorem shield_fast (f : K.Symbol ≃ Fin r) :
    Fast (input (symbol e)) (file (symbol f)) (shield a R P D L' c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun p => p.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun p => p.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv : Fast (input (symbol e)) unary (fun p => count p.2) := (count_fast _).comp Fast.snd
  exact protect_fast P D L' f (enter_fast a R e c _)
    (Fast₂.mul.comp hx (Fast.const _)) (Fast₂.mul.comp hy (Fast.const _))
    (rounds_fast c hk hv) (rounds_bound c hk hv)

theorem hardware_fast [Finite K.Symbol] (b : W.Symbol → Bits) :
    Fast (input (symbol e)) (file b) (printHardware a g R P D L' Z c) := by
  let := Fintype.ofFinite K.Symbol
  let f := Fintype.equivFin K.Symbol
  exact (expand_fast Z f b).comp ((digits_fast g K f).comp (shield_fast a R P D L' e c f))

end

/-!
## The bit machine uses the actual numbered translation
-/

section

open Entrance

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)

theorem digit_forget (u : Net G J A B) :
    (a.expand u).forget = a.expand u.forget :=
  ((digits a G).index u (fun _ => ())).symm

theorem canonical_erase (u : Net G J A B) :
    (a.expand (canonical u)).forget = (a.expand u).forget := by
  rw [digit_forget, canonical_forget, digit_forget]

theorem canonical_entry (u : Net G J A B) :
    (a.expand (canonical u)).ideal = (a.expand u).ideal := by
  calc
    _ = (a.expand (canonical u)).forget.ideal := (Net.ideal_index _ _).symm
    _ = (a.expand u).forget.ideal := congrArg Net.ideal (canonical_erase a u)
    _ = _ := Net.ideal_index _ _

def translated (c : ℕ) (u : Net G J A B) (k : ℕ) :=
  (R.impl (localPrecision c k u.events.length)).compile (a.expand (canonical u))

theorem enter_file (c : ℕ) (u : Net G J A B) (k : ℕ) :
    Spells (translated a R c u k)
      (blocksOf X (position A)) (blocksOf X (position B)) (enter a R c (query u k)) := by
  have he := ordered_file (canonical u)
  have hh : encode (canonical u) = encode u := by
    rw [← encode_forget, canonical_forget, encode_forget]
  rw [hh] at he
  let V := R.impl (localPrecision c k u.events.length)
  have hv := expand_file V (digit_file a he)
  have hc : enter a R c (query u k) =
      expandFile V (digitFile a G (normalize (encode u))) := by
    change expandFile (R.impl (localPrecision c k (count (encode u))))
      (digitFile a G (normalize (encode u))) = _
    rw [count_encode]
  rw [hc]
  exact hv.index (V.expand (a.expand (canonical u))).enumerate

end

/-!
## A checked scheduled file

The physical locations, their input edges, output terminals and
tick numbers must be exactly those of the schedule that is run.
-/

section

theorem source_timed {u v : Net G J A B} (h : Reorders u v) (ht : v.Timed) :
    u.Timed := by
  induction h with
  | refl => exact ht
  | trans _ _ a b => exact a (b ht)
  | seq _ _ a b => exact ⟨a ht.1, b ht.2⟩
  | par h k a b => exact ⟨a ht.1, b ht.2.1, h.ticks.trans (ht.2.2.trans k.ticks.symm)⟩
  | ports _ _ _ e => exact e ht
  | assoc => exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
  | swap u v w z h k =>
    exact ⟨⟨ht.1.1, ht.2.1⟩, ⟨ht.1.2.1, ht.2.2.1⟩, congrArg₂ Nat.add h k⟩
  | spread => exact ht

def Scheduled (z : Rows G J A B) (x : A → ℕ) (y : B → ℕ) (l : List (Token G.Symbol)) :=
  ∃ u : Net G J A B, Spells u x y l ∧ Reorders u z.net

variable {z : Rows G J A B} {x : A → ℕ} {y : B → ℕ} {l : List (Token G.Symbol)}

theorem Scheduled.graph (h : Scheduled z x y l) (ht : z.net.Timed)
    (hn : z.net.events.Nodup) :
    ∃ u : Net G J A B, Spells u x y l ∧ u.Timed ∧ u.events.Nodup ∧
      CircuitCode.graph u = CircuitCode.graph z.net := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨u, hu, ?_, e.events.nodup_iff.mpr hn, graph_preserved e⟩
  exact source_timed e ht

theorem Scheduled.occurrences (h : Scheduled z x y l) : count l = z.net.events.length := by
  obtain ⟨_, hu, e⟩ := h
  exact hu.occurrences.trans e.events.length_eq

theorem Scheduled.numbered (h : Scheduled z x y l) :
    Numbering (A := A) x ∧ Numbering (A := B) y := by
  obtain ⟨_, hu, _⟩ := h
  exact hu.numbered

end

/-!
## The physical program prints the scheduled hardware graph

Scheduling admits only the certified synchronous regroupings. In
particular each predecessor edge and every tick number is checked.
-/

section

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)

def hardwareOrder (X S Y : Ports) (r : ℕ) (A : Ports) :=
  blocksOf Y (regionOrder S r (blocksOf X (position A)))

theorem hardware_order (X S Y : Ports) (r : ℕ) (A : Ports) :
    Numbering (A := grid (region S r (grid A X)) Y) (hardwareOrder X S Y r A) :=
  (((natural_order A).blocks X).region S r).blocks Y

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X]

def protectedNet (c : ℕ) (u : Net G J A B) (k : ℕ) :=
  Entrance.physical P D L' (rounds c k u.events.length) (translated a R c u k)

theorem shield_file (c : ℕ) (u : Net G J A B) (k : ℕ) :
    Spells (protectedNet a R P D L' c u k)
      (regionOrder S (rounds c k u.events.length) (blocksOf X (position A)))
      (regionOrder S (rounds c k u.events.length) (blocksOf X (position B)))
      (shield a R P D L' c (query u k)) := by
  have he := protect_file P D L' (enter_file a R c u k) (rounds c k u.events.length)
  rw [grid_card, grid_card] at he
  have hc : shield a R P D L' c (query u k) =
      protect P D L' (rounds c k u.events.length)
        (Fintype.card A * Fintype.card X) (Fintype.card B * Fintype.card X)
        (enter a R c (query u k)) := by
    change protect P D L' (rounds c k (count (encode u)))
      (Fintype.card A * Fintype.card X) (Fintype.card B * Fintype.card X)
      (enter a R c (query u k)) = _
    rw [count_encode]
  rw [hc]
  exact he

theorem scheduled_file (c : ℕ) (u : Net G J A B) (k : ℕ)
    (z : Z.Schedule (g.expand (protectedNet a R P D L' c u k)) true) :
    Scheduled z.rows
      (hardwareOrder X S Y (rounds c k u.events.length) A)
      (hardwareOrder X S Y (rounds c k u.events.length) B)
      (printHardware a g R P D L' Z c (query u k)) :=
  ⟨_, expand_file Z (digit_file g (shield_file a R P D L' c u k)), z.orders⟩

end

end

section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

/-!
## Matching the first approximation with an integer clock

The auxiliary tolerance is a real used only in the proof. It is
chosen so that the local logarithm is an integer and the required
power of two lies between two consecutive depth boundaries.
-/

def reserve (c k v : ℕ) := 2 * ((v : ℝ) + 1) * Real.exp (-(scale c k v : ℝ))

theorem scale_lower (c k v : ℕ) :
    4 * ((k : ℝ) + v.size + c + 1) < (scale c k v : ℝ) := by
  have hh : targetBits c k v < scale c k v := Nat.lt_size_self _
  unfold targetBits at hh
  exact_mod_cast hh

theorem reserve_pos (c k v : ℕ) : 0 < reserve c k v := by unfold reserve; positivity

theorem log_width (v : ℕ) : Real.log ((v : ℝ) + 1) ≤ v.size := by
  have h : (v : ℝ) + 1 ≤ 2 ^ v.size := by
    exact_mod_cast (show v + 1 ≤ 2 ^ v.size from Nat.lt_size_self v)
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem reserve_log (c k v : ℕ) :
    Real.log (reserve c k v) =
      Real.log 2 + Real.log ((v : ℝ) + 1) - scale c k v := by
  rw [reserve, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_exp, sub_eq_add_neg]

theorem reserve_le (c k v : ℕ) :
    reserve c k v ≤ FinitePrecision.radius (k + 1) := by
  apply (Real.log_le_log_iff (reserve_pos _ _ _) (FinitePrecision.radius_pos _)).mp
  rw [reserve_log, FinitePrecision.radius, Real.log_inv, Real.log_pow, Nat.cast_add, Nat.cast_one]
  have he : ((k : ℝ) + 1) * Real.log 2 ≤ k + 1 :=
    mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  linarith [log_width v, scale_lower c k v, Real.log_two_lt_d9,
    Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) v.size]

theorem reserve_half (c k v : ℕ) : reserve c k v ≤ 1 / 2 := by
  apply (reserve_le c k v).trans
  rw [FinitePrecision.radius_step]
  exact div_le_div_of_nonneg_right (FinitePrecision.radius_le_one _) (by norm_num)

theorem reserve_one (c k v : ℕ) : min (reserve c k v) 1 = reserve c k v :=
  min_eq_left ((reserve_half _ _ _).trans (by norm_num))

theorem reserve_accuracy (c v : ℕ) (he : 0 < ε) :
    2 * reserve c (Program.request ε) v ≤ ε := by
  have h := reserve_le c (Program.request ε) v
  rw [FinitePrecision.radius_step] at h
  linarith [Program.request_bound he, reserve_pos c (Program.request ε) v]

/-!
## The gate clock and size budget use the exact chosen bit count
-/

theorem reserve_tolerance (c k v : ℕ) :
    Entrance.tolerance v (reserve c k v) = 2 * Real.exp (-(scale c k v : ℝ)) := by
  have h : reserve c k v / ((v : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [reserve_half c k v, Nat.cast_nonneg (α := ℝ) v]
  rw [Entrance.tolerance, sourceTolerance, min_eq_left h, div_eq_iff (by positivity),
    reserve]
  ring

theorem reserve_digits (c k v : ℕ) :
    Entrance.digits v (reserve c k v) = scale c k v + 1 := by
  have he : 2 / (2 * Real.exp (-(scale c k v : ℝ))) = Real.exp (scale c k v) := by
    rw [Real.exp_neg, div_eq_iff (by positivity)]
    field_simp
  rw [Entrance.digits, Program.bits, reserve_tolerance, he, Real.log_exp, Nat.ceil_natCast]

theorem reserve_bits (c k v : ℕ) :
    localBits v (reserve c k v) = localPrecision c k v := by
  have h := bits_eq v (reserve c k v)
  rw [reserve_digits] at h
  unfold localPrecision
  omega

theorem reserve_volume {N : ℕ}
    (h : N ≤ v * Entrance.factor w d v (reserve c k v)) :
    7 * N ≤ v * (Entrance.price w * (scale c k v + 1) ^ d) := by
  have hu := Entrance.scale_bound h
  rw [Entrance.scale, reserve_digits] at hu
  exact hu

def installation (w d : ℕ) := 2 * (2 * Entrance.price w + 16 * d ^ 2)

theorem volume_le (h : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    ((b : ℝ) + 1) / ((v : ℝ) + 1) ≤
      (Entrance.price w : ℝ) * (scale c k v + (1 : ℝ)) ^ d := by
  have hp : 0 < Entrance.price w * (scale c k v + 1) ^ d :=
    Nat.mul_pos (Entrance.price_pos _) (pow_pos (Nat.succ_pos _) _)
  rw [div_le_iff₀ (by positivity), mul_comm _ ((v : ℝ) + 1)]
  rw [add_mul, one_mul]
  exact_mod_cast Nat.add_le_add h (show 1 ≤ _ from hp)

/-!
## Physical charges after choosing the integer exponent
-/

def premium (c : ℕ) : ℝ := 180 * (c + 1 : ℝ)

theorem scale_log (c : ℕ) (hv : 0 < v) (he : 0 < ε) (hk : k ≤ Program.request ε) :
    (scale c k v : ℝ) ≤ premium c * Entrance.logSize v ε := by
  have hp := precision_bound hv he
  rw [bitCount] at hp
  push_cast at hp
  have h₁ : 1 ≤ 20 * Entrance.logSize v ε := by
    linarith [Nat.cast_nonneg (α := ℝ) (Program.request ε), Nat.cast_nonneg (α := ℝ) v.size]
  have hn : (scale c k v : ℝ) ≤
      2 * targetBits c k v + 1 := by
    exact_mod_cast pow_two_size (targetBits c k v)
  unfold targetBits at hn
  push_cast at hn
  unfold premium
  linarith [show (k : ℝ) ≤ Program.request ε by exact_mod_cast hk,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (c : ℝ) by positivity),
    Nat.cast_nonneg (α := ℝ) c]

theorem charge_log (c : ℕ) (hv : 0 < v) (he : 0 < ε) (hk : k ≤ Program.request ε) :
    Entrance.logSize v (reserve c k v) ≤ premium c * Entrance.logSize v ε := by
  apply le_trans _ (scale_log c hv he hk)
  rw [Entrance.logSize, min_eq_left (reserve_half _ _ _),
    Real.log_div (by positivity) (reserve_pos _ _ _).ne', reserve_log]
  linarith [Real.log_le_log (by positivity : 0 < (v : ℝ))
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)), Real.log_two_gt_d9]

def raiseCharge (c : ℕ) (P : Entrance.Polylog) : Entrance.Polylog :=
  ⟨P.factor * premium c ^ P.degree, P.degree,
    mul_pos P.pos (pow_pos (by unfold premium; positivity) _), P.degree_pos⟩

theorem charge_bound (c : ℕ) (P : Entrance.Polylog) (hv : 0 < v)
    (he : 0 < ε) (hk : k ≤ Program.request ε) :
    P.cost v (reserve c k v) ≤ (raiseCharge c P).cost v ε := by
  let e := reserve c k v
  have hp : 0 ≤ Entrance.logSize v e := by
    have h₀ : 1 ≤ (v : ℝ) := by exact_mod_cast hv
    have he' : 0 < e := reserve_pos _ _ _
    rw [Entrance.logSize, min_eq_left (show e ≤ 1 / 2 from reserve_half _ _ _)]
    exact Real.log_nonneg ((le_div_iff₀ he').mpr (by
      have hh : e ≤ 1 / 2 := reserve_half _ _ _
      linarith))
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (charge_log c hv he hk) P.degree) P.pos.le
  rw [mul_pow, ← mul_assoc] at h
  exact h

def adjusted (c : ℕ) (C : Entrance.Budget) : Entrance.Budget :=
  ⟨raiseCharge c C.space, raiseCharge c C.time, raiseCharge c C.size⟩

theorem bill {Q T A B C D : Ports} {G : Alphabet Q} {H : Alphabet T} {I J : Type}
    {u : Net G J A B} {v : Net H I C D} {Y : Entrance.Budget}
    (h : Y.Holds u v n (reserve c k u.events.length)) (he : 0 < ε) (hk : k ≤ Program.request ε) :
    (adjusted c Y).Holds u v n ε :=
  ⟨h.space.trans (mul_le_mul_of_nonneg_left (charge_bound c _ u.events_pos he hk) (by positivity)),
    h.time.trans (mul_le_mul_of_nonneg_left (charge_bound c _ u.events_pos he hk) (by positivity)),
    h.size.trans (mul_le_mul_of_nonneg_left (charge_bound c _ u.events_pos he hk) (by positivity))⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
