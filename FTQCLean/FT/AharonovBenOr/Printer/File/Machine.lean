/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Protection

/-!
# The machine that prints the protected circuit

The depth computed from the size of the source, the dictionary of gates, and the polynomial-time
machine, also for open circuits.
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
## Polynomial-time iteration for the encoded circuit without external panels
-/

section

variable (P : Book G S m) (a : G.Symbol → Bits) (e : G.Symbol ≃ Fin n)

theorem internal_growth [Fintype G.Symbol] (l : List (Token G.Symbol)) (i : ℕ) :
    (file a ((growFile P)^[i] l)).length ≤
      (multiplier P a + 1) ^ i * (file a l).length := by
  induction i with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ', Nat.mul_assoc]
    exact (grow_size P _ _).trans (Nat.mul_le_mul (Nat.le_succ _) ih)

theorem internal_fast {b : E → Bits} {j : E → ℕ} {u : E → List (Token G.Symbol)}
    (hu : Fast b (file (symbol e)) u) (hj : Fast b unary j)
    (hp : Bound (FinitePrecision.BitTime.length b) fun x => 2 ^ j x) :
    Fast b (file (symbol e)) fun x => (growFile P)^[j x] (u x) := by
  let := Fintype.ofEquiv (Fin n) e.symm
  let k := multiplier P (symbol e) + 1
  have hr := (fixed_exp k hp).mul hu.size
  refine Fast.iterate (s := fun x i => (growFile P)^[i] (u x)) hj hu (grow_fast P e)
    (fun _ _ _ => (Function.iterate_succ_apply' ..).symm) hr ?_
  intro x i hi
  exact (internal_growth P _ _ _).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hi))

theorem internal_file {u : Net G J A B} {x y l} (h : Spells u x y l) (r : ℕ) :
    Spells (P.compile r u) (regionOrder S r x) (regionOrder S r y) ((growFile P)^[r] l) := by
  induction r generalizing J A B l with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (grow_file P h)

end

/-!
## A finite dictionary even when the target is uncountable

Only finitely many physical symbols occur in the fixed installation.
Names need to distinguish exactly this subset. The routing code is
independent of the vocabulary.
-/

def OnMenu (S : Set E) (l : List (Token E)) := ∀ g, .inl g ∈ l → g ∈ S

theorem finite_menu [Finite E] (c : E → List (Token F)) :
    ∃ S : Set F, S.Finite ∧ ∀ n l, OnMenu S (replace c n l) := by
  classical
  let := Fintype.ofFinite E
  let t := univ.biUnion (fun g => (c g).toFinset)
  let S := {g : F | (.inl g : Token F) ∈ t}
  have h : S.Finite :=
    t.finite_toSet.preimage (Function.Injective.injOn Sum.inl_injective)
  refine ⟨S, h, fun n l g hg => ?_⟩
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
  rcases i with i | ⟨i, p, q⟩
  · exact mem_biUnion.mpr ⟨i, mem_univ i, List.mem_toFinset.mpr hi⟩
  simp [change] at hi

theorem dictionary {S : Set E} (h : S.Finite) :
    ∃ b : E → Bits, Set.InjOn b S := by
  classical
  let := h.fintype
  let e := Fintype.equivFin S
  refine ⟨fun x => if hx : x ∈ S then unary (e ⟨x, hx⟩).val else [], ?_⟩
  intro x hx y hy he
  simp only [hx, hy, ↓reduceDIte] at he
  exact congrArg Subtype.val (e.injective (Fin.ext (unary_inj he)))

theorem restricted_token {S : Set E} {a : E → Bits} (ha : Set.InjOn a S)
    {x y : Token E} (hx : ∀ i, .inl i = x → i ∈ S) (hy : ∀ i, .inl i = y → i ∈ S)
    (he : tokenCode a x = tokenCode a y) : x = y := by
  have hr : Function.Injective routeCode :=
    both_inj unary_inj (both_inj (lists_inj unary_inj) (lists_inj unary_inj))
  rcases x with i | i <;> rcases y with j | j
  · exact congrArg Sum.inl (ha (hx i rfl) (hy j rfl) (List.cons.inj he).2)
  · simp [tokenCode, FinitePrecision.BitTime.union] at he
  · simp [tokenCode, FinitePrecision.BitTime.union] at he
  exact congrArg Sum.inr (hr (List.cons.inj he).2)

theorem restricted_file {S : Set E} {a : E → Bits} (ha : Set.InjOn a S) :
    Set.InjOn (file a) {l | OnMenu S l} := by
  intro l hl r hr he
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => simp [file, lists] at he
  | cons x l ih =>
    cases r with
    | nil => simp [file, lists] at he
    | cons y r =>
      simp only [file, lists, List.cons.injEq, true_and] at he
      obtain ⟨hx, ht⟩ := pair_eq he
      have hxy := restricted_token ha
        (fun i hi => hl i (List.mem_cons.mpr (Or.inl hi)))
        (fun i hi => hr i (List.mem_cons.mpr (Or.inl hi))) hx
      exact congrArg₂ List.cons hxy (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
        (fun i hi => hr i (List.mem_cons_of_mem _ hi)) ht)

/-!
## The physical Turing machine and the dictionary are fixed before the circuit
-/

section

structure Printer (G : Alphabet Q) (K : Alphabet T) where
  read : G.Symbol → Bits
  write : K.Symbol → Bits
  menu : Set K.Symbol
  program : FinitePrecision.BitTime.Block
  cost : Polynomial ℕ
  request_unique : Function.Injective (input read)
  finite : menu.Finite
  unique : Set.InjOn (file write) {l | OnMenu menu l}

def Printer.Halts (M : Printer G K) (p : Request G.Symbol) (l : List (Token K.Symbol)) :=
  OnMenu M.menu l ∧
    Nonempty (TM2OutputsInTime M.program.bundle (input M.read p)
      (some (file M.write l)) (M.cost.eval (input M.read p).length))

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d)
    (P : Book K S m) (D L' : Reader K S m)
    (Z : Implementation (g.gates K) W t)

theorem hardware_machine [Finite G.Symbol] [Finite K.Symbol] (c : ℕ) :
    ∃ M : Printer G W,
      ∀ p, M.Halts p (printHardware a g R P D L' Z c p) := by
  let := Fintype.ofFinite G.Symbol
  let e := Fintype.equivFin G.Symbol
  let : Finite (g.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨S', hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have h := hardware_fast a g R P D L' Z e c b
  obtain ⟨M, q, hq⟩ := h.budget (Bound.same _)
  exact ⟨⟨symbol e, b, S', M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun p => ⟨hv 1 _, hq p⟩⟩

theorem Printer.Halts.canonical {M : Printer G K} {p : Request G.Symbol}
    {l l' : List (Token K.Symbol)} (h : M.Halts p l) (h' : M.Halts p l') : l = l' := by
  obtain ⟨hl, ⟨a⟩⟩ := h
  obtain ⟨hr, ⟨b⟩⟩ := h'
  have he := terminal_unique (y := haltList M.program.bundle (file M.write l))
    (z := haltList M.program.bundle (file M.write l')) a.toEvalsTo b.toEvalsTo rfl rfl
  exact M.unique hl hr (congrArg (fun c : M.program.bundle.Cfg => c.stk Lane.main) he)

end

section

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d) (P : Book K S m)
    (Z : Implementation (g.gates K) W t)

/-!
## A polynomial-time finite-stack machine for the open channel
-/

def openBody (c : ℕ) (p : Request G.Symbol) :=
  (growFile P)^[rounds c p.1.1 (count p.2)] (enter a R c p)

def openFile (c : ℕ) (p : Request G.Symbol) :=
  expandFile Z (digitFile g K (openBody a R P c p))

theorem openBody_fast (e : G.Symbol ≃ Fin n) (c : ℕ) (f : K.Symbol ≃ Fin r) :
    Fast (input (symbol e)) (file (symbol f)) (openBody a R P c) := by
  have hk : Fast (input (symbol e)) unary (fun p => p.1.1) := Fast.fst.comp Fast.fst
  have hv : Fast (input (symbol e)) unary (fun p => count p.2) := (count_fast _).comp Fast.snd
  exact internal_fast P f (enter_fast a R e c _) (rounds_fast c hk hv) (rounds_bound c hk hv)

theorem openFile_fast [Finite K.Symbol] (e : G.Symbol ≃ Fin n) (c : ℕ) (b : W.Symbol → Bits) :
    Fast (input (symbol e)) (file b) (openFile a g R P Z c) := by
  let := Fintype.ofFinite K.Symbol
  let f := Fintype.equivFin K.Symbol
  exact (expand_fast Z f b).comp ((digits_fast g K f).comp (openBody_fast a R P e c f))

theorem open_machine [Finite G.Symbol] [Finite K.Symbol] (c : ℕ) :
    ∃ M : Printer G W, ∀ p, M.Halts p (openFile a g R P Z c p) := by
  let := Fintype.ofFinite G.Symbol
  let e := Fintype.equivFin G.Symbol
  let : Finite (g.gates K).Symbol := inferInstanceAs (Finite K.Symbol)
  obtain ⟨S', hs, hv⟩ := finite_menu (bodyFile Z)
  obtain ⟨b, hb⟩ := dictionary hs
  have h := openFile_fast a g R P Z e c b
  obtain ⟨M, q, hq⟩ := h.budget (Bound.same _)
  exact ⟨⟨symbol e, b, S', M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun p => ⟨hv 1 _, hq p⟩⟩

/-!
## Printed operations remain the same through packing and the two schedules
-/

theorem open_body (c : ℕ) (u : Net G J A B) (k : ℕ) :
    let r := rounds c k u.events.length
    Spells (g.expand (P.compile r (translated a R c u k)))
      (hardwareOrder X S Y r A) (hardwareOrder X S Y r B)
      (digitFile g K (openBody a R P c (query u k))) := by
  intro r
  have he := internal_file P (enter_file a R c u k) r
  have hx : openBody a R P c (query u k) =
      (growFile P)^[r] (enter a R c (query u k)) := by
    change (growFile P)^[rounds c k (count (encode u))] (enter a R c (query u k)) = _
    rw [count_encode]
  rw [hx]
  exact digit_file g he

end

/-!
## What a machine fabrication certificate guarantees on its unique output file
-/

section

def Printer.Fabricates (M : Printer G K) (u : Net G J A B) (k : ℕ)
    (z : Rows K I C D) (x : C → ℕ) (y : D → ℕ) :=
  ∃ l, M.Halts (query u k) l ∧ Scheduled z x y l

variable {M : Printer G K} {u : Net G J A B} {k : ℕ} {z : Rows K I C D}
    {x : C → ℕ} {y : D → ℕ} {l : List (Token K.Symbol)}

theorem Printer.Fabricates.output (h : M.Fabricates u k z x y) (ht : z.net.Timed)
    (hn : z.net.events.Nodup) (hl : M.Halts (query u k) l) :
    count l = z.net.events.length ∧
      ∃ v : Net K I C D, Spells v x y l ∧ v.Timed ∧ v.events.Nodup ∧
        CircuitCode.graph v = CircuitCode.graph z.net := by
  obtain ⟨_, hl', hs⟩ := h
  rw [hl.canonical hl']
  exact ⟨hs.occurrences, hs.graph ht hn⟩

end

end

section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

/-!
## The logarithmic cost of the first translation fits the depth margin
-/

theorem log_sqrt (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs := Real.sqrt_pos.mpr hx
  have he := congrArg Real.log (Real.sq_sqrt hx.le)
  rw [Real.log_pow, Nat.cast_ofNat] at he
  linarith [Real.log_le_sub_one_of_pos hs]

theorem log_overhead {p n d : ℝ} (hp : 1 ≤ p) (hd : 0 ≤ d)
    (hn : 4 * (2 * (2 * p + 16 * d ^ 2) + 1) < n) :
    Real.log 2 + Real.log p + d * Real.log (n + 1) ≤ n / 4 := by
  have h : 1 ≤ n := by nlinarith [sq_nonneg d]
  have he := mul_le_mul_of_nonneg_left (log_sqrt (n + 1) (by linarith)) hd
  have hr : 2 * d * Real.sqrt (n + 1) ≤ (n + 1) / 16 + 16 * d ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (n + 1) - 16 * d), Real.sq_sqrt
      (show 0 ≤ n + 1 by linarith)]
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by linarith : 0 < p)]

theorem translation_log (hc : c = installation w d)
    (hb : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    Real.log 2 + Real.log ((b : ℝ) + 1) - Real.log ((v : ℝ) + 1) ≤
      (scale c k v : ℝ) / 4 := by
  have hp : (1 : ℝ) ≤ Entrance.price w := by exact_mod_cast Entrance.price_pos w
  have hc' : (c : ℝ) = 2 * (2 * Entrance.price w + 16 * (d : ℝ) ^ 2) := by
    rw [hc, installation]
    push_cast
    rfl
  have hh := log_overhead hp (Nat.cast_nonneg d)
    (show 4 * (2 * (2 * (Entrance.price w : ℝ) + 16 * (d : ℝ) ^ 2) + 1) <
      scale c k v by
      rw [← hc']
      linarith [scale_lower c k v, Nat.cast_nonneg (α := ℝ) k,
        Nat.cast_nonneg (α := ℝ) v.size])
  have he := Real.log_le_log (by positivity) (volume_le hb)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow] at he
  linarith

/-!
## Both endpoints of the dyadic depth interval
-/

theorem target_formula (b c k v : ℕ) :
    Real.log (reserve c k v / 2 / 2 / ((b : ℝ) + 1)) / Real.log (1 / 2) =
      ((scale c k v : ℝ) + (Real.log 2 + Real.log ((b : ℝ) + 1) -
        Real.log ((v : ℝ) + 1))) / Real.log 2 := by
  have hp := reserve_pos c k v
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by norm_num),
    Real.log_div hp.ne' (by norm_num), reserve_log, Real.log_div (by norm_num) (by norm_num),
    Real.log_one, zero_sub, div_neg]
  ring

theorem target_window (hc : c = installation w d)
    (hb : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    (scale c k v : ℝ) < logTarget b (reserve c k v / 2 / 2) ∧
    logTarget b (reserve c k v / 2 / 2) ≤ 2 * scale c k v := by
  rw [logTarget, target_formula]
  have hn : 4 ≤ (scale c k v : ℝ) := by
    linarith [scale_lower c k v, Nat.cast_nonneg (α := ℝ) k,
      Nat.cast_nonneg (α := ℝ) v.size, Nat.cast_nonneg (α := ℝ) c]
  have ht : (5 : ℝ) / 8 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hp : 0 < Real.log 2 := by linarith
  constructor
  · apply lt_max_of_lt_right
    rw [lt_div_iff₀ hp]
    have hv : 0 ≤ Real.log ((b : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have hl := mul_lt_mul_of_pos_left hu (by linarith : 0 < (scale c k v : ℝ))
    linarith [scale_lower c k v, Nat.cast_nonneg (α := ℝ) k,
      Nat.cast_nonneg (α := ℝ) c, log_width v]
  refine max_le (by linarith) ?_
  rw [div_le_iff₀ hp]
  have hl := mul_lt_mul_of_pos_left ht (by linarith : 0 < (scale c k v : ℝ))
  linarith [translation_log hc hb]

/-!
## Agreement with the depth of the checked threshold theorem
-/

section

theorem level_exact {x : ℝ} (hl : 2 ^ n < x) (hu : x ≤ 2 * 2 ^ n) :
    targetLevel 1 x = n + 2 := by
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₁ := Real.log_lt_log (by positivity) hl
  have h₂ := Real.log_le_log ((by positivity : 0 < (2 : ℝ) ^ n).trans hl) hu
  rw [Real.log_pow] at h₁
  rw [← pow_succ', Real.log_pow] at h₂
  have he : ⌈Real.logb 2 x⌉₊ = n + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), show n.succ - 1 = n from rfl,
      Real.logb, lt_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨h₁, h₂⟩
  rw [targetLevel, Nat.cast_one, one_add_one_eq_two, he]

theorem depth_exact (hc : c = installation w d)
    (hb : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    rounds c k v = depth 1 b (reserve c k v / 2 / 2) := by
  obtain ⟨hl, hu⟩ := target_window hc hb
  rw [scale, Nat.cast_pow, Nat.cast_ofNat] at hl hu
  exact (level_exact hl hu).symm

variable {Q A B : Ports} {G H : Alphabet Q} {J : Type}

theorem translated_depth {X : Type} [Fintype X]
    {u : Net G J A B} {z : Net H X A B} (hs : Entrance.Small H)
    (h : Entrance.Translation u z w d (reserve (installation w d) k u.events.length)) :
    rounds (installation w d) k u.events.length =
      depth 1 (Entrance.volume z)
        (reserve (installation w d) k u.events.length / 2 / 2) :=
  depth_exact rfl ((Entrance.volume_bound hs z).trans (reserve_volume h.size))

end

end

section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## The printed front has the exact period and accuracy needed by level reduction
-/

section

variable (a : Adapter Q (words X T)) (R : Bank (a.gates G) K w d)

open Entrance

theorem front_estimate (c : ℕ) (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    Translation (a.expand u) (translated a R c u k)
      (work w d) d (reserve c k u.events.length) := by
  let i := localPrecision c k u.events.length
  let y := a.expand (canonical u)
  have hn : y.events.Nodup := by
    rw [show y = a.expand (canonical u) from rfl, a.events]
    exact (canonical_numbered u).once
  have hy : y.Timed := (a.timed _).mpr ((canonical_timed _).mpr ht)
  have h₁ : y.events.length = u.events.length :=
    (congrArg List.length (a.events _)).trans (canonical_length u)
  have h₂ : y.ticks = (a.expand u).ticks :=
    (a.ticks _).trans ((canonical_ticks _).trans (a.ticks _).symm)
  have h₃ : y.space = (a.expand u).space := by
    rw [show y = a.expand (canonical u) from rfl, a.space, canonical_space, a.space]
  have he : i = localBits u.events.length (reserve c k u.events.length) :=
    (reserve_bits _ _ _).symm
  have hf := R.fits i
  obtain ⟨hv, ht', ht₁, hs, hc⟩ := hf.compile y hn hy
  refine ⟨hv, ht', ?_, ?_, ?_, ?_⟩
  · rw [a.events, ← local_clock, ← he, ← h₂]
    exact ht₁
  · rw [h₁] at hc
    rw [a.events]
    apply hc.trans
    apply Nat.mul_le_mul_left
    rw [he]
    exact local_size _ _ _ _
  · rw [h₃] at hs
    exact hs.trans (Nat.mul_le_mul_left _ (work_le _ _))
  have h := hf.translate (R.close i) (FinitePrecision.radius_pos _).le y
  have hu : y.ideal = (a.expand u).ideal := canonical_entry _ _
  rw [hu, h₁, ← Net.packed_ideal ((R.impl i).expand y)] at h
  apply h.mono
  rw [he]
  exact local_error _ (reserve_pos _ _ _)

theorem front_depth (hs : Small K) (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    let c := installation (work w d) d
    rounds c k u.events.length =
      PhysicalClock.depth 1 (volume (translated a R c u k))
        (reserve c k u.events.length / 2 / 2) := by
  let c := installation (work w d) d
  have hu := front_estimate a R c u ht k
  have hv := hu.size
  rw [a.events] at hv
  exact depth_exact rfl ((volume_bound hs _).trans (reserve_volume hv))

end

/-!
## The rounded programming depth is exact for an open net
-/

section

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d) (P : Book K S m)
    (Z : Implementation (g.gates K) W t)

open PhysicalClock

theorem internal_depth (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    let c := installation (work w d) d
    rounds c k u.events.length =
      depth 1 (translated a R c u k).events.length (reserve c k u.events.length / 2 / 2) := by
  let c := installation (work w d) d
  have hh := (front_estimate a R c u ht k).size
  rw [a.events] at hh
  exact depth_exact rfl ((Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans
    (reserve_volume hh))

end

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
