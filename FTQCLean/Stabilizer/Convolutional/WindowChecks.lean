/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Convolutional.LinkedWindows
import FTQCLean.Stabilizer.Expander.SmallSetFlip

/-!
# Sparse phase generators for linked windows

A phase move on one wire may violate a link check. If the windows
of incident checks are disjoint, at most one such check sees the move.
Equal moves on two wires cancel. Four moves around a square of the
register cancel as well. To see that these suffice, integrate the
corresponding finite differences. The periods around each coordinate
cycle already vanish because the data along that coordinate come from
a function on the whole cycle.
-/

open Finset Matrix

namespace WindowCode.Linked

variable {b M n : ℕ}

section Differences

def delta (d : Fin M) (f : State b M → F2) (s : State b M) := f s + f (step d s)

theorem delta_add (d : Fin M) (f g : State b M → F2) :
    delta d (f + g) = delta d f + delta d g :=
  funext fun _ => add_add_add_comm _ _ _ _

theorem delta_comm (d e : Fin M) (f : State b M → F2) :
    delta d (delta e f) = delta e (delta d f) := by
  funext s
  have he : step e (step d s) = step d (step e s) := add_right_comm _ _ _
  simp only [delta, he]
  exact add_add_add_comm _ _ _ _

theorem step_clear {d e : Fin M} (h : d ≠ e) (s : State b M) :
    step e (clear d s) = clear d (step e s) := by
  funext i
  by_cases hi : i = d
  · subst i; simp [step, clear, h]
  · simp [step, clear, hi]

/-- Integrate a field made of separate coordinate differences.
Commutation on each square is sufficient even on a torus: the input
`F d` itself supplies a primitive around the `d` cycle. -/
theorem integrate [NeZero b] (F : Fin M → State b M → F2)
    (h : ∀ d e, delta e (delta d (F d)) = delta d (delta e (F e))) :
    ∃ f : State b M → F2, ∀ d, delta d f = delta d (F d) := by
  suffices ∀ T : Finset (Fin M), ∃ f : State b M → F2, ∀ d ∈ T, delta d f = delta d (F d) by
    obtain ⟨f, hf⟩ := this univ
    exact ⟨f, fun d => hf d (mem_univ _)⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert d T hd ih =>
    obtain ⟨f, hf⟩ := ih
    let g := F d + f
    refine ⟨F d + g ∘ clear d, fun e he => ?_⟩
    rw [delta_add]
    rcases mem_insert.mp he with rfl | he
    · have hz : delta e (g ∘ clear e) = 0 := by
        funext s; simp [delta, F2.add_self]
      rw [hz, add_zero]
    have hne : d ≠ e := by rintro rfl; exact hd he
    have hz : delta d (delta e g) = 0 := by
      rw [show g = _ from rfl, delta_add, hf e he, delta_add, delta_comm d e (F d),
        h, F2.vec_add_self]
    have hc (s : State b M) : delta e g s = delta e g (step d s) := by
      have hh : delta e g s + delta e g (step d s) = 0 := congrFun hz s
      rwa [add_eq_zero_iff_eq_neg, F2.neg_eq] at hh
    have hu : delta e (g ∘ clear d) = delta e g := by
      funext s
      convert invariant (delta e g) d hc s using 1
      simp only [delta, Function.comp_apply, step_clear hne]
    rw [hu, show g = _ from rfl, delta_add, ← add_assoc, F2.vec_add_self, zero_add, hf e he]

end Differences

variable {V X : Type*} {A : Matrix X V F2} {t : X → Fin n}

/-- A move at absolute position `z` is visible at this layer. -/
def sees (i : Fin n) (z : Fin (n + M)) : Prop := i.val ≤ z.val ∧ z.val < i.val + M

/-- A single move on a wire is tested by the indicated outer bit check. -/
def hits (A : Matrix X V F2) (t : X → Fin n) (v : V) (z : Fin (n + M)) (x : X) : Prop :=
  A x v ≠ 0 ∧ sees (t x) z

/-- Windows of checks incident to the same wire are disjoint. -/
def Separated (M : ℕ) (A : Matrix X V F2) (t : X → Fin n) : Prop :=
  ∀ (v : V) (z : Fin (n + M)) (x y : X), hits A t v z x → hits A t v z y → x = y

variable [NeZero M]

theorem digit_inj {i : Fin n} {z w : Fin (n + M)}
    (hz : sees i z) (hw : sees i w) (he : digit M z.val = digit M w.val) : z = w := by
  obtain ⟨ha, hb⟩ := hz
  obtain ⟨hc, hd⟩ := hw
  have hh : i.val + (z.val - i.val) ≡ i.val + (w.val - i.val) [MOD M] := by
    rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hc]
    exact congrArg Fin.val he
  have := (hh.add_left_cancel' i.val).eq_of_lt_of_lt (by omega) (by omega)
  exact Fin.ext (by omega)

theorem exists_positions (i : Fin n) :
    ∃ p : Fin M → Fin (n + M), ∀ d, sees i (p d) ∧ digit M (p d).val = d := by
  let p (d : Fin M) : Fin (n + M) := ⟨i.val + d.val, by omega⟩
  have hs (d) : sees i (p d) := by unfold sees p; simp
  have hin : Function.Injective (fun d => digit M (p d).val) := by
    intro d e h
    have he : p d = p e := digit_inj (hs _) (hs _) h
    simpa [p, Fin.ext_iff] using he
  choose a ha using (Finite.surjective_of_injective hin)
  exact ⟨fun d => p (a d), fun d => ⟨hs _, ha _⟩⟩

/-- The face values recording the finite difference at each possible move. -/
abbrev Moves (V : Type*) (b M n : ℕ) := V × Face b M n

/-- The free moves, pair moves and squares all give zero. -/
structure Compatible (A : Matrix X V F2) (t : X → Fin n) (g : Moves V b M n → F2) : Prop where
  free : ∀ v z, (∀ x, ¬ hits A t v z x) → ∀ s, g (v, z, s) = 0
  same : ∀ v w z x, hits A t v z x → hits A t w z x → ∀ s, g (v, z, s) = g (w, z, s)
  square : ∀ v z w x, hits A t v z x → hits A t v w x →
    delta (digit M w.val) (fun s => g (v, z, s)) =
      delta (digit M z.val) (fun s => g (v, w, s))

/-- A primitive in each linked check, with no field on free moves. -/
def Potential (A : Matrix X V F2) (t : X → Fin n)
    (g : Moves V b M n → F2) (f : X → State b M → F2) : Prop :=
  (∀ v z, (∀ x, ¬ hits A t v z x) → ∀ s, g (v, z, s) = 0) ∧
    ∀ v z x, hits A t v z x → (fun s => g (v, z, s)) = delta (digit M z.val) (f x)

theorem Potential.compatible {g : Moves V b M n → F2} {f : X → State b M → F2}
    (h : Potential A t g f) : Compatible A t g := by
  refine ⟨h.1, fun v w z x hv hw => congrFun ((h.2 v z x hv).trans (h.2 w z x hw).symm),
    fun v z w x hz hw => ?_⟩
  rw [h.2 v z x hz, h.2 v w x hw, delta_comm]

variable [NeZero b]

/-- Integrate at each active check. We need only that the individual
coordinate fields already are differences, which holds for all
physical bit operators. -/
theorem Compatible.potential {g : Moves V b M n → F2} (h : Compatible A t g)
    (hg : ∀ v z, ∃ u : State b M → F2, (fun s => g (v, z, s)) = delta (digit M z.val) u) :
    ∃ f, Potential A t g f := by
  have hc (x : X) : ∃ u : State b M → F2,
      ∀ v z, hits A t v z x → (fun s => g (v, z, s)) = delta (digit M z.val) u := by
    by_cases hy : ∃ v, A x v ≠ 0
    · obtain ⟨w, hw⟩ := hy
      obtain ⟨p, hp⟩ := exists_positions (M := M) (t x)
      choose F hF using fun d => hg w (p d)
      have he (d) : (fun s => g (w, p d, s)) = delta d (F d) := by
        rw [hF d, (hp d).2]
      have hh (d) : hits A t w (p d) x := ⟨hw, (hp d).1⟩
      obtain ⟨u, hu⟩ := integrate F (fun d e => by
        have hq := h.square w _ _ x (hh d) (hh e)
        rwa [he d, he e, (hp d).2, (hp e).2] at hq)
      refine ⟨u, fun v z hz => ?_⟩
      have hj : p (digit M z.val) = z := digit_inj (hp _).1 hz.2 (hp _).2
      rw [hu, ← he, hj]
      exact funext (h.same v w z x hz ⟨hw, hz.2⟩)
    · exact ⟨0, fun v z hz => (hy ⟨v, hz.1⟩).elim⟩
  choose f hf using hc
  exact ⟨f, h.free, fun v z x => hf x v z⟩

omit [NeZero b] in
theorem Potential.unique {g g' : Moves V b M n → F2} {f : X → State b M → F2}
    (h : Potential A t g f) (h' : Potential A t g' f) : g = g' := by
  funext ⟨v, z, s⟩
  by_cases hx : ∃ x, hits A t v z x
  · obtain ⟨x, hx⟩ := hx
    exact congrFun ((h.2 v z x hx).trans (h'.2 v z x hx).symm) s
  push Not at hx
  rw [h.1 v z hx, h'.1 v z hx]

section Derivatives

variable [Fintype V] [DecidableEq V] [Fintype X]

/-- The sum of the bit values at a register state across layers seeing `z`. -/
def slice (e : Wire V b M n → F2) (v : V) (z : Fin (n + M)) (s : State b M) : F2 :=
  ∑ i : Fin n, if i.val ≤ z.val ∧ z.val < i.val + M then e (v, i, s) else 0

theorem deriv (e : Wire V b M n → F2) (v : V) (z : Fin (n + M)) :
    (fun s => (copies V (phase b M n) *ᵥ e) (v, z, s)) =
      delta (digit M z.val) (slice e v z) := by
  funext s
  rw [copies_eval, phase_eval, delta, slice, slice, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

omit [Fintype V] [DecidableEq V] [NeZero M] in
theorem slice_link (f : X → State b M → F2) (v : V) (z : Fin (n + M)) (s : State b M) :
    slice (Function.uncurry f ᵥ* link b M A t) v z s =
      ∑ x, if (t x).val ≤ z.val ∧ z.val < (t x).val + M then f x s * A x v else 0 := by
  have he (i : Fin n) : (Function.uncurry f ᵥ* link b M A t) (v, i, s) =
      ∑ x, if i = t x then f x s * A x v else 0 := by
    rw [vecMul, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    by_cases hi : i = t x <;> simp [link, hi, mul_ite]
  have ha (i : Fin n) (p : Prop) [Decidable p] :
      (if p then (Function.uncurry f ᵥ* link b M A t) (v, i, s) else 0) =
        ∑ x, if p then (if i = t x then f x s * A x v else 0) else 0 := by
    rw [he, sum_ite_irrel, sum_const_zero]
  simp_rw [slice, ha]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (t x)]
  · simp
  · intro i _ h; simp [h]
  · simp

theorem deriv_link (hs : Separated M A t) (f : X → State b M → F2) :
    Potential A t (copies V (phase b M n) *ᵥ (Function.uncurry f ᵥ* link b M A t)) f := by
  let e := Function.uncurry f ᵥ* link b M A t
  constructor
  · intro v z h s
    have hz : slice e v z = 0 := by
      funext u
      rw [show e = _ from rfl, slice_link]
      refine sum_eq_zero fun x _ => ?_
      split
      · rename_i hi
        have ha : A x v = 0 := by_contra fun hw => h x ⟨hw, hi⟩
        rw [ha, mul_zero]
      · rfl
    have hd := deriv e v z
    rw [hz] at hd
    exact (congrFun hd s).trans (zero_add 0)
  · intro v z x hx
    rw [deriv]
    congr 1
    funext u
    rw [slice_link, sum_eq_single x]
    · have ht : (t x).val ≤ z.val ∧ z.val < (t x).val + M := hx.2
      rw [ite_eq_left ht, F2.eq_one_of_ne_zero hx.1, mul_one]
    · intro y _ hy
      split
      · rename_i hi
        have ha : A y v = 0 := by_contra fun hw => hy (hs v z y x ⟨hw, hi⟩ hx)
        rw [ha, mul_zero]
      · rfl
    · simp

theorem compatible_iff (hs : Separated M A t) (e : Wire V b M n → F2) :
    Compatible A t (copies V (phase b M n) *ᵥ e) ↔
      ∃ f, copies V (phase b M n) *ᵥ e = copies V (phase b M n) *ᵥ (f ᵥ* link b M A t) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.potential fun v z => ⟨_, deriv e v z⟩
    exact ⟨_, hf.unique (deriv_link hs f)⟩
  · rintro ⟨f, hf⟩
    rw [hf]
    exact (deriv_link hs (Function.curry f)).compatible

end Derivatives

/-! ## Matrices of the three tests -/

section Tests

open Classical in
/-- Select a coordinate on active rows and output zero otherwise. -/
noncomputable def pick {I J : Type*} [DecidableEq J] (P : I → Prop) (f : I → J) :
    Matrix I J F2 :=
  Matrix.of fun i => if P i then Pi.single (f i) 1 else 0

open Classical in
theorem pick_eval {I J : Type*} [DecidableEq J] [Fintype J] (P : I → Prop) (f : I → J)
    (g : J → F2) (i : I) : (pick P f *ᵥ g) i = if P i then g (f i) else 0 := by
  change (if P i then Pi.single (f i) 1 else (0 : J → F2)) ⬝ᵥ g = _
  by_cases h : P i <;> simp [h, single_dotProduct]

variable [DecidableEq V]

noncomputable def freeTest (b M : ℕ) [NeZero b] (A : Matrix X V F2) (t : X → Fin n) :
    Matrix (Moves V b M n) (Moves V b M n) F2 :=
  pick (fun a => ∀ x, ¬ hits A t a.1 a.2.1 x) id

def Pair (A : Matrix X V F2) (t : X → Fin n) (a : Moves V b M n × V) :=
  ∃ x, hits A t a.1.1 a.1.2.1 x ∧ hits A t a.2 a.1.2.1 x

noncomputable def pairTest (b M : ℕ) [NeZero b] (A : Matrix X V F2) (t : X → Fin n) :
    Matrix (Moves V b M n × V) (Moves V b M n) F2 :=
  pick (Pair A t) Prod.fst + pick (Pair A t) (fun a => (a.2, a.1.2))

abbrev SquareIndex (V : Type*) (b M n : ℕ) := Moves V b M n × Fin (n + M)

def Square (A : Matrix X V F2) (t : X → Fin n) (a : SquareIndex V b M n) :=
  ∃ x, hits A t a.1.1 a.1.2.1 x ∧ hits A t a.1.1 a.2 x

noncomputable def squareTest (b M : ℕ) [NeZero b] [NeZero M] (A : Matrix X V F2) (t : X → Fin n) :
    Matrix (SquareIndex V b M n) (Moves V b M n) F2 :=
  pick (Square A t) Prod.fst +
  pick (Square A t) (fun a => (a.1.1, a.1.2.1, step (digit M a.2.val) a.1.2.2)) +
  (pick (Square A t) (fun a => (a.1.1, a.2, a.1.2.2)) +
  pick (Square A t) (fun a => (a.1.1, a.2, step (digit M a.1.2.1.val) a.1.2.2)))

/-- Every nonzero row specifies a combination of one, two or four moves.
The zero rows are only padding. -/
noncomputable def tests (b M : ℕ) [NeZero b] [NeZero M] (A : Matrix X V F2) (t : X → Fin n) :=
  Matrix.fromRows (freeTest b M A t)
    (Matrix.fromRows (pairTest b M A t) (squareTest b M A t))

variable [Fintype V]

theorem tests_iff (g : Moves V b M n → F2) : tests b M A t *ᵥ g = 0 ↔ Compatible A t g := by
  classical
  rw [tests, fromRows_mulVec, fromRows_mulVec]
  constructor
  · intro h
    refine ⟨fun v z hz s => ?_, fun v w z x hv hw s => ?_, fun v z w x hz hw => funext fun s => ?_⟩
    · have he : (freeTest b M A t *ᵥ g) (v, z, s) = 0 := congrFun h (.inl _)
      simpa [freeTest, pick_eval, hz] using he
    · have he : (pairTest b M A t *ᵥ g) ((v, z, s), w) = 0 := congrFun h (.inr (.inl _))
      have hp : Pair A t ((v, z, s), w) := ⟨x, hv, hw⟩
      simpa [pairTest, add_mulVec, pick_eval, hp, add_eq_zero_iff_eq_neg, F2.neg_eq] using he
    · have he : (squareTest b M A t *ᵥ g) ((v, z, s), w) = 0 := congrFun h (.inr (.inr _))
      have hp : Square A t ((v, z, s), w) := ⟨x, hz, hw⟩
      simpa only [squareTest, add_mulVec, Pi.add_apply, pick_eval, ite_eq_left hp,
        add_eq_zero_iff_eq_neg, F2.neg_eq, delta]
        using he
  · intro h
    funext a
    rcases a with ⟨v, z, s⟩ | (⟨⟨v, z, s⟩, w⟩ | ⟨⟨v, z, s⟩, w⟩)
    · change (freeTest b M A t *ᵥ g) (v, z, s) = 0
      rw [freeTest, pick_eval]
      split
      · exact h.free v z ‹_› s
      · rfl
    · change (pairTest b M A t *ᵥ g) ((v, z, s), w) = 0
      by_cases hp : Pair A t ((v, z, s), w)
      · obtain ⟨x, hv, hw⟩ := hp
        have hp : Pair A t ((v, z, s), w) := ⟨x, hv, hw⟩
        simp [pairTest, add_mulVec, pick_eval, hp, h.same v w z x hv hw s, F2.add_self]
      · simp [pairTest, add_mulVec, pick_eval, hp]
    · change (squareTest b M A t *ᵥ g) ((v, z, s), w) = 0
      by_cases hp : Square A t ((v, z, s), w)
      · obtain ⟨x, hz, hw⟩ := hp
        have hp : Square A t ((v, z, s), w) := ⟨x, hz, hw⟩
        simpa only [squareTest, add_mulVec, Pi.add_apply, pick_eval, ite_eq_left hp,
        add_eq_zero_iff_eq_neg, F2.neg_eq, delta]
          using congrFun (h.square v z w x hz hw) s
      · simp [squareTest, add_mulVec, pick_eval, hp]

end Tests

/-! ## What the mixed rows span -/

/-- Span of the combinations of a matrix `B` that commute with `L`.
The hypothesis is on the dual side, where one can integrate differences. -/
theorem mix {I J U W : Type*} [Fintype I] [Fintype J] [Fintype U] [Finite W]
    (B : Matrix J I F2) (L : Matrix U I F2) (R : Matrix W J F2)
    (h : ∀ e, R *ᵥ (B *ᵥ e) = 0 ↔ ∃ f, B *ᵥ e = B *ᵥ (f ᵥ* L)) :
    LinearCode.ofGenerator (R * B) = LinearCode.ofGenerator B ⊓ LinearCode.ofCheck L := by
  let := Fintype.ofFinite W
  apply le_antisymm
  · apply le_inf
    · intro x hx
      obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.mp hx
      exact LinearCode.mem_ofGenerator.mpr ⟨_, vecMul_vecMul c R B⟩
    intro x hx
    rw [← LinearCode.dual_ofGenerator, LinearCode.mem_dual]
    intro y hy
    obtain ⟨f, rfl⟩ := LinearCode.mem_ofGenerator.mp hy
    have hu : f ᵥ* L ∈ (LinearCode.ofGenerator (R * B)).dual := by
      rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, ← mulVec_mulVec]
      exact (h _).mpr ⟨_, rfl⟩
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.mp hu _ hx
  · intro x hx
    rw [← LinearCode.dual_dual (LinearCode.ofGenerator _), LinearCode.mem_dual]
    intro y hy
    rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, ← mulVec_mulVec] at hy
    obtain ⟨f, hf⟩ := (h y).mp hy
    have hz : y - f ᵥ* L ∈ (LinearCode.ofGenerator B).dual := by
      rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, mulVec_sub, hf, sub_self]
    have hl : x ∈ (LinearCode.ofGenerator L).dual := by
      rw [LinearCode.dual_ofGenerator]; exact hx.2
    have he := LinearCode.mem_dual.mp hz _ hx.1
    rwa [dotProduct_comm, sub_dotProduct, LinearCode.mem_dual.mp hl (f ᵥ* L)
      (LinearCode.mem_ofGenerator.mpr ⟨_, rfl⟩), sub_zero] at he

theorem fromRows_span {I J U : Type*} [Finite J] [Finite U]
    (B : Matrix J I F2) (L : Matrix U I F2) :
    LinearCode.ofGenerator (Matrix.fromRows B L) =
      LinearCode.ofGenerator B ⊔ LinearCode.ofGenerator L := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite U
  ext e
  rw [LinearCode.mem_ofGenerator, Submodule.mem_sup]
  constructor
  · rintro ⟨f, rfl⟩
    rw [vecMul_fromRows]
    exact ⟨_, LinearCode.mem_ofGenerator.mpr ⟨_, rfl⟩,
      _, LinearCode.mem_ofGenerator.mpr ⟨_, rfl⟩, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨f, rfl⟩ := LinearCode.mem_ofGenerator.mp hu
    obtain ⟨g, rfl⟩ := LinearCode.mem_ofGenerator.mp hv
    exact ⟨Sum.elim f g, vecMul_fromRows B L _⟩

section Generate

variable [Fintype V] [DecidableEq V] [Fintype X]

omit [NeZero M] [NeZero b] [Fintype V] in
theorem copies_span {I J : Type*} [Finite V] [Finite I] (B : Matrix I J F2) (e : V × J → F2) :
    e ∈ LinearCode.ofGenerator (copies V B) ↔
      ∀ v, (fun j => e (v, j)) ∈ LinearCode.ofGenerator B := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite I
  have he (f : V × I → F2) (v : V) (j : J) :
      (f ᵥ* copies V B) (v, j) = ((fun i => f (v, i)) ᵥ* B) j := by
    simp [vecMul, dotProduct, copies, Fintype.sum_prod_type, mul_ite]
  simp_rw [LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨f, rfl⟩ v
    exact ⟨_, funext fun j => (he f v j).symm⟩
  · intro h
    choose f hf using h
    refine ⟨Function.uncurry f, funext fun ⟨v, j⟩ => ?_⟩
    rw [he]
    exact congrFun (hf v) j

noncomputable def inner (b M : ℕ) [NeZero b] [NeZero M] (A : Matrix X V F2) (t : X → Fin n) :=
  tests b M A t * copies V (phase b M n)

variable [NeZero n]

omit [Fintype X] in
theorem inner_span [Finite X] (hs : Separated M A t) (e : Wire V b M n → F2) :
    e ∈ LinearCode.ofGenerator (inner b M A t) ↔
      checks b M A t *ᵥ e = 0 ∧ read V b M n e = 0 := by
  let := Fintype.ofFinite X
  rw [inner, mix _ (link b M A t) _
    (fun u => (tests_iff _).trans (compatible_iff hs u)), Submodule.mem_inf, copies_span,
    LinearCode.mem_ofCheck, kernel]
  have hl : link b M A t *ᵥ e = 0 ↔ ∀ x s, ∑ v, A x v * e (v, t x, s) = 0 := by
    rw [funext_iff, Prod.forall]
    simp only [link_eval, Pi.zero_apply]
  rw [hl]
  have hX (v : V) : wire e v ∈ (code b M n).C_X.dual ↔ bit b M n *ᵥ wire e v = 0 := by
    rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  have hZ (v : V) : wire e v ∈ (code b M n).C_Z ↔
      (fun j => e (v, j)) ∈ LinearCode.ofGenerator (phase b M n) := by
    rw [code, CSSCode.ofCheck_C_Z]; rfl
  constructor
  · rintro ⟨he, hx⟩
    refine ⟨⟨fun v => (hX v).mp ((code b M n).C_Z_le_C_X_dual ((hZ v).mpr (he v))), hx⟩,
      funext fun v => ?_⟩
    have hh := LinearCode.mem_dual.mp (section_dual (0 : Fin n)) _ ((hZ v).mpr (he v))
    rw [dotProduct_comm, section_eval] at hh
    exact hh
  · rintro ⟨⟨he, hx⟩, hr⟩
    refine ⟨fun v => (hZ v).mp (phase_trivial ((hX v).mpr (he v)) 0 ?_), hx⟩
    rw [section_eval]
    exact congrFun hr v

end Generate

section Lift

variable {Z : Type*} {D : Matrix Z V F2}

/-- A straight lift of each outer phase check at state zero. -/
def lifts (b M n : ℕ) [NeZero b] (D : Matrix Z V F2) : Matrix Z (Wire V b M n) F2 :=
  Matrix.of fun i => straight n 0 (D.row i)

omit [NeZero M] in
theorem lifts_eval [Fintype Z] (f : Z → F2) :
    f ᵥ* lifts b M n D = straight n 0 (f ᵥ* D) := by
  funext ⟨v, i, s⟩
  simp [vecMul, dotProduct, lifts, straight, path, sum_mul, mul_assoc]

/-- A generating matrix of phase checks for the linked code. -/
noncomputable def generators (b M : ℕ) [NeZero b] [NeZero M] [Fintype V] [DecidableEq V]
    (A : Matrix X V F2) (t : X → Fin n) (D : Matrix Z V F2) :=
  Matrix.fromRows (inner b M A t) (lifts b M n D)

variable [Fintype V] [DecidableEq V] [Finite X] [Finite Z] [NeZero n] {C : CSSCode V}

/-- Completeness of the explicit phase checks. After removing a lift of
the readout, the remaining operator is in the span of the local tests. -/
theorem generated (hs : Separated M A t) (hA : LinearCode.ofGenerator A = C.C_X)
    (hD : LinearCode.ofGenerator D = C.C_Z) :
    LinearCode.ofGenerator (generators b M A t D) = (linked b M C A t).C_Z := by
  let := Fintype.ofFinite Z
  rw [generators, fromRows_span]
  apply le_antisymm
  · apply sup_le
    · intro e he
      obtain ⟨hx, hz⟩ := (inner_span hs e).mp he
      exact phase_mem.mpr ⟨hx, hz ▸ C.C_Z.zero_mem⟩
    · intro e he
      obtain ⟨f, rfl⟩ := LinearCode.mem_ofGenerator.mp he
      rw [lifts_eval]
      exact straight_mem hA (hD ▸ LinearCode.mem_ofGenerator.mpr ⟨f, rfl⟩) 0
  · intro e he
    have hr := (phase_mem.mp he).2
    have hu := straight_mem (A := A) (t := t) hA hr (0 : State b M)
    refine Submodule.mem_sup.mpr ⟨e + straight n 0 (read V b M n e), (inner_span hs _).mpr
      ⟨(dual (C := C)).mp (Submodule.add_mem _ he.1 hu.1), ?_⟩,
      straight n 0 (read V b M n e), ?_, ?_⟩
    · rw [map_add, read_straight, F2.vec_add_self]
    · rw [← hD, LinearCode.mem_ofGenerator] at hr
      obtain ⟨f, hf⟩ := hr
      exact LinearCode.mem_ofGenerator.mpr ⟨f, by rw [lifts_eval, hf]⟩
    · rw [add_assoc, F2.vec_add_self, add_zero]

end Lift

/-! ## Incidences -/

section Pick

variable {I J K : Type*} {P : I → Prop} {f : I → J} [DecidableEq J]

theorem pick_rows [Fintype J] : (pick P f).RowWeightLe 1 := by
  classical
  intro i
  change hammingNorm (if P i then (Pi.single (f i) 1 : J → F2) else 0) ≤ 1
  split
  · exact le_of_eq (hammingNorm_single _ one_ne_zero)
  · simp

theorem pick_incidence {i : I} {j : J} (h : pick P f i j ≠ 0) : P i ∧ f i = j := by
  classical
  change (if P i then (Pi.single (f i) 1 : J → F2) else 0) j ≠ 0 at h
  split at h
  · refine ⟨‹_›, ?_⟩
    by_contra he
    exact h (Pi.single_eq_of_ne (Ne.symm he) _)
  · exact (h rfl).elim

theorem pick_bound [Fintype I] (j : J) (tag : I → K) (S : Finset K)
    (h : ∀ i, P i → f i = j → tag i ∈ S)
    (hi : ∀ i i', P i → P i' → f i = f i' → tag i = tag i' → i = i') :
    hammingNorm ((pick P f).col j) ≤ #S := by
  unfold hammingNorm
  refine card_le_card_of_injOn tag ?_ ?_
  · intro i h0
    obtain ⟨hp, he⟩ := pick_incidence (P := P) (f := f) (i := i) (j := j) (mem_filter.mp h0).2
    exact h i hp he
  · intro i h₁ i' h₂ ht
    obtain ⟨hp, he⟩ := pick_incidence (P := P) (f := f) (i := i) (j := j) (mem_filter.mp h₁).2
    obtain ⟨hp', he'⟩ := pick_incidence (P := P) (f := f) (i := i') (j := j) (mem_filter.mp h₂).2
    exact hi i i' hp hp' (he.trans he'.symm) ht

omit [DecidableEq J] in
theorem add_rows [Fintype J] {B L : Matrix I J F2} {r s : ℕ}
    (hB : B.RowWeightLe r) (hL : L.RowWeightLe s) : (B + L).RowWeightLe (r + s) :=
  fun i => (hammingNorm_add_le (B.row i) (L.row i)).trans (Nat.add_le_add (hB i) (hL i))

omit [DecidableEq J] in
theorem add_cols [Fintype I] {B L : Matrix I J F2} {r s : ℕ}
    (hB : B.ColWeightLe r) (hL : L.ColWeightLe s) : (B + L).ColWeightLe (r + s) :=
  fun i => (hammingNorm_add_le (B.col i) (L.col i)).trans (Nat.add_le_add (hB i) (hL i))

omit [DecidableEq J] in
theorem stack_cols [Fintype I] [Fintype K] {B : Matrix I J F2} {L : Matrix K J F2} {r s : ℕ}
    (hB : B.ColWeightLe r) (hL : L.ColWeightLe s) : (B.fromRows L).ColWeightLe (r + s) := by
  intro i
  have he : (B.fromRows L).col i = Sum.elim (B.col i) (L.col i) := by
    funext j; cases j <;> rfl
  rw [he, F2.hammingNorm_sumElim]
  exact Nat.add_le_add (hB i) (hL i)

end Pick

section Weights

variable [Fintype V] [DecidableEq V] {r : ℕ}

omit [NeZero M] in
theorem free_cols : (freeTest b M A t).ColWeightLe 1 := by
  intro j
  rw [freeTest]
  refine (pick_bound j (fun _ => ()) univ (fun _ _ _ => mem_univ _) ?_).trans (by simp)
  exact fun _ _ _ _ he _ => he

omit [NeZero b] [NeZero M] [DecidableEq V] in
theorem partners (hs : Separated M A t) (h : A.RowWeightLe r) (v : V) (z : Fin (n + M)) :
    ∃ S : Finset V, #S ≤ r ∧ ∀ w x, hits A t v z x → hits A t w z x → w ∈ S := by
  by_cases hx : ∃ x, hits A t v z x
  · obtain ⟨x, hx⟩ := hx
    refine ⟨univ.filter (fun w => A x w ≠ 0), h x, fun w y hv hw => ?_⟩
    rw [hs v z x y hx hv]
    exact mem_filter.mpr ⟨mem_univ _, hw.1⟩
  · exact ⟨∅, by simp, fun _ x hv _ => (hx ⟨x, hv⟩).elim⟩

omit [NeZero M] in
theorem pair_cols (hs : Separated M A t) (h : A.RowWeightLe r) :
    (pairTest b M A t).ColWeightLe (2 * r) := by
  rw [two_mul]
  apply add_cols
  · rintro ⟨v, z, s⟩
    obtain ⟨S, hw, hS⟩ := partners hs h v z
    refine (pick_bound _ Prod.snd S ?_ (fun _ _ _ _ he ht => Prod.ext he ht)).trans hw
    rintro ⟨⟨u, z', s'⟩, w⟩ ⟨x, hu, hw⟩ he
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact hS w x hu hw
  · rintro ⟨v, z, s⟩
    obtain ⟨S, hw, hS⟩ := partners hs h v z
    refine (pick_bound _ (fun a => a.1.1) S ?_ ?_).trans hw
    · rintro ⟨⟨u, z', s'⟩, w⟩ ⟨x, hu, hw⟩ he
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
      exact hS u x hw hu
    · intro i i' _ _ he ht
      exact Prod.ext (Prod.ext ht (Prod.mk.inj he).2) (Prod.mk.inj he).1

omit [Fintype V] [DecidableEq V] [NeZero b] in
theorem partner_digit (hs : Separated M A t) {v : V} {z w w' : Fin (n + M)} {x y : X}
    (hx : hits A t v z x) (hw : hits A t v w x)
    (hy : hits A t v z y) (hw' : hits A t v w' y)
    (he : digit M w.val = digit M w'.val) : w = w' := by
  obtain rfl := hs v z x y hx hy
  exact digit_inj hw.2 hw'.2 he

/-- Bound one corner of a square by labeling a row with the other digit.
The map `k` is either the identity or a step in that digit. -/
theorem first_corner (hs : Separated M A t)
    (k : Fin M → State b M → State b M) (hk : ∀ d, Function.Injective (k d)) :
    (pick (Square (b := b) (M := M) A t)
      (fun a => (a.1.1, a.1.2.1, k (digit M a.2.val) a.1.2.2))).ColWeightLe M := by
  intro j
  refine (pick_bound j (fun a => digit M a.2.val) univ
    (fun _ _ _ => mem_univ _) ?_).trans (by simp)
  rintro ⟨⟨v, z, s⟩, w⟩ ⟨⟨v', z', s'⟩, w'⟩ ⟨x, hx, hw⟩ ⟨y, hy, hw'⟩ he ht
  obtain ⟨rfl, rfl, he⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  obtain rfl := partner_digit hs hx hw hy hw' ht
  obtain rfl := hk _ he
  rfl

theorem second_corner (hs : Separated M A t)
    (k : Fin M → State b M → State b M) (hk : ∀ d, Function.Injective (k d)) :
    (pick (Square (b := b) (M := M) A t)
      (fun a => (a.1.1, a.2, k (digit M a.1.2.1.val) a.1.2.2))).ColWeightLe M := by
  intro j
  refine (pick_bound j (fun a => digit M a.1.2.1.val) univ
    (fun _ _ _ => mem_univ _) ?_).trans (by simp)
  rintro ⟨⟨v, z, s⟩, w⟩ ⟨⟨v', z', s'⟩, w'⟩ ⟨x, hx, hw⟩ ⟨y, hy, hw'⟩ he ht
  obtain ⟨rfl, rfl, he⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  obtain rfl := partner_digit hs hw hx hw' hy ht
  obtain rfl := hk _ he
  rfl

theorem square_cols (hs : Separated M A t) :
    (squareTest b M A t).ColWeightLe (4 * M) := by
  rw [show 4 * M = M + M + (M + M) by omega]
  exact add_cols (add_cols (first_corner hs (fun _ => id) (fun _ => Function.injective_id))
    (first_corner hs step step_inj))
    (add_cols (second_corner hs (fun _ => id) (fun _ => Function.injective_id))
      (second_corner hs step step_inj))

theorem tests_cols (hs : Separated M A t) (h : A.RowWeightLe r) :
    (tests b M A t).ColWeightLe (1 + 2 * r + 4 * M) := by
  rw [add_assoc]
  exact stack_cols free_cols (stack_cols (pair_cols hs h) (square_cols hs))

theorem tests_rows : (tests b M A t).RowWeightLe 4 := by
  rintro (a | (a | a))
  · have h : (freeTest b M A t).RowWeightLe 1 := pick_rows
    exact (h a).trans (by decide)
  · have h : (pairTest b M A t).RowWeightLe 2 := add_rows pick_rows pick_rows
    exact (h a).trans (by decide)
  · have h : (squareTest b M A t).RowWeightLe 4 :=
      add_rows (add_rows pick_rows pick_rows) (add_rows pick_rows pick_rows)
    exact h a

theorem inner_rows : (inner b M A t).RowWeightLe (8 * M) := by
  intro i
  rw [inner, row_mul_eq_vecMul_row, ← mulVec_transpose]
  refine (SmallSetFlip.hammingNorm_mulVec_le _
    (Δ := 2 * M) (fun j => copies_rows phase_rows j) _).trans ?_
  exact (Nat.mul_le_mul_left _ (tests_rows i)).trans_eq (by ring)

theorem inner_cols (hs : Separated M A t) (h : A.RowWeightLe r) :
    (inner b M A t).ColWeightLe ((1 + 2 * r + 4 * M) * (2 * M)) := by
  intro i
  rw [inner, col_mul_eq_mulVec_col]
  exact (SmallSetFlip.hammingNorm_mulVec_le _ (tests_cols hs h) _).trans
    (Nat.mul_le_mul_left _ (copies_cols phase_cols i))

variable {Z : Type*} {D : Matrix Z V F2} {d : ℕ}

omit [NeZero M] [DecidableEq V] in
theorem lifts_rows (h : D.RowWeightLe d) : (lifts b M n D).RowWeightLe (d * n) := by
  intro z
  change hammingNorm (straight n (0 : State b M) (D.row z)) ≤ _
  rw [weight_straight]
  exact Nat.mul_le_mul_right n (h z)

omit [NeZero M] [DecidableEq V] [Fintype V] in
theorem lifts_cols [Fintype Z] (h : D.ColWeightLe d) : (lifts b M n D).ColWeightLe d := by
  rintro ⟨v, i, s⟩
  have he : (lifts b M n D).col (v, i, s) = if s = 0 then D.col v else 0 := by
    funext z
    by_cases hs : s = 0 <;> simp [lifts, straight, path, line, hs]
  rw [he]
  split
  · exact h v
  · simp

theorem generators_rows (h : D.RowWeightLe d) :
    (generators b M A t D).RowWeightLe (max (8 * M) (d * n)) := by
  rintro (i | i)
  · exact (inner_rows i).trans (le_max_left _ _)
  · exact (lifts_rows h i).trans (le_max_right _ _)

theorem generators_cols [Fintype Z] (hs : Separated M A t) (ha : A.RowWeightLe r)
    (hd : D.ColWeightLe d) :
    (generators b M A t D).ColWeightLe ((1 + 2 * r + 4 * M) * (2 * M) + d) :=
  stack_cols (inner_cols hs ha) (lifts_cols hd)

end Weights

end WindowCode.Linked
