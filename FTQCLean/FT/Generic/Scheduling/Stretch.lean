/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Reorder

/-!
# A circuit in time steps with a step of wait locations before every step

Gottesman, Definition 10.1, item 3, with Section 15.8.3. A circuit `s` runs in the time steps `τ`.
The circuit `s.stretch τ w` runs the step `t` of `s` at the step `2 t + 1`, and at the step `2 t`
every system of a location of the step `t` has the wait location `w b`. Every system in use has a
location in every step, and from every even step on the first location on every system is a wait
location. So every even step is a cut before which the next location on each system has the shape
of a wait (`Kit.ACircuit.FirstIn`), as the causal argument of Theorem 15.5 needs at the cuts
between the blocks of records. The first location on every system is a wait location as well.

## Main definitions

* `Kit.KSpec.SWait`: the wait locations, a location of `s` and one of its systems.
* `Kit.KSpec.stretch`: the circuit with the steps of wait locations.
* `Kit.KSpec.stretchCut`: the position of a time step.

## Main statements

* `Kit.KSpec.isSched_stretch`, `Kit.KSpec.isFull_stretch`: **the circuit runs in time steps**,
  every system in use in a location at every step, and `Kit.KSpec.lt_stretchCut_iff`: every step is
  a cut.
* `Kit.KSpec.firstIn_stretch`: **from every even step on the first location on every system is a
  wait location.**
* `Kit.KSpec.stretch_n_le`: the number of locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3.
-/

open Finset

namespace HilbertMB

namespace Kit

namespace KSpec

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type}
  (s : KSpec A Out)

/-- **The wait locations**: a location of `s` and one of its systems, which waits in the step
before the location. -/
abbrev SWait : Type := Σ j : Fin (s.n + 2), s.circ.blk j

variable (τ : Fin (s.n + 2) → ℕ) (w : s.B → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ)

/-- **The time steps**: the location `j` at the step `2 τ j + 1`, its wait locations at `2 τ j`. -/
def stretchTime : s.SWait ⊕ Fin (s.n + 2) → ℕ :=
  Sum.elim (fun x => 2 * τ x.1) fun j => 2 * τ j + 1

/-- **The locations**: the wait locations and those of `s`. -/
def stretchData : LocData A s.B s.M (s.SWait ⊕ Fin (s.n + 2)) :=
  s.circ.prog.data.before fun x => w x.2.val

theorem two_le_card_stretch : 2 ≤ Fintype.card (s.SWait ⊕ Fin (s.n + 2)) := by
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

theorem map_pos_inl (x : s.SWait) :
    univ.map ((s.stretchData w).pos (.inl x)) = univ.map (w x.2.val).2.1 := rfl

theorem map_pos_inr (j : Fin (s.n + 2)) :
    univ.map ((s.stretchData w).pos (.inr j)) = s.circ.blk j := rfl

variable {s τ w}

theorem mem_pos_inl (hw : ∀ b, univ.map (w b).2.1 = {b}) {x : s.SWait} {b : s.B} :
    b ∈ univ.map ((s.stretchData w).pos (.inl x)) ↔ b = x.2.val := by
  rw [map_pos_inl, hw, mem_singleton]

/-- The location of `s` of a location of the circuit. -/
def sloc : s.SWait ⊕ Fin (s.n + 2) → Fin (s.n + 2) :=
  Sum.elim (fun x => x.1) id

theorem mem_blk_sloc (hw : ∀ b, univ.map (w b).2.1 = {b}) {x : s.SWait ⊕ Fin (s.n + 2)} {b : s.B}
    (hb : b ∈ univ.map ((s.stretchData w).pos x)) : b ∈ s.circ.blk (sloc x) := by
  rcases x with ⟨j, b', hb'⟩ | j
  · rw [mem_pos_inl hw] at hb
    exact hb ▸ hb'
  · exact hb

theorem stretchTime_ge (x : s.SWait ⊕ Fin (s.n + 2)) : 2 * τ (sloc x) ≤ s.stretchTime τ x := by
  rcases x with x | j
  · exact le_rfl
  · exact Nat.le_succ _

theorem stretchTime_le (x : s.SWait ⊕ Fin (s.n + 2)) :
    s.stretchTime τ x ≤ 2 * τ (sloc x) + 1 := by
  rcases x with x | j
  · exact Nat.le_succ _
  · exact le_rfl

/-- **Two locations of one time step are independent.** -/
theorem indep_stretch (hτ : s.circ.prog.IsSched id τ) (hw : ∀ b, univ.map (w b).2.1 = {b})
    (x y : s.SWait ⊕ Fin (s.n + 2)) (hxy : x ≠ y) (he : s.stretchTime τ x = s.stretchTime τ y) :
    (s.stretchData w).Indep x y := by
  rcases x with ⟨j, b, hb⟩ | j <;> rcases y with ⟨j', b', hb'⟩ | j'
  · have hjj : τ j = τ j' := by
      change 2 * τ j = 2 * τ j' at he
      omega
    refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    rw [map_pos_inl, map_pos_inl, hw, hw, disjoint_singleton]
    rintro rfl
    rcases lt_trichotomy j j' with h | rfl | h
    · have h1 := (hτ j j' h hjj.ge).1
      rw [image_id, image_id] at h1
      exact disjoint_left.1 h1 hb hb'
    · exact hxy rfl
    · have h1 := (hτ j' j h hjj.le).1
      rw [image_id, image_id] at h1
      exact disjoint_left.1 h1 hb' hb
  · change 2 * τ j = 2 * τ j' + 1 at he
    omega
  · change 2 * τ j + 1 = 2 * τ j' at he
    omega
  · have hjj : τ j = τ j' := by
      change 2 * τ j + 1 = 2 * τ j' + 1 at he
      omega
    have hne : j ≠ j' := fun h => hxy (h ▸ rfl)
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨h1, h2, h3, h4⟩ := hτ j j' h hjj.ge
      rw [image_id, image_id] at h1
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hτ j' j h hjj.le
      rw [image_id, image_id] at h1
      exact LocData.Indep.symm (D := s.stretchData w) (x := .inr j') (y := .inr j)
        ⟨h1, h2, h3, h4⟩

/-- **Every system in use has a location at every step.** -/
theorem full_stretch (hf : s.circ.prog.IsFull τ) (hw : ∀ b, univ.map (w b).2.1 = {b})
    (x y : s.SWait ⊕ Fin (s.n + 2)) (b : s.B) (hx : b ∈ univ.map ((s.stretchData w).pos x))
    (hy : b ∈ univ.map ((s.stretchData w).pos y)) (hlt : s.stretchTime τ x < s.stretchTime τ y) :
    ∃ z, b ∈ univ.map ((s.stretchData w).pos z) ∧ s.stretchTime τ z + 1 = s.stretchTime τ y := by
  rcases y with ⟨j, b', hb'⟩ | j
  · rw [mem_pos_inl hw] at hy
    subst hy
    have h1 := stretchTime_ge (τ := τ) x
    change _ < 2 * τ j at hlt
    obtain ⟨k, hk, hkt⟩ := hf (sloc x) j b (mem_blk_sloc hw hx) hb' (by omega)
    refine ⟨.inr k, hk, ?_⟩
    change 2 * τ k + 1 + 1 = 2 * τ j
    omega
  · rw [map_pos_inr] at hy
    refine ⟨.inl ⟨j, b, hy⟩, ?_, rfl⟩
    rw [mem_pos_inl hw]

/-- The number of wait locations: at most `a` for each location on at most `a` systems. -/
theorem card_sWait_le {a : ℕ} (h : ∀ j, #(s.circ.blk j) ≤ a) :
    Fintype.card s.SWait ≤ a * (s.n + 2) := by
  rw [Fintype.card_sigma]
  refine (sum_le_sum fun j _ => (Fintype.card_coe (s.circ.blk j)).trans_le (h j)).trans ?_
  simp [mul_comm]

variable [Inhabited Lb]

variable (s τ w)

/-- **The circuit with a step of wait locations before every step**, the locations in the order
of their times. -/
noncomputable def stretch : KSpec A Out :=
  timed (s.stretchData w) (s.stretchTime τ) s.two_le_card_stretch s.circ.m0 s.circ.read

/-- The time step of a location of the circuit. -/
noncomputable def stretchSched : Fin ((s.stretch τ w).n + 2) → ℕ :=
  s.stretchTime τ ∘ timeEnum (s.stretchTime τ) s.two_le_card_stretch

omit [Inhabited Lb] in
/-- **The position of the time step `c`.** -/
noncomputable def stretchCut (c : ℕ) : ℕ :=
  timeCut (s.stretchTime τ) s.two_le_card_stretch c

theorem lt_stretchCut_iff (c : ℕ) (i : Fin ((s.stretch τ w).n + 2)) :
    i.val < s.stretchCut τ c ↔ s.stretchSched τ w i < c :=
  lt_timeCut_iff _ _

theorem stretchCut_le (c : ℕ) : s.stretchCut τ c ≤ (s.stretch τ w).n + 2 :=
  timeCut_le _ _ c

omit [Inhabited Lb] in
theorem stretchCut_zero : s.stretchCut τ 0 = 0 :=
  timeCut_zero _ _

variable {s τ}

/-- **The circuit runs in its time steps**: the locations of one step are independent. -/
theorem isSched_stretch (hτ : s.circ.prog.IsSched id τ) (hw : ∀ b, univ.map (w b).2.1 = {b}) :
    (s.stretch τ w).circ.prog.IsSched id (s.stretchSched τ w) := by
  intro i j hij hle
  rw [image_id, image_id]
  exact indep_stretch hτ hw _ _ (fun h => absurd ((timeEnum _ _).injective h) hij.ne)
    (le_antisymm (monotone_timeEnum _ _ hij.le) hle)

/-- **Every system in use has a location at every step.** -/
theorem isFull_stretch (hf : s.circ.prog.IsFull τ) (hw : ∀ b, univ.map (w b).2.1 = {b}) :
    (s.stretch τ w).circ.prog.IsFull (s.stretchSched τ w) := by
  intro i j b hi hj hij
  obtain ⟨z, h1, h3⟩ := full_stretch hf hw _ _ b hi hj hij
  obtain ⟨k, rfl⟩ := (timeEnum (s.stretchTime τ) s.two_le_card_stretch).surjective z
  exact ⟨k, h1, h3⟩

variable {w}

/-- **The circuit runs in time steps, every step a cut.** -/
theorem inTimeStepsCut_stretch (hτ : s.circ.prog.IsSched id τ) (hf : s.circ.prog.IsFull τ)
    (hw : ∀ b, univ.map (w b).2.1 = {b}) (c : ℕ) :
    (s.stretch τ w).InTimeStepsCut (s.stretchCut τ c) :=
  ⟨s.stretchSched τ w, c, isSched_stretch w hτ hw, isFull_stretch w hf hw,
    fun i => s.lt_stretchCut_iff τ w c i⟩

/-- **From every even step on the first location on every system is a wait location**, of a shape
in `Q`. -/
theorem firstIn_stretch {Q : A.Sh → Prop} (hQ : ∀ b, Q (w b).1)
    (hw : ∀ b, univ.map (w b).2.1 = {b}) (c : ℕ) :
    (s.stretch τ w).circ.FirstIn Q (s.stretchCut τ (2 * c)) := by
  intro b i hi
  have key : (s.stretchData w).nxt (timeList (s.stretchTime τ) s.two_le_card_stretch
      fun x => ¬ s.stretchTime τ x < 2 * c) b =
        some (timeEnum (s.stretchTime τ) s.two_le_card_stretch i) :=
    (nxt_timed (D := s.stretchData w) (T := s.stretchTime τ) s.two_le_card_stretch s.circ.m0
      s.circ.read (2 * c) b).symm.trans (congrArg (Option.map _) hi)
  change Q ((s.stretchData w).sh (timeEnum (s.stretchTime τ) s.two_le_card_stretch i))
  generalize timeEnum (s.stretchTime τ) s.two_le_card_stretch i = x at key
  rcases x with y | j
  · exact hQ _
  · exfalso
    have hb := List.find?_some key
    simp only [decide_eq_true_eq] at hb
    have hm := (mem_timeList _ _).1 (List.mem_of_find?_eq_some key)
    change ¬ 2 * τ j + 1 < 2 * c at hm
    rw [map_pos_inr] at hb
    have hle := LocData.le_of_nxt_timeList (s.stretchTime τ) s.two_le_card_stretch key
      (y := .inl ⟨j, b, hb⟩) (by change ¬ 2 * τ j < 2 * c; omega) ((mem_pos_inl hw).2 rfl)
    change 2 * τ j + 1 ≤ 2 * τ j at hle
    omega

/-- **The first location on every system is a wait location.** -/
theorem firstIn_stretch_zero {Q : A.Sh → Prop} (hQ : ∀ b, Q (w b).1)
    (hw : ∀ b, univ.map (w b).2.1 = {b}) : (s.stretch τ w).circ.FirstIn Q 0 := by
  have h := firstIn_stretch (s := s) (τ := τ) hQ hw 0
  rwa [Nat.mul_zero, stretchCut_zero] at h

variable (τ w) in
theorem stretch_n_add_two : (s.stretch τ w).n + 2 = Fintype.card s.SWait + (s.n + 2) := by
  change Fintype.card (s.SWait ⊕ Fin (s.n + 2)) - 2 + 2 = _
  rw [Nat.sub_add_cancel s.two_le_card_stretch, Fintype.card_sum, Fintype.card_fin]

variable (τ w) in
/-- **The number of locations**: at most `a + 1` times that of `s`, for locations on at most `a`
systems. -/
theorem stretch_n_le {a : ℕ} (h : ∀ j, #(s.circ.blk j) ≤ a) :
    (s.stretch τ w).n + 2 ≤ (a + 1) * (s.n + 2) := by
  rw [stretch_n_add_two, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (card_sWait_le h) _

end KSpec

end Kit

end HilbertMB
